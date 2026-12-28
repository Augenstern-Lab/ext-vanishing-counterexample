module

public import Ext12.Socle
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Block multiplication and descent of a cubic along the trace relations. -/

@[expose] public section
noncomputable section
open LinearMap Module Function
open scoped TensorProduct
namespace Ext12

/-- The polarization data of one quartic block. -/
structure Block (k T P : Type*) [Field k] [AddCommGroup T] [Module k T]
    [AddCommGroup P] [Module k P] where
  mu : T →ₗ[k] T →ₗ[k] P
  form : P →ₗ[k] Dual k P
  mu_comm : ∀ x y, mu x y = mu y x
  form_comm : ∀ p q, form p q = form q p
  nonsingular : ∀ p, (∀ r, form p r = 0) → p = 0
  polar : ∀ x y z t, form (mu x y) (mu z t) = form (mu y z) (mu x t)

/-- The constraints are allowed to be evaluated in a larger ambient space
even when the evaluation map on C is not injective. -/
structure Frame (k J T Q W C : Type*) [Field k]
    [AddCommGroup T] [Module k T] [AddCommGroup Q] [Module k Q]
    [AddCommGroup W] [Module k W] [AddCommGroup C] [Module k C] where
  label : J → Dual k W
  inc : Q →ₗ[k] (J → T)
  view : C →ₗ[k] (J → T)
  a : W →ₗ[k] Q →ₗ[k] C
  coherent : ∀ w q j, view (a w q) j = label j w • inc q j
  onto : Surjective (TensorProduct.lift a)
  base : W
  normal : ∀ j, label j base = 1
  faithful : Injective (a base)

variable {k J T P Q W C : Type*} [Field k]
    [AddCommGroup T] [Module k T] [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q] [AddCommGroup W] [Module k W]
    [AddCommGroup C] [Module k C]

/-- The extra product is higher order, with prescribed symmetry on
multiplication by one more degree-one input. -/
structure Cubic (F : Frame k J T Q W C) where
  delta : Q →ₗ[k] Q →ₗ[k] Dual k C
  symm : ∀ x y, delta x y = delta y x
  cyclic : ∀ x y z w, delta x y (F.a w z) = delta y z (F.a w x)

namespace Block
variable (D : Block k T P) (F : Frame k J T Q W C)

def product : Q →ₗ[k] Q →ₗ[k] (J → P) :=
  LinearMap.mk₂ k (fun x y j => D.mu (F.inc x j) (F.inc y j))
    (by intros; funext j; simp)
    (by intros; funext j; simp)
    (by intros; funext j; simp)
    (by intros; funext j; simp)

theorem product_apply (x y : Q) (j : J) :
    D.product F x y j = D.mu (F.inc x j) (F.inc y j) := rfl

def evalB (F : Frame k J T Q W C) : Q →ₗ[k] Dual k C →ₗ[k] Dual k W :=
  LinearMap.mk₂ k (fun q b => b.comp (F.a.flip q))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)

theorem evalB_apply (q : Q) (b : Dual k C) (w : W) :
    evalB F q b w = b (F.a w q) := rfl

variable [Fintype J]

def pair : (J → P) →ₗ[k] (J → P) →ₗ[k] Dual k W :=
  LinearMap.mk₂ k (fun p r => ∑ j, D.form (p j) (r j) • F.label j)
    (by intros; simp [add_smul,Finset.sum_add_distrib])
    (by intros; simp [Finset.smul_sum,mul_smul])
    (by intros; simp [add_smul,Finset.sum_add_distrib])
    (by intros; simp [Finset.smul_sum,mul_smul])

theorem pair_apply (p r : J → P) (w : W) :
    D.pair F p r w = ∑ j, D.form (p j) (r j) * F.label j w := by
  simp [pair,LinearMap.sum_apply]

def mixed : Q →ₗ[k] (J → P) →ₗ[k] Dual k C :=
  LinearMap.mk₂ k (fun q p => ∑ j,
    (D.form (p j)).comp ((D.mu (F.inc q j)).comp ((LinearMap.proj j).comp F.view)))
    (by intros; ext; simp [LinearMap.sum_apply,Finset.sum_add_distrib])
    (by intros; ext; simp [LinearMap.sum_apply,Finset.mul_sum])
    (by intros; ext; simp [LinearMap.sum_apply,Finset.sum_add_distrib])
    (by intros; ext; simp [LinearMap.sum_apply,Finset.mul_sum])

theorem mixed_apply (q : Q) (p : J → P) (c : C) :
    D.mixed F q p c = ∑ j, D.form (p j) (D.mu (F.inc q j) (F.view c j)) := by
  simp [mixed,LinearMap.sum_apply]

def table (d : Cubic F) : Table k Q (J → P) (Dual k C) (Dual k W) where
  mu := D.product F
  delta := d.delta
  qp := D.mixed F
  pp := D.pair F
  qb := evalB F
  mu_symm x y := funext fun j => D.mu_comm _ _
  delta_symm := d.symm
  pp_symm p r := by
    ext w
    rw [pair_apply,pair_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * F.label j w) (D.form_comm _ _)
  quartic x y z := by
    ext c
    rw [mixed_apply,mixed_apply]
    exact Finset.sum_congr rfl fun j _ => D.polar _ _ _ _
  cubic x y z := by
    ext w
    exact d.cyclic x y z w
  mixed x y p := by
    ext w
    rw [pair_apply,evalB_apply,mixed_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [product_apply, F.coherent, map_smul, map_smul, smul_eq_mul, mul_comm,
      D.form_comm,D.mu_comm]


theorem perfect (d : Cubic F) : (D.table F d).Perfect where
  left q h := by
    apply F.faithful
    rw [map_zero]
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro b
    exact LinearMap.congr_fun (h b) F.base
  right b h := by
    apply LinearMap.dualMap_injective_of_surjective F.onto
    ext w q
    change b (F.a w q) = 0
    exact LinearMap.congr_fun (h q) w
  middle p h := by
    classical
    funext j
    apply D.nonsingular
    intro r
    have hr : D.pair F p (Pi.single j r) F.base = 0 :=
      LinearMap.congr_fun (h (Pi.single j r)) F.base
    rw [pair_apply, Fintype.sum_eq_single j] at hr
    · simpa [F.normal] using hr
    · intro i hi
      simp [Pi.single_eq_of_ne hi]

end Block

namespace Cubic

variable (F : Frame k J T Q W C)

/-- Descent from the generators W ⊗ Q. The third slot must annihilate
all relations, including those coming from the diagonal trace. -/
theorem descend (t : Q →ₗ[k] Q →ₗ[k] Dual k (W ⊗[k] Q))
    (rel : ∀ x y, ker (TensorProduct.lift F.a) ≤ ker (t x y))
    (sym : ∀ x y, t x y = t y x)
    (cyc : ∀ x y z w, t x y (w ⊗ₜ[k] z) = t y z (w ⊗ₜ[k] x)) :
    ∃ d : Cubic F, ∀ x y w z, d.delta x y (F.a w z) = t x y (w ⊗ₜ[k] z) := by
  let g := TensorProduct.lift F.a
  let r := (g.exists_rightInverse_of_surjective (range_eq_top.mpr F.onto)).choose
  have hr : g.comp r = LinearMap.id :=
    (g.exists_rightInverse_of_surjective (range_eq_top.mpr F.onto)).choose_spec
  let d : Q →ₗ[k] Q →ₗ[k] Dual k C :=
    LinearMap.mk₂ k (fun x y => (t x y).comp r)
      (by intros; ext; simp) (by intros; ext; simp)
      (by intros; ext; simp) (by intros; ext; simp)
  have hd (x y : Q) (w : W) (z : Q) : d x y (F.a w z) = t x y (w ⊗ₜ[k] z) := by
    let u := w ⊗ₜ[k] z
    have h : r (g u) - u ∈ ker g := by
      rw [mem_ker,map_sub,← LinearMap.comp_apply,hr,id_apply,sub_self]
    have h' := LinearMap.mem_ker.mp (rel x y h)
    rw [map_sub, sub_eq_zero] at h'
    exact h'
  exact ⟨⟨d, by intros; simp only [d, LinearMap.mk₂_apply]; rw [sym],
    by intros; rw [hd,hd,cyc]⟩, hd⟩

end Cubic
end Ext12
