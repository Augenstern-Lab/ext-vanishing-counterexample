module

public import Ext12.BalanceFourth
public import Mathlib.Tactic.LinearCombination

/-!
# Degree three, one block

The first parameter is extracted by evaluating the quadratic component of the
pair of functionals on the diagonal. Polarization allows us to work entirely
with ordinary bilinear forms on the dual. For functionals killed by this first
extraction, the remaining data are symmetric trilinear forms.
-/

@[expose] public noncomputable section

namespace Ext12.Balance

open Module

abbrev Form2 (k X : Type*) [Field k] [AddCommGroup X] [Module k X] :=
  X →ₗ[k] X →ₗ[k] k

abbrev Form3 (k X : Type*) [Field k] [AddCommGroup X] [Module k X] :=
  X →ₗ[k] X →ₗ[k] X →ₗ[k] k

variable {k X U H : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup U] [Module k U]

/-- The quotient by the factor `φ a` on the constrained quadratics.
The formula defines a linear map on the entire space of bilinear forms. -/
def qprobe (a : X) (δ : Dual k X) : Form2 k (Dual k X) →ₗ[k] Dual k (Dual k X) where
  toFun Q :=
    { toFun φ := Q φ δ + Q δ φ - φ a * Q δ δ
      map_add' := by
        intro φ ψ
        simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := by
        intro t φ
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' Q R := by
    ext φ
    change (Q φ δ + R φ δ) + (Q δ φ + R δ φ) - φ a * (Q δ δ + R δ δ) =
      (Q φ δ + Q δ φ - φ a * Q δ δ) + (R φ δ + R δ φ - φ a * R δ δ)
    ring
  map_smul' t Q := by
    ext φ
    change (t * Q φ δ) + (t * Q δ φ) - φ a * (t * Q δ δ) =
      t * (Q φ δ + Q δ φ - φ a * Q δ δ)
    ring

theorem qprobe_factoring {a : X} {δ : Dual k X} (hδ : δ a = 1)
    (Q : Form2 k (Dual k X))
    (h : ∀ φ : Dual k X, φ a = 0 → Q φ φ = 0)
    (φ : Dual k X) : Q φ φ = φ a * qprobe a δ Q φ := by
  have hz := h (φ - φ a • δ) (by simp [hδ])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hz
  change Q φ φ = φ a * (Q φ δ + Q δ φ - φ a * Q δ δ)
  linear_combination hz

/-- A quadratic form vanishing off a hyperplane vanishes everywhere in
characteristic different from two. -/
theorem diag_zero_affine (h2 : (2 : k) ≠ 0)
    {a : X} {δ : Dual k X} (hδ : δ a = 1)
    (Q : Form2 k (Dual k X)) (h : ∀ φ : Dual k X, φ a ≠ 0 → Q φ φ = 0)
    (φ : Dual k X) : Q φ φ = 0 := by
  by_cases ha : φ a = 0
  · have h₁ := h δ (by simp [hδ])
    have h₂ := h (φ + δ) (by simp [ha, hδ])
    have h₃ := h (φ - δ) (by simp [ha, hδ])
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h₂ h₃
    apply (mul_eq_zero.mp (show (2 : k) * Q φ φ = 0 from ?_)).resolve_left h2
    linear_combination h₂ + h₃ - 2 * h₁
  exact h φ ha

/-- A linear section for every slot, supported in that slot. -/
theorem slot_sections [DecidableEq H] (x : H → U →ₗ[k] X)
    (hx : Function.Surjective (LinearMap.pi x)) :
    ∃ σ : H → X →ₗ[k] U, ∀ i r y, x r (σ i y) = if r = i then y else 0 := by
  obtain ⟨s, hs⟩ := (LinearMap.pi x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hx)
  refine ⟨fun i => s.comp (LinearMap.single k (fun _ : H => X) i), ?_⟩
  intro i r y
  have he := congrFun (DFunLike.congr_fun hs (Pi.single i y)) r
  change x r (s (Pi.single i y)) = (Pi.single i y : H → X) r at he
  simpa only [LinearMap.comp_apply, LinearMap.single_apply, Pi.single_apply] using he

variable [Fintype H] [DecidableEq H]

/-- The kernel of the first recording map has no quadratic component. Both
sides are needed to pass to the pure bilinear identities in the next step. -/
theorem quadratic_kernel (h2 : (2 : k) ≠ 0)
    (x : H → U →ₗ[k] X)
    {a : X} {δ : Dual k X} (hδ : δ a = 1)
    (σ : H → X →ₗ[k] U)
    (hσ : ∀ i r y, x r (σ i y) = if r = i then y else 0)
    (L R : H → U →ₗ[k] Form2 k (Dual k X))
    (h : ∀ (v w : U) (φ : Dual k X),
      ∑ i, φ (x i v) * L i w φ φ = ∑ j, φ (x j w) * R j v φ φ)
    (hz : ∀ i j, qprobe a δ (R j (σ i a)) = 0) :
    (∀ i w φ, L i w φ φ = 0) ∧ (∀ j v φ, R j v φ φ = 0) := by
  have eq (i : H) (w : U) (φ : Dual k X) :
      φ a * L i w φ φ = ∑ j, φ (x j w) * R j (σ i a) φ φ := by
    rw [← h (σ i a) w φ]
    exact (extract_slot x (fun r => hσ i r a) φ (fun r => L r w φ φ)).symm
  have hr (i j : H) (φ : Dual k X) : R j (σ i a) φ φ = 0 := by
    have hq (ψ : Dual k X) (ha : ψ a = 0) : R j (σ i a) ψ ψ = 0 := by
      by_cases hz' : ∀ z : X, ψ z = 0
      · have hz'' : ψ = 0 := by ext z; exact hz' z
        simp [hz'']
      obtain ⟨z, hz'⟩ := not_forall.mp hz'
      have he := eq i (σ j z) ψ
      rw [ha, zero_mul, extract_slot x (fun r => hσ j r z) ψ
        (fun r => R r (σ i a) ψ ψ)] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hz'
    rw [qprobe_factoring hδ _ hq φ, hz i j, LinearMap.zero_apply, mul_zero]
  have hL (i : H) (w : U) (φ : Dual k X) : L i w φ φ = 0 := by
    apply diag_zero_affine h2 hδ
    intro ψ hψ
    have he := eq i w ψ
    simp only [hr, mul_zero, Finset.sum_const_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hψ
  refine ⟨hL, ?_⟩
  intro j v φ
  by_cases hz' : ∀ z : X, φ z = 0
  · have hz'' : φ = 0 := by ext z; exact hz' z
    simp [hz'']
  obtain ⟨z, hz'⟩ := not_forall.mp hz'
  have he := h v (σ j z) φ
  rw [extract_slot x (fun r => hσ j r z) φ (fun r => R r v φ φ)] at he
  simp only [hL, mul_zero, Finset.sum_const_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hz'

/-- Two generating transpositions for symmetry of all three arguments. -/
def symmetric3 (F : Form3 k X) : Prop :=
  (∀ a b c, F a b c = F a c b) ∧ (∀ a b c, F a b c = F b a c)

theorem cubic_extract
    (x : H → U →ₗ[k] X)
    (σ : H → X →ₗ[k] U)
    (hσ : ∀ i r y, x r (σ i y) = if r = i then y else 0)
    (L R : H → U →ₗ[k] Form2 k X)
    (h : ∀ (v w : U) (z : X),
      ∑ i, L i w z (x i v) = ∑ j, R j v z (x j w))
    (i : H) (y : X) (w : U) (z : X) :
    L i w z y = ∑ j, R j (σ i y) z (x j w) := by
  rw [← h (σ i y) w z, Finset.sum_eq_single i]
  · simp [hσ]
  · intro r _ hr
    simp [hσ, hr]
  · simp

theorem cubic_exchange
    (x : H → U →ₗ[k] X)
    (σ : H → X →ₗ[k] U)
    (hσ : ∀ i r y, x r (σ i y) = if r = i then y else 0)
    (L R : H → U →ₗ[k] Form2 k X)
    (h : ∀ (v w : U) (z : X),
      ∑ i, L i w z (x i v) = ∑ j, R j v z (x j w))
    (i j : H) (y w z : X) :
    L i (σ j w) z y = R j (σ i y) z w := by
  rw [cubic_extract x σ hσ L R h, Finset.sum_eq_single j]
  · simp [hσ]
  · intro r _ hr
    simp [hσ, hr]
  · simp

theorem cubic_symmetric
    (x : H → U →ₗ[k] X)
    (σ : H → X →ₗ[k] U)
    (hσ : ∀ i r y, x r (σ i y) = if r = i then y else 0)
    (L R : H → U →ₗ[k] Form2 k X)
    (h : ∀ (v w : U) (z : X),
      ∑ i, L i w z (x i v) = ∑ j, R j v z (x j w))
    (hL : ∀ i w z y, L i w z y = L i w y z)
    (hR : ∀ j v z w, R j v z w = R j v w z)
    (i j : H) : symmetric3 ((L i).comp (σ j)) := by
  constructor
  · exact fun a b c => hL i (σ j a) b c
  intro a b c
  exact (cubic_exchange x σ hσ L R h i j c a b).trans
    ((hR j (σ i c) b a).trans (cubic_exchange x σ hσ L R h i j c b a).symm)

theorem cubic_kernel
    (x : H → U →ₗ[k] X)
    (σ : H → X →ₗ[k] U)
    (hσ : ∀ i r y, x r (σ i y) = if r = i then y else 0)
    (L R : H → U →ₗ[k] Form2 k X)
    (h : ∀ (v w : U) (z : X),
      ∑ i, L i w z (x i v) = ∑ j, R j v z (x j w))
    (hz : ∀ i j, (L i).comp (σ j) = 0) :
    ∀ i w z y, L i w z y = 0 := by
  intro i w z y
  rw [cubic_extract x σ hσ L R h]
  apply Finset.sum_eq_zero
  intro j _
  rw [← cubic_exchange x σ hσ L R h]
  change (L i).comp (σ j) (x j w) z y = 0
  rw [hz]
  rfl

end Ext12.Balance
