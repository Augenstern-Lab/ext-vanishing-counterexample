module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ring

/-!
# Scalar rigidity in degree four

Each polarized quartic block admits the tests in `squareTests` by evaluating
the symmetric-square component against identical linear forms. We work on the
complement of one hyperplane in the dual space throughout.
-/

@[expose] public noncomputable section

namespace Ext12.Balance

open Module

variable {k X U T P H : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup U] [Module k U]
  [AddCommGroup T] [Module k T] [AddCommGroup P] [Module k P]

/-- Test on the complement of one dual hyperplane. -/
theorem dual_ext_affine {a : X} (δ : Dual k X) (hδ : δ a = 1) {y z : X}
    (h : ∀ φ : Dual k X, φ a ≠ 0 → φ y = φ z) : y = z := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro φ
  rw [map_sub, sub_eq_zero]
  by_cases ha : φ a = 0
  · have h₁ := h δ (by simp [hδ])
    have h₂ := h (φ + δ) (by simp [ha, hδ])
    simp only [LinearMap.add_apply, h₁, add_left_inj] at h₂
    exact h₂
  exact h φ ha

/-- A vector annihilated by every form vanishing at `a` lies on the line of `a`. -/
theorem dual_line {a b : X} (δ : Dual k X) (hδ : δ a = 1)
    (h : ∀ φ : Dual k X, φ a = 0 → φ b = 0) (φ : Dual k X) :
    φ b = φ a * δ b := by
  have h₀ := h (φ - φ a • δ) (by simp [hδ])
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] using h₀

/-- Joint surjectivity produces a single active slot with any prescribed value. -/
theorem single_slot (x : H → U →ₗ[k] X)
    (hx : Function.Surjective (LinearMap.pi x))
    [DecidableEq H] (h : H) (a : X) :
    ∃ v : U, ∀ i, x i v = if i = h then a else 0 := by
  obtain ⟨v, hv⟩ := hx (fun i => if i = h then a else 0)
  exact ⟨v, fun i => congrFun hv i⟩

variable [Fintype H]

theorem extract_slot (x : H → U →ₗ[k] X)
    [DecidableEq H] {h : H} {a : X} {v : U}
    (hv : ∀ i, x i v = if i = h then a else 0) (φ : Dual k X) (f : H → k) :
    ∑ i, φ (x i v) * f i = φ a * f h := by
  rw [Finset.sum_eq_single h]
  · simp [hv]
  · intro i _ hi
    simp [hv, hi]
  · simp

/-- The two matrices of coefficients are transposes. -/
theorem scalar_rigidity [Nontrivial X] (x A B : H → U →ₗ[k] X)
    (hx : Function.Surjective (LinearMap.pi x))
    (h : ∀ (v w : U) (φ : Dual k X),
      ∑ i, φ (x i v) * φ (A i w) = ∑ j, φ (x j w) * φ (B j v)) :
    ∃ c : H → H → k,
      (∀ i w, A i w = ∑ j, c i j • x j w) ∧
      (∀ j v, B j v = ∑ i, c i j • x i v) := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : X)
  obtain ⟨δ, hδ⟩ := Module.Projective.exists_dual_eq_one k ha
  choose s hs using fun i => single_slot x hx i a
  let c : H → H → k := fun i j => δ (B j (s i))
  have eq (i : H) (w : U) (φ : Dual k X) :
      φ a * φ (A i w) = ∑ j, φ (x j w) * φ (B j (s i)) := by
    rw [← h (s i) w φ]
    exact (extract_slot x (hs i) φ (fun r => φ (A r w))).symm
  have rel (i j : H) (φ : Dual k X) :
      φ (B j (s i)) = φ a * c i j := by
    apply dual_line δ hδ _ φ
    intro ψ hψ
    by_cases hz : ∀ z : X, ψ z = 0
    · exact hz _
    obtain ⟨z, hz⟩ := not_forall.mp hz
    obtain ⟨w, hw⟩ := single_slot x hx j z
    have he := eq i w ψ
    rw [hψ, zero_mul, extract_slot x hw ψ (fun r => ψ (B r (s i)))] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hz
  have hA (i : H) (w : U) : A i w = ∑ j, c i j • x j w := by
    apply dual_ext_affine δ hδ
    intro φ hφ
    apply mul_left_cancel₀ hφ
    rw [eq i w φ, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [rel i j φ, map_smul, smul_eq_mul]
    ring
  refine ⟨c, hA, ?_⟩
  intro j v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro φ
  rw [map_sub, sub_eq_zero]
  by_cases hz : ∀ z : X, φ z = 0
  · rw [hz, hz]
  obtain ⟨z, hz⟩ := not_forall.mp hz
  obtain ⟨w, hw⟩ := single_slot x hx j z
  have he := h v w φ
  rw [extract_slot x hw φ (fun r => φ (B r v))] at he
  apply mul_left_cancel₀ hz
  rw [← he, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hw' : A i w = c i j • z := by
    rw [hA, Finset.sum_eq_single j]
    · simp [hw]
    · intro r _ hr
      simp [hw, hr]
    · simp
  rw [hw', map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- A matrix acting on the slot index of a family of linear maps. -/
def mix (u : H → U →ₗ[k] T) (c : H → H → k) (i : H) : U →ₗ[k] T :=
  ∑ j, c i j • u j

theorem mix_apply (u : H → U →ₗ[k] T) (c : H → H → k) (i : H) (v : U) :
    mix u c i v = ∑ j, c i j • u j v := by
  simp only [mix, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Balanced identity for one block, before restriction to the linear parts. -/
def fourthEq (μ : T →ₗ[k] T →ₗ[k] P)
    (u L R : H → U →ₗ[k] T) : Prop :=
  ∀ v w, ∑ i, μ (u i v) (L i w) = ∑ j, μ (u j w) (R j v)

def squareTests (p : T →ₗ[k] X) (μ : T →ₗ[k] T →ₗ[k] P) : Prop :=
  ∀ φ : Dual k X, ∃ d : Dual k P, ∀ a b, d (μ a b) = φ (p a) * φ (p b)

theorem mix_fourthEq (μ : T →ₗ[k] T →ₗ[k] P)
    (hcomm : ∀ a b, μ a b = μ b a)
    (u : H → U →ₗ[k] T) (c : H → H → k) :
    fourthEq μ u (mix u c) (mix u (Function.swap c)) := by
  intro v w
  simp only [mix_apply, map_sum, map_smul, Function.swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hcomm (u i v) (u j w)]

theorem fourthEq.sub {μ : T →ₗ[k] T →ₗ[k] P}
    {u L R L' R' : H → U →ₗ[k] T}
    (h : fourthEq μ u L R) (h' : fourthEq μ u L' R') :
    fourthEq μ u (L - L') (R - R') := by
  intro v w
  simp only [Pi.sub_apply, LinearMap.sub_apply, map_sub, Finset.sum_sub_distrib,
    h v w, h' v w]

theorem fourthEq.swap {μ : T →ₗ[k] T →ₗ[k] P}
    {u L R : H → U →ₗ[k] T}
    (h : fourthEq μ u L R) : fourthEq μ u R L :=
  fun v w => (h w v).symm

/-- The residual cubic component vanishes on inputs with all X-coordinates zero.
It need not vanish on general inputs before the global gluing argument. -/
theorem residual_zero (p : T →ₗ[k] X) (μ : T →ₗ[k] T →ₗ[k] P)
    (hn : ∀ b, (∀ a, μ a b = 0) → b = 0)
    (hsq : ∀ a b, p a = 0 → p b = 0 → μ a b = 0)
    (u L R : H → U →ₗ[k] T)
    (hx : Function.Surjective (LinearMap.pi (fun i => p.comp (u i))))
    (h : fourthEq μ u L R)
    (hL : ∀ i w, p (L i w) = 0) (hR : ∀ i v, p (R i v) = 0)
    (w : U) (hw : ∀ i, p (u i w) = 0) (i : H) : L i w = 0 := by
  classical
  apply hn
  intro a
  obtain ⟨v, hv⟩ := single_slot (fun i => p.comp (u i)) hx i (p a)
  simp only [LinearMap.comp_apply] at hv
  have he := h v w
  rw [Finset.sum_eq_single i] at he
  · have he' : μ (u i v) (L i w) = 0 :=
      he.trans (Finset.sum_eq_zero (fun j _ => hsq _ _ (hw j) (hR j v)))
    have hz := hsq (u i v - a) (L i w) (by simp [hv]) (hL i w)
    rw [map_sub, LinearMap.sub_apply, he', zero_sub, neg_eq_zero] at hz
    exact hz
  · intro r _ hr
    exact hsq _ _ (by simp [hv, hr]) (hL r w)
  · simp

/-- The same scalar matrix controls both sides on the local common kernel. -/
theorem fourth_local [Nontrivial X] (p : T →ₗ[k] X) (μ : T →ₗ[k] T →ₗ[k] P)
    (hcomm : ∀ a b, μ a b = μ b a)
    (hn : ∀ b, (∀ a, μ a b = 0) → b = 0)
    (hsq : ∀ a b, p a = 0 → p b = 0 → μ a b = 0)
    (htest : squareTests p μ) (u L R : H → U →ₗ[k] T)
    (hx : Function.Surjective (LinearMap.pi (fun i => p.comp (u i))))
    (h : fourthEq μ u L R) :
    ∃ c : H → H → k, ∀ w, (∀ i, p (u i w) = 0) →
      (∀ i, L i w = mix u c i w) ∧
      (∀ i, R i w = mix u (Function.swap c) i w) := by
  have hscalar (v w : U) (φ : Dual k X) :
      ∑ i, φ (p (u i v)) * φ (p (L i w)) =
      ∑ j, φ (p (u j w)) * φ (p (R j v)) := by
    obtain ⟨d, hd⟩ := htest φ
    simpa only [map_sum, hd] using congrArg d (h v w)
  obtain ⟨c, hA, hB⟩ := scalar_rigidity (fun i => p.comp (u i))
    (fun i => p.comp (L i)) (fun i => p.comp (R i)) hx hscalar
  have hL (i : H) (w : U) : p ((L - mix u c) i w) = 0 := by
    simp only [Pi.sub_apply, LinearMap.sub_apply, mix_apply, map_sub, map_sum, map_smul,
      sub_eq_zero]
    exact hA i w
  have hR (i : H) (v : U) : p ((R - mix u (Function.swap c)) i v) = 0 := by
    simp only [Pi.sub_apply, LinearMap.sub_apply, mix_apply, map_sub, map_sum, map_smul,
      sub_eq_zero]
    exact hB i v
  have h' := h.sub (mix_fourthEq μ hcomm u c)
  refine ⟨c, ?_⟩
  intro w hw
  constructor
  · intro i
    exact sub_eq_zero.mp (residual_zero p μ hn hsq u _ _ hx h' hL hR w hw i)
  · intro i
    exact sub_eq_zero.mp (residual_zero p μ hn hsq u _ _ hx h'.swap hR hL w hw i)

end Ext12.Balance
