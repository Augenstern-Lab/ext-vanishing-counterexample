module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Tactic.Linarith

/-!
# Counting field parameters

The containing subfield can depend on all the data. We do not assume
that the parameters are algebraically independent, or even distinct.
-/

@[expose] public section
namespace Ext12.Incidence
open Module Submodule

variable {K : Type*} [Field K]

theorem independent_bound {k : Type*} [Field k] [Algebra k K]
    {α : Type*} [Fintype α] {x : α → K} (hx : AlgebraicIndependent k x)
    {T : Finset K} (hT : ∀ F : Subfield K, (∀ a ∈ T, a ∈ F) → ∀ i, x i ∈ F) :
    Fintype.card α ≤ T.card := by
  classical
  let M := AlgebraicIndependent.matroid k K
  have hI : M.Indep (Set.range x) := by
    exact (algebraicIndependent_subtype_range hx.injective).mpr hx
  have hsub : Set.range x ⊆ M.closure (T : Set K) := by
    rintro _ ⟨i, rfl⟩
    have hF : x i ∈ IntermediateField.adjoin k (T : Set K) :=
      hT (IntermediateField.adjoin k (T : Set K)).toSubfield
        (fun _ h => IntermediateField.subset_adjoin k _ h) i
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hF
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure, hab, div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (A := K)
      (⟨a, ha⟩ : Algebra.adjoin k (T : Set K))).mul
        (isAlgebraic_algebraMap (A := K) (⟨b, hb⟩ : Algebra.adjoin k (T : Set K))).inv
  have h : Cardinal.mk (Set.range x) ≤ Cardinal.mk (T : Set K) := by
    rw [hI.cRk_eq_cardinalMk]
    exact (M.cRk_mono hsub).trans ((M.cRk_closure _).le.trans (M.cRk_le_cardinalMk _))
  have hc := Cardinal.toNat_le_toNat h (by simp)
  have he := congrArg Cardinal.toNat (Cardinal.mk_range_eq_of_injective hx.injective)
  simp only [Cardinal.toNat_lift] at he
  rw [he] at hc
  simpa using hc

lemma cost_bound {a b r c : ℕ} (hab : a ≤ b) (hr : 0 < r)
    (h : a*a + b*r ≤ 2*c + a + a*r) :
    b*b ≤ 2*c + b ∨ b*r ≤ 4*c + r := by
  by_cases hb : 2*b ≤ r
  · left
    have h1 : 0 ≤ (b : ℤ) - a := by omega
    have h2 : 0 ≤ (r : ℤ) + 1 - b - a := by omega
    have hi : (a : ℤ)*a + b*r ≤ 2*c + a + a*r := by exact_mod_cast h
    have hn : (b : ℤ)*b ≤ 2*c + b := by
      nlinarith only [hi, mul_nonneg h1 h2]
    exact_mod_cast hn
  · right
    have h1 : 1 ≤ (r : ℤ) := by omega
    have h2 : 1 ≤ 2*(b : ℤ) - r := by omega
    have hi : (a : ℤ)*a + b*r ≤ 2*c + a + a*r := by exact_mod_cast h
    have hn : (b : ℤ)*r ≤ 4*c + r := by
      nlinarith only [hi, mul_le_mul h1 h2 (by decide) (by omega),
                       sq_nonneg (2*(a : ℤ) - r - 1)]
    exact_mod_cast hn

end Ext12.Incidence
