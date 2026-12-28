module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A direct proof for separated powers over ℚ. Distinct positive
evaluation points and distinct exponents suffice. -/
@[expose] public noncomputable section
namespace Ext12.Sparse
open Polynomial Function

theorem variations (p : ℚ[X]) (hp : p ≠ 0) : p.signVariations < p.support.card := by
  by_cases he : p.eraseLead = 0
  · obtain ⟨d,a,_,ha⟩ := Polynomial.card_support_eq_one.mp
      (card_support_eq_one_of_eraseLead_eq_zero hp he)
    have h := card_support_eq_one_of_eraseLead_eq_zero hp he
    rw [h,ha,C_mul_X_pow_eq_monomial,signVariations_monomial]
    decide
  · have hs := signVariations_le_eraseLead_succ p
    have hh := variations p.eraseLead he
    rw [← card_support_eraseLead_add_one hp]
    omega
termination_by p.support.card
decreasing_by exact eraseLead_support_card_lt hp

variable {R B : Type} [Fintype R] [Fintype B]

theorem zeros (p : ℚ[X]) (hp : p ≠ 0) (x : R → ℚ)
    (hx : Injective x) (pos : ∀ i, 0 < x i) (hz : ∀ i, p.eval (x i) = 0) :
    Fintype.card R < p.support.card := by
  have hs : Finset.univ.image x ⊆ (p.roots.filter (0 < ·)).toFinset := by
    intro y h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨(Polynomial.mem_roots hp).mpr (hz i),pos i⟩)
  have hc := (Finset.card_le_card hs).trans (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hx,Finset.card_univ,← Multiset.countP_eq_card_filter] at hc
  exact lt_of_le_of_lt (hc.trans p.roots_countP_pos_le_signVariations) (variations p hp)

theorem unique (x : R → ℚ) (d : B → ℕ)
    (hx : Injective x) (pos : ∀ i, 0 < x i) (hd : Injective d)
    (size : Fintype.card B ≤ Fintype.card R)
    (c : B → ℚ) (hz : ∀ i, ∑ j, c j * (x i) ^ d j = 0) : ∀ j, c j = 0 := by
  classical
  let p : ℚ[X] := ∑ j, monomial (d j) (c j)
  have hc (a : ℕ) : p.coeff a = ∑ j, if d j = a then c j else 0 := by
    simp only [p,Polynomial.finsetSum_coeff,coeff_monomial,Finsupp.single_apply,eq_comm]
  have hs : p.support ⊆ Finset.univ.image d := by
    intro a ha
    by_contra hn
    have h (j : B) : d j ≠ a := fun he => hn (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩)
    exact (Polynomial.mem_support_iff.mp ha) (by simp [hc,h])
  have he : p = 0 := by
    by_contra hne
    have hh : ∀ i, p.eval (x i) = 0 := by
      intro i
      simpa [p,eval_finsetSum,eval_monomial] using hz i
    have hl := zeros p hne x hx pos hh
    have ht := (Finset.card_le_card hs).trans Finset.card_image_le
    rw [Finset.card_univ] at ht
    omega
  intro j
  have h := hc (d j)
  rw [he] at h
  simpa [hd.eq_iff] using h.symm

end Ext12.Sparse
