module

public import Ext12.Digits
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Perm

/-! Coefficient and degree bounds for arbitrary minors of a polynomial
matrix. The argument also covers the empty determinant. -/
@[expose] public noncomputable section
namespace Ext12.Digits
open Finset MvPolynomial

def mass (p : Poly) := ∑ d ∈ p.support, (p.coeff d).natAbs

theorem mass_at (p : Poly) (s : Finset (ℕ →₀ ℕ)) (h : p.support ⊆ s) :
    mass p = ∑ d ∈ s, (p.coeff d).natAbs := by
  apply Finset.sum_subset h
  intro i _ hi
  simp [MvPolynomial.notMem_support_iff.mp hi]

theorem mass_add (p q : Poly) : mass (p+q) ≤ mass p + mass q := by
  let s := p.support ∪ q.support
  rw [mass_at _ s MvPolynomial.support_add,mass_at p s subset_union_left,
    mass_at q s subset_union_right,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using Int.natAbs_add_le (p.coeff i) (q.coeff i)

theorem mass_one : mass 1 = 1 := by
  rw [one_def,mass_at _ {0} support_monomial_subset]
  simp

theorem mass_mono (d : ℕ →₀ ℕ) (a : ℤ) : mass (monomial d a) = a.natAbs := by
  rw [mass_at _ {d} support_monomial_subset]
  simp

theorem mass_sum {I : Type} (s : Finset I) (p : I → Poly) :
    mass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, mass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (mass_add _ _).trans (Nat.add_le_add_left ih _)

theorem mass_mul (p q : Poly) : mass (p*q) ≤ mass p * mass q := by
  conv => lhs; rw [p.as_sum,q.as_sum,Finset.sum_mul]
  apply (mass_sum _ _).trans
  rw [mass,Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  apply (mass_sum _ _).trans
  rw [mass,Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => by
    rw [monomial_mul_monomial,mass_mono,Int.natAbs_mul]

theorem mass_prod {I : Type} (s : Finset I) (p : I → Poly) :
    mass (∏ i ∈ s, p i) ≤ ∏ i ∈ s, mass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (mass_mul _ _).trans (Nat.mul_le_mul_left _ ih)

theorem mass_unit (u : ℤˣ) (p : Poly) : mass (u • p) = mass p := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simp
  · simp [mass,Units.smul_def]

theorem degree_unit (u : ℤˣ) (p : Poly) : totalDegree (u • p) = p.totalDegree := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simp
  · simp [Units.smul_def]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem mass_det (a : Matrix I I Poly) {H : ℕ} (ha : ∀ i j, mass (a i j) ≤ H) :
    mass a.det ≤ (Fintype.card I).factorial * H ^ Fintype.card I := by
  rw [Matrix.det_apply]
  refine (mass_sum _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm I, H ^ Fintype.card I := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [mass_unit]
      refine (mass_prod _ _).trans ?_
      simpa using (Finset.prod_le_prod (s:=Finset.univ)
        (f:=fun i => mass (a (σ i) i)) (g:=fun _ => H) (fun i _ => ha _ _))
    _ = _ := by simp [Fintype.card_perm]

theorem degree_det (a : Matrix I I Poly) {d : ℕ} (ha : ∀ i j, (a i j).totalDegree ≤ d) :
    a.det.totalDegree ≤ Fintype.card I * d := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [degree_unit]
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s:=Finset.univ) (f:=fun i => (a (σ i) i).totalDegree)
    (g:=fun _ => d) (fun i _ => ha (σ i) i)

end Ext12.Digits
