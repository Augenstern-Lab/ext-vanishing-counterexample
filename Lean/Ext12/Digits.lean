module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

/-! Two uses of uniqueness of small signed digits. Neither the parameter
indices nor the exponents have to be numerically expanded. -/
@[expose] public noncomputable section
namespace Ext12.Digits
open MvPolynomial Finset Function

theorem signed {I : Type} (s : Finset I) (e : I → ℕ) (c : I → ℤ) (b : ℕ)
    (hb : 0 < b) (he : Set.InjOn e s) (hc : ∀ i ∈ s, (c i).natAbs < b)
    (h : ∑ i ∈ s, c i * (b : ℤ)^e i = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  intro i hi
  by_contra hn
  let t := s.filter (fun j => c j ≠ 0)
  obtain ⟨r,hr,hm⟩ := exists_min_image t e ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨hrs,hcr⟩ := mem_filter.mp hr
  have hd : (b : ℤ)^(e r+1) ∣ ∑ j ∈ s.erase r, c j * (b : ℤ)^e j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hne,hjs⟩ := mem_erase.mp hj
    by_cases hz : c j = 0
    · rw [hz,zero_mul]; exact dvd_zero _
    · have hlt : e r < e j := lt_of_le_of_ne (hm j (mem_filter.mpr ⟨hjs,hz⟩))
        (fun eq => hne (he hjs hrs eq.symm))
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hlt) _
  rw [← Finset.add_sum_erase _ _ hrs] at h
  rw [eq_neg_of_add_eq_zero_right h,dvd_neg,pow_succ,mul_comm (c r)] at hd
  have hne : (b : ℤ) ^ e r ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  have he' : (b : ℤ) ∣ c r := (mul_dvd_mul_iff_left hne).mp hd
  exact hcr (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he' (by simpa using hc r hrs))

def code (b : ℕ) (d : ℕ →₀ ℕ) := ∑ i ∈ d.support, d i * b ^ i

theorem code_at (b : ℕ) (d : ℕ →₀ ℕ) (s : Finset ℕ) (hs : d.support ⊆ s) :
    (code b d : ℤ) = ∑ i ∈ s, (d i : ℤ) * (b : ℤ)^i := by
  simp only [code,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  apply Finset.sum_subset hs
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem code_injective (b : ℕ) (hb : 0 < b) (u v : ℕ →₀ ℕ)
    (hu : ∀ i, u i < b) (hv : ∀ i, v i < b) (h : code b u = code b v) : u = v := by
  let s := u.support ∪ v.support
  have ht : ∑ i ∈ s, ((u i : ℤ) - v i) * (b : ℤ)^i = 0 := by
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    rw [← code_at b u s subset_union_left,← code_at b v s subset_union_right,h,sub_self]
  have he := signed s id (fun i => (u i : ℤ) - v i) b hb (fun _ _ _ _ eq => eq)
    (by intro i _; have := hu i; have := hv i; omega) ht
  ext i
  by_cases hi : i ∈ s
  · have := he i hi; omega
  · simp [s] at hi
    exact hi.1.trans hi.2.symm

abbrev Poly := MvPolynomial ℕ ℤ

def param (b z i : ℕ) : ℤ := (z : ℤ) ^ (b ^ i)

theorem evaluate (p : Poly) (b z : ℕ) :
    eval (param b z) p = ∑ d ∈ p.support, p.coeff d * (z : ℤ)^code b d := by
  rw [eval_eq]
  refine Finset.sum_congr rfl fun d _ => congrArg (p.coeff d * ·) ?_
  unfold code param
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _)

theorem variable_le {p : Poly} {d : ℕ →₀ ℕ} (h : d ∈ p.support) (i : ℕ) :
    d i ≤ p.totalDegree := by
  refine le_trans ?_ (le_totalDegree h)
  by_cases hi : i ∈ d.support
  · exact Finset.single_le_sum (f:=fun j => d j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

theorem nonzero {p : Poly} {b z : ℕ} (hp : p ≠ 0)
    (hb : p.totalDegree < b) (hz : 0 < z)
    (hc : ∀ d ∈ p.support, (p.coeff d).natAbs < z) : eval (param b z) p ≠ 0 := by
  intro h
  rw [evaluate] at h
  have hi : Set.InjOn (code b) p.support := by
    intro u hu v hv he
    exact code_injective b (Nat.zero_le _ |>.trans_lt hb) u v
      (fun i => (variable_le hu i).trans_lt hb) (fun i => (variable_le hv i).trans_lt hb) he
  have he := signed _ _ _ _ hz hi hc h
  apply hp
  ext d
  by_cases hd : d ∈ p.support
  · simpa using he d hd
  · simpa using MvPolynomial.notMem_support_iff.mp hd

end Ext12.Digits
