module

public import Ext12.Rays

/-! Kernel-computed certificates for finite interpolation problems.
All products in the certificate are signed integers. -/
@[expose] public section
namespace Ext12.Grid
open LinearMap Module Function

def dot (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => dot f n + f n

def checkTo (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && checkTo p n

theorem checkTo_true {p : ℕ → Bool} {n : ℕ} (h : checkTo p n = true) (i : Fin n) :
    p i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [checkTo,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with he|hl
    · exact he.symm ▸ h.1
    · exact ih h.2 ⟨i.val,hl⟩

theorem dot_sum (f : ℕ → ℤ) (n : ℕ) : dot f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot,ih,Fin.sum_univ_castSucc]; rfl

abbrev Table := ℕ → ℕ → ℤ

def checkRow (a b : Table) (d : ℕ → ℤ) (n i : ℕ) : Bool :=
  (d i != 0) && checkTo (fun j =>
    dot (fun r => b i r * a r j) n == if i = j then d i else 0) n

def valid (a b : Table) (d : ℕ → ℤ) (n : ℕ) := checkTo (checkRow a b d n) n

variable {n : ℕ} {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
variable {a b : Table} {d : ℕ → ℤ}

omit [CharZero k] in
theorem entry (h : valid a b d n = true) (i j : Fin n) :
    (∑ r : Fin n, (b i r : k) * (a r j : k)) = if i = j then (d i : k) else 0 := by
  have hi := checkTo_true h i
  rw [checkRow,Bool.and_eq_true] at hi
  have e := beq_iff_eq.mp (checkTo_true hi.2 j)
  rw [dot_sum] at e
  have e' := congrArg (fun z : ℤ => (z : k)) e
  simpa [Int.cast_sum,apply_ite,Fin.ext_iff] using e'

theorem diagonal (h : valid a b d n = true) (i : Fin n) : (d i : k) ≠ 0 := by
  have hi := checkTo_true h i
  rw [checkRow,Bool.and_eq_true,bne_iff_ne] at hi
  exact_mod_cast hi.1

theorem independent (h : valid a b d n = true) (v : Fin n → V)
    (p : Fin n → Dual k V) (test : ∀ r j, p r (v j) = (a r j : k)) :
    LinearIndependent k v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let g : Dual k V := ∑ r : Fin n, (b i r : k) • p r
  have he (j : Fin n) : g (v j) = if i = j then (d i : k) else 0 := by
    simp only [g,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,test]
    exact entry h i j
  have hz := congrArg g hc
  simp only [map_sum,map_smul,map_zero,he,smul_eq_mul,mul_ite,mul_zero] at hz
  have hi : c i * (d i : k) = 0 := by simpa using hz
  exact (mul_eq_zero.mp hi).resolve_right (diagonal h i)

omit [CharZero k] in
theorem onto_of_columns [NeZero n] {M : Type} [AddCommGroup M] [Module k M]
    [FiniteDimensional k V] (f : M →ₗ[k] V) (dim : finrank k V = n)
    (v : Fin n → V) (li : LinearIndependent k v)
    (mem : ∀ j, v j ∈ range f) : Surjective f := by
  rw [← range_eq_top]
  have h := li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,dim])
  apply top_unique
  rw [← h]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)

end Ext12.Grid
