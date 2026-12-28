module

public import Ext12.IncidenceBlocks
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Multiset.Count

/-!
# A linear form times a quadratic in monomial coordinates

This proof works in every characteristic. A mixed submatrix of the polarized
Perazzo block is the matrix of multiplication by a nonzero quadratic.
-/

@[expose] public section
noncomputable section
namespace Ext12.Incidence
open Module Submodule Matrix

variable {K S : Type*} [Field K] [Fintype S] [DecidableEq S]

/-- Matrix of multiplication by a quadratic on linear forms. The sums have
at most one contributing term per pair of row and column indices. -/
def mixed (c : Sym S 2 → K) : Matrix (Sym S 3) S K :=
  Matrix.of fun t i => ∑ p : Sym S 2, if i ::ₛ p = t then c p else 0

lemma mixed_cons (c : Sym S 2 → K) (i : S) (p : Sym S 2) :
    mixed c (i ::ₛ p) i = c p := by
  simp [mixed]

/-- Choose a monomial of c containing as many copies of j as possible. -/
theorem isolated_row {c : Sym S 2 → K} (hc : c ≠ 0) (j : S) :
    ∃ t : Sym S 3, mixed c t j ≠ 0 ∧ ∀ i, i ≠ j → mixed c t i = 0 := by
  classical
  let support := Finset.univ.filter (fun p => c p ≠ 0)
  have hs : support.Nonempty := by
    obtain ⟨p, hp⟩ : ∃ p, c p ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨p, hp, hmax⟩ := support.exists_max_image
    (fun p : Sym S 2 => Multiset.count j p.val) hs
  refine ⟨j ::ₛ p, ?_, ?_⟩
  · rw [mixed_cons]
    exact (Finset.mem_filter.mp hp).2
  · intro i hi
    apply Finset.sum_eq_zero
    intro q _
    split
    next he =>
      by_contra hq
      have hb := hmax q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
      have hn := congrArg (fun t : Sym S 3 => Multiset.count j t.val) he
      change Multiset.count j (i ::ₘ q.val) = Multiset.count j (j ::ₘ p.val) at hn
      rw [Multiset.count_cons_of_ne (Ne.symm hi), Multiset.count_cons_self] at hn
      exact Nat.not_succ_le_self _ (hn ▸ hb)
    next => rfl

theorem mixed_injective {c : Sym S 2 → K} (hc : c ≠ 0) :
    Function.Injective (mixed c).mulVecLin := by
  intro x y h
  funext j
  obtain ⟨t, ht, hz⟩ := isolated_row hc j
  have he : ∑ i, mixed c t i * x i = ∑ i, mixed c t i * y i := congrFun h t
  rw [Fintype.sum_eq_single j (fun i hi => by rw [hz i hi, zero_mul]),
      Fintype.sum_eq_single j (fun i hi => by rw [hz i hi, zero_mul])] at he
  exact mul_left_cancel₀ ht he

theorem mixed_rank {c : Sym S 2 → K} (hc : c ≠ 0) :
    (mixed c).rank = Fintype.card S := by
  rw [← Matrix.finrank_range_mulVecLin,
    LinearMap.finrank_range_of_inj (mixed_injective hc), Module.finrank_pi]

end Ext12.Incidence
