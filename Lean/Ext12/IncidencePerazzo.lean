module

public import Ext12.IncidenceQuadratic
public import Mathlib.Tactic.Ring

/-!
# The two-slot Perazzo blocks

The first Boolean is the L index. In an output coordinate the third
Boolean selects the pure part (false) or the mixed part (true) of P.
All coordinates use ordinary monomials or the dual monomial basis.
-/

@[expose] public section
noncomputable section
namespace Ext12.Incidence
open Module Submodule Matrix

abbrev LocalIn (S : Type*) := Bool × (S ⊕ Sym S 3)
abbrev LocalOut (S : Type*) := Bool × Bool × Bool × Sym S 2
abbrev Input (A S : Type*) := A × LocalIn S
abbrev Output (A S : Type*) := A × LocalOut S

variable {K A S : Type*} [Field K] [Fintype S] [DecidableEq S]

/-- Symmetric square monomial. -/
def pair (i j : S) : Sym S 2 := i ::ₛ j ::ₛ Sym.nil

omit [Fintype S] [DecidableEq S] in
lemma pair_comm (i j : S) : pair i j = pair j i := Sym.cons_swap ..

omit [Fintype S] [DecidableEq S] in
lemma pair_surjective (p : Sym S 2) : ∃ i j, p = pair i j := by
  obtain ⟨i, q, rfl⟩ := p.exists_eq_cons_of_succ
  obtain ⟨j, t, rfl⟩ := q.exists_eq_cons_of_succ
  exact ⟨i,j,by rw [t.eq_nil_of_card_zero]; rfl⟩

/-- Dual matrix of the componentwise quadratic map of one block.
The off-diagonal terms are precisely the two contractions of cubic forms. -/
def piece (c : LocalOut S → K) : Matrix (LocalIn S) (LocalIn S) K :=
  Matrix.of fun x y =>
    match x.2, y.2 with
    | .inl i, .inl j => c (x.1, y.1, false, pair i j)
    | .inr t, .inl i => mixed (fun p => c (x.1, y.1, true, p)) t i
    | .inl i, .inr t => mixed (fun p => c (x.1, y.1, true, p)) t i
    | .inr _, .inr _ => 0

lemma piece_mem {c : LocalOut S → K} {F : Subfield K} (hc : ∀ u, c u ∈ F)
    (x y : LocalIn S) : piece c x y ∈ F := by
  have hm (h l : Bool) (t : Sym S 3) (i : S) :
      mixed (fun p => c (h,l,true,p)) t i ∈ F := by
    apply F.sum_mem
    intro p _
    split
    · exact hc _
    · exact F.zero_mem
  obtain ⟨h, i | t⟩ := x <;> obtain ⟨l, j | u⟩ := y
  · exact hc _
  · exact hm _ _ _ _
  · exact hm _ _ _ _
  · exact F.zero_mem

/-- Detect a nonzero output functional using pairs of basis vectors. -/
lemma piece_faithful {c : LocalOut S → K} (h : piece c = 0) : c = 0 := by
  funext p
  obtain ⟨a,b,d,t⟩ := p
  obtain ⟨i,j,rfl⟩ := pair_surjective t
  cases d
  · exact congrFun (congrFun h (a, .inl i)) (b, .inl j)
  · have e : mixed (fun p => c (a,b,true,p)) (i ::ₛ pair i j) i = 0 :=
      congrFun (congrFun h (a, .inr (i ::ₛ pair i j))) (b, .inl i)
    rwa [mixed_cons] at e

lemma piece_mixed_rank {c : LocalOut S → K} {a b : Bool}
    (h : (fun p => c (a,b,true,p)) ≠ 0) :
    Fintype.card S ≤ (piece c).rank := by
  rw [← mixed_rank h]
  exact (piece c).rank_submatrix_le (fun t => (a, .inr t)) (fun i => (b, .inl i))

lemma pure_parameters {c : LocalOut S → K}
    (hc : ∀ a b : Bool, (fun p => c (a,b,true,p)) = 0) :
    ∃ C : Finset K, Generates (piece c) C ∧
      C.card ≤ 4 * Fintype.card S * (piece c).rank := by
  let f := fun t : Bool × S => (t.1, (Sum.inl t.2 : S ⊕ Sym S 3))
  let M := (piece c).submatrix f f
  obtain ⟨C,hgen,hbound⟩ := matrix_parameters M
  refine ⟨C, ?_, ?_⟩
  · intro F hF
    apply piece_mem
    rintro ⟨a,b,d,p⟩
    cases d
    · obtain ⟨i,j,rfl⟩ := pair_surjective p
      exact hgen F hF (a,i) (b,j)
    · have hz : c (a,b,true,p) = 0 := congrFun (hc a b) p
      rw [hz]
      exact F.zero_mem
  · rw [Fintype.card_prod, Fintype.card_bool, ← Nat.mul_assoc, show 2 * 2 = 4 by decide] at hbound
    exact hbound.trans (Nat.mul_le_mul_left _ ((piece c).rank_submatrix_le f f))

lemma local_card :
    Fintype.card (LocalOut S) = 4 * (Fintype.card S + 1) * Fintype.card S := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Sym.card_sym_eq_choose]
  rw [Nat.add_sub_assoc (by decide : 1 ≤ 2), Nat.two_mul_choose_two, Nat.add_sub_cancel]
  ring

/-- The cost 4(s+1)r works both in pure blocks and in mixed blocks.
It is intentionally a little looser than the bound in the article. -/
lemma piece_parameters (c : LocalOut S → K) :
    ∃ C : Finset K, Generates (piece c) C ∧
      C.card ≤ 4 * (Fintype.card S + 1) * (piece c).rank := by
  classical
  by_cases h : ∀ a b : Bool, (fun p => c (a,b,true,p)) = 0
  · obtain ⟨C,hC,hb⟩ := pure_parameters h
    exact ⟨C,hC,hb.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩
  push Not at h
  obtain ⟨a,b,h⟩ := h
  refine ⟨Finset.univ.image c, ?_, ?_⟩
  · intro F hF
    exact piece_mem (fun p => hF _ (Finset.mem_image_of_mem c (Finset.mem_univ p)))
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ, local_card]
    exact Nat.mul_le_mul_left _ (piece_mixed_rank h)

variable [Fintype A] [DecidableEq A]

def assemble (c : Output A S → K) : Matrix (Input A S) (Input A S) K :=
  blocks (fun a => piece (fun p => c (a,p)))

lemma small_parameters (c : Output A S → K) :
    ∃ C : Finset K, Generates (assemble c) C ∧
      C.card ≤ 4 * (Fintype.card S + 1) * (assemble c).rank :=
  block_parameters _ _ (fun _ => piece_parameters _)

omit [Fintype A] in
lemma assemble_faithful {c : Output A S → K} (h : assemble c = 0) : c = 0 := by
  funext ⟨a,p⟩
  have hpiece : piece (fun p => c (a,p)) = 0 := by
    ext x y
    have e := congrFun (congrFun h (a,x)) (a,y)
    simpa only [assemble, blocks, Matrix.of_apply, ite_true, Matrix.zero_apply] using e
  exact congrFun (piece_faithful hpiece) p

theorem assemble_rank_pos {c : Output A S → K} (hc : c ≠ 0) :
    0 < (assemble c).rank := by
  rw [← Matrix.finrank_span_range_col, Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h
  apply hc
  apply assemble_faithful
  ext i j
  have hm := Submodule.subset_span (R := K) (Set.mem_range_self (f := (assemble c).col) j)
  rw [h] at hm
  exact congrFun (show (assemble c).col j = 0 from hm) i

end Ext12.Incidence
