module

public import Ext12.IncidenceForm
public import Mathlib.Data.Fintype.Option

/-!
# Surjectivity of the quadratic product for independent columns

For the 63 blocks of size 64 on 1323 columns all numerical hypotheses of
`quadratic_span` are discharged in `quadratic_span_63`.
-/

@[expose] public section
noncomputable section
namespace Ext12.Incidence
open Module Submodule Matrix

variable {K A S J : Type*} [Field K] [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A]

/-- Two diagonal and one off-diagonal slot determine a functional of either parity. -/
def keep (c : Output A S → K) (p : A × Option Bool × Bool × Sym S 2) : K :=
  match p.2.1 with
  | none => c (p.1, false, true, p.2.2)
  | some a => c (p.1, a, a, p.2.2)

lemma large_parameters {c : Output A S → K}
    (h : c ∘ swapSlots = c ∨ c ∘ swapSlots = -c) :
    ∃ C : Finset K, Generates (assemble c) C ∧
      C.card ≤ 3 * Fintype.card A * (Fintype.card S + 1) * Fintype.card S := by
  classical
  refine ⟨Finset.univ.image (keep c), ?_, ?_⟩
  · intro F hF
    have hk (p : A × Option Bool × Bool × Sym S 2) : keep c p ∈ F :=
      hF _ (Finset.mem_image_of_mem (keep c) (Finset.mem_univ p))
    have hc (p : Output A S) : c p ∈ F := by
      obtain ⟨a,b,d,z⟩ := p
      cases b <;> cases d
      · exact hk (a,some false,z)
      · exact hk (a,none,z)
      · rcases h with h | h
        · have he : c (a,true,false,z) = c (a,false,true,z) :=
            congrFun h (a,false,true,z)
          rw [he]
          exact hk (a,none,z)
        · have he : c (a,true,false,z) = -c (a,false,true,z) :=
            congrFun h (a,false,true,z)
          rw [he]
          exact F.neg_mem (hk (a,none,z))
      · exact hk (a,some true,z)
    rintro ⟨a,i⟩ ⟨b,j⟩
    simp only [assemble, blocks, Matrix.of_apply]
    split
    · exact piece_mem (fun p => hc (a,p)) i j
    · exact F.zero_mem
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_option, Fintype.card_bool, Sym.card_sym_eq_choose,
      Nat.add_sub_assoc (by decide : 1 ≤ 2), Nat.two_mul_choose_two, Nat.add_sub_cancel]
    exact le_of_eq (by ring)

variable {k : Type*} [Field k] [Algebra k K] [Fintype J]

/-- Small-rank and large-rank regimes exclude every dual obstruction. -/
theorem quadratic_span {X : J → Input A S → K}
    (hX : AlgebraicIndependent k (Function.uncurry X))
    (hlarge : 2 * (3 * Fintype.card A * (Fintype.card S + 1) * Fintype.card S) +
      Fintype.card J < Fintype.card J * Fintype.card J)
    (hsmall : 16 * (Fintype.card S + 1) + 1 < Fintype.card J) :
    span K (Set.range (fun p : J × J => quadratic (X p.1) (X p.2))) = ⊤ := by
  by_contra hn
  obtain ⟨c, hc, ho, hsig⟩ := annihilator hn
  have hr := assemble_rank_pos hc
  obtain ⟨C, hC, hcb⟩ := small_parameters c
  obtain ⟨D, hD, hdb⟩ := large_parameters hsig
  have he : ∃ T : Finset K, Generates (assemble c) T ∧ T.card ≤ C.card ∧ T.card ≤ D.card := by
    rcases le_total C.card D.card with h | h
    · exact ⟨C, hC, le_rfl, h⟩
    · exact ⟨D, hD, h, le_rfl⟩
  obtain ⟨T, hT, hTC, hTD⟩ := he
  rcases incidence_bound hX hr ho hT with h | h
  · omega
  · have hs := Nat.mul_lt_mul_of_pos_right hsmall hr
    nlinarith only [hs, h, hcb, hTC]

/-- The actual numerical block sizes of the article. -/
theorem quadratic_span_63 {X : J → Input A S → K}
    (hX : AlgebraicIndependent k (Function.uncurry X))
    (hA : Fintype.card A = 63) (hS : Fintype.card S = 64) (hJ : Fintype.card J = 1323) :
    span K (Set.range (fun p : J × J => quadratic (X p.1) (X p.2))) = ⊤ := by
  apply quadratic_span hX
  · rw [hA, hS, hJ]
    decide
  · rw [hS, hJ]
    decide

end Ext12.Incidence
