module

public import Ext12.Incidence

/-!
# Block matrices and their parameter costs

A rank-r square matrix on n coordinates can be described by at most 2nr
scalars. The estimate is applied to blocks supported only on the two
copies of X. Costs add over block diagonal sums.
-/

@[expose] public section
noncomputable section
namespace Ext12.Incidence
open Module Submodule Matrix

variable {K I A : Type*} [Field K] [Fintype I]

lemma matrix_parameters (M : Matrix I I K) :
    ∃ C : Finset K, Generates M C ∧ C.card ≤ 2 * Fintype.card I * M.rank := by
  classical
  obtain ⟨κ, f, hf, he, hi⟩ := exists_linearIndependent' K M.col
  let _ := Fintype.ofInjective f hf
  have hκ : Fintype.card κ = M.rank := by
    rw [← finrank_span_eq_card hi, he, M.finrank_span_range_col]
  let D : Finset K := Finset.univ.image (fun p : κ × I => M p.2 (f p.1))
  have hD : D.card ≤ Fintype.card κ * Fintype.card I :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_prod])
  let P := span K (Set.range M.col)
  have hP (j : I) : M.col j ∈ P := Submodule.subset_span (Set.mem_range_self j)
  choose U hu hu' using fun j => readVector (hP j)
  let E : Finset K := Finset.univ.biUnion U
  have hE : E.card ≤ Fintype.card I * M.rank := by
    calc
      E.card ≤ ∑ j, (U j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : I, M.rank := Finset.sum_le_sum (fun j _ => hu j)
      _ = _ := by simp
  refine ⟨D ∪ E, ?_, ?_⟩
  · intro F hF i j
    have hS : Stable F P := by
      unfold P
      rw [← he]
      refine stable_span ?_
      rintro _ ⟨l, rfl⟩ a
      exact hF _ (Finset.mem_union_left E
        (Finset.mem_image.mpr ⟨(l,a), Finset.mem_univ _, rfl⟩))
    exact hu' j F (fun x hx => hF x (Finset.mem_union_right D
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩))) hS i
  · nlinarith only [Finset.card_union_le D E, hE, hD, congrArg (· * Fintype.card I) hκ]

/-- The block labels come first, followed by internal coordinates. -/
def blocks [DecidableEq A] (H : A → Matrix I I K) : Matrix (A × I) (A × I) K :=
  Matrix.of fun a b => if a.1 = b.1 then H a.1 a.2 b.2 else 0

variable [Fintype A] [DecidableEq A]

lemma blocks_mulVec (H : A → Matrix I I K) (x : A × I → K) (a : A) (i : I) :
    (blocks H *ᵥ x) (a, i) = (H a *ᵥ (fun j => x (a, j))) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blocks, Matrix.of_apply]
  rw [Fintype.sum_eq_single a]
  · simp
  · intro b hb
    simp [Ne.symm hb]

/-- The rank of a direct sum dominates the sum of the ranks. -/
theorem sum_rank_le (H : A → Matrix I I K) :
    (∑ a, (H a).rank) ≤ (blocks H).rank := by
  let U := fun a => LinearMap.range (H a).mulVecLin
  let V := LinearMap.range (blocks H).mulVecLin
  let g : (∀ a, U a) →ₗ[K] V :=
    { toFun := fun x => ⟨fun p => (x p.1).val p.2, by
        choose v hv using fun a => (x a).property
        refine ⟨fun p => v p.1 p.2, ?_⟩
        funext ⟨a, i⟩
        exact (blocks_mulVec H (fun p => v p.1 p.2) a i).trans (congrFun (hv a) i)⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  have hg : Function.Injective g := by
    intro x y eq
    funext a
    apply Subtype.ext
    funext i
    exact congrFun (congrArg Subtype.val eq) (a,i)
  have h := LinearMap.finrank_le_finrank_of_injective hg
  dsimp [U, V] at h
  rw [Module.finrank_pi_fintype] at h
  simpa only [Matrix.finrank_range_mulVecLin] using h

theorem block_parameters (H : A → Matrix I I K) (n : ℕ)
    (h : ∀ a, ∃ C : Finset K, Generates (H a) C ∧ C.card ≤ n * (H a).rank) :
    ∃ C : Finset K, Generates (blocks H) C ∧ C.card ≤ n * (blocks H).rank := by
  classical
  choose C hc hb using h
  refine ⟨Finset.univ.biUnion C, ?_, ?_⟩
  · intro F hF i j
    simp only [blocks, Matrix.of_apply]
    split
    · exact hc i.1 F (fun x hx => hF x (Finset.mem_biUnion.mpr
        ⟨i.1, Finset.mem_univ _, hx⟩)) i.2 j.2
    · exact F.zero_mem
  · calc
      _ ≤ ∑ a, (C a).card := Finset.card_biUnion_le
      _ ≤ ∑ a, n * (H a).rank := Finset.sum_le_sum (fun a _ => hb a)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (sum_rank_le H)

end Ext12.Incidence
