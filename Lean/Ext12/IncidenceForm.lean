module

public import Ext12.IncidencePerazzo

/-!
# Pulling back a functional through the ordered quadratic map

Product coordinates are evaluated against the elementary duals. The lemma
`form_dot` identifies the matrix attached to an arbitrary dual vector.
-/

@[expose] public section
noncomputable section
namespace Ext12.Incidence
open Module Submodule Matrix

variable {K A S : Type*} [Field K] [Fintype S] [DecidableEq S]

lemma mixed_add (c d : Sym S 2 → K) (t : Sym S 3) (i : S) :
    mixed (c + d) t i = mixed c t i + mixed d t i := by
  simp only [mixed, Matrix.of_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp

lemma mixed_smul (a : K) (c : Sym S 2 → K) (t : Sym S 3) (i : S) :
    mixed (a • c) t i = a * mixed c t i := by
  simp only [mixed, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp

lemma piece_add (c d : LocalOut S → K) (x y : LocalIn S) :
    piece (c + d) x y = piece c x y + piece d x y := by
  obtain ⟨h, i | t⟩ := x <;> obtain ⟨l, j | u⟩ := y
  · rfl
  · exact mixed_add (fun p => c (h,l,true,p)) (fun p => d (h,l,true,p)) u i
  · exact mixed_add (fun p => c (h,l,true,p)) (fun p => d (h,l,true,p)) t j
  · exact (add_zero 0).symm

lemma piece_smul (a : K) (c : LocalOut S → K) (x y : LocalIn S) :
    piece (a • c) x y = a * piece c x y := by
  obtain ⟨h, i | t⟩ := x <;> obtain ⟨l, j | u⟩ := y
  · rfl
  · exact mixed_smul a (fun p => c (h,l,true,p)) u i
  · exact mixed_smul a (fun p => c (h,l,true,p)) t j
  · exact (mul_zero a).symm

variable [DecidableEq A]

lemma assemble_add (c d : Output A S → K) :
    assemble (c + d) = assemble c + assemble d := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [assemble, blocks, Matrix.of_apply, Matrix.add_apply]
  split
  · exact piece_add (fun p => c (a,p)) (fun p => d (a,p)) x y
  · exact (add_zero 0).symm

lemma assemble_smul (r : K) (c : Output A S → K) :
    assemble (r • c) = r • assemble c := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [assemble, blocks, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split
  · exact piece_smul r (fun p => c (a,p)) x y
  · exact (mul_zero r).symm

def swapSlots (p : Output A S) : Output A S :=
  (p.1,p.2.2.1,p.2.1,p.2.2.2)

lemma assemble_swap (c : Output A S → K) :
    assemble (c ∘ swapSlots) = (assemble c)ᵀ := by
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases h : a = b
  · subst b
    simp only [assemble, blocks, Matrix.of_apply, Matrix.transpose_apply, ite_true]
    obtain ⟨i, j | t⟩ := x <;> obtain ⟨l, k | u⟩ := y
    · change c (a,l,i,false,pair j k) = c (a,l,i,false,pair k j)
      rw [pair_comm]
    all_goals rfl
  · simp [assemble, blocks, h, Ne.symm h]

variable [Fintype A]

/-- Functional evaluation on the ordered quadratic product of x and y. -/
def form (x y : Input A S → K) : (Output A S → K) →ₗ[K] K where
  toFun c := x ⬝ᵥ (assemble c *ᵥ y)
  map_add' c d := by rw [assemble_add, add_mulVec, dotProduct_add]
  map_smul' a c := by rw [assemble_smul, smul_mulVec, dotProduct_smul]; rfl

/-- Ordered quadratic product in the split monomial bases.
The two indices of the L slots are retained as ordered indices. -/
def quadratic (x y : Input A S → K) : Output A S → K :=
  fun p => form x y (Pi.single p 1)

lemma form_dot (x y : Input A S → K) (c : Output A S → K) :
    form x y c = quadratic x y ⬝ᵥ c := by
  have h : c = ∑ p, c p • (Pi.single p (1 : K) : Output A S → K) := by
    funext p
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    _ = form x y (∑ p, c p • (Pi.single p (1 : K) : Output A S → K)) :=
      congrArg _ h
    _ = _ := by
      rw [dotProduct_comm]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, quadratic]

lemma form_swap (c : Output A S → K) (x y : Input A S → K) :
    form x y (c ∘ swapSlots) = form y x c := by
  change x ⬝ᵥ (assemble (c ∘ swapSlots) *ᵥ y) = y ⬝ᵥ (assemble c *ᵥ x)
  rw [assemble_swap, Matrix.dotProduct_transpose_mulVec]

variable {J : Type*}

/-- Any compression failure produces a nonzero annihilating functional which
is symmetric or alternating. Subtraction works even in characteristic two. -/
theorem annihilator {X : J → Input A S → K}
    (h : span K (Set.range (fun p : J × J => quadratic (X p.1) (X p.2))) ≠ ⊤) :
    ∃ c : Output A S → K, c ≠ 0 ∧ (∀ i j, (assemble c *ᵥ X i) ⬝ᵥ X j = 0) ∧
      (c ∘ swapSlots = c ∨ c ∘ swapSlots = -c) := by
  let P := span K (Set.range (fun p : J × J => quadratic (X p.1) (X p.2)))
  have hlt : finrank K P < Fintype.card (Output A S) := by
    rw [← Module.finrank_pi K]
    exact Submodule.finrank_lt h
  have hp : 0 < finrank K (perp P) := by
    have := finrank_perp P
    omega
  obtain ⟨c,hc,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hp)
  have hz (i j : J) : form (X i) (X j) c = 0 := by
    rw [form_dot]
    exact hc _ (Submodule.subset_span ⟨(i,j),rfl⟩)
  by_cases he : c ∘ swapSlots = c
  · exact ⟨c, hne, fun i j => (dotProduct_comm _ _).trans (hz j i), Or.inl he⟩
  · refine ⟨c ∘ swapSlots - c, sub_ne_zero.mpr he, ?_, Or.inr ?_⟩
    · intro i j
      rw [dotProduct_comm]
      change form (X j) (X i) (c ∘ swapSlots - c) = 0
      rw [map_sub, form_swap, hz, hz, sub_zero]
    · funext p
      change c p - c (swapSlots p) = -(c (swapSlots p) - c p)
      rw [neg_sub]

end Ext12.Incidence
