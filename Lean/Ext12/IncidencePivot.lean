module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Reading a vector from few entries over a subfield

The field of coefficients may be chosen after the pivots. This matters when
the matrix of the form is allowed to depend on the generic columns.
-/

@[expose] public section
noncomputable section
namespace Ext12.Incidence
open Module Submodule Matrix

variable {K I J : Type*} [Field K]

/-- Stability under the coordinatewise action of linear endomorphisms of
the ambient field over the field of coefficients. -/
def Stable (F : Subfield K) (P : Submodule K (I → K)) : Prop :=
  ∀ f : K →ₗ[F] K, ∀ x ∈ P, (fun i => f (x i)) ∈ P

/-- A finite set of coordinates separating vectors in a subspace. -/
theorem pivots [Fintype I] (P : Submodule K (I → K)) :
    ∃ t : Finset I, t.card ≤ finrank K P ∧
      ∀ x ∈ P, (∀ i ∈ t, x i = 0) → x = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ S : Submodule K (I → K), finrank K S ≤ n →
      ∃ t : Finset I, t.card ≤ n ∧
        ∀ x ∈ S, (∀ i ∈ t, x i = 0) → x = 0 from this _ P le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS
    by_cases ht : S = ⊥
    · exact ⟨∅, by simp, by simp [ht]⟩
    obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    let T := S ⊓ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : I => K) i)
    have hlt : T < S := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro h
      exact hi (h hv).2
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨t, hc, hu⟩ := ih (finrank K T) (hr.trans_le hS) T le_rfl
    refine ⟨insert i t, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    intro x hx hz
    exact hu x ⟨hx, hz i (Finset.mem_insert_self ..)⟩
      fun j hj => hz j (Finset.mem_insert_of_mem hj)

/-- An endomorphism of the ambient field projecting onto its subfield. -/
theorem subfieldProjection (F : Subfield K) :
    ∃ π : K →ₗ[F] K, (∀ x : K, x ∈ F → π x = x) ∧ ∀ x, π x ∈ F := by
  let u := Algebra.linearMap F K
  have hu : Function.Injective u := FaithfulSMul.algebraMap_injective F K
  obtain ⟨g, hg⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  refine ⟨u.comp g, ?_, fun x => (g x).property⟩
  intro x hx
  change u (g (u ⟨x,hx⟩)) = u ⟨x,hx⟩
  exact congrArg u (LinearMap.congr_fun hg ⟨x,hx⟩)

/-- The entries of a vector in a subspace can be recovered from at most
its dimension many numbers, uniformly over all subfields of definition. -/
theorem readVector [Fintype I] {P : Submodule K (I → K)} {x : I → K} (hx : x ∈ P) :
    ∃ T : Finset K, T.card ≤ finrank K P ∧
      ∀ F : Subfield K, (∀ a ∈ T, a ∈ F) → Stable F P → ∀ i, x i ∈ F := by
  classical
  obtain ⟨t, ht, he⟩ := pivots P
  refine ⟨t.image x, Finset.card_image_le.trans ht, ?_⟩
  intro F hF hP i
  obtain ⟨π, hπ, hmem⟩ := subfieldProjection F
  have h : (fun i => π (x i)) - x = 0 := by
    apply he _ (P.sub_mem (hP π x hx) hx)
    intro j hj
    exact sub_eq_zero.mpr (hπ (x j) (hF _ (Finset.mem_image_of_mem x hj)))
  exact (congrFun (sub_eq_zero.mp h) i) ▸ hmem (x i)

lemma map_entry {F : Subfield K} (f : K →ₗ[F] K) {c : K} (hc : c ∈ F) (x : K) :
    f (c * x) = c * f x :=
  f.map_smul (⟨c,hc⟩ : F) x

lemma map_dotProduct [Fintype I] {F : Subfield K} (f : K →ₗ[F] K)
    {v : I → K} (hv : ∀ i, v i ∈ F) (x : I → K) :
    f (v ⬝ᵥ x) = v ⬝ᵥ (fun i => f (x i)) := by
  simp only [dotProduct, map_sum, map_entry f (hv _)]

lemma map_mulVec [Fintype I] {F : Subfield K} (f : K →ₗ[F] K)
    {H : Matrix J I K} (hH : ∀ j i, H j i ∈ F) (x : I → K) :
    (fun j => f ((H *ᵥ x) j)) = H *ᵥ (fun i => f (x i)) := by
  funext j
  exact map_dotProduct f (hH j) x

lemma stable_comap [Fintype I] {F : Subfield K} {H : Matrix J I K}
    (hH : ∀ j i, H j i ∈ F) {P : Submodule K (J → K)} (hP : Stable F P) :
    Stable F (P.comap H.mulVecLin) := by
  intro f x hx
  change H *ᵥ (fun i => f (x i)) ∈ P
  rw [← map_mulVec f hH x]
  exact hP f _ hx

lemma stable_span {F : Subfield K} {s : Set (I → K)}
    (hs : ∀ v ∈ s, ∀ i, v i ∈ F) : Stable F (span K s) := by
  intro f x hx
  suffices ∀ g : K →ₗ[F] K, (fun i => g (x i)) ∈ span K s from this f
  induction hx using Submodule.span_induction with
  | mem v hv =>
    intro g
    have eq : (fun i => g (v i)) = (g 1) • v := by
      funext i
      change g (v i) = g 1 * v i
      rw [mul_comm, ← map_entry g (hs v hv i), mul_one]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
  | zero => intro g; simp only [Pi.zero_apply, map_zero]; exact (span K s).zero_mem
  | add y z _ _ hy hz =>
    intro g
    simp only [Pi.add_apply, map_add]
    exact (span K s).add_mem (hy g) (hz g)
  | smul c v _ hv =>
    intro g
    exact hv (g.comp (c • (LinearMap.id : K →ₗ[F] K)))

def perp [Fintype I] (P : Submodule K (I → K)) : Submodule K (I → K) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin K K) P

lemma mem_perp_span [Fintype I] {s : Set (I → K)} {x : I → K}
    (h : ∀ v ∈ s, v ⬝ᵥ x = 0) : x ∈ perp (span K s) := by
  intro v hv
  change v ⬝ᵥ x = 0
  induction hv using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => simp
  | add _ _ _ _ hy hz => rw [add_dotProduct, hy, hz, add_zero]
  | smul _ _ _ hy => rw [smul_dotProduct, hy, smul_zero]

lemma stable_perp_span [Fintype I] {F : Subfield K} {s : Set (I → K)}
    (hs : ∀ v ∈ s, ∀ i, v i ∈ F) : Stable F (perp (span K s)) := by
  intro f x hx
  apply mem_perp_span
  intro v hv
  rw [← map_dotProduct f (hs v hv)]
  have hz : v ⬝ᵥ x = 0 := hx v (Submodule.subset_span hv)
  rw [hz, map_zero]

lemma finrank_perp [Fintype I] (P : Submodule K (I → K)) :
    finrank K (perp P) + finrank K P = Fintype.card I := by
  have h : (dotProductBilin K K : LinearMap.BilinForm K (I → K)).Nondegenerate :=
    ⟨fun x hx => dotProduct_eq_zero x hx,
      fun x hx => dotProduct_eq_zero x (fun y => (dotProduct_comm x y).trans (hx y))⟩
  unfold perp
  rw [LinearMap.BilinForm.finrank_orthogonal h, Nat.sub_add_cancel P.finrank_le,
      Module.finrank_fintype_fun_eq_card]

lemma comap_bound [Fintype I] (H : Matrix I I K) (P : Submodule K (I → K)) :
    finrank K (P.comap H.mulVecLin) + H.rank ≤ Fintype.card I + finrank K P := by
  have h : finrank K (P.comap H.mulVecLin) ≤
      finrank K P + finrank K H.mulVecLin.ker := by
    have h' := H.mulVecLin.lift_rank_comap_le P
    simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at h'
    exact_mod_cast h'
  have e := H.mulVecLin.finrank_range_add_finrank_ker
  rw [H.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at e
  omega

end Ext12.Incidence
