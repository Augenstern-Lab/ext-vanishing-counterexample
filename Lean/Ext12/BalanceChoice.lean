module

public import Ext12.BalanceSamples
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# A simultaneous test subspace over any infinite field

The same vectors can test all pairs at once. This constructs a witness
without independent transcendental coefficients. It also avoids a separate
choice for each basis pair in the third-degree argument.
-/

@[expose] public noncomputable section

namespace Ext12.Balance

open Module

section Selection

variable {k M V Y I : Type*} [Field k] [Infinite k]
  [AddCommGroup M] [Module k M] [Module.Finite k M]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup Y] [Module k Y] [Module.Finite k Y]
  [Finite I]

theorem common_tests_step (F : I → M →ₗ[k] V) (n : ℕ) :
    ∃ W : Submodule k M, finrank k W ≤ n ∧
      ∀ i, W.map (F i) = LinearMap.range (F i) ∨ n ≤ finrank k (W.map (F i)) := by
  classical
  induction n with
  | zero => exact ⟨⊥, by simp, fun _ => Or.inr (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨W, hW, hgood⟩ := ih
    let Active := {i : I // W.map (F i) ≠ LinearMap.range (F i)}
    let A : Active → Submodule k M := fun i => (W.map (F i.val)).comap (F i.val)
    have hp (i : Active) : A i ≠ ⊤ := by
      intro hf
      apply i.property
      apply le_antisymm
      · rintro _ ⟨y, _, rfl⟩
        exact ⟨y, rfl⟩
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ A i := by rw [hf]; exact Submodule.mem_top
      exact hy
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top A hp
    refine ⟨W ⊔ Submodule.span k {x}, ?_, ?_⟩
    · apply (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      exact Nat.add_le_add hW (finrank_span_le_card ({x} : Set M))
    intro i
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
    by_cases hi : W.map (F i) = LinearMap.range (F i)
    · left
      rw [hi, sup_eq_left]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨x, rfl⟩)
    right
    have hx' : F i x ∉ W.map (F i) := hx ⟨i, hi⟩
    rw [Submodule.finrank_sup_span_singleton hx']
    exact Nat.succ_le_succ ((hgood i).resolve_left hi)

/-- Pick one linear map from Y simultaneously recovering the entire image of
every member of a finite family whose ranks are bounded by dim Y. -/
theorem common_tests (F : I → M →ₗ[k] V)
    (hF : ∀ i, finrank k (LinearMap.range (F i)) ≤ finrank k Y) :
    ∃ η : Y →ₗ[k] M, ∀ i, LinearMap.range ((F i).comp η) = LinearMap.range (F i) := by
  obtain ⟨W, hW, hgood⟩ := common_tests_step F (finrank k Y)
  have hc (i : I) : W.map (F i) = LinearMap.range (F i) := by
    rcases hgood i with h | h
    · exact h
    apply Submodule.eq_of_le_of_finrank_le _ ((hF i).trans h)
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨b, hb⟩ := finrank_le_iff_exists_linearMap.mp hW
  obtain ⟨s, hs⟩ := b.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hb)
  refine ⟨W.subtype.comp s, ?_⟩
  intro i
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact ⟨(s y).val, rfl⟩
  rw [← hc i]
  rintro _ ⟨x, hx, rfl⟩
  have he : s (b ⟨x, hx⟩) = ⟨x, hx⟩ := DFunLike.congr_fun hs _
  exact ⟨b ⟨x, hx⟩, by simp [he]⟩

end Selection

section Third

variable {k X U T P H J ι Y : Type*} [Field k] [Infinite k]
  [AddCommGroup X] [Module k X] [Module.Finite k X]
  [AddCommGroup U] [Module k U]
  [AddCommGroup T] [Module k T] [Module.Finite k T]
  [AddCommGroup P] [Module k P] [Module.Finite k P]
  [AddCommGroup Y] [Module k Y] [Module.Finite k Y]
  [Finite ι] [Fintype J] [Fintype H]

theorem choose_samples
    (p : T →ₗ[k] X) (s : X →ₗ[k] T) (hs : ∀ a, p (s a) = a)
    (μ : T →ₗ[k] T →ₗ[k] P) (u : J → H → U →ₗ[k] T)
    (D : Submodule k P) (hD : ∀ a b, p a = 0 → μ a b ∈ D)
    (b : Basis ι k U)
    (hd : Fintype.card J * finrank k X +
      Fintype.card J * (Fintype.card H * (finrank k D + finrank k D)) ≤ finrank k Y) :
    ∃ η : Y →ₗ[k] (J → T), ∀ a c, LinearMap.range ((samples μ u (b a) (b c)).comp η) =
      LinearMap.range (samples μ u (b a) (b c)) := by
  let F := fun i : ι × ι => samples μ u (b i.1) (b i.2)
  obtain ⟨η, hη⟩ := common_tests F
    (fun i => (samples_bound p s hs μ u D hD (b i.1) (b i.2)).trans hd)
  exact ⟨η, fun a c => hη (a, c)⟩

/-- The rank estimate and simultaneous witness in the 63-block case. -/
theorem choose_samples_main
    (p : T →ₗ[k] X) (s : X →ₗ[k] T) (hs : ∀ a, p (s a) = a)
    (μ : T →ₗ[k] T →ₗ[k] P) (u : J → H → U →ₗ[k] T)
    (D : Submodule k P) (hD : ∀ a b, p a = 0 → μ a b ∈ D)
    (b : Basis ι k U)
    (hJ : Fintype.card J = 63) (hH : Fintype.card H = 2)
    (hX : finrank k X = 64) (hP : finrank k D = 2080) (hY : finrank k Y = 579915) :
    ∃ η : Y →ₗ[k] (J → T), ∀ a c, LinearMap.range ((samples μ u (b a) (b c)).comp η) =
      LinearMap.range (samples μ u (b a) (b c)) :=
  choose_samples p s hs μ u D hD b (by rw [hJ, hH, hX, hP, hY]; decide)

end Third

end Ext12.Balance
