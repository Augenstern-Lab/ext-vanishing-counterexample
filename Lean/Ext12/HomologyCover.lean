module

public import Ext12.HomologyRows

/-! # Explicit free covers of the canonical module -/

@[expose] public section

noncomputable section

open Module Function LinearMap
open scoped TensorProduct

namespace Ext12.Homology

variable {k R I : Type*} [Field k] [CommRing R] [Algebra k R]
  [Fintype I] [DecidableEq I] (forms : I → Dual k R)

/-- The free cover candidates used in the row tests. -/
def cover : (I → R) →ₗ[R] Canonical k R :=
  LinearMap.lsum R (fun _ : I ↦ R) R
    (fun i ↦ LinearMap.toSpanSingleton R _ ((Canonical.equiv k R).symm (forms i)))

theorem eval_cover (v : I → R) (x : R) :
    Canonical.equiv k R (cover forms v) x = ∑ i, forms i (v i * x) := by
  simp only [cover, lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply, proj_apply,
    toSpanSingleton_apply, map_sum, Canonical.equiv_smul, LinearEquiv.apply_symm_apply]

theorem cover_single (i : I) (r : R) :
    cover forms (Pi.single i r) = r • (Canonical.equiv k R).symm (forms i) := by
  rw [cover, LinearMap.lsum_piSingle, LinearMap.toSpanSingleton_apply]

theorem eval_cover_single (i : I) (r x : R) :
    Canonical.equiv k R (cover forms (Pi.single i r)) x = forms i (r * x) := by
  rw [cover_single, Canonical.equiv_smul, LinearEquiv.apply_symm_apply]

theorem mem_ker_cover (v : I → R) :
    v ∈ ker (cover forms) ↔ ∀ x, ∑ i, forms i (v i * x) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x
    rw [← eval_cover, h, map_zero, LinearMap.zero_apply]
  · intro h
    apply (Canonical.equiv k R).injective
    apply LinearMap.ext
    intro x
    rw [eval_cover, h, map_zero, LinearMap.zero_apply]

/-- Testing all translates of the chosen linear forms detects surjectivity.
There is no assumption that the residue field is the base field. -/
theorem cover_surjective [FiniteDimensional k R]
    (h : ∀ x : R, (∀ i r, forms i (r * x) = 0) → x = 0) : Surjective (cover forms) := by
  let f := (Canonical.equiv k R).toLinearMap.comp ((cover forms).restrictScalars k)
  have hs : Surjective f := by
    rw [← LinearMap.dualMap_injective_iff]
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro t ht
    obtain ⟨x, rfl⟩ := (Module.evalEquiv k R).surjective t
    have hx : x = 0 := by
      apply h
      intro i r
      rw [← eval_cover_single]
      exact LinearMap.congr_fun ht (Pi.single i r)
    rw [hx, map_zero]
  intro m
  obtain ⟨v, hv⟩ := hs (Canonical.equiv k R m)
  exact ⟨v, (Canonical.equiv k R).injective hv⟩

end Ext12.Homology
