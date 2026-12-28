module

public import Mathlib.RingTheory.Flat.Basic

/-!
# Tensor tests for the first two obstructions

No derived functor conventions occur in this file.  The two chases below will be
applied to the kernels of two successive projective covers. No finite generation
or minimality is required.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Function LinearMap

namespace Ext12.Homology

variable {R : Type*} [CommRing R]
  {K F M L G N : Type*}
  [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
  [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]
  [AddCommGroup G] [Module R G] [AddCommGroup N] [Module R N]

private lemma lr (i : K →ₗ[R] F) (j : L →ₗ[R] G) (x : K ⊗[R] L) :
    j.lTensor F (i.rTensor L x) = TensorProduct.map i j x := by
  rw [← LinearMap.comp_apply, lTensor_comp_rTensor]

private lemma rl (i : K →ₗ[R] F) (j : L →ₗ[R] G) (x : K ⊗[R] L) :
    i.rTensor G (j.lTensor K x) = TensorProduct.map i j x := by
  rw [← LinearMap.comp_apply, rTensor_comp_lTensor]

private lemma square (i : K →ₗ[R] F) (j : L →ₗ[R] G) (x : K ⊗[R] L) :
    j.lTensor F (i.rTensor L x) = i.rTensor G (j.lTensor K x) :=
  (lr i j x).trans (rl i j x).symm

/-- For an arbitrary linear map into a flat module, joint injectivity in
the tensor square is equivalent to injectivity after tensoring by its source. -/
theorem map_self_injective_iff [Module.Flat R F] (i : K →ₗ[R] F) (hi : Injective i) :
    Injective (TensorProduct.map i i) ↔ Injective (i.rTensor K) := by
  constructor
  · intro h x y e
    exact h (by rw [← lr, ← lr, e])
  · intro h x y e
    apply h
    apply Module.Flat.lTensor_preserves_injective_linearMap i hi
    rwa [lr, lr]

/-- The image of the product always lies in the row-column intersection. -/
theorem range_map_le_inter (i : K →ₗ[R] F) :
    range (TensorProduct.map i i) ≤ range (i.rTensor F) ⊓ range (i.lTensor F) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, rl i i x⟩, ⟨_, lr i i x⟩⟩

/-- The first obstruction vanishes exactly when the product spans the
intersection.  The flatness hypothesis is on the ambient module only. -/
theorem range_map_eq_iff [Module.Flat R F] (i : K →ₗ[R] F) (p : F →ₗ[R] M)
    (hi : Injective i) (hex : Exact i p) (hp : Surjective p) :
    range (TensorProduct.map i i) = range (i.rTensor F) ⊓ range (i.lTensor F) ↔
      Injective (i.lTensor M) := by
  have exK := rTensor_exact K hex hp
  have exF := rTensor_exact F hex hp
  constructor
  · intro h
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨y, rfl⟩ := rTensor_surjective K hp x
    rw [square] at hx
    have hy : i.lTensor F y ∈ range (TensorProduct.map i i) := by
      rw [h]
      exact ⟨(exF _).mp hx, ⟨y, rfl⟩⟩
    obtain ⟨z, hz⟩ := hy
    rw [← lr] at hz
    exact (exK _).mpr ⟨z, Module.Flat.lTensor_preserves_injective_linearMap i hi hz⟩
  · intro h
    refine le_antisymm (range_map_le_inter _) ?_
    rintro _ ⟨hx, ⟨y, rfl⟩⟩
    have hy : p.rTensor K y = 0 := by
      apply h
      rw [map_zero, square]
      exact (exF _).mpr hx
    obtain ⟨z, rfl⟩ := (exK _).mp hy
    exact ⟨z, (lr i i z).symm⟩

/-- One direction of dimension shifting, proved directly in the two
right-exact rows.  In particular, the second presentation can be infinite. -/
theorem shift_tensor [Module.Flat R F]
    (i : K →ₗ[R] F) (p : F →ₗ[R] M) (hex : Exact i p) (hp : Surjective p)
    (j : L →ₗ[R] G) (q : G →ₗ[R] N) (hj : Injective j) (hex' : Exact j q)
    (hq : Surjective q) (h : Injective (i.rTensor N)) :
    Injective (j.lTensor M) := by
  have exL := rTensor_exact L hex hp
  have exG := rTensor_exact G hex hp
  have ex'K := lTensor_exact K hex' hq
  have ex'F := lTensor_exact F hex' hq
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨y, rfl⟩ := rTensor_surjective L hp x
  rw [square] at hx
  obtain ⟨z, hz⟩ := (exG _).mp hx
  have hz' : q.lTensor K z = 0 := by
    apply h
    rw [← square, hz, map_zero]
    exact (ex'F _).mpr ⟨y, rfl⟩
  obtain ⟨t, rfl⟩ := (ex'K _).mp hz'
  rw [← square] at hz
  exact (exL _).mpr ⟨t, Module.Flat.lTensor_preserves_injective_linearMap j hj hz⟩

/-- The second obstruction.  The kernel presentation of the second
syzygy can be chosen independently of the first cover. -/
theorem map_self_injective_iff_next [Module.Flat R F] [Module.Flat R G]
    (i : K →ₗ[R] F) (p : F →ₗ[R] M) (hi : Injective i) (hex : Exact i p)
    (hp : Surjective p) (j : L →ₗ[R] G) (q : G →ₗ[R] K)
    (hj : Injective j) (hex' : Exact j q) (hq : Surjective q) :
    Injective (TensorProduct.map i i) ↔ Injective (j.lTensor M) := by
  rw [map_self_injective_iff i hi]
  refine ⟨shift_tensor i p hex hp j q hj hex' hq, fun h ↦ ?_⟩
  exact (i.lTensor_inj_iff_rTensor_inj K).mp
    (shift_tensor j q hex' hq i p hi hex hp ((j.lTensor_inj_iff_rTensor_inj M).mp h))

end Ext12.Homology
