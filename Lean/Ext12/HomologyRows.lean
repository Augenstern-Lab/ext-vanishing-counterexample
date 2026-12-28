module

public import Ext12.Homology
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The column product in coordinates

The tensor test for Ext can be expressed entirely using a rectangular
array of elements of R. For finite I, the row-column submodule consists of
all arrays whose rows and columns lie in K. No conditions are placed on I
beyond finiteness.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Function LinearMap CategoryTheory Abelian

universe u v

namespace Ext12.Homology

section Array

variable {R I : Type*} [CommRing R]
variable (K : Submodule R (I → R))

/-- Arrays satisfying the two simultaneous syzygy tests. -/
def rowCol : Submodule R (I → I → R) where
  carrier := {z | (∀ i, z i ∈ K) ∧ (∀ j, (fun i ↦ z i j) ∈ K)}
  zero_mem' := ⟨fun _ ↦ K.zero_mem, fun _ ↦ K.zero_mem⟩
  add_mem' hx hy := ⟨fun i ↦ K.add_mem (hx.1 i) (hy.1 i), fun i ↦ K.add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' r _ hx := ⟨fun i ↦ K.smul_mem r (hx.1 i), fun i ↦ K.smul_mem r (hx.2 i)⟩

@[simp]
theorem mem_rowCol (z : I → I → R) :
    z ∈ rowCol K ↔ (∀ i, z i ∈ K) ∧ (∀ j, (fun i ↦ z i j) ∈ K) := Iff.rfl

variable [Fintype I] [DecidableEq I]

/-- Expand the first tensor factor against the coordinate basis. -/
def splitRows (R I N : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    [AddCommGroup N] [Module R N] :
    (I → R) ⊗[R] N ≃ₗ[R] (I → N) :=
  (TensorProduct.comm R _ _).trans (TensorProduct.piScalarRight R R N I)

@[simp]
theorem splitRows_tmul {N : Type*} [AddCommGroup N] [Module R N]
    (v : I → R) (x : N) (i : I) : splitRows R I N (v ⊗ₜ[R] x) i = v i • x := by
  simp [splitRows]

/-- The tensor product of the ambient free modules is the module of arrays. -/
abbrev asArray (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I] :=
  splitRows R I (I → R)

@[simp]
theorem asArray_tmul (x y : I → R) (i j : I) :
    asArray R I (x ⊗ₜ[R] y) i j = x i * y j := by
  rw [asArray, splitRows_tmul]
  rfl

theorem asArray_lTensor (z : (I → R) ⊗[R] K) (i : I) :
    asArray R I (K.subtype.lTensor (I → R) z) i = (splitRows R I K z i : I → R) := by
  induction z using TensorProduct.inductionOn with
  | tmul v x => rw [lTensor_tmul, asArray, splitRows_tmul, splitRows_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply]; rfl

theorem asArray_rTensor (z : K ⊗[R] (I → R)) (j : I) :
    (fun i ↦ asArray R I (K.subtype.rTensor (I → R) z) i j) =
      (TensorProduct.piScalarRight R R K I z j : I → R) := by
  induction z using TensorProduct.inductionOn with
  | tmul x v =>
    funext i
    rw [rTensor_tmul, asArray_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, mul_comm]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply]
    funext i
    rw [Pi.add_apply, Pi.add_apply, congrFun hx i, congrFun hy i]
    rfl

/-- The row test computes the exact image, not just a necessary condition. -/
theorem mem_range_lTensor_iff (z : (I → R) ⊗[R] (I → R)) :
    z ∈ range (K.subtype.lTensor (I → R)) ↔ ∀ i, asArray R I z i ∈ K := by
  constructor
  · rintro ⟨t, rfl⟩ i
    rw [asArray_lTensor]
    exact (splitRows R I K t i).property
  · intro h
    let a : I → K := fun i ↦ ⟨_, h i⟩
    refine ⟨(splitRows R I K).symm a, (asArray R I).injective ?_⟩
    funext i
    rw [asArray_lTensor, LinearEquiv.apply_symm_apply]

/-- The column test computes the other image. -/
theorem mem_range_rTensor_iff (z : (I → R) ⊗[R] (I → R)) :
    z ∈ range (K.subtype.rTensor (I → R)) ↔ ∀ j, (fun i ↦ asArray R I z i j) ∈ K := by
  constructor
  · rintro ⟨t, rfl⟩ j
    rw [asArray_rTensor]
    exact (TensorProduct.piScalarRight R R K I t j).property
  · intro h
    let a : I → K := fun j ↦ ⟨_, h j⟩
    let e := TensorProduct.piScalarRight R R K I
    refine ⟨e.symm a, (asArray R I).injective ?_⟩
    funext i j
    have hh := asArray_rTensor K (e.symm a) j
    rw [show TensorProduct.piScalarRight R R K I (e.symm a) = a from e.apply_symm_apply a] at hh
    exact congrFun hh i

/-- This identifies the categorical intersection with the coordinate submodule J. -/
theorem inter_iff_mem_rowCol (z : (I → R) ⊗[R] (I → R)) :
    z ∈ range (K.subtype.rTensor (I → R)) ⊓ range (K.subtype.lTensor (I → R)) ↔
    asArray R I z ∈ rowCol K := by
  rw [Submodule.mem_inf, mem_range_rTensor_iff, mem_range_lTensor_iff, mem_rowCol, and_comm]

/-- The restriction of the product to the row-column submodule. -/
def rowProduct : K ⊗[R] K →ₗ[R] rowCol K :=
  ((asArray R I).toLinearMap.comp (TensorProduct.map K.subtype K.subtype)).codRestrict
    (rowCol K) fun z ↦ (inter_iff_mem_rowCol K _).mp
      (range_map_le_inter K.subtype ⟨z, rfl⟩)

theorem rowProduct_apply (t : K ⊗[R] K) :
    ((rowProduct K t : rowCol K) : I → I → R) =
      asArray R I (TensorProduct.map K.subtype K.subtype t) := rfl

@[simp]
theorem rowProduct_tmul (x y : K) (i j : I) :
    (rowProduct K (x ⊗ₜ[R] y) : I → I → R) i j = x.val i * y.val j := by
  rw [rowProduct_apply, TensorProduct.map_tmul, asArray_tmul]
  rfl

theorem rowProduct_injective_iff :
    Injective (rowProduct K) ↔ Injective (TensorProduct.map K.subtype K.subtype) := by
  constructor
  · intro h x y he
    apply h
    apply Subtype.ext
    rw [rowProduct_apply, rowProduct_apply, he]
  · intro h x y he
    apply h
    apply (asArray R I).injective
    exact congrArg Subtype.val he

theorem rowProduct_surjective_iff :
    Surjective (rowProduct K) ↔
    range (TensorProduct.map K.subtype K.subtype) =
      range (K.subtype.rTensor (I → R)) ⊓ range (K.subtype.lTensor (I → R)) := by
  constructor
  · intro h
    refine le_antisymm (range_map_le_inter K.subtype) ?_
    intro z hz
    obtain ⟨t, ht⟩ := h ⟨_, (inter_iff_mem_rowCol K z).mp hz⟩
    exact ⟨t, (asArray R I).injective (congrArg Subtype.val ht)⟩
  · intro h y
    have hy := (inter_iff_mem_rowCol K ((asArray R I).symm y.val)).mpr
      (by rw [LinearEquiv.apply_symm_apply]; exact y.property)
    rw [← h] at hy
    obtain ⟨t, ht⟩ := hy
    refine ⟨t, Subtype.ext ?_⟩
    rw [rowProduct_apply, ht, LinearEquiv.apply_symm_apply]

end Array


section Criterion

variable {k : Type v} {R M : Type u} {I : Type u}
  [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The scalar tensor product really is finite-dimensional over the base field,
even though the coefficient ring need not be a field. -/
theorem rowProduct_finite (k : Type v) [Field k] [Algebra k R] [FiniteDimensional k R]
    (K : Submodule R (I → R)) :
    FiniteDimensional k (K ⊗[R] K) ∧ FiniteDimensional k (rowCol K) := by
  have hK : Module.Finite k K := Module.Finite.of_injective (K.subtype.restrictScalars k)
    K.injective_subtype
  have hKR : Module.Finite R K := Module.Finite.of_restrictScalars_finite k R K
  refine ⟨Module.Finite.trans R _, ?_⟩
  exact Module.Finite.of_injective ((rowCol K).subtype.restrictScalars k)
    (rowCol K).injective_subtype

variable (e : M ≃ₗ[k] Module.Dual k R)
  (he : ∀ (r : R) m x, e (r • m) x = e m (r * x))
  (p : (I → R) →ₗ[R] M) (hp : Surjective p)

include he hp

theorem ext_one_iff_rowProduct_surjective :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 1) ↔
      Surjective (rowProduct (ker p)) :=
  (ext_one_iff_range e he p hp).trans (rowProduct_surjective_iff _).symm

theorem ext_two_iff_rowProduct_injective :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 2) ↔
      Injective (rowProduct (ker p)) :=
  (ext_two_iff_injective e he p hp).trans (rowProduct_injective_iff _).symm

theorem vanishings_iff_rowProduct_bijective :
    (Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 1) ∧
      Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 2)) ↔
      Bijective ((rowProduct (ker p)).restrictScalars k) := by
  rw [ext_one_iff_rowProduct_surjective e he p hp, ext_two_iff_rowProduct_injective e he p hp,
    and_comm]
  rfl

/-- An exact interface to a graded dimension bound. The inequality is in the
direction used in the proof, so equality does not have to be assumed. -/
theorem vanishings_of_rowProduct_size (hs : Surjective (rowProduct (ker p)))
    (hd : Module.finrank k ((ker p) ⊗[R] (ker p)) ≤ Module.finrank k (rowCol (ker p))) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 1) ∧
      Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 2) := by
  obtain ⟨h₁, h₂⟩ := rowProduct_finite k (ker p)
  let π := (rowProduct (ker p)).restrictScalars k
  have hs' : Surjective π := hs
  have eq := hd.antisymm (LinearMap.finrank_le_finrank_of_surjective hs')
  have htest := @LinearMap.injective_iff_surjective_of_finrank_eq_finrank k _ _ _ _ _ _ _ h₁ h₂ eq π
  have hh := htest.2 hs'
  apply (vanishings_iff_rowProduct_bijective e he p hp).mpr
  exact ⟨hh, hs'⟩

end Criterion

end Ext12.Homology
