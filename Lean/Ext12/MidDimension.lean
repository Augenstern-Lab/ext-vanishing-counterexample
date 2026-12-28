module

public import Ext12.GroupedPoint

/-! Counting the actual third syzygy layer using its single
contraction. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open Module Function LinearMap
variable {k U Y : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y]

def sumMid (k U Y : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] : (I → Dual k (C k U Y)) →ₗ[k] Dual k (Q U Y) where
  toFun b := ∑ i, (b i).comp (ctest k U Y i)
  map_add' x y := by
    apply LinearMap.ext
    intro q
    simp [LinearMap.sum_apply,Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro q
    simp [LinearMap.sum_apply,Finset.mul_sum]

theorem sumMid_onto : Surjective (sumMid k U Y) := by
  intro f
  obtain ⟨a,ha⟩ := LinearMap.dualMap_surjective_of_injective
    (coord_faithful (k:=k) (U:=U) (Y:=Y)) f
  refine ⟨Pi.single 0 a,?_⟩
  change ∑ i, ((Pi.single (0:I) a : I → Dual k (C k U Y)) i).comp (ctest k U Y i) = f
  rw [Fintype.sum_eq_single 0,Pi.single_eq_same]
  · exact ha
  · intro i hi
    rw [Pi.single_eq_of_ne hi,LinearMap.zero_comp]

theorem mid_kernel : Mid k U Y = ker (sumMid k U Y) := by
  ext b
  change (∀ q, ∑ i, b i (ctest k U Y i q) = 0) ↔ sumMid k U Y b = 0
  rw [LinearMap.ext_iff]
  simp [sumMid,LinearMap.sum_apply]

theorem mid_dim [FiniteDimensional k U] [FiniteDimensional k Y]
    (hu : finrank k U = 1323) (hy : finrank k Y = 579915) :
    finrank k (Mid k U Y) = 4667103 := by
  obtain ⟨hq,hc⟩ := dims hu hy
  have he := (sumMid k U Y).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr sumMid_onto,finrank_top,Subspace.dual_finrank_eq,hq,
    finrank_pi_fintype] at he
  simp only [Subspace.dual_finrank_eq,hc,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at he
  rw [mid_kernel]
  omega

end Ext12.Columns
