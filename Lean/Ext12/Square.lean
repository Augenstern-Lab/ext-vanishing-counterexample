module

public import Ext12.Leading

/-! Exact reduction for the specified rational table. The square map is
smaller than the balanced tensor presentation and has a fixed source and
target even when the parameters are varied. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open Module LinearMap Function
open scoped TensorProduct
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
variable (D : Data k J S U Y) (A : Pairing k U Y)

theorem takeLow_onto : Surjective (D.takeLow A) := by
  intro z
  obtain ⟨w,hw⟩ := (D.split A).surjective (z.1,z.2,0)
  exact ⟨w,congrArg (fun x : Target k J S U Y => (x.1,x.2.1)) hw⟩

theorem leading_needed (hs : Surjective (D.piR A)) : Surjective (D.leading A) := by
  intro z
  obtain ⟨w,rfl⟩ := D.takeLow_onto A z
  obtain ⟨t,rfl⟩ := hs w
  change D.takeLow A (D.piR A t) ∈ range (D.leading A)
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact D.pure_low A x y
  | add x y hx hy =>
    rw [map_add,map_add]
    exact (range (D.leading A)).add_mem hx hy

theorem leading_effect (hs : Surjective (D.leading A)) :
    Surjective D.m₂ ∧ D.fills A := by
  constructor
  · intro p
    obtain ⟨⟨x,v⟩,h⟩ := hs (p,0)
    exact ⟨x,congrArg Prod.fst h⟩
  · intro z
    obtain ⟨⟨x,v⟩,h⟩ := hs (0,z)
    rw [lead_pair] at h
    exact ⟨⟨x,mem_ker.mpr (congrArg Prod.fst h)⟩,v,(congrArg Prod.snd h).symm⟩

theorem leading_iff (hs : Fintype.card S = 64) (h₄ : Surjective D.push4) (ho : D.localOnto) :
    Surjective (D.piR A) ↔ Surjective (D.leading A) := by
  refine ⟨D.leading_needed A, fun h => ?_⟩
  obtain ⟨hl,hc⟩ := D.leading_effect A h
  exact D.actual_onto A hl hs h₄ ho hc

theorem source_size [FiniteDimensional k U] (hu : finrank k U = 1323)
    (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) :
    finrank k ((U ⊗[k] U) × Blocks3 k J S) = 13297977 := by
  rw [finrank_prod,finrank_tensorProduct,hu]
  simp [Blocks3,finrank_pi_fintype,Subspace.dual_finrank_eq,Perazzo.atom_dimension hs,hj]

theorem output_size [FiniteDimensional k U] [FiniteDimensional k Y]
    (hu : finrank k U = 1323) (hy : finrank k Y = 579915)
    (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) :
    finrank k (Corners k J S × ↥(Third k U Y)) = 13297977 := by
  exact (prodRank (k:=k) (X:=Corners k J S) (V:=↥(Third k U Y))).trans
    (congrArg₂ (· + ·) (dim₂ (k:=k) hj hs) (dim₃ hu hy))

theorem leading_bijective [FiniteDimensional k U] [FiniteDimensional k Y]
    (hu : finrank k U = 1323) (hy : finrank k Y = 579915)
    (hj : Fintype.card J = 63) (hs : Fintype.card S = 64)
    (h : Surjective (D.leading A)) : Bijective (D.leading A) := by
  have ht := source_size hu hj hs
  have ho := output_size hu hy hj hs
  have hd : finrank k ((U ⊗[k] U) × Blocks3 k J S) = finrank k (Corners k J S × ↥(Third k U Y)) :=
    ht.trans ho.symm
  exact ⟨(@LinearMap.injective_iff_surjective_of_finrank_eq_finrank k
    ((U ⊗[k] U) × Blocks3 k J S) _ _ _ (Corners k J S × ↥(Third k U Y))
    _ _ _ _ hd (D.leading A)).mpr h,h⟩

end Ext12.Columns.Params
namespace Ext12.Explicit
open Columns Module LinearMap Function Homology

theorem fixed_first_iff : D.Vanishes A 1 ↔ Bijective (D.leading A) := by
  have h := ext_one_iff_rowProduct_surjective (Canonical.equiv ℚ _) Canonical.equiv_smul
    (D.pres A) (D.onto A)
  refine h.trans ((D.leading_iff A (Fintype.card_fin _) fixed_quartic_rank fixed_local).trans ?_)
  exact ⟨D.leading_bijective A u_dim y_dim (Fintype.card_fin _) (Fintype.card_fin _),
    fun h => h.2⟩

theorem fixed_iff : (D.Vanishes A 1 ∧ D.Vanishes A 2) ↔
    (Bijective (D.leading A) ∧ finrank ℚ (D.TensorK A) ≤ 13297998) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have h := fixed_first_iff.mp h₁
    obtain ⟨a,b⟩ := D.leading_effect A h.2
    exact ⟨h,(fixed_first_size a b).2.mp h₂⟩
  · rintro ⟨h,hb⟩
    obtain ⟨a,b⟩ := D.leading_effect A h.2
    exact ⟨fixed_first_iff.mpr h,(fixed_first_size a b).2.mpr hb⟩

end Ext12.Explicit
