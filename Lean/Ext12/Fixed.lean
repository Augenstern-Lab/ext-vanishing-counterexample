module

public import Ext12.PowerRank

/-! Residual statements for the exact rational parameters. This file
separates finding some suitable cubic from verifying the specified cubic. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns LinearMap Module Function Homology

theorem ranks (low : Surjective D.m₂) (indep : Injective D.push3) : D.Ranks :=
  ⟨u_dim,y_dim,Fintype.card_fin _,Fintype.card_fin _,low,fixed_local,indep,
    fixed_coverage,fixed_quartic_rank⟩

theorem choose_correction (low : Surjective D.m₂) (indep : Injective D.push3) :
    ∃ H : Pairing.Coeff ℚ (U ℚ) (Y ℚ), let B := Pairing.fromCoefficients H
      D.Vanishes B 1 ∧ (D.Vanishes B 2 ↔ finrank ℚ (D.TensorK B) ≤ 13297998) := by
  obtain ⟨H,hH⟩ := D.correction_exists (ranks low indep)
  exact ⟨H,D.first_and_size _ (ranks low indep) hH⟩

theorem fixed_first_size (low : Surjective D.m₂) (correction : D.fills A) :
    D.Vanishes A 1 ∧ (D.Vanishes A 2 ↔ finrank ℚ (D.TensorK A) ≤ 13297998) := by
  have hs := D.actual_onto A low (Fintype.card_fin _) fixed_quartic_rank fixed_local correction
  have he : D.Vanishes A 1 :=
    (ext_one_iff_rowProduct_surjective (Canonical.equiv ℚ _) Canonical.equiv_smul
      (D.pres A) (D.onto A)).mpr hs
  refine ⟨he, ?_, ?_⟩
  · intro hv
    obtain ⟨_,h₂⟩ := rowProduct_finite ℚ (D.K A)
    have hi := (target.mp ⟨he,hv⟩).1
    exact (finrank_le_finrank_of_injective hi).trans target_dimension.le
  · intro hb
    exact (vanishings_of_rowProduct_size (Canonical.equiv ℚ _) Canonical.equiv_smul
      (D.pres A) (D.onto A) hs (hb.trans target_dimension.ge)).2

theorem fixed_sufficient (low : Surjective D.m₂) (correction : D.fills A)
    (bound : finrank ℚ (D.TensorK A) ≤ 13297998) :
    IsLocalRing R ∧ FiniteDimensional ℚ R ∧ finrank ℚ R = 2596297 ∧
    finrank ℚ (D.tbl A).socle = 3 ∧ ¬ Module.Injective R R ∧
    D.Vanishes A 1 ∧ D.Vanishes A 2 := by
  obtain ⟨l,f,d,s,ng⟩ := model
  obtain ⟨v,h⟩ := fixed_first_size low correction
  exact ⟨l,f,d,s,ng,v,h.mpr bound⟩

end Ext12.Explicit
