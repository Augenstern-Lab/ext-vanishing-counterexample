module

public import Ext12.LeadPoly

/-! First Ext vanishing for the prescribed rational table. The only
remaining hypothesis in the two-Ext criterion is an upper bound. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Five Digits Function Module LinearMap

theorem lead_witness : ∃ H : Coeff, Bijective (D.leading (Pairing.fromCoefficients H)) := by
  obtain ⟨H,hH⟩ := D.correction_exists fixed_ranks
  have h := D.actual_onto _ fixed_quadratic (Fintype.card_fin _) fixed_quartic_rank fixed_local hH
  exact ⟨H,D.leading_bijective _ u_dim y_dim (Fintype.card_fin _) (Fintype.card_fin _)
    (D.leading_needed _ h)⟩

theorem fixed_lead_cols : LinearIndependent ℚ (leadPoly.map (point M)).col := by
  obtain ⟨H,hH⟩ := lead_witness
  apply transfer_cols leadPoly (altered H) (by rw [source_size]; decide) (by decide)
    (by decide) lead_good
  rw [lead_eval (same_start H) (alt_matches H)]
  exact (std.linearIndependent.map' _ (ker_eq_bot_of_injective hH.1)).map' _
    (ker_eq_bot_of_injective measurements_inj)

theorem fixed_leading : Bijective (D.leading A) := by
  have h := fixed_lead_cols
  rw [lead_eval (fun i _ => powers_eq i) point_matches] at h
  unfold A
  have hi := inj_of_family (D.leading (Pairing.fromCoefficients (coefficients powers))) std
    (finrank_eq_card_basis std).symm (LinearIndependent.of_comp measurements h)
  have he : finrank ℚ LeftSide = finrank ℚ RightSide :=
    (Params.source_size u_dim (Fintype.card_fin _) (Fintype.card_fin _)).trans
      (Params.output_size u_dim y_dim (Fintype.card_fin _) (Fintype.card_fin _)).symm
  exact ⟨hi,(@LinearMap.injective_iff_surjective_of_finrank_eq_finrank ℚ
    LeftSide _ _ _ RightSide _ _ _ _ he (D.leading (Pairing.fromCoefficients (coefficients powers)))).mp hi⟩

theorem fixed_fills : D.fills A := (D.leading_effect A fixed_leading.2).2

theorem fixed_first : D.Vanishes A 1 := fixed_first_iff.mpr fixed_leading

theorem fixed_second_iff :
    D.Vanishes A 2 ↔ finrank ℚ (D.TensorK A) ≤ 13297998 :=
  (fixed_first_size fixed_quadratic fixed_fills).2

theorem fixed_pi_onto : Surjective (D.piR A) :=
  (D.leading_iff A (Fintype.card_fin _) fixed_quartic_rank fixed_local).mpr fixed_leading.2

theorem fixed_lower : 13297998 ≤ finrank ℚ (D.TensorK A) := by
  obtain ⟨_,_⟩ := Homology.rowProduct_finite ℚ (D.K A)
  rw [← target_dimension]
  have hs : Surjective ((D.piR A).restrictScalars ℚ) := fixed_pi_onto
  exact finrank_le_finrank_of_surjective hs

theorem fixed_second_eq :
    D.Vanishes A 2 ↔ finrank ℚ (D.TensorK A) = 13297998 :=
  fixed_second_iff.trans ⟨fun h => le_antisymm h fixed_lower,fun h => h.le⟩

theorem exact_table (upper : finrank ℚ (D.TensorK A) ≤ 13297998) :
    IsLocalRing R ∧ FiniteDimensional ℚ R ∧ finrank ℚ R = 2596297 ∧
    finrank ℚ (D.tbl A).socle = 3 ∧ ¬ Module.Injective R R ∧
    D.Vanishes A 1 ∧ D.Vanishes A 2 :=
  fixed_sufficient fixed_quadratic fixed_fills upper

end Ext12.Explicit
