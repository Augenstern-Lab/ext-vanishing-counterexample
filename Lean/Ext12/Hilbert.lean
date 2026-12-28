module

public import Ext12.Powers
public import Ext12.Tails

/-! Dimensions of the quotients of powers of the actual maximal ideal
for the fixed rational specialization. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Module LinearMap Balance

abbrev table := D.tbl A

theorem middle_total : total ℚ (D.op₃ A) := by
  have hm := sub_finite (k:=ℚ) (Z:=I → Dual ℚ (C ℚ (U ℚ) (Y ℚ))) (Mid ℚ (U ℚ) (Y ℚ))
  exact total_of_small (D.op₃ A) (lt_of_le_of_lt Grouped.fourth_done (by rw [u_dim]; decide))

theorem two_eq : table.power 2 = range table.low₂ := by
  refine le_antisymm table.power_two_le ?_
  rintro _ ⟨⟨p,b,s⟩,rfl⟩
  exact D.tailP A (by rw [u_dim]; decide) fixed_quadratic middle_total p b s

theorem three_eq : table.power 3 = range table.low₃ := by
  refine le_antisymm table.power_three_le ?_
  rintro _ ⟨⟨b,s⟩,rfl⟩
  exact D.tailB A (by rw [u_dim]; decide) fixed_quadratic middle_total b s

theorem socle_four : table.socle = table.power 4 := by
  refine le_antisymm ?_ table.power_four_le
  rw [Table.socle_eq _ (D.tbl_perfect A)]
  rintro _ ⟨s,rfl⟩
  exact D.liftS A (by rw [u_dim]; decide) fixed_quadratic middle_total s

theorem radical_sizes :
    finrank ℚ (table.power 0) = 2596297 ∧ finrank ℚ (table.power 1) = 2596296 ∧
    finrank ℚ (table.power 2) = 2012412 ∧ finrank ℚ (table.power 3) = 1750332 ∧
    finrank ℚ (table.power 4) = 3 ∧ finrank ℚ (table.power 5) = 0 := by
  have hq := dims (k:=ℚ) u_dim y_dim
  have hp : finrank ℚ (Pts ℚ Blocks Vars) = 262080 := by
    simp [Pts,finrank_pi_fintype,Perazzo.output_dimension (Fintype.card_fin _),
      Blocks,Vars]
  have hw : finrank ℚ (W ℚ) = 3 := by rw [finrank_pi,Fintype.card_fin]
  rw [Table.power_zero,finrank_top,Table.power_one,finrank_range_of_inj table.low₁_inj,
    two_eq,finrank_range_of_inj table.low₂_inj,three_eq,finrank_range_of_inj table.low₃_inj,
    ← socle_four,Table.power_stop _ (le_refl _),finrank_bot]
  refine ⟨model.2.2.1,?_,?_,?_,D.type_three A,rfl⟩
  all_goals
    simp only [finrank_prod,hq.1,hp,Subspace.dual_finrank_eq,hq.2,hw]

theorem hilbert_function :
    table.hilbert 0 = 1 ∧ table.hilbert 1 = 583884 ∧ table.hilbert 2 = 262080 ∧
    table.hilbert 3 = 1750329 ∧ table.hilbert 4 = 3 ∧ ∀ i ≥ 5, table.hilbert i = 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := radical_sizes
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Table.hilbert_sub,h0,h1]
  · rw [Table.hilbert_sub,h1,h2]
  · rw [Table.hilbert_sub,h2,h3]
  · rw [Table.hilbert_sub,h3,h4]
  · rw [Table.hilbert_sub,h4,h5]
  · intro i hi
    rw [Table.hilbert_sub,Table.power_stop _ hi,finrank_bot,Nat.zero_sub]

end Ext12.Explicit
