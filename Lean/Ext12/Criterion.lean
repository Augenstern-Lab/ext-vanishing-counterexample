module

public import Ext12.Surjectivity

/-! A conditional theorem with the actual categorical Ext groups.
The remaining hypotheses are external linear algebra conditions, not
the existence of a pairing or the bijectivity of the homological map. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open LinearMap Module Homology CategoryTheory Abelian
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
variable (D : Data k J S U Y) (A : Pairing k U Y)

abbrev Vanishes (i : ℕ) : Prop :=
  Subsingleton (Ext (ModuleCat.of (D.tbl A).R (Canonical k (D.tbl A).R))
    (ModuleCat.of (D.tbl A).R (D.tbl A).R) i)

structure Ranks : Prop where
  dimU : finrank k U = 1323
  dimY : finrank k Y = 579915
  blocks : Fintype.card J = 63
  atoms : Fintype.card S = 64
  quadratic : Function.Surjective D.m₂
  localBlocks : D.localOnto
  independence : Function.Injective D.push3
  support : D.covers
  quartic : Function.Surjective D.push4

variable [FiniteDimensional k U] [FiniteDimensional k Y]

theorem first_and_size (r : D.Ranks) (ha : D.fills A) :
    D.Vanishes A 1 ∧ (D.Vanishes A 2 ↔ finrank k (D.TensorK A) ≤ 13297998) := by
  have hs := D.actual_onto A r.quadratic r.atoms r.quartic r.localBlocks ha
  have he : D.Vanishes A 1 :=
    (ext_one_iff_rowProduct_surjective (Canonical.equiv k _) Canonical.equiv_smul
      (D.pres A) (D.onto A)).mpr hs
  have hd := D.intersection_dimension A r.dimU r.dimY r.blocks r.atoms
  refine ⟨he, ?_, ?_⟩
  · intro hv
    obtain ⟨_,h₂⟩ := rowProduct_finite k (D.K A)
    have hi := ((D.criterion A).mp ⟨he,hv⟩).1
    exact (finrank_le_finrank_of_injective hi).trans hd.le
  · intro hb
    exact (vanishings_of_rowProduct_size (Canonical.equiv k _) Canonical.equiv_smul
      (D.pres A) (D.onto A) hs (hb.trans hd.ge)).2

theorem correction_exists [CharZero k] (r : D.Ranks) :
    ∃ H : Pairing.Coeff k U Y, D.fills (Pairing.fromCoefficients H) := by
  obtain ⟨B,hB⟩ := D.lift_correction r.dimU r.dimY r.blocks r.atoms
    r.quadratic r.independence r.support
  obtain ⟨H,rfl⟩ := Pairing.realize B
  exact ⟨H,hB⟩

/-- A reduction, not yet an unconditional existence theorem. -/
theorem conditional_example [CharZero k] (r : D.Ranks)
    (bound : ∀ B : Pairing k U Y, finrank k (D.TensorK B) ≤ 13297998) :
    ∃ H : Pairing.Coeff k U Y, let B := Pairing.fromCoefficients H
      IsLocalRing (D.tbl B).R ∧ finrank k (D.tbl B).R = 2596297 ∧
      finrank k (D.tbl B).socle = 3 ∧ ¬ Module.Injective (D.tbl B).R (D.tbl B).R ∧
      D.Vanishes B 1 ∧ D.Vanishes B 2 := by
  obtain ⟨H,hH⟩ := D.correction_exists r
  obtain ⟨h₁,h₂⟩ := D.first_and_size _ r hH
  exact ⟨H,inferInstance,D.size _ r.dimU r.dimY r.blocks r.atoms,D.type_three _,
    D.nonGorenstein _,h₁,h₂.mpr (bound _)⟩

end Ext12.Columns.Params
