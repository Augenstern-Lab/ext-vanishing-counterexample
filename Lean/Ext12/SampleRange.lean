module

public import Ext12.SamplePoly

/-! Transfer of the joint sample rank, keeping the original two columns
fixed. Only the values on Y are changed in the witness. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Tests
open Columns Five Digits Module Function LinearMap Balance

theorem column_span {B R : Type} [Fintype B] [DecidableEq B]
    (m : Matrix R B ℚ) (l : (B → ℚ) →ₗ[ℚ] (R → ℚ))
    (h : ∀ b, m.col b = l (Pi.single b 1)) :
    Submodule.span ℚ (Set.range m.col) = range l := by
  have he : m.col = l ∘ (Pi.basisFun ℚ B) := by
    funext b
    rw [Function.comp_apply,Pi.basisFun_apply,h]
  rw [he,Set.range_comp,← Submodule.map_span,Module.Basis.span_eq,← range_eq_map]

theorem rank_sample {u : Inputs} {φ : Poly →+* ℚ} {η : Eta} (h : Witness u φ η) (v w : Cols) :
    ((samplePoly v w).map φ).rank = finrank ℚ (range ((smp u v w).comp η)) := by
  rw [← Matrix.finrank_span_range_col,
    column_span _ (output.comp ((smp u v w).comp η)) (columns h v w),range_comp]
  exact (Submodule.equivMapOfInjective output output_inj _).finrank_eq.symm

theorem some_eta (u : Inputs) :
    ∃ η : Eta, ∀ v w, range ((smp u v w).comp η) = range (smp u v w) := by
  obtain ⟨η,hη⟩ := choose_samples_main (Y:=Y ℚ) (Perazzo.projX ℚ Vars)
    (Perazzo.injectX ℚ Vars) Perazzo.proj_inj Perazzo.mu u
    (range (Perazzo.injectP ℚ Vars)) Perazzo.in_image (Pi.basisFun ℚ Cols)
    (Fintype.card_fin _) Fintype.card_bool (by rw [finrank_pi,Fintype.card_fin])
    (Perazzo.image_size (Fintype.card_fin _)) y_dim
  refine ⟨η,fun v w => ?_⟩
  specialize hη v w
  simp only [Pi.basisFun_apply] at hη
  exact hη

theorem actual_range (v w : Cols) :
    range ((smp D.u v w).comp eta) = range (smp D.u v w) := by
  obtain ⟨η,hη⟩ := some_eta D.u
  have hm : ((samplePoly v w).map (choose η)).rank ≤ M := by
    refine (Matrix.rank_le_card_width _).trans ?_
    rw [Fintype.card_fin]
    decide
  have hg (o y) : Good (samplePoly v w o y) (10^41) := local_good _ _ _
  have h := rank_transfer (samplePoly v w) (choose η) hm (by decide) (by decide)
    (fun i j => (hg i j).1) (fun i j => (hg i j).2)
  rw [rank_sample (choice_witness η),rank_sample powers_witness,hη] at h
  exact Submodule.eq_of_le_of_finrank_le (range_comp_le_range ..) h

theorem full_of_eta (B : Data ℚ Blocks Vars (U ℚ) (Y ℚ))
    (h : ∀ v w, range ((smp B.u v w).comp (LinearMap.pi B.eta)) = range (smp B.u v w)) :
    B.testFull (Pi.basisFun ℚ Cols) := by
  intro v w
  rw [Pi.basisFun_apply,Pi.basisFun_apply]
  change range ((smp B.u v w).comp B.inc) = range (smp B.u v w)
  refine le_antisymm (range_comp_le_range ..) ?_
  conv => lhs; rw [← h v w]
  rintro _ ⟨x,rfl⟩
  refine ⟨(0,x),?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  congr 1
  funext j
  simp [Params.inc]

theorem fixed_tests : D.testFull (Pi.basisFun ℚ Cols) :=
  full_of_eta D actual_range

theorem fixed_third : finrank ℚ D.system3 ≤ 11547648 :=
  D.third_estimate (by norm_num) fixed_quadratic fixed_x _ fixed_tests
    (Fintype.card_fin _) (Fintype.card_fin _)



end Ext12.Explicit.Tests

namespace Ext12.Explicit
open Columns Module

theorem via_fourth (fourth : finrank ℚ (D.system4 A) ≤ 21) :
    IsLocalRing R ∧ FiniteDimensional ℚ R ∧ finrank ℚ R = 2596297 ∧
    finrank ℚ (D.tbl A).socle = 3 ∧ ¬ Module.Injective R R ∧
    D.Vanishes A 1 ∧ D.Vanishes A 2 :=
  via_systems Tests.fixed_third fourth

end Ext12.Explicit
