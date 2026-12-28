module

public import Ext12.Capture

/-! An upper bound for the real balanced tensor product using two
linear systems. The cubic perturbation cancels on the kernel of the
first restriction. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open LinearMap Module Function Balance
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
    [FiniteDimensional k U] [FiniteDimensional k Y]
variable (D : Data k J S U Y) (A : Pairing k U Y)

theorem tensor_upper (hu : 1 < finrank k U) (h₂ : Surjective D.m₂)
    (h₄ : finrank k (D.system4 A) < finrank k U) :
    finrank k (D.TensorK A) ≤ finrank k (D.system4 A) + finrank k D.system3 +
      finrank k U * finrank k U := by
  have hm := sub_finite (k:=k) (Z:=I → Dual k (C k U Y)) (Mid k U Y)
  have h₃ := total_of_small (D.op₃ A) h₄
  have hP := two_forms_finite (k:=k) (D.op₃ A)
  have hQ := two_forms_finite (k:=k) D.op₂
  have ht : FiniteDimensional k (D.TensorK A) := (Homology.rowProduct_finite k (D.K A)).1
  have hf (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
      FiniteDimensional k (Dual k V) ∧ finrank k (Dual k V) = finrank k V :=
    ⟨inferInstance,Subspace.dual_finrank_eq⟩
  obtain ⟨hfd,hfe⟩ := hf (D.TensorK A)
  have hi := cut (k:=k) (T:=Dual k (D.TensorK A))
    (W:=TwoForms k U ↥(Mid k U Y)) (Z:=TwoForms k U (Sec k J S)) (L:=U →ₗ[k] Dual k U)
    (D.level4 A) (D.level3 A) (D.level2 A) (D.system4 A) D.system3
    (D.capture4 A) (D.capture3 A) (D.capture_detect A hu h₂ h₃)
  rw [hfe,form_size] at hi
  exact hi

theorem numeric_upper (hu : finrank k U = 1323) (h₂ : Surjective D.m₂)
    (h₃ : finrank k D.system3 ≤ 11547648) (h₄ : finrank k (D.system4 A) ≤ 21) :
    finrank k (D.TensorK A) ≤ 13297998 := by
  have h := D.tensor_upper A (by omega) h₂ (by omega)
  rw [hu] at h
  omega

end Ext12.Columns.Params
namespace Ext12.Explicit
open Columns Module

theorem via_systems
    (third : finrank ℚ D.system3 ≤ 11547648)
    (fourth : finrank ℚ (D.system4 A) ≤ 21) :
    IsLocalRing R ∧ FiniteDimensional ℚ R ∧ finrank ℚ R = 2596297 ∧
    finrank ℚ (D.tbl A).socle = 3 ∧ ¬ Module.Injective R R ∧
    D.Vanishes A 1 ∧ D.Vanishes A 2 :=
  exact_table (D.numeric_upper A u_dim fixed_quadratic third fourth)

end Ext12.Explicit
