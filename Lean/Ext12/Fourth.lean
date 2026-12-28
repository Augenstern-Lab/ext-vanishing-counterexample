module

public import Ext12.Forms
public import Ext12.MidAction

/-! The ordered solutions on the actual middle layer are covered by
solutions of the coordinate system. Only this inclusion is needed. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Module Function LinearMap Balance

variable {B : ParamsV} {H : Pairing ℚ UV (Y ℚ)} {t : Coefs →ₗ[ℚ] Info}

theorem restrict_forms (hs : Reads B t) (x : Unknown) (hx : liftForms t x ∈ B.system4 H) :
    x ∈ ker (system B.u) := by
  rw [system_eq]
  intro j v w
  apply sub_eq_zero.mp
  apply (Perazzo.block ℚ Vars).nonsingular
  intro p
  rw [(Perazzo.block ℚ Vars).form_comm,map_sub,sub_eq_zero]
  have h := hx (Pi.single j p) v w
  change side t false x w (B.op₃ H (Pi.single j p) v) =
    side t true x v (B.op₃ H (Pi.single j p) w) at h
  rw [side_apply,side_apply,op_eval H hs,op_eval H hs] at h
  exact h

theorem cover_forms (H : Pairing ℚ UV (Y ℚ)) (hs : Reads B t) (ht : Surjective t) :
    B.system4 H ≤ (ker (system B.u)).map (liftForms t) := by
  intro p hp
  obtain ⟨x,rfl⟩ := lift_onto t ht p
  exact ⟨x,restrict_forms hs x hp,rfl⟩

theorem fourth_done : finrank ℚ (D.system4 A) ≤ 21 := by
  have hm := sub_finite (k:=ℚ) (Z:=I → Dual ℚ (C ℚ UV (Y ℚ))) (Mid ℚ UV (Y ℚ))
  have hf := two_forms_finite (k:=ℚ) (D.op₃ A)
  have hle := cover_forms A (gen_reads (t:=genMap) actual_labels gen_pulse) gen_bij.2
  exact (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_map_le _ _).trans fixed_kernel)

end Ext12.Explicit.Grouped
