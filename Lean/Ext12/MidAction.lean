module

public import Ext12.MidBasis

/-! Multiplication in a single block reads exactly the two entries
of the recorded input against the block pairing. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Module Function LinearMap Balance

variable {B : ParamsV} (H : Pairing ℚ UV (Y ℚ))

theorem op_single (B : ParamsV) (j : Blocks) (p : Explicit.Tests.P) (v : UV) :
    B.op₃ H (Pi.single j p) v =
      ∑ h, rayMid B j h (atom (B.u j h v) p) := by
  apply Subtype.ext
  funext i
  rw [B.op₃_value,Fintype.sum_bool]
  change (B.tbl H).qp (col ℚ (Y ℚ) i v) (Pi.single j p) = _
  rw [B.mixed_single H,B.decompose_col]
  apply LinearMap.ext
  intro c
  simp only [rayMid,atom,LinearMap.comp_apply,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,Submodule.coe_add,Pi.add_apply]
  ring

theorem atom_value (a b : Tv) (p : Explicit.Tests.P) :
    atom a p b = (Perazzo.block ℚ Vars).form p (Perazzo.mu a b) := rfl

def Reads (B : ParamsV) (t : Coefs →ₗ[ℚ] Info) := ∀ (x : Coefs) (j : Blocks)
    (h : Bool) (f : Dual ℚ Tv),
    t x (rayMid B j h f) = f (record B.u x j h)

theorem gen_reads {t : Coefs →ₗ[ℚ] Info} (hs : Labels B)
    (ht : ∀ d, t (pulse d) = gen d) : Reads B t := by
  intro x j h f
  induction x using pulse_induction with
  | hz => simp
  | ha x y hx hy =>
    rw [map_add,LinearMap.add_apply,hx,hy,map_add,Pi.add_apply,Pi.add_apply,map_add]
  | hp c d =>
    rw [map_smul,LinearMap.smul_apply,ht,gen_ray hs,map_smul,Pi.smul_apply,
      Pi.smul_apply,map_smul]

theorem op_eval {t : Coefs →ₗ[ℚ] Info} (hs : Reads B t)
    (x : Coefs) (j : Blocks) (p : Explicit.Tests.P) (v : UV) :
    t x (B.op₃ H (Pi.single j p) v) =
      (Perazzo.block ℚ Vars).form p (∑ h, Perazzo.mu (B.u j h v) (record B.u x j h)) := by
  rw [op_single,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [hs x,atom_value]

end Ext12.Explicit.Grouped
