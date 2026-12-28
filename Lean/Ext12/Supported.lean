module

public import Ext12.LayerSigns

/-! Every equivariant map into the part of J₃ supported on Y is realized
by an actual allowed cubic. This avoids choosing representatives in a
quotient of the dual space. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open LinearMap Module Function Character
open scoped TensorProduct

variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y]

def supported (k U Y : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] : Submodule k (Third k U Y) where
  carrier := {z | ∀ i j w x, z.val i j (coord k U Y w (x,0)) = 0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by
    intro z u hz hu i j w x
    exact (congrArg₂ (· + ·) (hz i j w x) (hu i j w x)).trans (zero_add _)
  smul_mem' := by
    intro c z hz i j w x
    exact (congrArg (c * ·) (hz i j w x)).trans (mul_zero _)

def onSupport (k U Y : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] : supported k U Y →ₗ[k] supported k U Y :=
  (onThird k U Y).restrict (by intro z hz i j w x; exact hz j i w x)

theorem onSupport_sq : Involutive (onSupport k U Y) := fun _ => rfl

def readout : Third k U Y →ₗ[k] Y →ₗ[k] Dual k (Trace.Raw k) :=
  LinearMap.mk₂ k (fun z y => {
    toFun := fun F => ∑ i, ∑ j, z.val i j (coord k U Y (F i j) (0,y))
    map_add' := by intros; simp [Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum] })
    (by intros; apply LinearMap.ext; intro F; simp [Finset.sum_add_distrib])
    (by intros; apply LinearMap.ext; intro F; simp [Finset.mul_sum])
    (by intro z y y'; apply LinearMap.ext; intro F
        change (∑ i, ∑ j, z.val i j (coord k U Y (F i j) (0,y+y'))) = _
        rw [show ((0,y+y') : Q U Y) = (0,y) + (0,y') by simp [Prod.mk_add_mk]]
        simp only [map_add,Finset.sum_add_distrib,LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk])
    (by intro c z y; apply LinearMap.ext; intro F
        change (∑ i, ∑ j, z.val i j (coord k U Y (F i j) (0,c • y))) = _
        rw [show ((0,c • y) : Q U Y) = c • (0,y) by simp [Prod.smul_mk]]
        simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,LinearMap.coe_mk,AddHom.coe_mk])

theorem readout_apply (z : Third k U Y) (y : Y) (F : Trace.Raw k) :
    readout z y F = ∑ i, ∑ j, z.val i j (coord k U Y (F i j) (0,y)) := rfl

theorem readout_trace (z : Third k U Y) (y : Y) (p : W k × W k) :
    readout z y (Trace.insertTr k p) = 0 := by
  have h := (constrain_iff _ _).mp z.property
  have he (i j : I) : Trace.insertTr k p i j = p.1 j • unit k i + p.2 i • unit k j := by
    funext l
    simp [Trace.insertTr,unit,Pi.single_apply,mul_ite]
  rw [readout_apply]
  simp only [he,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.sum_add_distrib]
  change (∑ i, ∑ j, p.1 j * z.val i j (ctest k U Y i (0,y))) +
    (∑ i, ∑ j, p.2 i * z.val i j (ctest k U Y j (0,y))) = 0
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h.1,h.2,mul_zero,Finset.sum_const_zero,zero_add]

theorem readout_turn (z : Third k U Y) (y : Y) (F : Trace.Raw k) :
    readout (onThird k U Y z) y (Trace.flip k F) = readout z y F := by
  rw [readout_apply,readout_apply,Finset.sum_comm]
  rfl

theorem readout_cell (z : supported k U Y) (q : Q U Y) (i j : I) (w : W k) :
    readout z.val q.2 (Pairing.cell k i j w) = z.val.val i j (coord k U Y w q) := by
  have h (a b : I) : Pairing.cell k i j w a b =
      if a = i then (if b = j then w else 0) else 0 := by
    funext c
    simp [Pairing.cell_at,ite_apply]
  rw [readout_apply]
  rw [Fintype.sum_eq_single i (by intro b hb; simp [h,hb]),
      Fintype.sum_eq_single j (by intro b hb; simp [h,hb])]
  simp only [h,ite_true]
  conv => rhs; rw [show q = (q.1,0) + (0,q.2) by simp [Prod.mk_add_mk]]
  rw [map_add,map_add,z.property,zero_add]

def fromSupported (g : U ⊗[k] U →ₗ[k] supported k U Y)
    (hg : ∀ x, g (exchange k U x) = onSupport k U Y (g x)) : Pairing k U Y where
  f := TensorProduct.curry (readout.comp ((supported k U Y).subtype.comp g))
  swap u v y F := by
    have h : g (v ⊗ₜ[k] u) = onSupport k U Y (g (u ⊗ₜ[k] v)) := hg (u ⊗ₜ[k] v)
    change readout (g (u ⊗ₜ[k] v)).val y F =
      readout (g (v ⊗ₜ[k] u)).val y (Trace.flip k F)
    rw [h]
    exact (readout_turn _ _ _).symm
  trace u v y p := readout_trace (g (u ⊗ₜ[k] v)).val y p

theorem on_coords {a b : Dual k (C k U Y)}
    (h : ∀ w q, a (coord k U Y w q) = b (coord k U Y w q)) : a = b := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (range (diag k U Y)).mkQ_surjective x
  rw [← row_decomp k z,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h _ _

theorem fromSupported_entry (D : Data k J S U Y)
    (g : U ⊗[k] U →ₗ[k] supported k U Y)
    (hg : ∀ x, g (exchange k U x) = onSupport k U Y (g x)) (u v : U) (i j : I) :
    ((fromSupported g hg).cubic D).delta (col k Y i u) (col k Y j v) =
      (g (u ⊗ₜ[k] v)).val.val i j := by
  apply on_coords
  intro w q
  exact ((fromSupported g hg).correction_entry D u v i j w q).trans
    (readout_cell (g (u ⊗ₜ[k] v)) q i j w)

end Ext12.Columns
