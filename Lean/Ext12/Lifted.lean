module

public import Ext12.Splice
public import Ext12.Supported

/-! Apply the equivariant correction to the concrete column multiplication.
Only the local rank conditions on the two block maps remain in the hypothesis. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open LinearMap Module Function Character
open scoped TensorProduct
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
variable (D : Data k J S U Y) (A : Pairing k U Y)

def covers : Prop := ∀ z : Third k U Y, ∃ y : supported k U Y, ∃ v : Blocks3 k J S,
  z = y.val + D.push3 v

def cproj : D.Jt A →ₗ[k] Third k U Y :=
  (LinearMap.fst k _ _).comp ((LinearMap.snd k _ _).comp (D.encode A))

def tproj : D.Jt A →ₗ[k] Fourth k :=
  (LinearMap.snd k _ _).comp ((LinearMap.snd k _ _).comp (D.encode A))

theorem higher (g : U ⊗[k] U →ₗ[k] supported k U Y)
    (hg : ∀ z, g (exchange k U z) = onSupport k U Y (g z)) (x : U ⊗[k] U) :
    D.cproj (fromSupported g hg)
      (D.piR (fromSupported g hg) (D.tensors (fromSupported g hg) x)) = (g x).val := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,hx,hy,map_add]
    rfl
  | tmul u v =>
    apply Subtype.ext
    funext i j
    let B := fromSupported g hg
    change ((D.tbl B).asLayers
      ((D.piR B (D.tensors B (u ⊗ₜ[k] v))).val i j)).2.2.2.1 = _
    rw [pure_entry,first,first,Table.axis_mul,Table.axis_apply]
    simp only [map_zero,add_zero]
    exact fromSupported_entry D g hg u v i j

def fills : Prop := ∀ z : Third k U Y, ∃ n : ker D.m₂, ∃ v : Blocks3 k J S,
  z = D.cproj A (D.piR A (D.tensors A n.val)) + D.push3 v

theorem lift_correction [CharZero k] [FiniteDimensional k U] [FiniteDimensional k Y]
    (hu : finrank k U = 1323) (hy : finrank k Y = 579915)
    (hj : Fintype.card J = 63) (hs : Fintype.card S = 64)
    (h₂ : Surjective D.m₂) (hi : Injective D.push3) (hcov : D.covers) :
    ∃ A : Pairing k U Y, D.fills A := by
  have htr : trace k (Third k U Y) (onThird k U Y) = 5250987 := by
    refine (kernel_trace _ _ _ (turn_constrain (ctest k U Y)) (constrain_onto ctest_apart)).trans ?_
    rw [swapDual_trace,turn_trace,Subspace.dual_finrank_eq,(dims hu hy).2]
    norm_num [I]
  have hdim : finrank k (Blocks3 k J S) = 11547648 := by
    simp [Blocks3,finrank_pi_fintype,Subspace.dual_finrank_eq,Perazzo.atom_dimension hs,hj]
  have htv : trace k _ (turn k Bool (J → Dual k (Perazzo.T k S))) = 5773824 := by
    rw [turn_trace]
    norm_num [finrank_pi_fintype,Subspace.dual_finrank_eq,Perazzo.atom_dimension hs,hj]
  obtain ⟨hp,hm⟩ := D.kerFlip_signs hu hj hs h₂
  let _ : AddCommGroup ↥(supported k U Y) :=
    @Submodule.addCommGroup k ↥(Third k U Y) _ _ _ (supported k U Y)
  obtain ⟨g,hg,hfull⟩ := Character.splice (k:=k) (W:=↥(Third k U Y))
    (V:=Blocks3 k J S) (N:=↥(ker D.m₂)) (L:=↥(supported k U Y)) (Z:=U ⊗[k] U)
    D.push3 (turn k Bool _) (onThird k U Y) D.push3_turn hi onThird_sq
    hdim (dim₃ hu hy) htv htr (ker D.m₂).subtype (ker D.m₂).subtype_injective
    D.kerFlip (exchange k U) D.kerFlip_sq exchange_sq (fun _ => rfl) hp hm
    (supported k U Y).subtype (onSupport k U Y) (onSupport_sq (k:=k) (U:=U) (Y:=Y)) (fun _ => rfl) (by intro w; obtain ⟨y,v,e⟩ := hcov w; exact ⟨y,v,e⟩)
  refine ⟨fromSupported g hg,?_⟩
  intro z
  obtain ⟨n,v,h⟩ := hfull z
  exact ⟨n,v,by rw [higher]; exact h⟩

end Ext12.Columns.Params
