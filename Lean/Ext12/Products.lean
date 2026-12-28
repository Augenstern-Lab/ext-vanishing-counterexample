module

public import Ext12.Lifted
public import Ext12.Planes

/-! Multiplying a lift of an elementary plane tensor by a ring element.
The unwanted quartic term is retained in the formula. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open LinearMap Function Module
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
variable (D : Data k J S U Y) (A : Pairing k U Y)

def result : D.TensorK A →ₗ[k] Target k J S U Y :=
  (D.encode A).comp ((D.piR A).restrictScalars k)

abbrev imageSpace := range (D.result A)

theorem record (z : D.Jt A) (hz : z ∈ range (D.piR A)) :
    (D.qproj A z,D.cproj A z,D.tproj A z) ∈ D.imageSpace A := by
  obtain ⟨x,rfl⟩ := hz
  exact ⟨x,rfl⟩

theorem second_of (z : D.Jt A) :
    D.complete (D.qproj A z) = D.second A z :=
  D.complete_corners (D.second A z) (fun i => (D.rtests A z i).2.2.1) (fun j => (D.ctests A z j).2.2.1)

theorem entry (z : D.Jt A) (i j : I) :
    z.val i j = (D.tbl A).axis 0 (D.second A z i j)
      (D.third A z |>.val i j) (D.fourth A z |>.val i j) := by
  have e := congrArg (fun v : D.Jt A => v.val i j) (D.decode_encode A z)
  change (D.tbl A).axis 0 (D.complete (D.qproj A z) i j)
    ((D.third A z).val i j) ((D.fourth A z).val i j) = z.val i j at e
  rw [second_of] at e
  exact e.symm

theorem action (z : D.Jt A) (q : Q U Y) (p : Pts k J S) (i j : I) :
    (((D.tbl A).axis q p 0 0 • z : D.Jt A).val i j) =
    (D.tbl A).axis 0 0 ((D.tbl A).qp q (D.second A z i j))
      ((D.tbl A).pp p (D.second A z i j) + (D.tbl A).qb q ((D.third A z).val i j)) := by
  change (D.tbl A).axis q p 0 0 * z.val i j = _
  rw [entry,Table.axis_mul]
  simp

theorem bump (z : D.Jt A) (q : Q U Y) (p : Pts k J S)
    (hz : z ∈ range (D.piR A)) :
    let t := (D.tbl A).axis q p 0 0 • z
    (0,D.cproj A t,D.tproj A t) ∈ D.imageSpace A := by
  have e : D.qproj A ((D.tbl A).axis q p 0 0 • z) = 0 := by
    funext h l
    change ((D.tbl A).asLayers
      (((D.tbl A).axis q p 0 0 • z : D.Jt A).val (slot h) (slot l))).2.2.1 = 0
    rw [action,Table.axis_apply]
  rw [← e]
  exact D.record A _ ((range (D.piR A)).smul_mem _ hz)

theorem piece_lift [DecidableEq J] (h₂ : Surjective D.m₂)
    (j : J) (h l : Bool) (p : Perazzo.P k S) :
    ∃ z ∈ range (D.piR A), D.second A z = D.piece j h l p := by
  obtain ⟨x,hx⟩ := h₂ (corners (D.piece j h l p))
  refine ⟨D.piR A (D.tensors A x),⟨_,rfl⟩,?_⟩
  rw [← second_of,D.low,hx]
  exact D.complete_corners _ (D.piece_rows j h l p) (D.piece_cols j h l p)

theorem generate4 [DecidableEq J] (h₂ : Surjective D.m₂) (hs : Fintype.card S = 64)
    (j : J) (h l : Bool) : (0,0,D.ray4 j h l) ∈ D.imageSpace A := by
  obtain ⟨p,r,hp⟩ := exists_unit_pair (k:=k) hs
  obtain ⟨z,hz,hp'⟩ := D.piece_lift A h₂ j h l r
  have e := D.bump A z 0 (Pi.single j p) hz
  let w : D.Jt A := (D.tbl A).axis 0 (Pi.single j p) 0 0 • z
  have hc : D.cproj A w = 0 := by
    apply Subtype.ext
    funext a b
    change ((D.tbl A).asLayers (w.val a b)).2.2.2.1 = 0
    simp [w,action,Table.axis_apply]
  have ht : D.tproj A w = D.ray4 j h l := by
    apply Subtype.ext
    funext a b
    change ((D.tbl A).asLayers (w.val a b)).2.2.2.2 = _
    unfold w
    rw [action,Table.axis_apply,hp']
    simp only [piece,dyad,coe_mk,AddHom.coe_mk,map_smul,D.paired_single A j p r hp,
      map_zero,LinearMap.zero_apply,add_zero]
    rfl
  change (0,D.cproj A w,D.tproj A w) ∈ D.imageSpace A at e
  rwa [hc,ht] at e

theorem generate3 [DecidableEq J] (h₂ : Surjective D.m₂)
    (j : J) (h l : Bool) (q : Q U Y) (p : Perazzo.P k S) :
    ∃ w : Fourth k, (0,D.ray3 j h l (atom (D.inc q j) p),w) ∈ D.imageSpace A := by
  obtain ⟨z,hz,hp⟩ := D.piece_lift A h₂ j h l p
  let w : D.Jt A := (D.tbl A).axis q 0 0 0 • z
  have hc : D.cproj A w = D.ray3 j h l (atom (D.inc q j) p) := by
    apply Subtype.ext
    funext a b
    change ((D.tbl A).asLayers (w.val a b)).2.2.2.1 = _
    unfold w
    rw [action,Table.axis_apply,hp]
    simp only [piece,dyad,coe_mk,AddHom.coe_mk,map_smul,D.mixed_single A]
    rfl
  rw [← hc]
  exact ⟨D.tproj A w,D.bump A z q 0 hz⟩

end Ext12.Columns.Params
