module

public import Ext12.TopTensor
public import Ext12.Systems

/-! A linear description of the two middle layers of the actual
syzygy, together with points of its top layer. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open LinearMap Module Function
open scoped TensorProduct

variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]

abbrev Sec (k J S : Type) := Bool → Pts k J S

def Mid (k U Y : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] : Submodule k (I → Dual k (C k U Y)) where
  carrier := {b | ∀ q, ∑ i, b i (ctest k U Y i q) = 0}
  zero_mem' := by intro q; simp
  add_mem' := by
    intro x y hx hy q
    simp [Finset.sum_add_distrib,hx q,hy q]
  smul_mem' := by
    intro c x hx q
    simp [← Finset.mul_sum,hx q]

namespace Params
variable (D : Data k J S U Y) (A : Pairing k U Y)

def lines (p : Sec k J S) (i : I) (j : J) :=
  D.line j false i • p false j + D.line j true i • p true j

omit [Fintype J] [Fintype S] [DecidableEq S] in
theorem lines_null (p : Sec k J S) : D.null₂ (D.lines p) := by
  apply (D.null_iff _).mpr
  intro j
  simp [lines,line]

theorem section_mem (p : Sec k J S) :
    (fun i => (D.tbl A).axis 0 (D.lines p i) 0 0) ∈ D.K A := by
  rw [D.memK]
  refine ⟨fun _ => rfl,⟨0,map_zero _⟩,D.lines_null p,?_,?_⟩
  · intro q; simp [Table.axis_apply]
  · intro x; simp [Table.axis_apply]

def secIn : Sec k J S →ₗ[k] D.K A where
  toFun p := ⟨_,D.section_mem A p⟩
  map_add' p r := by
    apply Subtype.ext
    funext i
    change (D.tbl A).axis 0 (D.lines (p+r) i) 0 0 =
      (D.tbl A).axis 0 (D.lines p i) 0 0 + (D.tbl A).axis 0 (D.lines r i) 0 0
    have he : D.lines (p+r) i = D.lines p i + D.lines r i := by
      funext j; simp [lines,smul_add]; abel
    simp [Table.axis_add,he]
  map_smul' c p := by
    apply Subtype.ext
    funext i
    change (D.tbl A).axis 0 (D.lines (c • p) i) 0 0 = c • (D.tbl A).axis 0 (D.lines p i) 0 0
    have he : D.lines (c • p) i = c • D.lines p i := by
      funext j
      simp [lines,smul_add,smul_comm _ c]
    apply (D.tbl A).asLayers.injective
    simp [Table.axis_apply,Prod.smul_mk,he]

theorem middle_mem (b : Mid k U Y) :
    (fun i => (D.tbl A).axis 0 0 (b.val i) 0) ∈ D.K A := by
  rw [D.memK]
  refine ⟨fun _ => rfl,⟨0,map_zero _⟩,?_,b.property,?_⟩
  · intro j; simp [Table.axis_apply]
  · intro x; simp [Table.axis_apply]

def midIn : Mid k U Y →ₗ[k] D.K A where
  toFun b := ⟨_,D.middle_mem A b⟩
  map_add' b c := by
    apply Subtype.ext
    funext i
    change (D.tbl A).axis 0 0 (b.val i + c.val i) 0 =
      (D.tbl A).axis 0 0 (b.val i) 0 + (D.tbl A).axis 0 0 (c.val i) 0
    simp [Table.axis_add]
  map_smul' c b := by
    apply Subtype.ext
    funext i
    change (D.tbl A).axis 0 0 (c • b.val i) 0 = c • (D.tbl A).axis 0 0 (b.val i) 0
    apply (D.tbl A).asLayers.injective
    simp [Table.axis_apply,Prod.smul_mk]

def midOut (x : D.K A) : Mid k U Y :=
  ⟨fun i => ((D.tbl A).asLayers (x.val i)).2.2.2.1,((D.memK A _).mp x.property).2.2.2.1⟩

theorem four_parts (x : D.K A) :
    ∃ u p b t, D.topOnly A t ∧
      x = D.seed A u + D.secIn A p + D.midIn A b + t := by
  obtain ⟨u,w,c,s,hw,hx⟩ := D.parts A x
  let p := fun h => w (slot h)
  let b := D.midOut A x
  let z := D.seed A u + D.secIn A p + D.midIn A b
  refine ⟨u,p,b,x-z,⟨s,?_⟩,by change x = z + (x-z); abel⟩
  intro i
  have hp : D.lines p i = w i := funext fun j => (D.p_split hw i j).symm
  have hb : b.val i = c i := by
    change ((D.tbl A).asLayers (x.val i)).2.2.2.1 = _
    rw [hx,Table.axis_apply]
  change x.val i - ((D.tbl A).axis (col k Y i u) 0 0 0 +
    (D.tbl A).axis 0 (D.lines p i) 0 0 + (D.tbl A).axis 0 0 (b.val i) 0) = _
  rw [sub_eq_iff_eq_add,hx,hp,hb]
  simp [Table.axis_add]

def op₂ (q : Q U Y) (u : U) : Sec k J S :=
  fun h j => (Perazzo.block k S).mu (D.inc q j) (D.u j h u)

def actQ (q : Q U Y) (u : U) : D.K A :=
  (D.tbl A).axis q 0 0 0 • D.seed A u

def actP (p : Pts k J S) (u : U) : D.K A :=
  (D.tbl A).axis 0 p 0 0 • D.seed A u

def op₃ (p : Pts k J S) (u : U) : Mid k U Y := D.midOut A (D.actP A p u)

theorem op₃_value (p : Pts k J S) (u : U) (i : I) :
    (D.op₃ A p u).val i = (Perazzo.block k S).mixed D.frame (col k Y i u) p := by
  change ((D.tbl A).asLayers ((D.tbl A).axis 0 p 0 0 *
    (D.tbl A).axis (col k Y i u) 0 0 0)).2.2.2.1 = (D.tbl A).qp _ _
  simp [Table.axis_mul,Table.axis_apply]

theorem actP_eq (p : Pts k J S) (u : U) :
    D.actP A p u = D.midIn A (D.op₃ A p u) := by
  apply Subtype.ext
  funext i
  change (D.tbl A).axis 0 p 0 0 * (D.tbl A).axis (col k Y i u) 0 0 0 =
    (D.tbl A).axis 0 0 ((D.op₃ A p u).val i) 0
  rw [D.op₃_value,Table.axis_mul]
  simp
  rfl

theorem op₂_value (q : Q U Y) (u : U) (i : I) :
    D.lines (D.op₂ q u) i = (D.tbl A).mu q (col k Y i u) := by
  funext j
  change _ = (Perazzo.block k S).mu (D.inc q j) (D.inc (col k Y i u) j)
  rw [D.decompose_col,map_add,map_smul,map_smul]
  rfl

theorem actQ_eq (q : Q U Y) (u : U) :
    D.actQ A q u = D.secIn A (D.op₂ q u) + D.midIn A (D.midOut A (D.actQ A q u)) := by
  apply Subtype.ext
  funext i
  let z := (D.tbl A).axis q 0 0 0 * (D.tbl A).axis (col k Y i u) 0 0 0
  change z = (D.tbl A).axis 0 (D.lines (D.op₂ q u) i) 0 0 +
    (D.tbl A).axis 0 0 ((D.tbl A).asLayers z).2.2.2.1 0
  rw [D.op₂_value A]
  simp [z,Table.axis_mul,Table.axis_add,Table.axis_apply]

end Params
end Ext12.Columns
