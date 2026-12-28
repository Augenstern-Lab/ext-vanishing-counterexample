module

public import Ext12.Fixed

/-! All products on the two lowest nonzero target layers. The reverse
inclusion does not require that the column lifts generate K over R. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open Module LinearMap Function
open scoped TensorProduct
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
variable (D : Data k J S U Y) (A : Pairing k U Y)

theorem parts (x : D.K A) :
    ∃ (u : U) (p : I → Pts k J S) (b : I → Dual k (C k U Y)) (s : I → Dual k (W k)),
    D.null₂ p ∧ ∀ i, x.val i = (D.tbl A).axis (col k Y i u) (p i) (b i) (s i) := by
  obtain ⟨hz,⟨u,hu⟩,hp,_,_⟩ := (D.memK A _).mp x.property
  refine ⟨u,_,fun i => ((D.tbl A).asLayers (x.val i)).2.2.2.1,
    fun i => ((D.tbl A).asLayers (x.val i)).2.2.2.2,hp,?_⟩
  intro i
  apply (D.tbl A).asLayers.injective
  exact Prod.ext (hz i) (Prod.ext (congrFun hu i).symm rfl)

omit [Fintype J] [Fintype S] [DecidableEq S] in
theorem p_split {p : I → Pts k J S} (hp : D.null₂ p) (i : I) (j : J) :
    p i j = D.line j false i • p 1 j + D.line j true i • p 2 j := by
  fin_cases i
  · have h := (D.null_iff _).mp hp j
    rw [add_assoc] at h
    simpa [line,neg_add,add_comm] using eq_neg_of_add_eq_zero_left h
  · simp [line]
  · simp [line]

def mixData (u : U) (p : I → Pts k J S) : Blocks3 k J S :=
  fun h l j => atom (D.u j h u) (p (slot l) j)

omit [Fintype S] [DecidableEq S] in
theorem push3_entry (w : Blocks3 k J S) (i b : I) (c : C k U Y) :
    (D.push3 w).val i b c =
    ∑ h, ∑ l, ∑ j, D.line j h i * D.line j l b * w h l j (D.view c j) := by
  let f : Dual k (Third k U Y) := {
    toFun := fun z => z.val i b c
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  change f (∑ h, ∑ l, ∑ j, D.ray3 j h l (w h l j)) = _
  simp only [map_sum]
  rfl

theorem mixed_value (u : U) (p : I → Pts k J S) (hp : D.null₂ p) (i b : I) :
    (D.tbl A).qp (col k Y i u) (p b) = (D.push3 (D.mixData u p)).val i b := by
  apply LinearMap.ext
  intro c
  change (Perazzo.block k S).mixed D.frame (col k Y i u) (p b) c = _
  rw [Block.mixed_apply,D.push3_entry]
  simp only [Fintype.sum_bool,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Perazzo.block k S).form (p b j)
    ((Perazzo.block k S).mu (D.inc (col k Y i u) j) (D.view c j)) = _
  rw [D.decompose_col,D.p_split hp b j]
  simp only [mixData,atom,LinearMap.comp_apply,slot,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

def leading : ((U ⊗[k] U) × Blocks3 k J S) →ₗ[k] (Corners k J S × ↥(Third k U Y)) :=
  (D.m₂.comp (LinearMap.fst k _ _)).prod
    (((D.cproj A).comp (((D.piR A).restrictScalars k).comp (D.tensors A))).coprod D.push3)

def takeLow : D.Jt A →ₗ[k] (Corners k J S × ↥(Third k U Y)) :=
  (D.qproj A).prod (D.cproj A)

theorem seed₃ (u v : U) (i j : I) :
    (D.cproj A (D.piR A (D.tensors A (u ⊗ₜ[k] v)))).val i j =
      (D.tbl A).delta (col k Y i u) (col k Y j v) := by
  change ((D.tbl A).asLayers ((D.piR A (D.tensors A (u ⊗ₜ[k] v))).val i j)).2.2.2.1 = _
  rw [pure_entry,first,first,Table.axis_mul,Table.axis_apply]
  simp

theorem lead_pair (x : U ⊗[k] U) (v : Blocks3 k J S) :
    D.leading A (x,v) = (D.m₂ x,D.cproj A (D.piR A (D.tensors A x)) + D.push3 v) := rfl

theorem shape (z : D.Jt A) (u v : U) (p r : I → Pts k J S)
    (hp : D.null₂ p) (hr : D.null₂ r)
    (hz : ∀ i j, ∃ w, z.val i j = (D.tbl A).axis 0
        ((D.tbl A).mu (col k Y i u) (col k Y j v))
        ((D.tbl A).delta (col k Y i u) (col k Y j v) +
          (D.tbl A).qp (col k Y i u) (r j) + (D.tbl A).qp (col k Y j v) (p i)) w) :
    D.takeLow A z ∈ range (D.leading A) := by
  refine ⟨(u ⊗ₜ[k] v,D.mixData u r + Character.turn k Bool _ (D.mixData v p)),?_⟩
  rw [lead_pair,map_add,push3_turn]
  apply Prod.ext
  · change D.m₂ (u ⊗ₜ[k] v) = D.qproj A z
    funext h l j
    obtain ⟨w,hw⟩ := hz (slot h) (slot l)
    change _ = ((D.tbl A).asLayers (z.val (slot h) (slot l))).2.2.1 j
    rw [hw,Table.axis_apply]
    change _ = (Perazzo.block k S).mu (D.inc (col k Y (slot h) u) j)
      (D.inc (col k Y (slot l) v) j)
    rw [inc_slot,inc_slot]
    rfl
  · apply Subtype.ext
    funext i j
    obtain ⟨w,hw⟩ := hz i j
    change (D.cproj A (D.piR A (D.tensors A (u ⊗ₜ[k] v)))).val i j +
      ((D.push3 (D.mixData u r)).val i j + (D.push3 (D.mixData v p)).val j i) =
      ((D.tbl A).asLayers (z.val i j)).2.2.2.1
    rw [hw,Table.axis_apply,seed₃]
    exact (congrArg₂ (· + ·) rfl
      (congrArg₂ (· + ·) (D.mixed_value A u r hr i j).symm
        (D.mixed_value A v p hp j i).symm)).trans (add_assoc _ _ _).symm

theorem pure_low (x y : D.K A) :
    D.takeLow A (D.piR A (x ⊗ₜ[(D.tbl A).R] y)) ∈ range (D.leading A) := by
  obtain ⟨u,p,b,s,hp,hx⟩ := D.parts A x
  obtain ⟨v,r,d,t,hr,hy⟩ := D.parts A y
  apply D.shape A _ u v p r hp hr
  intro i j
  have he : (D.piR A (x ⊗ₜ[(D.tbl A).R] y)).val i j = x.val i * y.val j :=
    Homology.rowProduct_tmul (D.K A) x y i j
  rw [he,hx,hy,Table.axis_mul]
  exact ⟨_,rfl⟩

end Ext12.Columns.Params
