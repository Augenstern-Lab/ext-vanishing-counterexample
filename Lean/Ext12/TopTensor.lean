module

public import Ext12.First

/-! Direct balanced-tensor elimination of the entire top layer of K.
A separate functional can be chosen for each pure tensor. The argument
does not require generation of the remaining layers or an associated
graded comparison. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open LinearMap Module Function
open scoped TensorProduct

variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]

theorem pick_dual (hu : 1 < finrank k U) (v : U) :
    ∃ (f : Dual k U) (u : U), f v = 0 ∧ f u = 1 := by
  have ht : Submodule.span k {v} ≠ ⊤ := by
    intro he
    have h : finrank k (Submodule.span k {v}) ≤ 1 := by
      by_cases hv : v = 0
      · rw [Submodule.span_singleton_eq_bot.mpr hv,finrank_bot]; exact Nat.zero_le _
      · exact (finrank_span_singleton hv).le
    rw [he,finrank_top] at h
    omega
  obtain ⟨u,hu'⟩ : ∃ u, u ∉ Submodule.span k {v} := by
    contrapose! ht
    exact top_unique fun u _ => ht u
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu' inferInstance
  have hv : f v = 0 := by
    rw [← Submodule.mem_bot k,← hz]
    exact ⟨v,Submodule.mem_span_singleton_self v,rfl⟩
  exact ⟨f,(f u)⁻¹ • u,hv,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hf]⟩

def traceRow (Y : Type) [AddCommGroup Y] [Module k Y]
    (s : I → Dual k (W k)) (f : Dual k U) : Dual k (Rows U Y) where
  toFun v := ∑ i : I, ∑ a : I, s i (unit k a) * f ((v a).1 i)
  map_add' v w := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum,mul_left_comm]

theorem traceRow_descends (s : I → Dual k (W k)) (f : Dual k U)
    (hs : ∑ i, s i (unit k i) = 0) :
    range (diag k U Y) ≤ ker (traceRow Y s f) := by
  rintro _ ⟨u,rfl⟩
  rw [mem_ker]
  simp [diag,col,traceRow,Pi.single_apply,apply_ite f,mul_ite,← Finset.sum_mul,hs]

def byTrace (Y : Type) [AddCommGroup Y] [Module k Y]
    (s : I → Dual k (W k)) (f : Dual k U)
    (hs : ∑ i, s i (unit k i) = 0) : Dual k (C k U Y) :=
  (range (diag k U Y)).liftQ (traceRow Y s f) (traceRow_descends s f hs)

theorem byTrace_eval (s : I → Dual k (W k)) (f : Dual k U)
    (hs : ∑ i, s i (unit k i) = 0) (v : U) (i : I) (w : W k) :
    byTrace Y s f hs (coord k U Y w (col k Y i v)) = f v * s i w := by
  change traceRow Y s f (outer k U Y w (col k Y i v)) = _
  have ht : ∑ a : I, w a * s i (unit k a) = s i w := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (s i) (expand w)
  simp [traceRow,outer_apply,col,Pi.single_apply,apply_ite f,mul_ite,
    Finset.sum_ite_irrel]
  rw [← ht]
  simp [Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

namespace Params
variable (D : Data k J S U Y) (A : Pairing k U Y)

def topOnly (x : D.K A) : Prop :=
  ∃ s : I → Dual k (W k), ∀ i, x.val i = (D.tbl A).axis 0 0 0 (s i)

theorem top_action (s : I → Dual k (W k)) (f : Dual k U)
    (hs : ∑ i, s i (unit k i) = 0) (v : U) (i : I)
    (p : Pts k J S) (b : Dual k (C k U Y)) (t : Dual k (W k)) :
    (D.tbl A).axis 0 0 (byTrace Y s f hs) 0 * (D.tbl A).axis (col k Y i v) p b t =
      (D.tbl A).axis 0 0 0 (f v • s i) := by
  have he : (D.tbl A).qb (col k Y i v) (byTrace Y s f hs) = f v • s i := by
    exact LinearMap.ext fun w => byTrace_eval s f hs v i w
  simp [Table.axis_mul,he]

theorem top_move (hu : 1 < finrank k U) (x y : D.K A) (hx : D.topOnly A x) :
    ∃ (r : (D.tbl A).R) (u : U), r • D.seed A u = x ∧ r • y = 0 := by
  obtain ⟨s,hx⟩ := hx
  have ht := ((D.memK A _).mp x.property).2.2.2.2
  have hs : ∑ i, s i (unit k i) = 0 := by
    apply (k₄ s).mpr
    simpa only [hx,Table.axis_apply] using ht
  obtain ⟨v,p,b,t,_,hy⟩ := D.parts A y
  obtain ⟨f,u,hv,hf⟩ := pick_dual hu v
  let r := (D.tbl A).axis 0 0 (byTrace Y s f hs) 0
  refine ⟨r,u,?_,?_⟩
  · apply Subtype.ext
    funext i
    change r * (D.tbl A).axis (col k Y i u) 0 0 0 = x.val i
    unfold r
    rw [hx,D.top_action A s f hs,hf,one_smul]
  · apply Subtype.ext
    funext i
    change r * y.val i = 0
    unfold r
    rw [hy,D.top_action A s f hs,hv,zero_smul,Table.axis_zero]

theorem top_tensor (hu : 1 < finrank k U) (x y : D.K A) (hx : D.topOnly A x) :
    x ⊗ₜ[(D.tbl A).R] y = 0 ∧ y ⊗ₜ[(D.tbl A).R] x = 0 := by
  obtain ⟨r,u,he,hz⟩ := D.top_move A hu x y hx
  rw [← he]
  constructor
  · rw [TensorProduct.smul_tmul,hz,TensorProduct.tmul_zero]
  · rw [← TensorProduct.smul_tmul,hz,TensorProduct.zero_tmul]

end Params

end Ext12.Columns
