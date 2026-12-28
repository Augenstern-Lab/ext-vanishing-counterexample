module

public import Ext12.FourthPoly

/-! Transferring the upper bound for the kernel back to the actual
rational columns. The ambient space of unknowns is fixed. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Digits Module LinearMap Function
open scoped Classical

theorem slice_unit (s t : Bool) (v w : Cols) (d : Addr) :
    slice (Pi.single (s,v,d) 1) t w =
    if t = s ∧ w = v then pulse d else 0 := by
  funext a
  by_cases h : t = s <;> by_cases e : w = v <;> simp [slice,pulse,Pi.single_apply,h,e]

variable {φ : Poly →+* ℚ} {u : In}

theorem read_piece (hφ : Explicit.Tests.Witness u φ Explicit.Tests.eta)
    (j : Blocks) (v w a : Cols) (p : Key) (s t : Bool) (d : Addr) :
    sumMu u (encoded u t (Pi.single (s,a,d) 1)) j (vec v) (vec w) p =
    if t = s ∧ w = a then φ (piecePoly j v p d) else 0 := by
  rw [sumMu_eq]
  change (∑ h, Perazzo.mu (u j h (vec v)) (maps u (Pi.single (s,a,d) 1) t j h (vec w))) p = _
  simp only [maps_basis,slice_unit]
  split
  · simp only [piecePoly,map_sum,atom_eval hφ,Finset.sum_apply]
  · simp

theorem matrix_col (hφ : Explicit.Tests.Witness u φ Explicit.Tests.eta) (x : Var) :
    (matrix.map φ).col x = system u (Pi.single x 1) := by
  obtain ⟨s,a,d⟩ := x
  funext o
  obtain ⟨j,v,w,p⟩ := o
  change φ (matrix (j,v,w,p) (s,a,d)) = _
  rw [matrix,Matrix.of_apply,system]
  simp only [LinearMap.coe_mk,AddHom.coe_mk,read_piece hφ]
  cases s <;> by_cases hv : v = a <;> by_cases hw : w = a <;> simp [hv,hw]

theorem matrix_rank (hφ : Explicit.Tests.Witness u φ Explicit.Tests.eta) :
    (matrix.map φ).rank = finrank ℚ (range (system u)) := by
  rw [← Matrix.finrank_span_range_col,Explicit.Tests.column_span _ _ (matrix_col hφ)]

theorem addr_card : Fintype.card Addr = 4667103 := by
  simp only [Addr,Fintype.card_sum,AddrU,Fintype.card_prod,Fintype.card_fin,
    Cell,One.ix_card]

theorem var_count {T : Type} [Fintype T] (n : ℕ) (h : Fintype.card T = n) :
    Fintype.card (Bool × Cols × T) = 2 * (1323 * n) := by
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,h]

theorem var_bound : Fintype.card Var ≤ M :=
  (var_count _ addr_card).le.trans (show 2*(1323*4667103) ≤ M by decide)

theorem fixed_kernel : finrank ℚ (ker (system D.u)) ≤ 21 := by
  have h := rank_transfer matrix (setU spec) ((Matrix.rank_le_card_width _).trans var_bound)
    (by decide) (by decide) (fun i j => (bound i j).1) (fun i j => (bound i j).2)
  rw [matrix_rank (setU_rule spec),matrix_rank Explicit.Tests.powers_witness] at h
  have hs := (system spec).finrank_range_add_finrank_ker
  have hd := (system D.u).finrank_range_add_finrank_ker
  have hk := special_bound
  omega

end Ext12.Explicit.Grouped
