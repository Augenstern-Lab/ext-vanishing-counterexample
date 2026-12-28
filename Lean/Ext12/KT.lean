module
public import Ext12.Model
public import Ext12.Joint

/-! The four independent tests defining the first syzygy. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open Module LinearMap

variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]

theorem k₀ (a : I → k) :
    (∀ s : Dual k (W k), ∑ i, dualBasis k i (a i • s) = 0) ↔ ∀ i, a i = 0 := by
  constructor
  · intro h j
    have e := h (LinearMap.proj j)
    change (∑ i, a i * unit k i j) = 0 at e
    simpa [unit,Pi.single_apply,mul_ite] using e
  · intro h s
    simp [h]

theorem k₁ (q : Rows U Y) :
    (∀ b : Dual k (C k U Y), ∑ i, b (ctest k U Y i (q i)) = 0) ↔
    q ∈ range (diag k U Y) := by
  simp only [← map_sum]
  rw [Module.forall_dual_apply_eq_zero_iff]
  simp only [ctest,coord_apply,← map_sum,row_decomp]
  exact Submodule.Quotient.mk_eq_zero _

theorem k₄ (s : I → Dual k (W k)) :
    (∑ i, dualBasis k i (s i)) = 0 ↔ (∀ x, ∑ i, s i (wtest k i x) = 0) := by
  change (∑ i, s i (unit k i)) = 0 ↔ _
  constructor
  · intro h x
    simp [wtest,← Finset.mul_sum,h]
  · intro h
    simpa [wtest] using h 1

abbrev Pts (k J S : Type) := J → Perazzo.P k S

namespace Params
variable (D : Data k J S U Y) (A : Pairing k U Y)

def null₂ (p : I → Pts k J S) : Prop :=
  ∀ j, ∑ i, D.label j (unit k i) • p i j = 0

theorem k₂ (p : I → Pts k J S) :
    (∀ r, ∑ i, dualBasis k i ((D.tbl A).pp (p i) r) = 0) ↔ D.null₂ p := by
  let H := Perazzo.block k S
  have e (r : Pts k J S) : (∑ i, dualBasis k i ((D.tbl A).pp (p i) r)) =
      ∑ j, H.form (∑ i, D.label j (unit k i) • p i j) (r j) := by
    change (∑ i, H.pair D.frame (p i) r (unit k i)) = _
    simp only [Block.pair_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [e]
  constructor
  · classical
    intro h j
    apply H.nonsingular
    intro r
    have hh := h (Pi.single j r)
    rw [Fintype.sum_eq_single j] at hh
    · simpa using hh
    · intro i hi
      simp [Pi.single_eq_of_ne hi]
  · intro h r
    simp [show ∀ j, ∑ i, D.label j (unit k i) • p i j = 0 from h]

def conditions (z : I → (D.tbl A).R) : Prop :=
  (∀ i, ((D.tbl A).asLayers (z i)).1 = 0) ∧
  (fun i => ((D.tbl A).asLayers (z i)).2.1) ∈ range (diag k U Y) ∧
  D.null₂ (fun i => ((D.tbl A).asLayers (z i)).2.2.1) ∧
  (∀ q, ∑ i, ((D.tbl A).asLayers (z i)).2.2.2.1 (ctest k U Y i q) = 0) ∧
  (∀ x, ∑ i, ((D.tbl A).asLayers (z i)).2.2.2.2 (wtest k i x) = 0)

theorem memK (z : I → (D.tbl A).R) : z ∈ D.K A ↔ D.conditions A z := by
  rw [show z ∈ D.K A ↔ _ from (D.tbl A).mem_ker (dualBasis k) z]
  exact and_congr (k₀ _) (and_congr (k₁ (k:=k) _) (and_congr (D.k₂ A _)
    (and_congr Iff.rfl (k₄ _))))

def first (u : U) (i : I) : (D.tbl A).R := (D.tbl A).axis (col k Y i u) 0 0 0

theorem first_mem (u : U) : D.first A u ∈ D.K A := by
  rw [D.memK]
  refine ⟨fun _ => rfl, ⟨u,rfl⟩, ?_, ?_, ?_⟩
  · intro j; simp [first,Table.axis_apply]
  · intro q; simp [first,Table.axis_apply]
  · intro x; simp [first,Table.axis_apply]

end Params

theorem diag_disjoint (i j : I) (h : i ≠ j) (u v : U)
    (he : col k Y i u = col k Y j v) : u = 0 := by
  have hv := congrArg (fun q : Q U Y => q.1 i) he
  simpa [col,h] using hv

theorem no_first (M : Mat (Q U Y))
    (hr : ∀ i, M i ∈ range (diag k U Y))
    (hc : ∀ j, (fun i => M i j) ∈ range (diag k U Y)) : M = 0 := by
  funext i j
  obtain ⟨u,hu⟩ := hr i
  obtain ⟨t,ht⟩ := exists_ne i
  obtain ⟨v,hv⟩ := hc t
  have eq : col k Y t u = col k Y i v := (congrFun hu t).trans (congrFun hv i).symm
  have hz := diag_disjoint t i ht u v eq
  rw [← hu,hz,map_zero]
  rfl

end Ext12.Columns
