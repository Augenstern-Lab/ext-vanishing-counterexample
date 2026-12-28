module

public import Ext12.Rays

/-! Local nondegeneracy and elementary block products. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open LinearMap Module Function

variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype S] [DecidableEq S]

def atom (x : Perazzo.T k S) (p : Perazzo.P k S) : Dual k (Perazzo.T k S) :=
  ((Perazzo.block k S).form p).comp ((Perazzo.block k S).mu x)

theorem atom_span (L : Submodule k (Dual k (Perazzo.T k S)))
    (h : ∀ x p, atom x p ∈ L) : L = ⊤ := by
  have hz : L.dualCoannihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Perazzo.mu_radical
    intro y
    apply (Perazzo.block k S).nonsingular
    intro p
    change (Perazzo.block k S).form ((Perazzo.block k S).mu x y) p = 0
    rw [Block.form_comm,Block.mu_comm]
    exact (Submodule.mem_dualCoannihilator x).mp hx _ (h y p)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=L),hz,Submodule.dualAnnihilator_bot]

theorem exists_unit_pair (hs : Fintype.card S = 64) :
    ∃ p r : Perazzo.P k S, (Perazzo.block k S).form p r = 1 := by
  have : Nontrivial (Perazzo.P k S) := Module.nontrivial_of_finrank_pos
    (R:=k) (by rw [Perazzo.output_dimension hs]; decide)
  obtain ⟨p,hp⟩ := exists_ne (0 : Perazzo.P k S)
  have h : ¬ ∀ r, (Perazzo.block k S).form p r = 0 :=
    fun h => hp ((Perazzo.block k S).nonsingular p h)
  obtain ⟨r,hr⟩ := not_forall.mp h
  exact ⟨p,((Perazzo.block k S).form p r)⁻¹ • r, by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hr]⟩

namespace Params

variable (D : Data k J S U Y)

omit [Fintype S] [DecidableEq S] in
theorem line_null (j : J) (h : Bool) (p : Perazzo.P k S) [DecidableEq J] (c : k) :
    D.null₂ (fun i => (c * D.line j h i) • Pi.single j p) := by
  intro t
  by_cases ht : t = j
  · subst t
    simp only [Pi.smul_apply,Pi.single_eq_same,smul_smul,← Finset.sum_smul]
    have e := congrArg (c * ·) (D.line_sum j h)
    rw [mul_zero,Finset.mul_sum] at e
    simp_rw [mul_left_comm (D.label j _) c, mul_comm (D.label j _)]
    rw [e,zero_smul]
  · simp [Pi.single_eq_of_ne ht]

variable [DecidableEq J]
abbrev piece (j : J) (h l : Bool) (p : Perazzo.P k S) :=
  dyad (D.line j h) (D.line j l) (Pi.single j p : Pts k J S)

omit [Fintype S] [DecidableEq S] in
theorem piece_rows (j : J) (h l : Bool) (p : Perazzo.P k S) (i : I) :
    D.null₂ (D.piece j h l p i) := D.line_null j l p (D.line j h i)

omit [Fintype S] [DecidableEq S] in
theorem piece_cols (j : J) (h l : Bool) (p : Perazzo.P k S) (i : I) :
    D.null₂ (fun b => D.piece j h l p b i) := by
  have e : (fun b => D.piece j h l p b i) = D.piece j l h p i :=
    congrFun (dyad_turn _ _ _) i
  rw [e]
  exact D.piece_rows j l h p i

variable [Fintype J] (A : Pairing k U Y)

theorem mixed_single (j : J) (q : Q U Y) (p : Perazzo.P k S) :
    (D.tbl A).qp q (Pi.single j p) = (atom (D.inc q j) p).comp (D.atBlock j) := by
  apply LinearMap.ext
  intro c
  change (Perazzo.block k S).mixed D.frame q (Pi.single j p) c = _
  rw [Block.mixed_apply,Fintype.sum_eq_single j]
  · rw [Pi.single_eq_same]; rfl
  · intro a ha
    simp [Pi.single_eq_of_ne ha]

theorem paired_single (j : J) (p r : Perazzo.P k S)
    (hp : (Perazzo.block k S).form p r = 1) :
    (D.tbl A).pp (Pi.single j p) (Pi.single j r) = D.label j := by
  apply LinearMap.ext
  intro w
  change (Perazzo.block k S).pair D.frame (Pi.single j p) (Pi.single j r) w = _
  rw [Block.pair_apply,Fintype.sum_eq_single j]
  · rw [Pi.single_eq_same,Pi.single_eq_same,hp,one_mul]; rfl
  · intro a ha
    simp [Pi.single_eq_of_ne ha]

end Params
end Ext12.Columns
