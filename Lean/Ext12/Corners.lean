module
public import Ext12.KT

/-! Two independent coordinates on each plane determine a matrix
satisfying both the row and the column equations. -/
@[expose] public noncomputable section
namespace Ext12.Columns

open Module LinearMap
def slot : Bool → I
  | false => 1
  | true => 2

abbrev Corners (k J S : Type) := Bool → Bool → Pts k J S

variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y]

def corners (M : Mat (Pts k J S)) : Corners k J S :=
  fun h l => M (slot h) (slot l)

theorem dim₂ [Fintype J] [Fintype S] [DecidableEq S] (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) :
    finrank k (Corners k J S) = 1048320 := by
  unfold Corners Pts
  simp [Module.finrank_pi_fintype,Perazzo.P,hj,Sym.card_sym_eq_choose,hs]
  decide

namespace Params

variable (D : Data k J S U Y)

def pad (p : Bool → Pts k J S) : I → Pts k J S :=
  ![fun j => -(D.a j • p false j + D.b j • p true j),p false,p true]

@[simp] theorem pad_slot (p : Bool → Pts k J S) (h : Bool) :
    D.pad p (slot h) = p h := by cases h <;> rfl

theorem null_iff (p : I → Pts k J S) :
    D.null₂ p ↔ ∀ j, p 0 j + D.a j • p 1 j + D.b j • p 2 j = 0 := by
  unfold null₂
  simp [I,Fin.sum_univ_three,unit,label,Pi.single_apply]

theorem null_pad (p : Bool → Pts k J S) : D.null₂ (D.pad p) := by
  rw [null_iff]
  intro j
  change -(D.a j • p false j + D.b j • p true j) + D.a j • p false j + D.b j • p true j = 0
  abel

theorem pad_rec {p : I → Pts k J S} (hp : D.null₂ p) : D.pad (p ∘ slot) = p := by
  funext i
  fin_cases i
  · funext j
    have e := (D.null_iff p).mp hp j
    rw [add_assoc] at e
    exact (eq_neg_of_add_eq_zero_left e).symm
  · rfl
  · rfl

def complete (m : Corners k J S) : Mat (Pts k J S) :=
  fun i j => D.pad (fun h => D.pad (m h) j) i

theorem complete_cols (m : Corners k J S) (j : I) :
    D.null₂ (fun i => D.complete m i j) := D.null_pad _

theorem complete_rows (m : Corners k J S) (i : I) : D.null₂ (D.complete m i) := by
  fin_cases i
  · rw [null_iff]
    intro j
    change -(D.a j • D.pad (m false) 0 j + D.b j • D.pad (m true) 0 j) +
      D.a j • (-(D.a j • D.pad (m false) 1 j + D.b j • D.pad (m true) 1 j)) +
      D.b j • (-(D.a j • D.pad (m false) 2 j + D.b j • D.pad (m true) 2 j)) = 0
    have h (i : Bool) :=
      (D.null_iff _).mp (D.null_pad (m i)) j
    have a := congrArg (fun x => D.a j • x) (h false)
    have b := congrArg (fun x => D.b j • x) (h true)
    simp only [smul_add,smul_zero] at a b
    simp only [smul_neg,smul_add]
    rw [smul_comm (D.a j) (D.b j) (D.pad (m true) 1 j),
        smul_comm (D.b j) (D.a j) (D.pad (m false) 2 j)]
    rw [← neg_add, ← neg_add, neg_eq_zero]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) a b).trans (add_zero _))
    abel
  · exact D.null_pad (m false)
  · exact D.null_pad (m true)

theorem corners_complete (m : Corners k J S) : corners (D.complete m) = m := by
  funext h l
  unfold corners complete
  rw [D.pad_slot,D.pad_slot]

theorem complete_corners (M : Mat (Pts k J S)) (hr : ∀ i, D.null₂ (M i))
    (hc : ∀ j, D.null₂ (fun i => M i j)) : D.complete (corners M) = M := by
  have h (l : Bool) : D.pad (corners M l) = M (slot l) :=
    D.pad_rec (hr (slot l))
  funext i j
  unfold complete
  simp_rw [h]
  exact congrFun (D.pad_rec (hc j)) i

end Params
end Ext12.Columns
