module

public import Ext12.GridTwo
public import Ext12.Explicit

/-! The quartic rank condition for the exact labels in the table, with
no hypothesis on the free parameters. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Grid.Two LinearMap Module Function

variable {k : Type} [Field k] (x : ℕ → k)

theorem letter (j : Blocks) (i : I) :
    (params x).label j (unit k i) = (alpha j i : k) := by
  fin_cases i <;> simp [alpha,Params.label,params,unit]

theorem line_eq (j : Blocks) (h : Bool) (i : I) :
    (params x).line j h i = (ell j h i : k) := by
  cases h <;> fin_cases i <;> norm_num [ell,alpha,slot,Params.line,params,I]

def ray (c : Fin 21) : Fourth k :=
  let ⟨j,h,l⟩ := column c
  (params x).ray4 j h l

def probe (k : Type) [Field k] (r : Fin 21) : Dual k (Fourth k) where
  toFun z :=
    let ⟨i,j,a⟩ := row r
    z.val i j (unit k a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem probe_ray (r c : Fin 21) :
    probe k r (ray x c) = (values r c : k) := by
  let t := row r.val
  let u := column c.val
  change ((params x).line u.1 u.2.1 t.1 * (params x).line u.1 u.2.2 t.2.1) *
    (params x).label u.1 (unit k t.2.2) = _
  rw [letter,line_eq,line_eq]
  unfold values
  simp only [Int.cast_mul]
  rfl

theorem ray_mem (c : Fin 21) : ray x c ∈ range (params x).push4 := by
  unfold ray
  generalize he : column c.val = a
  obtain ⟨j,h,l⟩ := a
  refine ⟨Pi.single h (Pi.single l (Pi.single j 1)), ?_⟩
  cases h <;> cases l <;> simp [Params.push4,Pi.single_apply,ite_smul]

theorem quartic_rank [CharZero k] : Surjective (params x).push4 :=
  Grid.onto_of_columns (k:=k) (V:=↥(Fourth k)) (params x).push4 dim₄ (ray x)
    (Grid.independent (k:=k) (V:=↥(Fourth k)) certificate (ray x) (probe k) (probe_ray x))
    (ray_mem x)

theorem fixed_quartic_rank : Surjective D.push4 := quartic_rank powers

end Ext12.Explicit
