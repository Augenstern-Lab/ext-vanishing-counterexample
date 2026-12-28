module

public import Ext12.GridThree
public import Ext12.ThreeTests
public import Ext12.QuarticRank

/-! Eight concrete labels suffice for the three-input interpolation
needed to lift the cubic correction. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open Module LinearMap
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] (D : Data k J S U Y)

def triple (j : J) (h l t : Bool) : Clear k :=
  ⟨cube (D.line j h) (D.line j l) (D.line j t) (D.label j),
    cube_mem _ _ _ _ (D.line_sum j h) (D.line_sum j l) (D.line_sum j t)⟩

end Ext12.Columns.Params
namespace Ext12.Explicit
open Columns Grid.Three LinearMap Module Function
variable {k : Type} [Field k] (x : ℕ → k)

def ray₃ (c : Fin 54) : Clear k :=
  let ⟨j,h,l,t⟩ := column c
  (params x).triple j h l t

def probe₃ (k : Type) [Field k] (r : Fin 54) : Dual k (Clear k) where
  toFun z :=
    let ⟨i,j,n,a⟩ := row r
    z.val i j n (unit k a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem probe_ray₃ (r c : Fin 54) :
    probe₃ k r (ray₃ x c) = (values r c : k) := by
  let t := row r.val
  let u := column c.val
  change ((params x).line u.1 u.2.1 t.1 * (params x).line u.1 u.2.2.1 t.2.1 *
    (params x).line u.1 u.2.2.2 t.2.2.1) * (params x).label u.1 (unit k t.2.2.2) = _
  rw [letter,line_eq,line_eq,line_eq]
  unfold values
  simp only [Int.cast_mul]
  rfl

theorem triple_rank [CharZero k] : LinearIndependent k (ray₃ x) :=
  Grid.independent (k:=k) (V:=↥(Clear k)) certificate (ray₃ x) (probe₃ k) (probe_ray₃ x)

theorem complete_basis {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f : Fin 54 → V) (hi : LinearIndependent k f) (hd : finrank k V = 54) :
    ∃ b : Basis (Fin 54) k V, ∀ i, b i = f i := by
  have h := (Fintype.card_fin _).trans hd.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi h,?_⟩
  intro i
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi h) i

theorem triple_basis [CharZero k] : ∃ b : Basis (Fin 54) k (Clear k), ∀ i, b i = ray₃ x i := by
  exact complete_basis (k:=k) (V:=↥(Clear k)) (ray₃ x) (triple_rank x) clear_dim

end Ext12.Explicit
