module

public import Ext12.Restriction

/-! Realization of all restrictions to Q₀ by elementary products. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open LinearMap Module Function
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] (D : Data k J S U Y)

theorem push_single (j : J) (h l : Bool) (f : Dual k (Perazzo.T k S)) :
    ∃ w, D.push3 w = D.ray3 j h l f := by
  classical
  refine ⟨Pi.single h (Pi.single l (Pi.single j f)),?_⟩
  cases h <;> cases l <;> simp [push3,Pi.single_apply,apply_ite]

theorem support_column (sep : D.separate) (j : J) (h l t : Bool) (φ : Dual k U) :
    ∃ w, ∀ v, restrictC (D.push3 w) v = φ v • D.triple j h l t := by
  cases t
  · obtain ⟨f,hf⟩ := D.choose_dual sep j φ 0
    obtain ⟨w,hw⟩ := D.push_single j h l f
    refine ⟨w,fun v => ?_⟩
    rw [hw,restrict_ray,(hf v).1,(hf v).2,LinearMap.zero_apply,zero_smul,add_zero]
  · obtain ⟨f,hf⟩ := D.choose_dual sep j 0 φ
    obtain ⟨w,hw⟩ := D.push_single j h l f
    refine ⟨w,fun v => ?_⟩
    rw [hw,restrict_ray,(hf v).1,(hf v).2,LinearMap.zero_apply,zero_smul,zero_add]

theorem cover_from_basis (b : Basis (Fin 54) k (Clear k))
    (hb : ∀ i (φ : Dual k U), ∃ w, ∀ v, restrictC (D.push3 w) v = φ v • b i) :
    D.covers := by
  intro z
  let p (i : Fin 54) : Dual k U := (b.coord i).comp (restrictC z)
  choose w hw using fun i => hb i (p i)
  let a := ∑ i, w i
  have e : restrictC (D.push3 a) = restrictC z := by
    apply LinearMap.ext
    intro v
    simp only [a,map_sum,LinearMap.sum_apply,hw]
    exact b.sum_repr (restrictC z v)
  have h : z - D.push3 a ∈ supported k U Y := by
    apply (restrict_eq _).mp
    have hh := congrArg (restrictC (k:=k) (U:=U) (Y:=Y)) (sub_add_cancel z (D.push3 a))
    rw [map_add,e] at hh
    apply LinearMap.ext
    intro u
    exact add_right_cancel ((LinearMap.congr_fun hh u).trans (zero_add (restrictC z u)).symm)
  exact ⟨⟨_,h⟩,a,(sub_add_cancel z (D.push3 a)).symm⟩

end Ext12.Columns.Params

namespace Ext12.Explicit
open Columns Module LinearMap
variable {k : Type} [Field k] [CharZero k] (x : ℕ → k)

theorem coverage (sep : (params x).separate) : (params x).covers := by
  obtain ⟨b,hb⟩ := triple_basis x
  apply (params x).cover_from_basis b
  intro i φ
  rw [hb]
  let u := Grid.Three.column i.val
  exact (params x).support_column sep u.1 u.2.1 u.2.2.1 u.2.2.2 φ

end Ext12.Explicit
