module

public import Ext12.Delete

/-! Coefficients from the 21 selected matrix cells are still detected
after a whole group has been erased. Each individual entry has at
most 21 monomials in the block label. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Two
open Columns Five Grouped Function Module LinearMap

abbrev Coeff := Blocks → Bool → Bool → ℚ
abbrev Code := Fin 21 → ℚ

def paint : Code →ₗ[ℚ] Coeff where
  toFun x j h l := ∑ r : Fin 21, x r * entry j h l (Grid.Two.row r)
  map_add' _ _ := by funext j h l; simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by funext j h l; simp [Finset.mul_sum,mul_assoc]

def paints := range paint

def tab (c r : Fin 21) : ℚ := Grid.Two.values r c

theorem tab_li : LinearIndependent ℚ tab :=
  Grid.independent Grid.Two.certificate tab (fun r => proj r) (fun _ _ => rfl)

theorem detect (x : Code) (hz : paint x = 0) : x = 0 := by
  let f : Dual ℚ Code := ∑ r : Fin 21, x r • proj r
  have hh : Submodule.span ℚ (Set.range tab) ≤ ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    obtain ⟨j,h,l,hc⟩ : ∃ j h l, Grid.Two.column c = (j,h,l) := by
      obtain ⟨j,h,l⟩ := Grid.Two.column c
      exact ⟨j,h,l,by rfl⟩
    have he := congrFun (congrFun (congrFun hz j) h) l
    have ht (r : Fin 21) : tab c r = entry j h l (Grid.Two.row r) := by
      unfold tab Grid.Two.values
      simp only [entry,e,a,Int.cast_mul,hc]
    change f (tab c) = 0
    simp only [f,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply,ht]
    exact he
  rw [tab_li.span_eq_top_of_card_eq_finrank (by rw [finrank_pi])] at hh
  funext i
  have hi : f (Pi.single i 1) = 0 := mem_ker.mp (hh Submodule.mem_top)
  simpa [f,LinearMap.sum_apply,Pi.single_apply,mul_ite] using hi

theorem paint_inj : Injective paint := (injective_iff_map_eq_zero _).mpr detect

theorem paints_size : finrank ℚ paints = 21 := by
  rw [paints,finrank_range_of_inj paint_inj,finrank_pi,Fintype.card_fin]

def Mono (u : Blocks → ℚ) := ∃ (c : ℚ) (n : ℕ), ∀ j, u j = c * t j ^ n

theorem mono_mul {u v : Blocks → ℚ} (hu : Mono u) (hv : Mono v) :
    Mono (fun j => u j * v j) := by
  obtain ⟨a,n,ha⟩ := hu
  obtain ⟨b,m,hb⟩ := hv
  exact ⟨a*b,n+m,fun j => by simp only [ha,hb,pow_add]; ring⟩

theorem mono_a (i : I) : Mono (fun j => a j i) := by
  fin_cases i
  · exact ⟨1,0,fun j => by norm_num [a,Grid.Two.alpha]⟩
  · exact ⟨1,1,fun j => by norm_num [a,Grid.Two.alpha,t]⟩
  · exact ⟨1,5,fun j => by norm_num [a,Grid.Two.alpha,t]⟩

theorem mono_e (h : Bool) (i : I) : Mono (fun j => e j h i) := by
  by_cases hi : i.val = 0
  · obtain ⟨c,n,hc⟩ := mono_a (slot h)
    exact ⟨-c,n,fun j => by rw [neg_mul,← hc]; simp [e,Grid.Two.ell,hi,a]⟩
  · exact ⟨(if i = slot h then 1 else 0),0,fun j => by simp [e,Grid.Two.ell,hi]⟩

theorem mono_entry (h l : Bool) (r : Co) : Mono (fun j => entry j h l r) :=
  mono_mul (mono_mul (mono_e h r.1) (mono_e l r.2.1)) (mono_a r.2.2)

open Polynomial in
theorem erased (g : G) (x : Code) (h l : Bool)
    (hz : ∀ j, grp j ≠ g → paint x j h l = 0) (j : Blocks) : paint x j h l = 0 := by
  choose c n hn using fun r : Fin 21 => mono_entry h l (Grid.Two.row r)
  let p : ℚ[X] := ∑ r : Fin 21, monomial (n r) (x r * c r)
  have hv (i : Blocks) : p.eval (t i) = paint x i h l := by
    simp only [p,eval_finsetSum,eval_monomial,paint,coe_mk,AddHom.coe_mk,hn,mul_assoc]
  rw [← hv]
  by_cases hp : p = 0
  · rw [hp,eval_zero]
  have hs : p.support ⊆ Finset.univ.image n := by
    intro d hd
    by_contra hne
    have hh (r : Fin 21) : n r ≠ d := fun e => hne (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,e⟩)
    exact (Polynomial.mem_support_iff.mp hd) (by
      simp [p,coeff_monomial,hh])
  have ht := Sparse.zeros p hp (t ∘ keep g) (inj.comp (keep_inj _)) (fun i => Five.pos _)
    (fun i => (hv _).trans (hz _ (out g i)))
  have hl := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_univ,Fintype.card_fin] at hl
  rw [Fintype.card_fin] at ht
  omega

theorem outside (g : G) (x : Code) (hz : ∀ j, grp j ≠ g → ∀ h l, paint x j h l = 0) :
    x = 0 := by
  apply detect
  funext j h l
  exact erased g x h l (fun i hi => hz i hi h l) j

end Ext12.Explicit.Two
