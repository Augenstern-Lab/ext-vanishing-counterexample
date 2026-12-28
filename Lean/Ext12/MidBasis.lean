module

public import Ext12.FourthRank
public import Ext12.MidDimension

/-! The coordinate space used for the fourth system really is the
dual of the middle syzygy layer. Independence can be checked using
auxiliary columns since the layer and the functionals do not vary. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Five Module Function LinearMap Balance

abbrev BV := ↥(Mid ℚ UV (Y ℚ))
abbrev Info := Dual ℚ BV
abbrev ParamsV := Data ℚ Blocks Vars UV (Y ℚ)

structure Labels (B : ParamsV) : Prop where
  line : ∀ j h i, B.line j h i = e j h i
  label : ∀ j i, B.label j (unit ℚ i) = a j i
  eta : ∀ j y, B.inc (extra y) j = D.eta j (Pi.single y 1)

theorem actual_labels : Labels D where
  line := line_eq powers
  label := letter powers
  eta j y := by simp [Params.inc,extra]

theorem new_labels {B : ParamsV} (hs : Labels B) (u : In) : Labels { B with u := u } where
  line := hs.line
  label := hs.label
  eta j y := by rw [← hs.eta]; simp [Params.inc,extra]

def rayMid (B : ParamsV) (j : Blocks) (h : Bool) (f : Dual ℚ Tv) : BV :=
  ⟨fun i => B.line j h i • f.comp (B.atBlock j), fun q => B.ray3_aux j h f q⟩

def evalAt (i l : I) (q : Qv) : Info where
  toFun b := b.val i (ctest ℚ UV (Y ℚ) l q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gen : Grouped.Addr → Info
  | .inl (v,r) => evalAt (Grid.Two.row r).1 (Grid.Two.row r).2.2
      (col ℚ (Y ℚ) (Grid.Two.row r).2.1 (vec v))
  | .inr (y,r) => evalAt r.val.1 r.val.2 (extra y)

def genMap : Coefs →ₗ[ℚ] Info := Explicit.extend gen

theorem gen_pulse (d : Grouped.Addr) : genMap (pulse d) = gen d := extend_unit ..

variable {B : ParamsV}

theorem eval_ray (hs : Labels B) (i l : I) (q : Qv)
    (j : Blocks) (h : Bool) (f : Dual ℚ Tv) :
    evalAt i l q (rayMid B j h f) = e j h i * (a j l * f (B.inc q j)) := by
  change B.line j h i * f (B.atBlock j (ctest ℚ UV (Y ℚ) l q)) = _
  rw [B.atBlock_rule,hs.line,hs.label,map_smul,smul_eq_mul]

theorem gen_ray (hs : Labels B) (d : Grouped.Addr)
    (j : Blocks) (h : Bool) (f : Dual ℚ Tv) :
    gen d (rayMid B j h f) = f (record B.u (pulse d) j h) := by
  rcases d with ⟨v,r⟩|⟨y,r⟩
  · rw [gen,pulseU,eval_ray hs,B.decompose_col]
    simp only [Fintype.sum_bool,entry,map_smul,map_add,smul_eq_mul,hs.line]
    ring
  · rw [gen,pulseY,eval_ray hs,hs.eta,map_smul,smul_eq_mul]
    ring

theorem pulse_induction (P : Coefs → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x + y)) (hp : ∀ c : ℚ, ∀ d, P (c • pulse d))
    (x : Coefs) : P x := by
  have hx : (∑ d, x d • pulse d) = x := by
    funext d
    simp [pulse,Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [← hx]
  exact Finset.sum_induction _ _ (fun _ _ => ha _ _) hz fun d _ => hp _ _

theorem gen_identity (hs : Labels B) (x : Coefs)
    (j : Blocks) (h : Bool) (f : Dual ℚ Tv) :
    genMap x (rayMid B j h f) = f (record B.u x j h) := by
  induction x using pulse_induction with
  | hz => simp
  | ha x y hx hy =>
    rw [map_add,LinearMap.add_apply,hx,hy,map_add,Pi.add_apply,Pi.add_apply,map_add]
  | hp c d =>
    rw [map_smul,LinearMap.smul_apply,gen_pulse,gen_ray hs,map_smul,Pi.smul_apply,
      Pi.smul_apply,map_smul]

theorem gen_inj : Injective genMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply record_inj
  rw [map_zero]
  funext j h
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro f
  have he := gen_identity (new_labels actual_labels spec) x j h f
  rw [hx] at he
  exact he.symm

theorem gen_bij : Bijective genMap := by
  have hm := sub_finite (k:=ℚ) (Z:=I → Dual ℚ (C ℚ UV (Y ℚ))) (Mid ℚ UV (Y ℚ))
  have he : finrank ℚ Coefs = finrank ℚ Info := by
    rw [finrank_pi,addr_card,Subspace.dual_finrank_eq,mid_dim u_dim y_dim]
  exact ⟨gen_inj,(@LinearMap.injective_iff_surjective_of_finrank_eq_finrank ℚ
    Coefs _ _ _ Info _ _ _ _ he genMap).mp gen_inj⟩

end Ext12.Explicit.Grouped
