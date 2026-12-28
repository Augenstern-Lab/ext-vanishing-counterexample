module

public import Ext12.FourPoint
public import Ext12.SampleRange

/-! Coordinates not used by the grouped columns give an injective
evaluation even after omitting every block in any one group. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Five Digits Function MvPolynomial

abbrev G := Fin 7
abbrev Free := Fin 43114
abbrev Keep := Fin 54
abbrev Res := (Bool × Cols) ⊕ Free
abbrev Cell := Extras × One.Ix
abbrev Tests := Keep × Free × Bool

def layout : Res ≃ Sym Vars 3 :=
  Fintype.equivOfCardEq (by
    simp only [Res,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      Sym.card_sym_eq_choose]
    decide)

def reserved (h : Bool) (v : Cols) : Atom64 := .inr (layout (.inl (h,v)))
def free (r : Free) : Atom64 := .inr (layout (.inr r))

theorem free_inj : Injective free :=
  Sum.inr_injective.comp (layout.injective.comp Sum.inr_injective)

def grp (j : Blocks) : G := ⟨j.val / 9,by omega⟩

def keep (t : G) (n : Keep) : Blocks :=
  ⟨if n.val < t.val*9 then n.val else n.val+9,by split <;> omega⟩

theorem out (t : G) (n : Keep) : grp (keep t n) ≠ t := by
  intro h
  have he := congrArg Fin.val h
  simp only [keep,grp] at he
  split at he <;> omega

theorem keep_inj (t : G) : Injective (keep t) := by
  intro a b h
  have he := congrArg Fin.val h
  simp only [keep] at he
  apply Fin.ext
  split_ifs at he <;> omega

def route (y : Extras) (i : Fin 4) : Keep :=
  ⟨(4*y.val + i.val) % 54,Nat.mod_lt _ (by decide)⟩

def socket (y : Extras) (i : Fin 4) : Free :=
  ⟨(4*y.val + i.val) / 54,by omega⟩

theorem route_inj (y : Extras) : Injective (route y) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [route] at he
  apply Fin.ext
  omega

theorem identify {y z : Extras} {i l : Fin 4}
    (h : route y i = route z l) (hs : socket y i = socket z l) : y = z := by
  have e := congrArg Fin.val h
  have f := congrArg Fin.val hs
  simp only [route,socket] at e f
  apply Fin.ext
  omega

def placeY (t : G) (r : Tests) (y : Extras) :=
  idxY (keep t r.1) y (free r.2.1)

def coeff (j : Blocks) (h : Bool) (c : One.Ix) :=
  Grid.Two.ell j h c.val.1 * Grid.Two.alpha j c.val.2

def poly (t : G) : Matrix Tests Cell Poly := Matrix.of fun r c =>
  MvPolynomial.C (coeff (keep t r.1) r.2.2 c.2) * X (placeY t r c.1)

theorem coeff_bound (j : Blocks) (h : Bool) (c : One.Ix) :
    (coeff j h c).natAbs ≤ 10^18 := by
  rw [coeff,Int.natAbs_mul]
  change _ ≤ 10^9 * 10^9
  exact Nat.mul_le_mul (line_size ..) (label_size ..)

theorem good (t : G) (r : Tests) (c : Cell) : Good (poly t r c) (10^41) := by
  have h := scaled (coeff (keep t r.1) r.2.2 c.2) (variable_good (placeY t r c.1))
  exact ⟨h.1,h.2.trans (by rw [mul_one]; exact (coeff_bound ..).trans (by decide))⟩

abbrev Pos := Keep × Free × Extras
def adr (t : G) (x : Pos) := idxY (keep t x.1) x.2.2 (free x.2.1)

theorem adr_inj (t : G) : Injective (adr t) := by
  rintro ⟨a,i,y⟩ ⟨b,l,z⟩ h
  have he : (y,keep t a,free i) = (z,keep t b,free l) := injY h
  simp only [Prod.mk.injEq] at he
  exact Prod.ext (keep_inj _ he.2.1) (Prod.ext (free_inj he.2.2) he.1)

def marker (x : Pos) : ℚ := if ∃ i, route x.2.2 i = x.1 ∧ socket x.2.2 i = x.2.1 then 1 else 0

def trial (t : G) : Poly →+* ℚ :=
  eval₂Hom (Int.castRingHom _) (Function.extend (adr t) marker 0)

theorem marked (t : G) (y z : Extras) (i : Fin 4) (h : Bool) :
    trial t (X (placeY t (route y i,socket y i,h) z)) = if z = y then 1 else 0 := by
  change trial t (X (adr t (route y i,socket y i,z))) = _
  rw [trial,eval₂Hom_X',(adr_inj t).extend_apply,marker]
  by_cases he : z = y
  · rw [he,ite_eq_left (show ∃ l, route y l = route y i ∧ socket y l = socket y i
      from ⟨i,rfl,rfl⟩),ite_eq_left rfl]
  · rw [ite_eq_right (show ¬∃ l, route z l = route y i ∧ socket z l = socket y i by
      rintro ⟨l,h₁,h₂⟩; exact he (identify h₁ h₂)),ite_eq_right he]

theorem test_li (t : G) (φ : Poly →+* ℚ)
    (hm : ∀ (y z : Extras) (i : Fin 4) (h : Bool),
    φ (X (placeY t (route y i,socket y i,h) z)) = if z = y then 1 else 0) :
    LinearIndependent ℚ ((poly t).map φ).col := by
  apply Fintype.linearIndependent_iff.mpr
  intro x hx
  rintro ⟨y,z⟩
  suffices (fun l => x (y,l)) = (0 : One.Code) from congrFun this z
  apply One.detect _ (keep t ∘ route y) ((keep_inj t).comp (route_inj y))
  intro i b
  have hz := congrFun hx (route y i,socket y i,b)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,Matrix.map_apply,
    poly,Matrix.of_apply,map_mul,c_eval,hm,Pi.zero_apply,Fintype.sum_prod_type] at hz
  rw [Fintype.sum_eq_single y] at hz
  · simpa only [coeff,Int.cast_mul,ite_true,mul_one,One.eval,e,a,Function.comp_apply,
      mul_assoc] using hz
  · intro s hs; simp [hs]

theorem trial_li (t : G) : LinearIndependent ℚ ((poly t).map (trial t)).col :=
  test_li t _ (marked t)

theorem cell_size : Fintype.card Cell = 579915 * 8 := by
  simp only [Cell,Fintype.card_prod,Fintype.card_fin,One.ix_card]

theorem fixed_li (t : G) : LinearIndependent ℚ ((poly t).map (point M)).col :=
  transfer_cols _ (trial t) (cell_size.le.trans (by decide))
    (by decide) (by decide) (good t) (trial_li t)

theorem general_delete (t : G) (φ : Poly →+* ℚ) (val : ℕ → ℚ)
    (hhφ : ∀ i, φ (X i) = val i) (li : LinearIndependent ℚ ((poly t).map φ).col)
    (x : Extras → One.Code)
    (hz : ∀ j, grp j ≠ t → ∀ b (l : Free),
      ∑ y, One.eval (x y) j b * val (idxY j y (free l)) = 0) : x = 0 := by
  let v := fun c : Cell => x c.1 c.2
  have he : ∑ c, v c • ((poly t).map φ).col c = 0 := by
    funext r
    obtain ⟨j,l,b⟩ := r
    have hh := hz (keep t j) (out t j) b l
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,Matrix.map_apply,
      poly,Matrix.of_apply,map_mul,c_eval,hhφ,Pi.zero_apply,Fintype.sum_prod_type,v,
      placeY,coeff]
    simpa only [One.eval,Finset.sum_mul,mul_assoc,e,a] using hh
  funext y i
  exact Fintype.linearIndependent_iff.mp li v he (y,i)

theorem delete_detect (t : G) (x : Extras → One.Code)
    (hz : ∀ j, grp j ≠ t → ∀ b (l : Free),
      ∑ y, One.eval (x y) j b * powers (idxY j y (free l)) = 0) : x = 0 :=
  general_delete t _ _ powers_eq (fixed_li t) x hz

end Ext12.Explicit.Grouped
