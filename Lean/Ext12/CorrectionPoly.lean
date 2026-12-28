module

public import Ext12.BlockRank

/-! Integral entries of eight times the cubic correction, using the
actual trace projector and both orders of its inputs. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Function Columns Five Module Digits MvPolynomial

abbrev Pair := Cols × Cols
abbrev Coeff := Pairing.Coeff ℚ (U ℚ) (Y ℚ)

def rawUnit (r : Co) : Trace.Raw ℚ :=
  Pairing.cell ℚ r.1 r.2.1 (unit ℚ r.2.2)

def rawInt (r : Co) (i j z : I) : ℤ :=
  if i = r.1 then (if j = r.2.1 then (if z = r.2.2 then 1 else 0) else 0) else 0

def scale8 (r z : Co) : ℤ :=
  let l (j : I) := ∑ i : I, rawInt r i j i
  let t (j : I) := ∑ i : I, rawInt r j i i
  8 * rawInt r z.1 z.2.1 z.2.2 -
    ((if z.2.2 = z.1 then 3*l z.2.1 - t z.2.1 else 0) +
    (if z.2.2 = z.2.1 then 3*t z.1 - l z.1 else 0))

theorem raw_cast (r : Co) (i j z : I) : (rawInt r i j z : ℚ) = rawUnit r i j z := by
  simp [rawInt,rawUnit,Pairing.cell_at,unit,Pi.single_apply]

theorem scale8_cast (r z : Co) : (scale8 r z : ℚ) =
    8 * Trace.project ℚ (rawUnit r) z.1 z.2.1 z.2.2 := by
  rw [Trace.project_formula]
  simp only [scale8,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,
    apply_ite (Int.cast (R:=ℚ)),Int.cast_zero,raw_cast,Pi.sub_apply,Trace.insertTr,
    LinearMap.coe_mk,AddHom.coe_mk,Trace.remove_fst,Trace.remove_snd,Trace.right,
    Trace.left,LinearMap.comp_apply,Trace.flip_apply]
  split_ifs <;> ring

set_option maxHeartbeats 1500000 in
theorem small_scale : ∀ r z : Co, (scale8 r z).natAbs ≤ 32 := by decide +kernel

theorem raw_expand (F : Trace.Raw ℚ) :
    ∑ z : Co, F z.1 z.2.1 z.2.2 • rawUnit z = F := by
  funext i j k
  simp [Fintype.sum_prod_type,rawUnit,Pairing.cell_at,unit,Finset.sum_apply,
    Pi.single_apply,mul_ite]

def flipCoord (z : Co) : Co := (z.2.1,z.1,z.2.2)
def xi (v : Pair) (y : Extras) (r : Co) :=
  idxXi v.1 v.2 y r.1 r.2.1 r.2.2

def partPoly (v : Pair) (y : Extras) (r : Co) : Poly :=
  ∑ z : Co, MvPolynomial.C (scale8 r z) * X (xi v y z)

def deltaPoly (v : Pair) (y : Extras) (r : Co) : Poly :=
  partPoly v y r + partPoly v.swap y (flipCoord r)

theorem part_good (v : Pair) (y : Extras) (r : Co) :
    Good (partPoly v y r) (Fintype.card Co * 32) := by
  refine good_sum fun z => ?_
  have h := scaled (scale8 r z) (variable_good (xi v y z))
  exact ⟨h.1,h.2.trans (by rw [mul_one]; exact small_scale ..)⟩

theorem delta_good (v : Pair) (y : Extras) (r : Co) :
    Good (deltaPoly v y r) (10^41) := by
  have h := good_add (part_good v y r) (part_good v.swap y (flipCoord r))
  exact ⟨h.1,h.2.trans (by simp [Co,I])⟩

def Matches (φ : Poly →+* ℚ) (H : Coeff) : Prop :=
  ∀ (v : Pair) (y : Extras) (r : Co), φ (X (xi v y r)) =
    H (vec v.1) (vec v.2) (Pi.single y 1) (rawUnit r)

theorem c_eval (φ : Poly →+* ℚ) (c : ℤ) : φ (MvPolynomial.C c) = (c : ℚ) := by
  simp

variable {φ : Poly →+* ℚ} {H : Coeff}

theorem part_eval (h : Matches φ H) (v : Pair) (y : Extras) (r : Co) :
    φ (partPoly v y r) = 8 * H (vec v.1) (vec v.2) (Pi.single y 1) (Trace.project ℚ (rawUnit r)) := by
  unfold Matches at h
  have he := raw_expand (Trace.project ℚ (rawUnit r))
  conv => rhs; rw [← he]
  simp only [partPoly,map_sum,map_mul,c_eval,h,scale8_cast,map_smul,smul_eq_mul,
    Finset.mul_sum,mul_assoc]

theorem delta_eval (h : Matches φ H) (v : Pair) (y : Extras) (r : Co) :
    φ (deltaPoly v y r) =
    8 * (Pairing.fromCoefficients H).f (vec v.1) (vec v.2) (Pi.single y 1) (rawUnit r) := by
  rw [deltaPoly,map_add,part_eval h,part_eval h,← mul_add]
  have hf : rawUnit (flipCoord r) = Trace.flip ℚ (rawUnit r) := (Pairing.cell_flip ..).symm
  rw [hf]
  rfl

end Ext12.Explicit
