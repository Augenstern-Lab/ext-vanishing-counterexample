module

public import Ext12.SampleAll

/-! One integral polynomial matrix realizes the first two output
coordinates. The extra rows for the cubic layer are scaled by eight. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Five Digits Function Module LinearMap MvPolynomial Grid.Two
open scoped TensorProduct

def incPoly (j : Blocks) (z : Atom64) : Qidx → Poly
  | .inl (i,v) =>
    MvPolynomial.C (ell j false i) * X (idxU j v false z) +
    MvPolynomial.C (ell j true i) * X (idxU j v true z)
  | .inr y => X (idxY j y z)

theorem inc_good (j : Blocks) (z : Atom64) (q : Qidx) :
    Good (incPoly j z q) (2*10^9) := by
  rcases q with ⟨i,v⟩|y
  · have h := good_add (scaled (ell j false i) (variable_good (idxU j v false z)))
      (scaled (ell j true i) (variable_good (idxU j v true z)))
    exact ⟨h.1,h.2.trans (by
      rw [mul_one,mul_one,two_mul]
      exact Nat.add_le_add (line_size ..) (line_size ..))⟩
  · have h := variable_good (idxY j y z)
    exact ⟨h.1,h.2.trans (by decide)⟩

theorem inc_eval {φ : Poly →+* ℚ} (h : SameStart φ) (j : Blocks) (z : Atom64) (q : Qidx) :
    φ (incPoly j z q) = D.inc (qpoint q) j z := by
  rcases q with ⟨i,v⟩|y
  · rw [incPoly,map_add,map_mul,map_mul,c_eval,c_eval,h _ (input_range ..),
      h _ (input_range ..),qpoint,D.decompose_col]
    simp only [D,vec,line_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,input_entry]
  · rw [incPoly,h _ (extra_range ..),qpoint,inc_extra]

def rightPoly (q : Qidx) (r : Co) (x : Src) : Poly :=
  MvPolynomial.C 8 * (MvPolynomial.C (factor x r) * incPoly x.1.1 x.1.2 q)

theorem right_good (q : Qidx) (r : Co) (x : Src) :
    Good (rightPoly q r x) (10^41) := by
  have h := scaled 8 (scaled (factor x r) (inc_good x.1.1 x.1.2 q))
  refine ⟨h.1,h.2.trans ?_⟩
  have he := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (2*10^9) (factor_size x r))
  exact he.trans (by decide)

def leadPoly : Matrix Sink Source Poly := Matrix.of fun r v =>
  match r, v with
  | .inl o, .inl s => prodMat o s
  | .inl _, .inr _ => 0
  | .inr (.inl _,_), .inl _ => 0
  | .inr (.inr y,z), .inl s => deltaPoly s y z
  | .inr (q,z), .inr x => rightPoly q z x

theorem lead_good (i : Sink) (j : Source) : Good (leadPoly i j) (10^41) := by
  have hb : Good 0 (10^41) := ⟨blank.1,blank.2.trans (by decide)⟩
  rcases i with o|⟨q,z⟩ <;> rcases j with v|x
  · exact bounds o v
  · exact hb
  · rcases q with p|y
    · exact hb
    · exact delta_good v y z
  · cases q <;> exact right_good ..

theorem right_eval {φ : Poly →+* ℚ} (h : SameStart φ) (q : Qidx) (r : Co) (x : Src) :
    φ (rightPoly q r x) = 8 * obs (qpoint q) r (D.push3 (blockVec x)) := by
  rw [rightPoly,map_mul,map_mul,c_eval,c_eval,inc_eval h,read_block,Int.cast_ofNat]

abbrev Corr := Pairing ℚ (U ℚ) (Y ℚ)

theorem left_low {φ : Poly →+* ℚ} (h : SameStart φ) (v : Pair) (o : Out) :
    φ (prodMat o v) = (D.m₂ (vec v.1 ⊗ₜ[ℚ] vec v.2)) o.2.1 o.2.2.1 o.1 o.2.2.2 := by
  have hh := col_formula φ v
  rw [sample_same h,sample_same h] at hh
  have he := congrArg (pack ℚ Blocks Vars) hh
  rw [D.pack_eq] at he
  exact congrArg (fun p : Corners ℚ Blocks Vars => p o.2.1 o.2.2.1 o.1 o.2.2.2) he

theorem left_high (B : Corr) (v : Pair) (q : Qidx) (r : Co) :
    obs (qpoint q) r (D.cproj B (D.piR B (D.tensors B (vec v.1 ⊗ₜ[ℚ] vec v.2)))) =
      B.f (vec v.1) (vec v.2) (qpoint q).2 (rawUnit r) := by
  simp only [obs,LinearMap.coe_mk,AddHom.coe_mk]
  rw [D.seed₃]
  exact B.correction_entry D _ _ _ _ _ _

theorem pair_eval {φ : Poly →+* ℚ} {H : Coeff} (h : SameStart φ) (hh : Matches φ H)
    (v : Pair) (r : Sink) : φ (leadPoly r (.inl v)) =
    measurements (D.leading (Pairing.fromCoefficients H) (std (.inl v))) r := by
  rw [std_pair,D.lead_pair,map_zero,add_zero]
  rcases r with o|⟨q,z⟩
  · exact left_low h v o
  · change _ = 8 * obs (qpoint q) z _
    rw [left_high]
    rcases q with p|y
    · change φ 0 = 8 * (Pairing.fromCoefficients H).f _ _ 0 _
      rw [map_zero,map_zero,LinearMap.zero_apply,mul_zero]
    · exact delta_eval hh v y z

theorem block_eval {φ : Poly →+* ℚ} (h : SameStart φ) (B : Corr)
    (x : Src) (r : Sink) : φ (leadPoly r (.inr x)) =
    measurements (D.leading B (std (.inr x))) r := by
  rw [std_block,D.lead_pair,map_zero,map_zero,map_zero,map_zero,zero_add]
  rcases r with o|⟨q,z⟩
  · exact map_zero φ
  · cases q <;> exact right_eval h _ z x

theorem lead_eval {φ : Poly →+* ℚ} {H : Coeff} (h : SameStart φ) (hh : Matches φ H) :
    (leadPoly.map φ).col =
      measurements ∘ (D.leading (Pairing.fromCoefficients H) ∘ std) := by
  funext v r
  rcases v with v|v
  · exact pair_eval h hh v r
  · exact block_eval h _ v r

end Ext12.Explicit
