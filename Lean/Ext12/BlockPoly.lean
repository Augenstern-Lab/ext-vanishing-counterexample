module

public import Ext12.Allocate

/-! Polynomial matrix for the restriction to the extra coordinates.
Full column rank survives the prescribed integral specialization. -/
@[expose] public noncomputable section
namespace Ext12.Digits
open Function MvPolynomial

theorem scaled {p : Poly} {n : ℕ} (c : ℤ) (hp : Good p n) : Good (C c * p) (c.natAbs * n) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hp.1),(mass_mul _ _).trans ?_⟩
  have hc : mass (C c) = c.natAbs := mass_mono 0 c
  exact Nat.mul_le_mul hc.le hp.2

theorem variable_good (i : ℕ) : Good (X i) 1 :=
  ⟨by simp,(var_mass i).le⟩

theorem transfer_cols {I J : Type} [Fintype I] [Fintype J]
    (p : Matrix I J Poly) (f : Poly →+* ℚ) {m : ℕ}
    (hn : Fintype.card J ≤ m) (hm : 0 < m) (hmax : m < 10^26)
    (good : ∀ i j, Good (p i j) (10^41)) (hi : LinearIndependent ℚ (p.map f).col) :
    LinearIndependent ℚ (p.map (point m)).col := by
  have h := rank_transfer p f ((Matrix.rank_le_card_width _).trans hn) hm hmax
    (fun i j => (good i j).1) (fun i j => (good i j).2)
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Matrix.finrank_span_range_col] at hi ⊢
  exact le_antisymm (hi.le.trans h) (Matrix.rank_le_card_width _)

end Ext12.Digits
namespace Ext12.Explicit.Five
open Columns Grid.Two Function Digits MvPolynomial

def factor (x : Src) (r : Co) :=
  ell x.1.1 x.2.1 r.1 * ell x.1.1 x.2.2 r.2.1 * alpha x.1.1 r.2.2

theorem cast_factor (x : Src) (r : Co) : (factor x r : ℚ) = entry x.1.1 x.2.1 x.2.2 r := by
  simp only [factor,entry,e,a,Int.cast_mul]

theorem label_size : ∀ (j : Blocks) (i : I), (alpha j i).natAbs ≤ 10^9 := by decide +kernel
theorem line_size : ∀ (j : Blocks) (b : Bool) (i : I), (ell j b i).natAbs ≤ 10^9 := by decide +kernel

theorem factor_size (x : Src) (r : Co) : (factor x r).natAbs ≤ 10^27 := by
  rw [factor,Int.natAbs_mul,Int.natAbs_mul]
  change _ ≤ 10^9 * 10^9 * 10^9
  exact Nat.mul_le_mul (Nat.mul_le_mul (line_size ..) (line_size ..)) (label_size ..)

def addrY (p : Extras × Addr) := idxY p.2.1 p.1 p.2.2

theorem injY : Injective addrY := by
  rintro ⟨x,j,a⟩ ⟨y,l,b⟩ h
  have ha := pos_lt a
  have hb := pos_lt b
  simp only [addrY,idxY] at h
  have e1 : x.val = y.val := by omega
  have e2 : j.val = l.val := by omega
  have e3 : Explicit.pos a = Explicit.pos b := by omega
  exact Prod.ext (Fin.ext e1) (Prod.ext (Fin.ext e2) (pos_injective e3))

def mat : Matrix Test Src Poly := Matrix.of fun r x =>
  MvPolynomial.C (factor x r.2) * X (addrY (r.1,x.1))

theorem mat_good (r : Test) (x : Src) : Good (mat r x) (10^41) := by
  have h := scaled (factor x r.2) (variable_good (addrY (r.1,x.1)))
  exact ⟨h.1,h.2.trans (by rw [mul_one]; exact (factor_size ..).trans (by decide))⟩

def vals (p : Extras × Addr) : ℚ := if assign p.2 = p.1 then 1 else 0

def alt : Poly →+* ℚ := eval₂Hom (Int.castRingHom _) (Function.extend addrY vals 0)

theorem eval_alt (r : Test) (x : Src) : alt (mat r x) = sparse r x := by
  simp only [mat,Matrix.of_apply,alt,map_mul,eval₂Hom_C,eval₂Hom_X',Int.coe_castRingHom,
    cast_factor,injY.extend_apply,vals,sparse]

theorem sparse_full : LinearIndependent ℚ (mat.map alt).col := by
  apply Fintype.linearIndependent_iff.mpr
  intro v hv
  apply sparse_kernel v
  intro r
  have h := congrFun hv r
  simpa only [Matrix.col_apply,Matrix.map_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    eval_alt,Pi.zero_apply,mul_comm] using h

theorem size : Fintype.card Src = 11547648 := by
  simp only [Src,Addr,Atom64,Fintype.card_prod,Fintype.card_bool,atom_card,Fintype.card_fin]

theorem fixed_cols : LinearIndependent ℚ (mat.map (point M)).col :=
  transfer_cols mat alt (by rw [size]; decide) (by decide) (by decide) mat_good sparse_full

end Ext12.Explicit.Five
