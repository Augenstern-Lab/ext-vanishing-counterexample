module

public import Ext12.Height
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Factorial.Basic

/-! A nonzero minor at another specialization cannot collapse at the
specified integer powers if its entries satisfy the uniform bounds. -/
@[expose] public noncomputable section
namespace Ext12.Digits
open Module Function MvPolynomial

theorem budget (n m : ℕ) (hn : n ≤ m) (hm : 0 < m) (hmax : m < 10^26) :
    n.factorial * (10^41)^n < 10^(80*m) := by
  calc
    _ ≤ (10^26)^n * (10^41)^n := Nat.mul_le_mul_right _
      ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (hn.trans hmax.le) n))
    _ = 10^(67*n) := by rw [← mul_pow,← pow_add,← pow_mul]
    _ < 10^(80*m) := Nat.pow_lt_pow_right (by decide) (by omega)

def point (m : ℕ) : Poly →+* ℚ :=
  (Int.castRingHom ℚ).comp (eval (param (2*m+1) (10^(80*m))))

theorem minor {I : Type} [Fintype I] [DecidableEq I] (p : Matrix I I Poly)
    {m : ℕ} (hn : Fintype.card I ≤ m) (hm : 0 < m) (hmax : m < 10^26)
    (hd : ∀ i j, (p i j).totalDegree ≤ 2) (hc : ∀ i j, mass (p i j) ≤ 10^41) :
    (p.map (point m)).det ≠ 0 ↔ p.det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  refine ⟨fun h he => h (he ▸ map_zero _),fun hp => ?_⟩
  have hdeg := degree_det p hd
  have hmass := (mass_det p hc).trans_lt (budget _ _ hn hm hmax)
  apply Int.cast_ne_zero.mpr
  apply nonzero hp (by omega) (Nat.pow_pos (by decide))
  intro d hd'
  exact (Finset.single_le_sum (f:=fun t => (p.det.coeff t).natAbs)
    (fun _ _ => Nat.zero_le _) hd').trans_lt hmass

theorem select {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype I]
    (v : I → V) {r : ℕ} (h : finrank K (Submodule.span K (Set.range v)) = r) :
    ∃ a : Fin r → I, Submodule.span K (Set.range (v ∘ a)) = Submodule.span K (Set.range v) := by
  classical
  obtain ⟨T,f,hf,hs,hi⟩ := exists_linearIndependent' K v
  let _ := Fintype.ofInjective f hf
  have he := linearIndependent_iff_card_eq_finrank_span.mp hi
  rw [Set.finrank,hs,h] at he
  let e := (Fintype.equivFinOfCardEq he).symm
  refine ⟨f ∘ e,?_⟩
  rw [← Function.comp_assoc,e.surjective.range_comp,hs]

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

theorem rank_witness (p : Matrix I J K) :
    ∃ (a : Fin p.rank → I) (b : Fin p.rank → J), (p.submatrix a b).det ≠ 0 := by
  obtain ⟨b,hb⟩ := select p.col p.finrank_span_range_col
  let t := p.submatrix id b
  have ht : t.rank = p.rank := by
    rw [← t.finrank_span_range_col]
    change finrank K (Submodule.span K (Set.range (p.col ∘ b))) = _
    rw [hb,p.finrank_span_range_col]
  obtain ⟨a,ha⟩ := select t.row (t.finrank_span_range_row.trans ht)
  have hw : (p.submatrix a b).rank = Fintype.card (Fin p.rank) := by
    rw [Fintype.card_fin,← Matrix.finrank_span_range_row]
    change finrank K (Submodule.span K (Set.range (t.row ∘ a))) = _
    rw [ha,t.finrank_span_range_row,ht]
  exact ⟨a,b,((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hw))).ne_zero⟩

theorem rank_transfer (p : Matrix I J Poly) (f : Poly →+* K)
    {m : ℕ} (hn : (p.map f).rank ≤ m) (hm : 0 < m) (hmax : m < 10^26)
    (hd : ∀ i j, (p i j).totalDegree ≤ 2) (hc : ∀ i j, mass (p i j) ≤ 10^41) :
    (p.map f).rank ≤ (p.map (point m)).rank := by
  obtain ⟨a,b,h⟩ := rank_witness (p.map f)
  rw [Matrix.submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det] at h
  have hi : (p.submatrix a b).det ≠ 0 := fun he => h (by rw [he,map_zero])
  have ht := (minor (p.submatrix a b) ((Fintype.card_fin _).le.trans hn) hm hmax
    (fun i j => hd (a i) (b j)) (fun i j => hc (a i) (b j))).mpr hi
  rw [← Matrix.submatrix_map] at ht
  have he := Matrix.rank_of_det_ne_zero ht
  rw [Fintype.card_fin] at he
  exact he.ge.trans ((p.map (point m)).rank_submatrix_le a b)

end Ext12.Digits
