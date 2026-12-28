module

public import Ext12.EntryBounds
public import Ext12.Square

/-! The exact ordered quadratic product over ℚ is surjective for the
prescribed powers, by a comparison with independent indeterminates. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Digits Incidence MvPolynomial Function Columns Module LinearMap
open scoped TensorProduct

abbrev Generic := FractionRing (MvPolynomial ℕ ℚ)

def gen (i : ℕ) : Generic := algebraMap (MvPolynomial ℕ ℚ) Generic (X i)
def genericPoint : Poly →+* Generic := eval₂Hom (Int.castRingHom _) gen

theorem gen_independent : AlgebraicIndependent ℚ gen :=
  (MvPolynomial.algebraicIndependent_X ℕ ℚ).map'
    (f:=IsScalarTower.toAlgHom ℚ (MvPolynomial ℕ ℚ) Generic)
    (IsFractionRing.injective (MvPolynomial ℕ ℚ) Generic)

theorem independent_sample : AlgebraicIndependent ℚ (uncurry (sample genericPoint)) := by
  have h : uncurry (sample genericPoint) = gen ∘ uncurry index := by
    funext z
    exact MvPolynomial.eval₂Hom_X' _ _ _
  rw [h]
  exact gen_independent.comp _ index_distinct

theorem generic_full : (prodMat.map genericPoint).rank = Fintype.card Out := by
  have he : Submodule.span Generic (Set.range (prodMat.map genericPoint).col) = ⊤ := by
    rw [show (prodMat.map genericPoint).col =
      (fun v => quadratic (sample genericPoint v.1) (sample genericPoint v.2))
      from funext (col_formula genericPoint)]
    exact quadratic_span_63 independent_sample (Fintype.card_fin _) (Fintype.card_fin _)
      (Fintype.card_fin _)
  rw [← Matrix.finrank_span_range_col,he,finrank_top,finrank_pi]

theorem powers_eq (i : ℕ) : point M (X i) = powers i := by
  rw [point,RingHom.comp_apply,MvPolynomial.eval_X,Int.coe_castRingHom]
  unfold param powers
  rw [Int.cast_pow,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]

theorem powers_full : (prodMat.map (point M)).rank = Fintype.card Out := by
  have hm : (prodMat.map genericPoint).rank ≤ M := by
    refine (Matrix.rank_le_card_width _).trans ?_
    rw [Fintype.card_prod,Fintype.card_fin]
    decide
  have h := rank_transfer prodMat genericPoint hm (by decide) (by decide)
    (fun i j => (bounds i j).1) (fun i j => (bounds i j).2)
  rw [generic_full] at h
  exact le_antisymm (Matrix.rank_le_card_height _) h

def vec (v : Cols) : U ℚ := Pi.single v 1

theorem col_input (v : Cols) : sample (point M) v = D.input (vec v) := by
  funext a
  obtain ⟨j,h,r⟩ := a
  exact (powers_eq _).trans (input_entry powers j h v r).symm

theorem fixed_quadratic : Surjective D.m₂ := by
  let B := prodMat.map (point M)
  have h : Submodule.span ℚ (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [B.finrank_span_range_col,finrank_pi]
    exact powers_full
  have hl : Submodule.span ℚ (Set.range B.col) ≤
      (range D.m₂).comap (pack ℚ Blocks Vars) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change pack ℚ Blocks Vars ((prodMat.map (point M)).col v) ∈ range D.m₂
    rw [col_formula,col_input,col_input,D.pack_eq]
    exact ⟨_,rfl⟩
  intro z
  obtain ⟨x,rfl⟩ := pack_surjective z
  rw [h] at hl
  exact hl (show x ∈ (⊤ : Submodule ℚ (Out → ℚ)) from Submodule.mem_top)

theorem fixed_nullity : finrank ℚ (ker D.m₂) = 702009 :=
  D.m₂_nullity u_dim (Fintype.card_fin _) (Fintype.card_fin _) fixed_quadratic

theorem fixed_signs : finrank ℚ (Correction.plus (k:=ℚ) (V:=↥(ker D.m₂)) D.kerFlip) = 89586 ∧
    finrank ℚ (Correction.minus (k:=ℚ) (V:=↥(ker D.m₂)) D.kerFlip) = 612423 :=
  D.kerFlip_signs u_dim (Fintype.card_fin _) (Fintype.card_fin _) fixed_quadratic

end Ext12.Explicit
