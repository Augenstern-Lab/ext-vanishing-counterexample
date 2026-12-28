module

public import Ext12.BlockPoly

/-! Comparison with push3 of the rational table. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Function LinearMap Module Digits Five

theorem inj_of_family {X Z B : Type} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ X] [Fintype B]
    (L : X →ₗ[ℚ] Z) (v : B → X) (size : Fintype.card B = finrank ℚ X)
    (hi : LinearIndependent ℚ (L ∘ v)) : Injective L := by
  have h : Submodule.span ℚ (Set.range (L ∘ v)) ≤ range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact ⟨v b,rfl⟩
  have he := linearIndependent_iff_card_eq_finrank_span.mp hi
  rw [Set.finrank] at he
  have hl := Submodule.finrank_mono h
  have hr := L.finrank_range_add_finrank_ker
  exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

abbrev Bl := Params.Blocks3 ℚ Blocks Vars
abbrev Cub := ↥(Third ℚ (U ℚ) (Y ℚ))
abbrev Qv := Q (U ℚ) (Y ℚ)

def blockVec (x : Src) : Bl :=
  Pi.single x.2.1 (Pi.single x.2.2 (Pi.single x.1.1 (LinearMap.proj x.1.2)))

def extra (y : Extras) : Qv := (0,Pi.single y 1)

def obs (q : Qv) (r : Co) : Dual ℚ Cub where
  toFun z := z.val r.1 r.2.1 (coord ℚ (U ℚ) (Y ℚ) (unit ℚ r.2.2) q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_block (x : Src) (q : Qv) (r : Co) :
    obs q r (D.push3 (blockVec x)) = (factor x r : ℚ) * D.inc q x.1.1 x.1.2 := by
  change (D.push3 _).val _ _ _ = _
  rw [D.push3_entry]
  obtain ⟨⟨j,z⟩,h,l⟩ := x
  have single (a b : Bool) (i : Blocks) (v : Perazzo.T ℚ Vars) :
      blockVec ((j,z),h,l) a b i v =
        if a = h then (if b = l then (if i = j then v z else 0) else 0) else 0 := by
    by_cases ha : a = h <;> by_cases hb : b = l <;> by_cases hi : i = j <;>
      simp [blockVec,ha,hb,hi]
  simp only [single,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const_zero,Finset.sum_ite_irrel]
  simp [D,Params.coherent,line_eq,letter,factor,mul_assoc]

theorem inc_extra (j : Blocks) (y : Extras) (z : Atom64) :
    D.inc (extra y) j z = powers (idxY j y z) := by
  have he : D.inc (extra y) j = D.eta j (Pi.single y 1) := by simp [Params.inc,extra]
  rw [he]
  exact extra_entry powers j y z

def sampleY : Cub →ₗ[ℚ] (Test → ℚ) :=
  LinearMap.pi fun r => obs (extra r.1) r.2

theorem read_Y : sampleY ∘ (D.push3 ∘ blockVec) = (mat.map (point M)).col := by
  funext x r
  change obs (extra r.1) r.2 (D.push3 (blockVec x)) = point M (mat r x)
  rw [read_block,inc_extra,mat,Matrix.of_apply,map_mul,powers_eq]
  have hc (c : ℤ) : point M (MvPolynomial.C c) = (c : ℚ) := by
    simp [point]
  rw [hc]; rfl

theorem block_li : LinearIndependent ℚ (D.push3 ∘ blockVec) :=
  LinearIndependent.of_comp sampleY (by rw [read_Y]; exact fixed_cols)

theorem block_size : Fintype.card Src = finrank ℚ Bl := by
  rw [Five.size]
  simp [Bl,Params.Blocks3,finrank_pi_fintype,Subspace.dual_finrank_eq,
    Perazzo.atom_dimension (Fintype.card_fin 64)]

theorem fixed_push3 : Injective D.push3 :=
  inj_of_family _ _ block_size block_li

theorem fixed_ranks : D.Ranks := ranks fixed_quadratic fixed_push3

theorem first_exists :
    ∃ H : Pairing.Coeff ℚ (U ℚ) (Y ℚ), let B := Pairing.fromCoefficients H
      D.Vanishes B 1 ∧ (D.Vanishes B 2 ↔ finrank ℚ (D.TensorK B) ≤ 13297998) :=
  choose_correction fixed_quadratic fixed_push3

end Ext12.Explicit
