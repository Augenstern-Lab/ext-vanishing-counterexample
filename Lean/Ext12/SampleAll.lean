module

public import Ext12.Alter

/-! Testing the leading two layers on all coordinate cells. Including
redundant rows avoids choosing a basis of the third layer quotient. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Five Digits Function Module LinearMap
open scoped TensorProduct

abbrev Qidx := (I × Cols) ⊕ Extras
abbrev Sink := Out ⊕ Qidx × Co
abbrev Source := Pair ⊕ Src
abbrev LeftSide := ((U ℚ ⊗[ℚ] U ℚ) × Bl)
abbrev RightSide := Corners ℚ Blocks Vars × Cub

def qpoint : Qidx → Qv
  | .inl (i,v) => col ℚ (Y ℚ) i (vec v)
  | .inr y => extra y

theorem qdetect (f : Dual ℚ Qv) (hz : ∀ i, f (qpoint i) = 0) (q : Qv) : f q = 0 := by
  let k : Y ℚ →ₗ[ℚ] Qv := LinearMap.inr ℚ _ _
  have he : (∑ i, col ℚ (Y ℚ) i (q.1 i)) + k q.2 = q := by
    apply Prod.ext
    · funext i
      simp [k,col,Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    · simp [k,col,Prod.snd_sum]
  have hu (i : I) (v : U ℚ) : f (col ℚ (Y ℚ) i v) = 0 := by
    let g := f.comp (col ℚ (Y ℚ) i)
    have h (j : Cols) : g (Pi.single j 1) = 0 := hz (.inl (i,j))
    change g v = 0
    rw [expansion]
    simp [h]
  have hy (y : Y ℚ) : f (k y) = 0 := by
    have h (j : Extras) : (f.comp k) (Pi.single j 1) = 0 := hz (.inr j)
    change (f.comp k) y = 0
    rw [expansion]
    simp only [h,zero_mul,Finset.sum_const_zero]
  rw [← he,map_add,map_sum]
  simp only [hu,hy,Finset.sum_const_zero,add_zero]

theorem obs_zero (z : Cub) (hz : ∀ q r, obs (qpoint q) r z = 0) : z = 0 := by
  apply Subtype.ext
  funext i j
  apply LinearMap.ext
  intro c
  obtain ⟨v,rfl⟩ := (range (diag ℚ (U ℚ) (Y ℚ))).mkQ_surjective c
  change z.val i j ((range _).mkQ v) = 0
  have he : ∑ a : I, coord ℚ (U ℚ) (Y ℚ) (unit ℚ a) (v a) =
      (range (diag ℚ (U ℚ) (Y ℚ))).mkQ v := by
    simp only [coord_apply,← map_sum,row_decomp]
  rw [← he,map_sum]
  exact Finset.sum_eq_zero fun a _ => qdetect
    ((z.val i j).comp (coord ℚ (U ℚ) (Y ℚ) (unit ℚ a))) (fun q => hz q (i,j,a)) _

def measurements : RightSide →ₗ[ℚ] (Sink → ℚ) where
  toFun z s := match s with
    | .inl (j,h,l,p) => z.1 h l j p
    | .inr (q,r) => 8 * obs (qpoint q) r z.2
  map_add' z w := by
    funext s
    rcases s with ⟨j,h,l,p⟩|⟨q,r⟩
    · rfl
    · exact (congrArg ((8 : ℚ) * ·) (map_add (obs (qpoint q) r) z.2 w.2)).trans (mul_add ..)
  map_smul' c z := by
    funext s
    rcases s with ⟨j,h,l,p⟩|⟨q,r⟩
    · rfl
    · exact (congrArg ((8 : ℚ) * ·) (map_smul (obs (qpoint q) r) c z.2)).trans (mul_left_comm ..)

theorem measurements_inj : Injective measurements := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply Prod.ext
  · funext h l j p
    exact congrFun hz (.inl (j,h,l,p))
  · apply obs_zero
    intro q r
    have he : 8 * obs (qpoint q) r z.2 = 0 := congrFun hz (.inr (q,r))
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)

def blockBasis : Basis Src ℚ Bl := basisOfLinearIndependentOfCardEqFinrank
  (LinearIndependent.of_comp D.push3 block_li) block_size

def std : Basis Source ℚ LeftSide :=
  ((Pi.basisFun ℚ Cols).tensorProduct (Pi.basisFun ℚ Cols)).prod blockBasis

theorem std_pair (v : Pair) : std (.inl v) = (vec v.1 ⊗ₜ[ℚ] vec v.2,0) := by
  obtain ⟨v,w⟩ := v
  simp [std,vec]

theorem std_block (x : Src) : std (.inr x) = (0,blockVec x) := by
  simp [std,blockBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

theorem source_size : Fintype.card Source = 13297977 := by
  rw [← finrank_eq_card_basis std]
  exact Params.source_size u_dim (Fintype.card_fin _) (Fintype.card_fin _)

end Ext12.Explicit
