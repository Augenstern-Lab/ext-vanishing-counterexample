module

public import Ext12.FourthCode

/-! Individual cells of a recorded input and the evaluation homomorphism
that varies only the two columns in each block. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Five Digits Module Function LinearMap MvPolynomial

def pulse (r : Grouped.Addr) : Coefs := Pi.single r 1

theorem pulseU (u : In) (v : Cols) (r : Fin 21) (j : Blocks) (h : Bool) :
    record u (pulse (.inl (v,r))) j h =
      ∑ l, entry j h l (Grid.Two.row r) • u j l (vec v) := by
  have hy : readY (pulse (.inl (v,r))) = 0 := by
    funext y i; simp [readY,pulse]
  have he (l) : left (pulse (.inl (v,r))) j h l =
      entry j h l (Grid.Two.row r) • vec v := by
    funext w
    by_cases hw : w = v
    · subst w
      simp [left,Two.paint,readU,pulse,vec,Pi.single_apply,ite_mul]
    · simp [left,Two.paint,readU,pulse,vec,hw]
  rw [record_apply,right_zero _ hy]
  simp only [he,map_smul,Pi.zero_apply,add_zero]

theorem pulseY (u : In) (y : Extras) (r : One.Ix) (j : Blocks) (h : Bool) :
    record u (pulse (.inr (y,r))) j h =
      (e j h r.val.1 * a j r.val.2) • D.eta j (Pi.single y 1) := by
  have hl (v) : readU (pulse (.inr (y,r))) v = 0 := by
    funext i; simp [readU,pulse]
  have hh (l) : left (pulse (.inr (y,r))) j h l = 0 := by
    funext v; simp [left,hl]
  rw [record_apply]
  simp only [hh,map_zero,Finset.sum_const_zero,zero_add,right]
  rw [Fintype.sum_eq_single y]
  · simp [One.eval,readY,pulse,Pi.single_apply,ite_mul]
  · intro z hz
    simp [One.eval,readY,pulse,hz]

def paramsAt (u : In) (p : Cols × Inp) := u p.2.1 p.2.2.1 (vec p.1) p.2.2.2

def setU (u : In) : Poly →+* ℚ :=
  eval₂Hom (Int.castRingHom _) (Function.extend (uncurry index) (paramsAt u) powers)

theorem disjoint (j : Blocks) (y : Extras) (r : Atom64) :
    idxY j y r ∉ Set.range (uncurry index) := by
  rintro ⟨⟨v,l,h,z⟩,he⟩
  have hh : h.toNat < 2 := by cases h <;> decide
  have hz := pos_lt z
  change idxU l v h z = idxY j y r at he
  unfold idxU idxY nu at he
  omega

theorem setU_rule (u : In) : Explicit.Tests.Witness u (setU u) Explicit.Tests.eta where
  hy j y z := by
    rw [setU,eval₂Hom_X',Function.extend_apply' _ _ _ (disjoint j y z),← powers_eq]
    exact Explicit.Tests.powers_witness.hy j y z
  hu j v h z := by
    change setU u (X (uncurry index (v,j,h,z))) = _
    rw [setU,eval₂Hom_X',index_distinct.extend_apply]
    rfl

end Ext12.Explicit.Grouped
