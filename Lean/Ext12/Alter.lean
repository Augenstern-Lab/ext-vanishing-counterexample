module

public import Ext12.CorrectionPoly

/-! Specializing the third parameter interval independently of the
two blocks of column data. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Five Digits MvPolynomial Function

abbrev Place := Pair × Extras × Co
def place (r : Place) := xi r.1 r.2.1 r.2.2

theorem place_inj : Injective place := by
  rintro ⟨⟨v,w⟩,x,i,j,t⟩ ⟨⟨v',w'⟩,x',i',j',t'⟩ h
  simp only [place,xi,idxXi] at h
  have hv : v.val = v'.val := by omega
  have hw : w.val = w'.val := by omega
  have hx : x.val = x'.val := by omega
  have hi : i.val = i'.val := by omega
  have hj : j.val = j'.val := by omega
  have ht : t.val = t'.val := by omega
  rw [Fin.ext hv,Fin.ext hw,Fin.ext hx,Fin.ext hi,Fin.ext hj,Fin.ext ht]

theorem input_range (j : Blocks) (v : Cols) (h : Bool) (r : Atom64) :
    idxU j v h r < nu + ny := by
  have := pos_lt r
  have hh : h.toNat < 2 := by cases h <;> decide
  unfold idxU nu ny
  omega

theorem extra_range (j : Blocks) (y : Extras) (r : Atom64) :
    idxY j y r < nu + ny := by
  have := pos_lt r
  unfold idxY ny
  omega

theorem last_range (r : Place) : nu + ny ≤ place r := by
  unfold place xi idxXi
  omega

def SameStart (φ : Poly →+* ℚ) := ∀ i, i < nu + ny → φ (X i) = powers i

def given (H : Coeff) (r : Place) : ℚ :=
  H (vec r.1.1) (vec r.1.2) (Pi.single r.2.1 1) (rawUnit r.2.2)

def altered (H : Coeff) : Poly →+* ℚ :=
  eval₂Hom (Int.castRingHom _) (fun i => if i < nu + ny then powers i
    else Function.extend place (given H) 0 i)

theorem same_start (H : Coeff) : SameStart (altered H) := by
  intro i hi
  rw [altered,eval₂Hom_X',ite_eq_left hi]

theorem alt_matches (H : Coeff) : Matches (altered H) H := by
  intro v y r
  change altered H (X (place (v,y,r))) = _
  rw [altered,eval₂Hom_X',ite_eq_right (not_lt.mpr (last_range _)),place_inj.extend_apply]
  rfl

def formRule {k : Type} [Field k] (x : ℕ → k) (H : Pairing.Coeff k (U k) (Y k)) :=
  ∀ (v w : Cols) (y : Extras) (i j r : I), H (Pi.single v 1) (Pi.single w 1) (Pi.single y 1)
      (Pairing.cell k i j (unit k r)) = x (idxXi v w y i j r)

theorem formRule_coeff {k : Type} [Field k] (x : ℕ → k) :
    formRule x (coefficients x) := by
  intro v w y i j r
  simp only [coefficients,extend_unit]
  simp [LinearMap.sum_apply,Pairing.cell_at,unit,Pi.single_apply,mul_ite]

theorem matches_rule (φ : Poly →+* ℚ) (p : ℕ → ℚ) (hp : ∀ i, φ (X i) = p i)
    (H : Coeff) (h : formRule p H) : Matches φ H := by
  intro v y r
  exact (hp (xi v y r)).trans (h v.1 v.2 y r.1 r.2.1 r.2.2).symm

theorem phi_matches (φ : Poly →+* ℚ) (p : ℕ → ℚ) (hp : ∀ i, φ (X i) = p i) :
    Matches φ (coefficients p) := by
  exact matches_rule φ p hp _ (formRule_coeff p)

theorem point_matches : Matches (point M) (coefficients powers) :=
  phi_matches _ _ powers_eq

theorem sample_same {φ : Poly →+* ℚ} (h : SameStart φ) (v : Cols) :
    sample φ v = D.input (vec v) := by
  rw [← col_input]
  funext x
  exact (h _ (input_range x.1 v x.2.1 x.2.2)).trans (powers_eq _).symm

end Ext12.Explicit
