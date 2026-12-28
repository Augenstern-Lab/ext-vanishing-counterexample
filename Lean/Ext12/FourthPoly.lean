module

public import Ext12.Pulse

/-! Polynomial entries of the variable fourth system. Their total
degree is at most two and their coefficient mass is below the same
uniform budget as for the first vanishing. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Five Digits Incidence Function LinearMap MvPolynomial

abbrev Key := Bool × Sym Vars 2
theorem local_tight (a b : Atom64 → ℕ) (r : Bool × Sym Vars 2) :
    Good (Explicit.Tests.localPoly a b r) (4096) := by
  unfold Explicit.Tests.localPoly
  split
  · have h := good_add
      (good_sum (fun i : Vars => term (a (.inl i)) (b (.inr (i ::ₛ r.2)))))
      (good_sum (fun i : Vars => term (b (.inl i)) (a (.inr (i ::ₛ r.2)))))
    exact ⟨h.1,h.2.trans (by rw [Fintype.card_fin]; decide)⟩
  · have h (i j : Vars) : Good
        (if pair i j = r.2 then X (a (.inl i)) * X (b (.inl j)) else 0) 1 := by
      split
      · exact term _ _
      · exact blank
    have ht := good_sum fun i => good_sum (h i)
    exact ⟨ht.1,ht.2.trans (by rw [Fintype.card_fin])⟩


def wt (j : Blocks) (h l : Bool) (r : Fin 21) :=
  factor ((j,.inl 0),h,l) (Grid.Two.row r)

def atomPoly (j : Blocks) (h : Bool) (v : Cols) (p : Key) : Grouped.Addr → Poly
  | .inl (w,r) => ∑ l, MvPolynomial.C (wt j h l r) *
      Explicit.Tests.localPoly (idxU j v h) (idxU j w l) p
  | .inr (y,r) => MvPolynomial.C (coeff j h r) *
      Explicit.Tests.localPoly (idxU j v h) (idxY j y) p

theorem atom_bound (j : Blocks) (h : Bool) (v : Cols) (p : Key) (d : Grouped.Addr) :
    Good (atomPoly j h v p d) (10^32) := by
  rcases d with ⟨w,r⟩|⟨y,r⟩
  · have hh (l : Bool) : Good (MvPolynomial.C (wt j h l r) *
        Explicit.Tests.localPoly (idxU j v h) (idxU j w l) p) (10^27 * 4096) := by
      have he := scaled (wt j h l r) (local_tight (idxU j v h) (idxU j w l) p)
      exact ⟨he.1,he.2.trans (Nat.mul_le_mul_right _ (factor_size ..))⟩
    have ht := good_sum hh
    exact ⟨ht.1,ht.2.trans (by rw [Fintype.card_bool]; decide)⟩
  · have he := scaled (coeff j h r) (local_tight (idxU j v h) (idxY j y) p)
    exact ⟨he.1,he.2.trans ((Nat.mul_le_mul_right _ (coeff_bound ..)).trans (by decide))⟩

theorem atomY {u : In} {φ : Poly →+* ℚ} {η : Explicit.Tests.Eta}
    (hφ : Explicit.Tests.Witness u φ η) (j : Blocks) (h : Bool) (v : Cols) (p : Key)
    (y : Extras) (r : One.Ix) :
    φ (atomPoly j h v p (.inr (y,r))) = Perazzo.mu (u j h (vec v))
      ((e j h r.val.1 * a j r.val.2) • η (Pi.single y 1) j) p := by
  rw [atomPoly,map_mul,c_eval,Explicit.Tests.local_eval]
  simp only [hφ.hu,hφ.hy,map_smul,Pi.smul_apply,smul_eq_mul,Grouped.coeff,Int.cast_mul,e,a]

theorem eta_apply (y : Extras) (j : Blocks) :
    Explicit.Tests.eta (Pi.single y 1) j = D.eta j (Pi.single y 1) := by
  rw [Explicit.Tests.eta,LinearMap.pi_apply]

theorem atom_eval {u : In} {φ : Poly →+* ℚ} (hφ : Explicit.Tests.Witness u φ Explicit.Tests.eta)
    (j : Blocks) (h : Bool) (v : Cols) (p : Key) (d : Grouped.Addr) :
    φ (atomPoly j h v p d) = Perazzo.mu (u j h (vec v)) (record u (pulse d) j h) p := by
  rcases d with ⟨w,r⟩|⟨y,r⟩
  · rw [pulseU,atomPoly]
    simp only [map_sum,map_mul,c_eval,Explicit.Tests.local_eval,hφ.hu,map_smul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wt,cast_factor]
  · rw [pulseY,← eta_apply]
    exact atomY hφ j h v p y r

def piecePoly (j : Blocks) (v : Cols) (p : Key) (d : Grouped.Addr) :=
  ∑ h, atomPoly j h v p d

theorem piece_bound (j : Blocks) (v : Cols) (p : Key) (d : Grouped.Addr) :
    Good (piecePoly j v p d) (10^41) := by
  have he := good_sum fun h => atom_bound j h v p d
  exact ⟨he.1,he.2.trans (by rw [Fintype.card_bool]; decide)⟩

def matrix : Matrix Pos4 Var Poly := Matrix.of fun o z =>
  if z.1 then
    if o.2.1 = z.2.1 then MvPolynomial.C (-1) * piecePoly o.1 o.2.2.1 o.2.2.2 z.2.2 else 0
  else if o.2.2.1 = z.2.1 then piecePoly o.1 o.2.1 o.2.2.2 z.2.2 else 0

theorem bound (o : Pos4) (z : Var) : Good (matrix o z) (10^41) := by
  have hb : Good 0 (10^41) := ⟨blank.1,blank.2.trans (by decide)⟩
  unfold matrix
  rw [Matrix.of_apply]
  split_ifs
  · exact scaled (-1) (piece_bound ..)
  · exact hb
  · exact piece_bound ..
  · exact hb

end Ext12.Explicit.Grouped
