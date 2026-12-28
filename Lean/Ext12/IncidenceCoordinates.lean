module

public import Ext12.IncidenceMain

/-!
# Coordinate identification with the Perazzo product

The two components of the ordered quadratic map are multiplication in the
symmetric algebra and contraction against a cubic tensor. No factorials occur.
-/

@[expose] public section
noncomputable section
namespace Ext12.Incidence
open Module Submodule Matrix

abbrev Atom (S : Type*) := S ⊕ Sym S 3

variable {K A S J : Type*} [Field K] [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A]

def component (c : Bool × Sym S 2 → K) (x y : Atom S) : K :=
  match x, y with
  | .inl i, .inl j => c (false, pair i j)
  | .inr t, .inl i => mixed (fun p => c (true, p)) t i
  | .inl i, .inr t => mixed (fun p => c (true, p)) t i
  | .inr _, .inr _ => 0

lemma piece_at (c : LocalOut S → K) (h l : Bool) (x y : Atom S) :
    piece c (h,x) (l,y) = component (fun p => c (h,l,p)) x y := by
  cases x <;> cases y <;> rfl

@[simp] lemma component_zero (x y : Atom S) :
    component (K := K) 0 x y = 0 := by
  cases x <;> cases y <;> simp [component, mixed]

omit [Fintype A] [Fintype S] in
lemma slice_single (a b : A) (h l i j : Bool) (p : Bool × Sym S 2) :
    (fun z => (Pi.single (a,h,l,p) (1 : K) : Output A S → K) (b,i,j,z))
    = if b = a ∧ i = h ∧ j = l then Pi.single p 1 else (0 : Bool × Sym S 2 → K) := by
  funext z
  by_cases hb : b = a <;> by_cases hi : i = h <;> by_cases hj : j = l <;>
    simp [Pi.single_apply, hb, hi, hj]

lemma component_mulVec (y : Input A S → K) (a b : A) (h l i : Bool)
    (p : Bool × Sym S 2) (t : Atom S) :
    (assemble (Pi.single (a,h,l,p) 1) *ᵥ y) (b,i,t) =
      if b = a ∧ i = h then
        ∑ u, component (Pi.single p 1) t u * y (b,l,u)
      else 0 := by
  unfold assemble
  rw [blocks_mulVec]
  change (∑ z : LocalIn S, piece (fun v => (Pi.single (a,h,l,p) 1 : Output A S → K) (b,v)) (i,t) z *
    y (b,z)) = _
  rw [Fintype.sum_prod_type]
  by_cases he : b = a ∧ i = h
  · rw [ite_eq_left he, Fintype.sum_eq_single l]
    · simp only [piece_at, slice_single, he.1, he.2, and_self, ite_true]
    · intro j hj
      have hn : ¬(b = a ∧ i = h ∧ j = l) := fun h' => hj h'.2.2
      simp only [piece_at, slice_single, ite_eq_right hn, component_zero, zero_mul,
        Finset.sum_const_zero]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬(b = a ∧ i = h ∧ j = l) := fun h' => he ⟨h'.1,h'.2.1⟩
    simp [piece_at, slice_single, hn]

lemma quadratic_coordinate (x y : Input A S → K) (a : A) (h l : Bool)
    (p : Bool × Sym S 2) :
    quadratic x y (a,h,l,p) =
      ∑ t, x (a,h,t) * ∑ u, component (Pi.single p 1) t u * y (a,l,u) := by
  change x ⬝ᵥ (assemble (Pi.single (a,h,l,p) 1) *ᵥ y) = _
  rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single h]
    · simp [component_mulVec]
    · intro i hi
      simp [component_mulVec, hi]
  · intro b hb
    rw [Fintype.sum_prod_type]
    simp [component_mulVec, hb]

/-- Multiplication of linear forms in the ordinary monomial basis of Sym². -/
def product (u v : S → K) (p : Sym S 2) : K :=
  ∑ i, u i * ∑ j, if pair i j = p then v j else 0

/-- Evaluation of a symmetric trilinear form on one vector and one monomial. -/
def contract (z : Sym S 3 → K) (u : S → K) (p : Sym S 2) : K :=
  ∑ i, u i * z (i ::ₛ p)

def linPart (x : Input A S → K) (a : A) (h : Bool) : S → K :=
  fun i => x (a,h,.inl i)

def cubPart (x : Input A S → K) (a : A) (h : Bool) : Sym S 3 → K :=
  fun t => x (a,h,.inr t)

lemma quadratic_pure (x y : Input A S → K) (a : A) (h l : Bool) (p : Sym S 2) :
    quadratic x y (a,h,l,false,p) = product (linPart x a h) (linPart y a l) p := by
  rw [quadratic_coordinate]
  simp [Fintype.sum_sum_type, component, mixed, Pi.single_apply, ite_mul, product, linPart]

lemma mixed_single (p : Sym S 2) (t : Sym S 3) (i : S) :
    mixed (fun q => (Pi.single (true,p) (1 : K) : Bool × Sym S 2 → K) (true,q)) t i =
    if i ::ₛ p = t then 1 else 0 := by
  unfold mixed
  rw [Matrix.of_apply, Fintype.sum_eq_single p]
  · simp
  · intro q hq
    simp [hq]

lemma quadratic_mixed (x y : Input A S → K) (a : A) (h l : Bool) (p : Sym S 2) :
    quadratic x y (a,h,l,true,p) =
      contract (cubPart y a l) (linPart x a h) p +
      contract (cubPart x a h) (linPart y a l) p := by
  rw [quadratic_coordinate]
  simp only [Fintype.sum_sum_type, component, mixed_single]
  simp [ite_mul, contract, cubPart, linPart]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite, mul_comm]

end Ext12.Incidence
