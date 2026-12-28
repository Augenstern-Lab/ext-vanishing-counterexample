module
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Abel

/-! A four-layer nilpotent algebra. The upper correction is allowed
in the product of two degree-one inputs. -/
@[expose] public section
noncomputable section
namespace Ext12

structure Table (k Q P B S : Type*) [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup S] [Module k S] where
  mu : Q →ₗ[k] Q →ₗ[k] P
  delta : Q →ₗ[k] Q →ₗ[k] B
  qp : Q →ₗ[k] P →ₗ[k] B
  pp : P →ₗ[k] P →ₗ[k] S
  qb : Q →ₗ[k] B →ₗ[k] S
  mu_symm : ∀ a b, mu a b = mu b a
  delta_symm : ∀ a b, delta a b = delta b a
  pp_symm : ∀ p r, pp p r = pp r p
  quartic : ∀ a b c, qp c (mu a b) = qp a (mu b c)
  cubic : ∀ a b c, qb c (delta a b) = qb a (delta b c)
  mixed : ∀ a b p, pp (mu a b) p = qb a (qp b p)

namespace Table
variable {k Q P B S : Type*} [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup S] [Module k S]

variable (T : Table k Q P B S)

def Rad (_ : Table k Q P B S) := Q × P × B × S

instance : AddCommGroup T.Rad := inferInstanceAs (AddCommGroup (Q × P × B × S))
instance : Module k T.Rad := inferInstanceAs (Module k (Q × P × B × S))

def coords : T.Rad ≃ₗ[k] (Q × P × B × S) :=
  LinearEquiv.refl k (Q × P × B × S)

def mulBody (x y : Q × P × B × S) : Q × P × B × S :=
  (0, T.mu x.1 y.1,
   T.delta x.1 y.1 + T.qp x.1 y.2.1 + T.qp y.1 x.2.1,
   T.pp x.2.1 y.2.1 + T.qb x.1 y.2.2.1 + T.qb y.1 x.2.2.1)

theorem mulBody_comm (x y : Q × P × B × S) : T.mulBody x y = T.mulBody y x := by
  simp only [mulBody, T.mu_symm x.1 y.1, T.delta_symm x.1 y.1,
    T.pp_symm x.2.1 y.2.1]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by abel) (by abel)))

theorem mixed_swap (a b : Q) (p : P) : T.qb a (T.qp b p) = T.qb b (T.qp a p) := by
  rw [← T.mixed, ← T.mixed, T.mu_symm]

theorem mulBody_assoc (x y z : Q × P × B × S) :
    T.mulBody (T.mulBody x y) z = T.mulBody x (T.mulBody y z) := by
  simp only [mulBody, map_zero, LinearMap.zero_apply, zero_add, add_zero, map_add,
    T.quartic x.1 y.1 z.1, T.cubic x.1 y.1 z.1, T.pp_symm x.2.1 (T.mu y.1 z.1),
    T.mixed, T.mixed_swap z.1 x.1, T.mixed_swap z.1 y.1]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by abel)))

theorem mulBody_add (x y z : Q × P × B × S) :
    T.mulBody x (y+z) = T.mulBody x y + T.mulBody x z := by
  simp only [mulBody, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
  apply Prod.ext
  · exact (add_zero _).symm
  apply Prod.ext
  · rfl
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

theorem mulBody_smul (c : k) (x y : Q × P × B × S) :
    T.mulBody x (c • y) = c • T.mulBody x y := by
  simp [mulBody, smul_add]

instance : Mul T.Rad := ⟨T.mulBody⟩

theorem rad_mul_comm (x y : T.Rad) : x * y = y * x := T.mulBody_comm x y

theorem rad_mul_add (x y z : T.Rad) : x * (y+z) = x*y + x*z := T.mulBody_add x y z

theorem rad_mul_zero (x : T.Rad) : x * 0 = 0 := by
  have h := T.rad_mul_add x 0 0
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero (x * 0)).trans h)).symm

instance : NonUnitalCommRing T.Rad where
  mul_assoc := T.mulBody_assoc
  mul_comm := T.rad_mul_comm
  left_distrib := T.rad_mul_add
  right_distrib x y z := by
    rw [T.rad_mul_comm, T.rad_mul_add, T.rad_mul_comm z x, T.rad_mul_comm z y]
  mul_zero := T.rad_mul_zero
  zero_mul x := (T.rad_mul_comm 0 x).trans (T.rad_mul_zero x)

instance : SMulCommClass k T.Rad T.Rad where
  smul_comm c x y := (T.mulBody_smul c x y).symm

instance : IsScalarTower k T.Rad T.Rad where
  smul_assoc c x y := by
    change (c • x) * y = c • (x * y)
    rw [mul_comm, mul_comm x y]
    exact T.mulBody_smul c y x

abbrev R := Unitization k T.Rad

def asLayers : T.R ≃ₗ[k] (k × Q × P × B × S) :=
  (Unitization.linearEquiv k k T.Rad).trans (LinearEquiv.prodCongr (.refl k k) T.coords)


def axis (q : Q) (p : P) (b : B) (s : S) : T.R :=
  T.asLayers.symm (0,q,p,b,s)

theorem axis_apply (q : Q) (p : P) (b : B) (s : S) :
    T.asLayers (T.axis q p b s) = (0,q,p,b,s) := rfl

@[simp] theorem axis_fst (q : Q) (p : P) (b : B) (s : S) :
    (T.axis q p b s).fst = 0 := rfl

@[simp] theorem axis_zero : T.axis 0 0 0 0 = 0 := rfl

theorem axis_mul (q r : Q) (p t : P) (b c : B) (s u : S) :
    (T.axis q p b s) * (T.axis r t c u) =
    T.axis 0 (T.mu q r) (T.delta q r + T.qp q t + T.qp r p)
       (T.pp p t + T.qb q c + T.qb r b) := by
  exact (Unitization.inr_mul k (show T.Rad from (q,p,b,s)) (show T.Rad from (r,t,c,u))).symm

theorem axis_add (q r : Q) (p t : P) (b c : B) (s u : S) :
    T.axis q p b s + T.axis r t c u = T.axis (q+r) (p+t) (b+c) (s+u) := by
  unfold axis
  rw [← map_add]
  simp [Prod.mk_add_mk]

theorem as_axis (x : T.R) (hx : x.fst = 0) :
    ∃ q p b s, x = T.axis q p b s := by
  rcases e : T.asLayers x with ⟨a,q,p,b,s⟩
  have ha : x.fst = a := congrArg Prod.fst e
  refine ⟨q,p,b,s,T.asLayers.injective ?_⟩
  rw [e, axis_apply, ← ha, hx]

theorem fivefold (x y z v w : T.R)
    (hx : x.fst = 0) (hy : y.fst = 0) (hz : z.fst = 0)
    (hv : v.fst = 0) (hw : w.fst = 0) : x*y*z*v*w = 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := T.as_axis x hx
  obtain ⟨_,_,_,_,rfl⟩ := T.as_axis y hy
  obtain ⟨_,_,_,_,rfl⟩ := T.as_axis z hz
  obtain ⟨_,_,_,_,rfl⟩ := T.as_axis v hv
  obtain ⟨_,_,_,_,rfl⟩ := T.as_axis w hw
  simp [axis_mul]

instance finite [Module.Finite k Q] [Module.Finite k P] [Module.Finite k B]
    [Module.Finite k S] : Module.Finite k T.R := Module.Finite.equiv T.asLayers.symm

theorem dim [Module.Finite k Q] [Module.Finite k P] [Module.Finite k B]
    [Module.Finite k S] :
    Module.finrank k T.R =
      1 + (Module.finrank k Q + (Module.finrank k P + (Module.finrank k B + Module.finrank k S))) := by
  rw [T.asLayers.finrank_eq]
  simp

end Table
end Ext12
