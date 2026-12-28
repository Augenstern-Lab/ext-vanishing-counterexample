module

public import Ext12.HomologyDual

/-! # Canonical module with the transpose action -/

@[expose] public section

noncomputable section

namespace Ext12.Homology

/-- The k-dual of the algebra. The separate type keeps the action on the
domain distinct from other scalar actions on a linear map space. -/
def Canonical (k R : Type*) [Field k] [CommRing R] [Algebra k R] := Module.Dual k R

namespace Canonical

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

instance : AddCommGroup (Canonical k R) := inferInstanceAs (AddCommGroup (Module.Dual k R))

instance : Module k (Canonical k R) := inferInstanceAs (Module k (Module.Dual k R))

instance : Module R (Canonical k R) :=
  Module.compHom (R := Rᵈᵐᵃ) (Module.Dual k R) (RingEquiv.toOpposite R |>.toRingHom : R →+* Rᵈᵐᵃ)

/-- Forgetting the transpose action recovers exactly the usual k-dual. -/
def equiv (k R : Type*) [Field k] [CommRing R] [Algebra k R] :
    Canonical k R ≃ₗ[k] Module.Dual k R := LinearEquiv.refl k (Module.Dual k R)

@[simp]
theorem equiv_smul (r : R) (m : Canonical k R) (x : R) :
    equiv k R (r • m) x = equiv k R m (r * x) := rfl

instance : IsScalarTower k R (Canonical k R) where
  smul_assoc a r m := by
    apply (equiv k R).injective
    apply LinearMap.ext
    intro x
    rw [equiv_smul, smul_mul_assoc, map_smul, map_smul (equiv k R) a, LinearMap.smul_apply,
      equiv_smul]

end Canonical
end Ext12.Homology
