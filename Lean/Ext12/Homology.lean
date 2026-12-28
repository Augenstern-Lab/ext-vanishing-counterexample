module

public import Ext12.HomologyTensor
public import Ext12.HomologyDual
public import Ext12.HomologyCanonical
public import Ext12.HomologyExt
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Row-column criterion for two vanishings of the canonical module

We give separate equivalences with genuine derived-category Ext, for any
projective cover (minimality is unnecessary). These statements are in one
universe for the ring and its modules, with an arbitrary universe for the field.
-/

@[expose] public section

noncomputable section

open CategoryTheory Abelian
open LinearMap

universe u v

namespace Ext12.Homology

variable {k : Type v} {R F M : Type u}
  [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
  [AddCommGroup F] [Module R F] [Module.Projective R F]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  (e : M ≃ₗ[k] Module.Dual k R)
  (he : ∀ (r : R) m x, e (r • m) x = e m (r * x))
  (p : F →ₗ[R] M) (hp : Function.Surjective p)

include he hp

/-- Ext in degree one detects the failure of the tensor product to fill
the intersection, independently of any kernel of that product. -/
theorem ext_one_iff_range :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 1) ↔
      range (TensorProduct.map (ker p).subtype (ker p).subtype) =
        range ((ker p).subtype.rTensor F) ⊓ range ((ker p).subtype.lTensor F) :=
  (ext_one_iff_extends p hp).trans ((extends_iff_lTensor_injective e he _).trans
    (range_map_eq_iff _ p (ker p).injective_subtype p.exact_subtype_ker_map hp).symm)

private theorem ext_two_iff_aux {G : Type u} [AddCommGroup G] [Module R G]
    [Module.Projective R G] (q : G →ₗ[R] (ker p)) (hq : Function.Surjective q) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 2) ↔
      Function.Injective (TensorProduct.map (ker p).subtype (ker p).subtype) := by
  exact (ext_two_iff_first_syzygy p hp).trans ((ext_one_iff_extends q hq).trans
    ((extends_iff_lTensor_injective e he (ker q).subtype).trans
      (map_self_injective_iff_next _ p (ker p).injective_subtype p.exact_subtype_ker_map hp
        (ker q).subtype q (ker q).injective_subtype q.exact_subtype_ker_map hq).symm))

/-- Ext in degree two detects exactly the kernel of the tensor product.
The auxiliary free presentation is used only internally. -/
theorem ext_two_iff_injective :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 2) ↔
      Function.Injective (TensorProduct.map (ker p).subtype (ker p).subtype) := by
  let q : ((ker p) →₀ R) →ₗ[R] (ker p) := Finsupp.linearCombination R _root_.id
  have hq : Function.Surjective q := Finsupp.linearCombination_id_surjective R _
  exact ext_two_iff_aux e he p hp q hq

/-- The two hypotheses can be discharged by independent linear algebra arguments. -/
theorem ext_vanishings
    (hinj : Function.Injective (TensorProduct.map (ker p).subtype (ker p).subtype))
    (himg : range (TensorProduct.map (ker p).subtype (ker p).subtype) =
      range ((ker p).subtype.rTensor F) ⊓ range ((ker p).subtype.lTensor F)) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 1) ∧
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 2) :=
  ⟨(ext_one_iff_range e he p hp).mpr himg, (ext_two_iff_injective e he p hp).mpr hinj⟩

end Ext12.Homology

namespace Ext12.Homology

section Canonical

variable {k R F : Type u} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]
  [AddCommGroup F] [Module R F] [Module.Projective R F]

/-- An interface using the actual transpose module. No duality or
Ext-vanishing assumption appears as a premise. -/
theorem canonical_vanishings (p : F →ₗ[R] Canonical k R) (hp : Function.Surjective p)
    (hinj : Function.Injective (TensorProduct.map (ker p).subtype (ker p).subtype))
    (himg : range (TensorProduct.map (ker p).subtype (ker p).subtype) =
      range ((ker p).subtype.rTensor F) ⊓ range ((ker p).subtype.lTensor F)) :
    Subsingleton (Ext (ModuleCat.of R (Canonical k R)) (ModuleCat.of R R) 1) ∧
    Subsingleton (Ext (ModuleCat.of R (Canonical k R)) (ModuleCat.of R R) 2) :=
  ext_vanishings (Canonical.equiv k R) Canonical.equiv_smul p hp hinj himg

end Canonical
end Ext12.Homology
