module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Duality in the required variance

For the given realization of the canonical module M we identify Hom_R(X,R)
with the k-dual of M ⊗_R X, naturally in X. This only uses reflexivity of R
over k.  The modules X and Y need not be finite or have given k-actions.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Module Function

namespace Ext12.Homology

variable {k R M X Y : Type*} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

variable (e : M ≃ₗ[k] Dual k R)
  (he : ∀ (r : R) m x, e (r • m) x = e m (r * x))

/-- Pair a linear map with the first tensor factor. -/
def toTensorDual (f : X →ₗ[R] R) : Dual k (M ⊗[R] X) :=
  (Dual.eval k R 1).comp (e.toLinearMap.comp
    (((TensorProduct.rid R M).toLinearMap.comp (f.lTensor M)).restrictScalars k))

include he in
theorem toTensorDual_tmul (f : X →ₗ[R] R) (m : M) (x : X) :
    toTensorDual e f (m ⊗ₜ[R] x) = e m (f x) := by
  change e (f x • m) 1 = e m (f x)
  rw [he, mul_one]

variable [FiniteDimensional k R]

omit [Module R M] [IsScalarTower k R M] in
private lemma dual_sep {a b : R} (h : ∀ m : M, e m a = e m b) : a = b := by
  apply (Module.evalEquiv k R).injective
  apply LinearMap.ext
  intro f
  obtain ⟨m, rfl⟩ := e.surjective f
  exact h m

/-- R-valued evaluation reconstructed using the finite-dimensional double dual. -/
def recover (t : Dual k (M ⊗[R] X)) (x : X) : R :=
  (Module.evalEquiv k R).symm (t.comp
    ((((TensorProduct.mk R M X).flip x).restrictScalars k).comp e.symm.toLinearMap))

private lemma eval_recover (t : Dual k (M ⊗[R] X)) (x : X) (m : M) :
    e m (recover e t x) = t (m ⊗ₜ[R] x) := by
  unfold recover
  rw [Module.apply_evalEquiv_symm_apply]
  change t (e.symm (e m) ⊗ₜ[R] x) = t (m ⊗ₜ[R] x)
  rw [e.symm_apply_apply]

/-- Recover the R-valued map. R-linearity uses tensor balancing. -/
def ofTensorDual (he : ∀ (r : R) m x, e (r • m) x = e m (r * x))
    (t : Dual k (M ⊗[R] X)) : X →ₗ[R] R where
  toFun := recover e t
  map_add' x y := by
    apply dual_sep e
    intro m
    rw [map_add, eval_recover, eval_recover, eval_recover, TensorProduct.tmul_add, map_add]
  map_smul' r x := by
    apply dual_sep e
    intro m
    change e m (recover e t (r • x)) = e m (r * recover e t x)
    rw [← he, eval_recover, eval_recover, TensorProduct.smul_tmul]

theorem ofTensorDual_apply (t : Dual k (M ⊗[R] X)) (x : X) (m : M) :
    e m (ofTensorDual e he t x) = t (m ⊗ₜ[R] x) :=
  eval_recover e t x m

/-- The natural equivalence `Hom_R(X,R) ≃ (M ⊗_R X)^*`. -/
def homTensorDualEquiv (he : ∀ (r : R) m x, e (r • m) x = e m (r * x))
    (X : Type*) [AddCommGroup X] [Module R X] :
    (X →ₗ[R] R) ≃ Dual k (M ⊗[R] X) where
  toFun := toTensorDual e
  invFun := ofTensorDual e he
  left_inv f := by
    apply LinearMap.ext
    intro x
    apply dual_sep e
    intro m
    rw [ofTensorDual_apply, toTensorDual_tmul e he]
  right_inv t := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m x => rw [toTensorDual_tmul e he, ofTensorDual_apply]
    | add x y hx hy => rw [map_add, hx, hy, map_add]

omit [FiniteDimensional k R] in
include he in
theorem toTensorDual_comp (i : X →ₗ[R] Y) (g : Y →ₗ[R] R) :
    toTensorDual e (g.comp i) =
      ((i.lTensor M).restrictScalars k).dualMap (toTensorDual e g) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m x =>
    change toTensorDual e (g.comp i) (m ⊗ₜ[R] x) = toTensorDual e g (m ⊗ₜ[R] i x)
    rw [toTensorDual_tmul e he, toTensorDual_tmul e he, LinearMap.comp_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add]

include he in
/-- Extension of all R-linear forms is equivalent to injectivity after
tensoring with the canonical module. -/
theorem extends_iff_lTensor_injective (i : X →ₗ[R] Y) :
    (∀ f : X →ₗ[R] R, ∃ g : Y →ₗ[R] R, g.comp i = f) ↔
      Injective (i.lTensor M) := by
  change _ ↔ Injective ((i.lTensor M).restrictScalars k)
  rw [← LinearMap.dualMap_surjective_iff]
  constructor
  · intro h t
    obtain ⟨f, rfl⟩ := (homTensorDualEquiv e he X).surjective t
    obtain ⟨g, rfl⟩ := h f
    exact ⟨toTensorDual e g, (toTensorDual_comp e he i g).symm⟩
  · intro h f
    obtain ⟨t, ht⟩ := h (toTensorDual e f)
    obtain ⟨g, rfl⟩ := (homTensorDualEquiv e he Y).surjective t
    refine ⟨g, (homTensorDualEquiv e he X).injective ?_⟩
    exact (toTensorDual_comp e he i g).trans ht

end Ext12.Homology
