module

public import Ext12.HomologyDual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Scalar-valued balanced forms and the tensor product over an algebra

The scalar-valued forms are k-bilinear, not R-bilinear.  An explicit
equivalence keeps track of precisely which forms descend to the quotient.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Function LinearMap Module

namespace Ext12.Homology

variable (k R X Y : Type*) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup X] [Module k X] [Module R X] [IsScalarTower k R X]
  [AddCommGroup Y] [Module k Y] [Module R Y] [IsScalarTower k R Y]

/-- k-valued k-bilinear forms balanced for the R-action. -/
def balanced : Submodule k (X →ₗ[k] Y →ₗ[k] k) where
  carrier := {f | ∀ (r : R) x y, f (r • x) y = f x (r • y)}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg r x y := congrArg₂ (· + ·) (hf r x y) (hg r x y)
  smul_mem' a _ hf r x y := congrArg (a • ·) (hf r x y)

/-- Evaluate a tensor functional on pairs of columns. -/
def tensorToBalanced : Dual k (X ⊗[R] Y) →ₗ[k] balanced k R X Y where
  toFun l := ⟨LinearMap.mk₂ k (fun x y ↦ l (x ⊗ₜ[R] y))
      (fun x x' y ↦ by rw [TensorProduct.add_tmul, map_add])
      (fun a x y ↦ by rw [← TensorProduct.smul_tmul', map_smul])
      (fun x y y' ↦ by rw [TensorProduct.tmul_add, map_add])
      (fun a x y ↦ by rw [TensorProduct.tmul_smul, map_smul]),
    fun r x y ↦ congrArg l (TensorProduct.smul_tmul r x y)⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)

def balancedLift (b : balanced k R X Y) : X ⊗[R] Y →+ k :=
  TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp b.val.toAddMonoidHom) b.property

omit [Algebra k R] [IsScalarTower k R X] [IsScalarTower k R Y] in
theorem balancedLift_tmul (b : balanced k R X Y) (x : X) (y : Y) :
    balancedLift k R X Y b (x ⊗ₜ[R] y) = b.val x y := rfl

/-- The lift factors through the tensor product over R. -/
def balancedToTensor (b : balanced k R X Y) : Dual k (X ⊗[R] Y) where
  toFun := balancedLift k R X Y b
  map_add' := map_add _
  map_smul' a z := by
    rw [RingHom.id_apply]
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [TensorProduct.smul_tmul', balancedLift_tmul, balancedLift_tmul,
        map_smul, LinearMap.smul_apply]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

def balancedEquiv : Dual k (X ⊗[R] Y) ≃ₗ[k] balanced k R X Y :=
  LinearEquiv.ofBijective (tensorToBalanced k R X Y) (by
    constructor
    · intro f g h
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x y => exact congrArg (fun b : balanced k R X Y ↦ b.val x y) h
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    · intro b
      exact ⟨balancedToTensor k R X Y b, Subtype.ext (LinearMap.ext fun _ ↦
        LinearMap.ext fun _ ↦ rfl)⟩)

theorem balancedEquiv_apply (l : Dual k (X ⊗[R] Y)) (x : X) (y : Y) :
    (balancedEquiv k R X Y l).val x y = l (x ⊗ₜ[R] y) := rfl

/-- Counting all balanced forms gives the actual dimension of the tensor
product, in the finite-dimensional case. -/
theorem finrank_balanced :
    finrank k (balanced k R X Y) = finrank k (X ⊗[R] Y) := by
  rw [← (balancedEquiv k R X Y).finrank_eq, Subspace.dual_finrank_eq]


/-- If the candidate target is A, injectivity is equivalent to extending
every balanced form from the generating products to A. -/
theorem injective_iff_balanced_extension {A : Type*} [AddCommGroup A] [Module k A]
    (π : X ⊗[R] Y →ₗ[k] A) :
    Injective π ↔ ∀ b : balanced k R X Y, ∃ l : Dual k A,
      ∀ x y, l (π (x ⊗ₜ[R] y)) = b.val x y := by
  rw [← LinearMap.dualMap_surjective_iff]
  constructor
  · intro h b
    obtain ⟨l, hl⟩ := h (balancedToTensor k R X Y b)
    exact ⟨l, fun x y ↦ LinearMap.congr_fun hl (x ⊗ₜ[R] y)⟩
  · intro h f
    obtain ⟨l, hl⟩ := h (balancedEquiv k R X Y f)
    refine ⟨l, (balancedEquiv k R X Y).injective ?_⟩
    exact Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hl x y)

omit [Module k Y] [IsScalarTower k R Y] in
/-- For the image criterion it is enough to span by pure products over k.
The scalar ring R need not be a field. -/
theorem range_eq_span_pure {A : Type*} [AddCommGroup A] [Module k A]
    (π : X ⊗[R] Y →ₗ[k] A) :
    range π = Submodule.span k {z | ∃ x y, π (x ⊗ₜ[R] y) = z} := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul x y => exact Submodule.subset_span ⟨x, y, rfl⟩
    | add t u ht hu => rw [map_add]; exact Submodule.add_mem _ ht hu
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact ⟨_, rfl⟩

end Ext12.Homology
