module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Fifth-degree balanced tensors

In the paper the degree-five identity lives in the dual of the third layer,
after application of an inclusion. This file makes explicit both uses of dual
separation, including the step that needs the dimension of the linear relations
to be strictly greater than one.
-/

@[expose] public noncomputable section

namespace Ext12.Balance

open Module Submodule
open scoped TensorProduct

variable {k U E B : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup E] [Module k E]
  [AddCommGroup B] [Module k B]

theorem tensor_cross_eq_zero (hdim : 1 < finrank k U)
    (F G : U →ₗ[k] E)
    (h : ∀ v w, v ⊗ₜ[k] F w = w ⊗ₜ[k] G v) :
    F = 0 := by
  ext w
  change F w = 0
  by_cases hw : w = 0
  · simp [hw]
  have hspan : Submodule.span k {w} ≠ ⊤ := by
    intro ht
    have hs : finrank k (Submodule.span k {w}) = 1 := finrank_span_singleton hw
    rw [ht, finrank_top] at hs
    exact (ne_of_gt hdim) hs
  obtain ⟨v, hv⟩ : ∃ v : U, v ∉ Submodule.span k {w} := by
    contrapose! hspan
    ext z
    exact iff_of_true (hspan z) Submodule.mem_top
  obtain ⟨φ, hv', hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have hw' : φ w = 0 := by
    rw [← Submodule.mem_bot k, ← hp]
    exact ⟨w, Submodule.mem_span_singleton_self w, rfl⟩
  have he := congrArg (fun t => TensorProduct.lid k E
    (TensorProduct.map φ (LinearMap.id : E →ₗ[k] E) t)) (h v w)
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
    hw', zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left hv'

/-- Injectivity of iota and all dual tests kill both possible factorizations. -/
theorem fifth_zero (hdim : 1 < finrank k U)
    (ι : U ⊗[k] E →ₗ[k] B) (hi : Function.Injective ι)
    (F G : U →ₗ[k] E)
    (h : ∀ (β : Dual k B) (v w : U),
      β (ι (v ⊗ₜ[k] F w)) = β (ι (w ⊗ₜ[k] G v))) :
    F = 0 ∧ G = 0 := by
  have h' (v w : U) : v ⊗ₜ[k] F w = w ⊗ₜ[k] G v := by
    apply hi
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro β
    rw [map_sub, h β, sub_self]
  exact ⟨tensor_cross_eq_zero hdim F G h',
    tensor_cross_eq_zero hdim G F (fun v w => (h' w v).symm)⟩

/-- The numerical input used in the main example. -/
theorem fifth_zero_main (hdim : finrank k U = 1323)
    (ι : U ⊗[k] E →ₗ[k] B) (hi : Function.Injective ι)
    (F G : U →ₗ[k] E)
    (h : ∀ (β : Dual k B) (v w : U),
      β (ι (v ⊗ₜ[k] F w)) = β (ι (w ⊗ₜ[k] G v))) :
    F = 0 ∧ G = 0 :=
  fifth_zero (by rw [hdim]; decide) ι hi F G h

end Ext12.Balance
