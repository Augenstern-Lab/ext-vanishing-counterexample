module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Dimension shifting for genuine Mathlib Ext in the module category -/

@[expose] public section

noncomputable section

open CategoryTheory Abelian

universe u v

namespace Ext12.Homology

section Shift

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]

/-- Both directions of dimension shifting follow from the two exactness
statements adjoining the connecting map. No truncation of a resolution is used. -/
theorem shift_ext_iff {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂]
    (Y : C) (n : ℕ) :
    Subsingleton (Ext S.X₃ Y (n + 2)) ↔ Subsingleton (Ext S.X₁ Y (n + 1)) := by
  constructor
  · intro h
    refine subsingleton_of_forall_eq 0 ?_
    intro x
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS Y x
      (add_comm 1 (n + 1)) (Subsingleton.elim _ _)
    rw [← hy, Ext.eq_zero_of_projective y, Ext.comp_zero]
  · intro h
    refine subsingleton_of_forall_eq 0 ?_
    intro x
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS Y x
      (Ext.eq_zero_of_projective _) (add_comm 1 (n + 1))
    rw [← hy, Subsingleton.elim y 0, Ext.comp_zero]

end Shift

variable {R F M X : Type u} [Ring R] [AddCommGroup F] [Module R F]
    [Module.Projective R F] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X]

/-- First Ext vanishes if and only if all morphisms from the syzygy extend. -/
theorem ext_one_iff_extends (p : F →ₗ[R] M) (hp : Function.Surjective p) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R X) 1) ↔
      ∀ f : LinearMap.ker p →ₗ[R] X, ∃ g : F →ₗ[R] X,
        g.comp (LinearMap.ker p).subtype = f := by
  change Subsingleton (Ext p.shortComplexKer.X₃ (ModuleCat.of R X) 1) ↔ _
  rw [Ext.one_subsingleton_iff_of_projective _
    p.shortComplexKer (LinearMap.shortExact_shortComplexKer hp)
    (by change Projective (ModuleCat.of R F); infer_instance)]
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := h (Ext.mk₀ (ModuleCat.ofHom f))
    rw [Ext.bilinearComp_apply_apply, ← Ext.mk₀_addEquiv₀_apply g,
      Ext.mk₀_comp_mk₀] at hg
    exact ⟨(Ext.addEquiv₀ g).hom, ModuleCat.hom_ext_iff.mp ((Ext.mk₀_bijective _ _).1 hg)⟩
  · intro h x
    obtain ⟨g, hg⟩ := h (Ext.addEquiv₀ x).hom
    refine ⟨Ext.mk₀ (ModuleCat.ofHom g), ?_⟩
    rw [Ext.bilinearComp_apply_apply, Ext.mk₀_comp_mk₀, ← Ext.mk₀_addEquiv₀_apply x]
    exact congrArg Ext.mk₀ (ModuleCat.hom_ext hg)

/-- A first-syzygy computation suffices for the second Ext. -/
theorem ext_two_iff_first_syzygy (p : F →ₗ[R] M) (hp : Function.Surjective p) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R X) 2) ↔
      Subsingleton (Ext (ModuleCat.of R (LinearMap.ker p)) (ModuleCat.of R X) 1) := by
  have : Projective p.shortComplexKer.X₂ := by
    change Projective (ModuleCat.of R F)
    infer_instance
  exact shift_ext_iff (LinearMap.shortExact_shortComplexKer hp) (ModuleCat.of R X) 0

end Ext12.Homology
