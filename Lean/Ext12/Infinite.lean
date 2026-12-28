module

public import Ext12.HomologyExt
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-! A finite positive injective dimension is impossible for the ring
in this example. We use Baer's criterion, dimension shifting from a
simple submodule of the ring and a finite length induction. -/
@[expose] public noncomputable section
namespace Ext12.Homology
open CategoryTheory Abelian IsLocalRing
variable {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

theorem simple_into_self [IsSimpleModule R M] (s : R) (hs : s ≠ 0)
    (hz : ∀ a ∈ maximalIdeal R, a * s = 0) :
    ∃ f : M →ₗ[R] R, Function.Injective f := by
  obtain ⟨I,hi,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R M)
  rw [eq_maximalIdeal hi] at e
  let g := (maximalIdeal R).liftQ (LinearMap.mulRight R s)
    (fun x hx => LinearMap.mem_ker.mpr (hz x hx))
  refine ⟨g.comp e.toLinearMap,LinearMap.injective_of_ne_zero ?_⟩
  intro h
  have he := LinearMap.congr_fun h (e.symm (Submodule.Quotient.mk (1:R)))
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] at he
  change 1 * s = 0 at he
  exact hs (by simpa using he)

theorem simple_step [IsSimpleModule R M] (s : R) (hs : s ≠ 0)
    (hz : ∀ a ∈ maximalIdeal R, a * s = 0) (n : ℕ)
    (hd : HasInjectiveDimensionLE (ModuleCat.of R R) (n+1)) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) (n+1)) := by
  obtain ⟨f,hf⟩ := simple_into_self (M:=M) s hs hz
  let S : ShortComplex (ModuleCat R) := ModuleCat.shortComplexOfCompEqZero _ _
    f.exact_map_mkQ_range.linearMap_comp_eq_zero
  have he : S.ShortExact := ModuleCat.shortComplex_shortExact S f.exact_map_mkQ_range hf
    (Submodule.mkQ_surjective _)
  have hp : Projective S.X₂ := by change Projective (ModuleCat.of R R); infer_instance
  exact (shift_ext_iff he (ModuleCat.of R R) n).mp
    (HasInjectiveDimensionLT.subsingleton _ (n+2) _ le_rfl _)

theorem length_step (s : R) (hs : s ≠ 0)
    (hz : ∀ a ∈ maximalIdeal R, a * s = 0) (n : ℕ)
    (hd : HasInjectiveDimensionLE (ModuleCat.of R R) (n+1)) (h : IsFiniteLength R M) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) (n+1)) := by
  induction h with
  | @of_subsingleton M _ _ inst =>
    have h0 : Limits.IsZero (ModuleCat.of R M) := ModuleCat.isZero_iff_subsingleton.mpr inst
    have hp := h0.projective
    exact Ext.subsingleton_of_projective _ _ _
  | @of_simple_quotient M _ _ N _ _ ih =>
    let S : ShortComplex (ModuleCat R) := ModuleCat.shortComplexOfCompEqZero _ _
      (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
    have he := ModuleCat.shortComplex_shortExact S (LinearMap.exact_subtype_mkQ N)
      N.subtype_injective N.mkQ_surjective
    have ha : Subsingleton (Ext S.X₁ (ModuleCat.of R R) (n+1)) := ih
    have hb : Subsingleton (Ext S.X₃ (ModuleCat.of R R) (n+1)) :=
      simple_step (M:=M ⧸ N) s hs hz n hd
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₂ he (ModuleCat.of R R) x
      (Subsingleton.elim _ _)
    rw [← hy,Subsingleton.elim y 0,Ext.comp_zero]

theorem infinite_self [IsArtinianRing R] [IsNoetherianRing R]
    (s : R) (hs : s ≠ 0) (hz : ∀ a ∈ maximalIdeal R, a * s = 0)
    (hn : ¬ Module.Injective R R) : injectiveDimension (ModuleCat.of R R) = ⊤ := by
  by_contra h
  obtain ⟨n,hd⟩ := (injectiveDimension_ne_top_iff _).mp h
  apply hn
  rw [Module.injective_iff_injective_object]
  induction n with
  | zero => exact (injective_iff_hasInjectiveDimensionLE_zero _).mpr hd
  | succ n ih =>
    apply ih
    apply ModuleCat.hasInjectiveDimensionLE_of_quotients
    intro I
    apply length_step s hs hz n hd
    apply (Shrink.linearEquiv R (R ⧸ I)).symm.isFiniteLength
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,inferInstance⟩

end Ext12.Homology
