import Ext12
import Mathlib.Algebra.Algebra.Rat
open CategoryTheory CategoryTheory.Abelian IsLocalRing

/- A statement using only the ordinary dual, powers of the maximal ideal,
   the derived-category Ext groups and explicit finite dimension bounds.
   Project constants enter only after "by". -/
-- The dual has the action (r • f) x = f (r * x).  Nonempty rules out
-- vacuous zero-group assertions. The two final clauses exclude both
-- self-injectivity and every finite bound on self-injective dimension.
theorem rational_witness :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℚ S) (_ : IsLocalRing S),
      letI : Module S (Module.Dual ℚ S) :=
        Module.compHom (R := Sᵈᵐᵃ) (Module.Dual ℚ S)
          (RingEquiv.toOpposite S |>.toRingHom : S →+* Sᵈᵐᵃ)
      Nontrivial S ∧ IsArtinianRing S ∧ FiniteDimensional ℚ S ∧ Module.finrank ℚ S = 2596297 ∧
      Nonempty ((S ⧸ maximalIdeal S) ≃ₐ[ℚ] ℚ) ∧
      maximalIdeal S ^ 5 = ⊥ ∧
      Module.finrank ℚ ↥((maximalIdeal S ^ 4 : Ideal S).restrictScalars ℚ) = 3 ∧
      (∀ x : S, x ∈ maximalIdeal S ^ 4 ↔ ∀ y ∈ maximalIdeal S, x * y = 0) ∧
      (∀ (r : S) (f : Module.Dual ℚ S) (x : S), (r • f) x = f (r * x)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 2 →
        Nonempty (Ext (ModuleCat.of S (Module.Dual ℚ S)) (ModuleCat.of S S) i) ∧
        ∀ u : Ext (ModuleCat.of S (Module.Dual ℚ S)) (ModuleCat.of S S) i, u = 0) ∧
      (¬ Module.Injective S S) ∧
      (¬ ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of S S) n) := by
  obtain ⟨hl,ha,hf,hd,⟨e⟩,h5,hs,ht,hni,h1,h2,hi⟩ := Ext12.Explicit.main
  refine ⟨Ext12.Explicit.R, inferInstance, inferInstance, hl, inferInstance, ha, hf, hd, ?_, h5,
    ?_, ?_, fun _ _ _ => rfl, ?_, hni, ?_⟩
  · exact ⟨AlgEquiv.ofCommutes e (fun r => e.toRingHom.map_rat_algebraMap r)⟩
  · rw [hs] at ht
    exact ht
  · intro x
    change x ∈ Ext12.Explicit.table.power 4 ↔ _
    rw [← hs]
    exact Iff.rfl
  · intro i hlo hhi
    refine ⟨⟨0⟩, ?_⟩
    intro u
    have hc : i = 1 ∨ i = 2 := by omega
    rcases hc with rfl | rfl
    · exact h1.elim u 0
    · exact h2.elim u 0
  · intro hex
    exact (injectiveDimension_ne_top_iff _).mpr hex hi

#check rational_witness
set_option pp.proofs false in
#print rational_witness
#print axioms rational_witness
#print Ext12.Explicit.main
#print Ext12.Explicit.refutation
#print axioms Ext12.Explicit.main
#print axioms Ext12.Explicit.refutation
#print axioms Ext12.Explicit.hilbert_function
#print axioms Ext12.Explicit.fixed_bijection
#print axioms Ext12.Explicit.fixed_tensor_dimension
#print axioms Ext12.Explicit.infinite_dimension
#print axioms Ext12.Explicit.fixed_first
#print axioms Ext12.Explicit.fixed_second
#print Ext12.Homology.Canonical
#print CategoryTheory.Abelian.Ext
#print CategoryTheory.injectiveDimension
#check CategoryTheory.injectiveDimension_ne_top_iff
