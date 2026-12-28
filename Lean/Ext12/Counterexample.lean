module

public import Ext12.Fourth
public import Ext12.SampleRange
public import Mathlib.RingTheory.Artinian.Module

/-! # An explicit counterexample to the two-Ext implication

The input to all statements below is the fixed table over ℚ. No
unspecified rank condition, chosen parameter or hypothesis remains.
We use the self-injectivity characterization for Artinian rings. -/

@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Module Homology CategoryTheory Abelian IsLocalRing

theorem fixed_tensor_dimension : finrank ℚ (D.TensorK A) = 13297998 :=
  le_antisymm (D.numeric_upper A u_dim fixed_quadratic Tests.fixed_third Grouped.fourth_done)
    fixed_lower

theorem fixed_second : D.Vanishes A 2 :=
  fixed_second_eq.mpr fixed_tensor_dimension

theorem fixed_bijection : Function.Bijective ((D.piR A).restrictScalars ℚ) :=
  target.mp ⟨fixed_first,fixed_second⟩

/-- The ring is commutative by construction. The residue field is ℚ,
the socle has dimension three, and both actual Ext groups vanish. -/
theorem counterexample :
    IsLocalRing R ∧ IsArtinianRing R ∧ FiniteDimensional ℚ R ∧
    finrank ℚ R = 2596297 ∧ Nonempty ((R ⧸ maximalIdeal R) ≃+* ℚ) ∧
    maximalIdeal R ^ 5 = ⊥ ∧ finrank ℚ (D.tbl A).socle = 3 ∧
    ¬ Module.Injective R R ∧
    Subsingleton (Ext (ModuleCat.of R (Canonical ℚ R)) (ModuleCat.of R R) 1) ∧
    Subsingleton (Ext (ModuleCat.of R (Canonical ℚ R)) (ModuleCat.of R R) 2) := by
  obtain ⟨hl,hf,hd,hs,hn,h₁,h₂⟩ := via_fourth Grouped.fourth_done
  exact ⟨hl,IsArtinianRing.of_finite ℚ R,hf,hd,⟨(D.tbl A).residue⟩,
    (D.tbl A).fifth_power,hs,hn,h₁,h₂⟩

/-- The universal implication in the question is false already in
universe zero, witnessed by the table over the rationals. -/
theorem not_two_ext_implication :
    ¬ (∀ (k S : Type) [Field k] [CommRing S] [Algebra k S]
      [IsLocalRing S] [FiniteDimensional k S],
      Subsingleton (Ext (ModuleCat.of S (Canonical k S)) (ModuleCat.of S S) 1) →
      Subsingleton (Ext (ModuleCat.of S (Canonical k S)) (ModuleCat.of S S) 2) →
      Module.Injective S S) := by
  intro h
  exact (D.nonGorenstein A) (h ℚ R fixed_first fixed_second)

end Ext12.Explicit
