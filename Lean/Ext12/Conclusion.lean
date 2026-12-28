module

public import Ext12.Hilbert
public import Ext12.Infinite

/-! # The two vanishings with infinite self-injective dimension

This version uses the injective dimension of the regular module,
so the conclusion is independent of choosing the socle or
self-injectivity characterization of Artinian Gorenstein rings. -/

@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Module Homology CategoryTheory Abelian IsLocalRing

theorem infinite_dimension : injectiveDimension (ModuleCat.of R R) = ⊤ := by
  have ha : IsArtinianRing R := IsArtinianRing.of_finite ℚ R
  have hn : IsNoetherianRing R := IsNoetherianRing.of_finite ℚ R
  have hd : 0 < finrank ℚ (D.tbl A).socle := by rw [D.type_three]; decide
  obtain ⟨s,hs⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=ℚ) (M:=(D.tbl A).socle)).mp hd
  apply infinite_self (R:=R) s.val (fun h => hs (Subtype.ext h)) _ (D.nonGorenstein A)
  intro a h
  rw [mul_comm]
  exact s.property a h

/-- Neither vanishing is conditional. The two Ext groups and the
injective dimension are those in the category of modules over R. -/
theorem main :
    IsLocalRing R ∧ IsArtinianRing R ∧ FiniteDimensional ℚ R ∧
    finrank ℚ R = 2596297 ∧ Nonempty ((R ⧸ maximalIdeal R) ≃+* ℚ) ∧
    maximalIdeal R ^ 5 = ⊥ ∧ table.socle = table.power 4 ∧
    finrank ℚ table.socle = 3 ∧ ¬ Module.Injective R R ∧
    Subsingleton (Ext (ModuleCat.of R (Canonical ℚ R)) (ModuleCat.of R R) 1) ∧
    Subsingleton (Ext (ModuleCat.of R (Canonical ℚ R)) (ModuleCat.of R R) 2) ∧
    injectiveDimension (ModuleCat.of R R) = ⊤ := by
  obtain ⟨hl,ha,hf,hd,hr,h5,hs,hn,h₁,h₂⟩ := counterexample
  exact ⟨hl,ha,hf,hd,hr,h5,socle_four,hs,hn,h₁,h₂,infinite_dimension⟩

theorem refutation :
    ¬ (∀ (k S : Type) [Field k] [CommRing S] [Algebra k S]
      [IsLocalRing S] [FiniteDimensional k S],
      Subsingleton (Ext (ModuleCat.of S (Canonical k S)) (ModuleCat.of S S) 1) →
      Subsingleton (Ext (ModuleCat.of S (Canonical k S)) (ModuleCat.of S S) 2) →
      injectiveDimension (ModuleCat.of S S) ≠ ⊤) := by
  intro h
  exact h ℚ R fixed_first fixed_second infinite_dimension

end Ext12.Explicit
