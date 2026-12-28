# The complete public theorem type

The following signature is extracted verbatim from [RationalWitness.lean](../Lean/RationalWitness.lean). Read the type before the proof. The log may abbreviate existential binders as `x` and `x_1`. Their types in the source are `CommRing S` and `Algebra ℚ S`. The local ring and all modules use this same ring.

```lean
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
      (¬ ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of S S) n)
```

## Semantic checks

1. All witnesses precede the two degree tests. The local ring is nontrivial. It is finite dimensional, Artinian, and the residue map is an algebra isomorphism. The ring lives in universe zero, enough to contradict a universal assertion including it.
2. The displayed module structure pulls the dual action back along the opposite-ring equivalence. The equation for all r, f and x checks multiplication by precomposition. The two arguments are the rational linear dual and the regular module in that order.
3. The integer interval is expressed over natural numbers with both endpoints. For each degree the proof supplies the zero element as a witness of nonemptiness before showing all elements are zero. Neither an empty group nor a conditional rank assumption can discharge this statement.
4. In the Artinian local setting the last two clauses exclude self-injectivity and every finite self-injective dimension bound. `CategoryTheory.injectiveDimension_ne_top_iff` converts between existence of a bound and dimension different from the top element. The original `main` proves equality to the top element.
5. `Ext12.Explicit.main` supplies the fixed example. `AlgEquiv.ofCommutes` upgrades the residue isomorphism over ℚ. `Ext12.Explicit.hilbert_function` supplies the full Hilbert vector separately. This stand-alone statement is logically dependent on the existing proof. It is not an unrelated second proof.

## Recheck in the Lean directory

```sh
lake build Ext12
lake env lean RationalWitness.lean
```

The wrapper prints the types, the core proof terms and nine `#print axioms` checks. See the [recorded results](../AUDIT_SUMMARY.md). In particular the witness, `Ext12.Explicit.main`, `Ext12.Explicit.refutation` and the Hilbert theorem all report only `[propext, Classical.choice, Quot.sound]`. These give propositional extensionality, classical choice and soundness of quotients. See the [audit procedure](../VERIFICATION.md) for the dependency replay and trust assumptions.
