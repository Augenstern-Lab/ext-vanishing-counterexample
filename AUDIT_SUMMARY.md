# Audit summary for v0.1.0

**Independent AI Mathematics Research Project**  
Augenstern · Experiment Organizer & Project Maintainer · GitHub Issues

GPT via OpenAI Codex led exploration, construction, proof development, Lean formalization and manuscript drafting. A separate Codex session reviewed the arguments and formalization, revised the papers and prepared the release. The organizer has not independently mastered or checked every mathematical step. **Independent human expert review is pending.** No formal peer review, OpenAI endorsement or priority claim is implied. See [the disclosure](AI_DISCLOSURE.md).

## Which assertion was checked?

The [public statement](Lean/RationalWitness.lean) exhibits a finite-dimensional commutative local rational algebra. Its dual is the rational linear dual acted on by precomposition with multiplication. Ext has the dual in the first argument and the regular module in the second. Both degrees one and two vanish, yet the regular module has infinite injective dimension. This contradicts the $n=2$ test in the first uniform bound conjecture of [Böhmler and Marczinzik, §4](https://arxiv.org/pdf/2608.09701#page=13). A uniform bound, if it exists, is at least three. Existence, sufficiency of three and the all-positive commutative first Tachikawa conjecture are undecided here.

The witness uses `Ext12.Explicit.main`. Its [full type](docs/STATEMENT.md) makes nontriviality, the dual action, nonempty Ext groups and both degree constraints explicit. The Hilbert vector is checked separately by `Ext12.Explicit.hilbert_function`.

## Evidence reused from the audited build

The figures below summarize an earlier run on the identical [119 project inputs](audit/manifests/core.sha256) and [two additional Lean entry points](audit/manifests/entrypoints.sha256). The external dependency cache was reused. The project build directory started empty. No claim of a second implementation or a cold build of all dependencies is made.

| Check | Recorded result |
|---|---|
| Build | All 115 library modules compiled with Lean 4.37.1 and [nine pinned external packages](audit/manifests/dependencies.tsv). |
| Project audit | 2,662 declarations, including 1,910 theorem entries and compiler-generated entries. Six key conclusions checked as closed. |
| Axioms | 59 library reports and nine wrapper reports each returned exactly `[propext, Classical.choice, Quot.sound]`. |
| Fresh environment | 2,660 logical roots, 42,511 constants and 29,969 theorem entries in the closure. No unsafe or partial entry was reachable from those roots. |
| Kernel replay | The 115 project modules replayed once each. The wrapper was also compiled and replayed separately. |
| Correspondence | 38 graded rows, 61 linked names type-checked. This checks names and types. A reader still needs to assess the mathematics. |
| Numerical tests | The nine stored comparisons and the finite cross-checks agreed. The full bar complex was never enumerated. |

The [closure program](Lean/FreshClosure.lean) excludes only `Ext12.Grid.dot._unsafe_rec` and `Ext12.Grid.checkTo._unsafe_rec` as starting roots. It checks the exclusion list and would reject either auxiliary if reached in the logical closure. Replay uses the same kernel implementation. The three reported axioms are propositional extensionality, classical choice and quotient soundness. None supplies the Ext calculation as an assumption.

The wrapper printed the following nine declarations' axiom dependencies.

- `rational_witness`
- `Ext12.Explicit.main`
- `Ext12.Explicit.refutation`
- `Ext12.Explicit.hilbert_function`
- `Ext12.Explicit.fixed_bijection`
- `Ext12.Explicit.fixed_tensor_dimension`
- `Ext12.Explicit.infinite_dimension`
- `Ext12.Explicit.fixed_first`
- `Ext12.Explicit.fixed_second`

## What changed in this release?

The publishing pass compared SHA-256 digests with the audited inputs, recompiled all three papers, checked the mathematical source text for changes and tested the distribution. It did not repeat the expensive Lean build, replay or arithmetic audit. Project-specific private records and raw logs are excluded. The [reproduction commands](VERIFICATION.md) generate new local evidence from the public sources.

The [formalization map](FORMALIZATION_MAP.md) separates the fixed example from the higher-degree estimates, families, smaller examples, minimality arguments and characteristic-two note. Those further results have no claim of complete Lean verification.
