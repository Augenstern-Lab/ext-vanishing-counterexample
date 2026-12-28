# Two vanishing extensions of the canonical module of a non-Gorenstein Artin local algebra

[![Verify the rational example](https://github.com/Augenstern-Lab/ext-vanishing-counterexample/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Augenstern-Lab/ext-vanishing-counterexample/actions/workflows/verify.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-5B5BD6)](Lean/lean-toolchain)
[![Latest release](https://img.shields.io/github/v/release/Augenstern-Lab/ext-vanishing-counterexample)](https://github.com/Augenstern-Lab/ext-vanishing-counterexample/releases/latest)
[![Code under Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue)](LICENSE)
[![Docs under CC BY 4.0](https://img.shields.io/badge/Docs-CC%20BY%204.0-green)](LICENSE-CC-BY-4.0)
[![Citation in CFF format](https://img.shields.io/badge/Citation-CFF-8A2BE2)](CITATION.cff)

**Independent AI Mathematics Research Project · v0.1.0**  
Augenstern · Experiment Organizer & Project Maintainer · Contact via GitHub Issues

**Does vanishing of the first two Ext groups from the canonical module to the ring force a finite-dimensional commutative local algebra to be Gorenstein?** No. This project gives a counterexample to the $n=2$ question for the first uniform finite vanishing bound conjecture in [Böhmler and Marczinzik, *Tor and Ext vanishing results for commutative Artinian rings*, §4, p. 13](https://arxiv.org/pdf/2608.09701#page=13).

[Paper](paper/TwoVanishings/main.pdf) · [LaTeX](paper/TwoVanishings/main.tex) · [中文说明](README.zh-CN.md) · [中文论文](paper/Chinese_proof.pdf) · [Lean theorem](Lean/RationalWitness.lean) · [Reproduce](VERIFICATION.md) · [Audit summary](AUDIT_SUMMARY.md)

GPT via OpenAI Codex led the mathematical exploration, counterexample construction, proofs, Lean formalization and manuscript generation. A separate Codex session audited the mathematics and formalization, revised the papers and prepared the release. **Independent human expert review is pending.** The organizer has not independently mastered or verified every step. No peer review, official OpenAI participation or endorsement is claimed. See [contributions and review status](AI_DISCLOSURE.md).

## The result

There exists a commutative local $\mathbb Q$-algebra $R$ of dimension $2\,596\,297$. Its residue field is $\mathbb Q$. Put $E=D(R)=\operatorname{Hom}_{\mathbb Q}(R,\mathbb Q)$ with $(a\lambda)(x)=\lambda(ax)$. Then

$$
\operatorname{Ext}^1_R(E,R)=\operatorname{Ext}^2_R(E,R)=0,
\qquad \operatorname{injdim}_R R=\infty.
$$

In particular $R$ is non-Gorenstein. Its maximal ideal $\mathfrak m$ satisfies $\mathfrak m^5=0$ and $\operatorname{Soc}R=\mathfrak m^4$ has dimension three. The Hilbert function is $(1,583884,262080,1750329,3)$.

The first uniform finite vanishing bound conjecture in §4 asks whether **some** $n\ge1$ works over every field $k$ and for every finite-dimensional commutative local $k$-algebra $S$. The proposed test would deduce that $S$ is Gorenstein from the vanishing of $\operatorname{Ext}^i_S(\operatorname{Hom}_k(S,k),S)$ for all $1\le i\le n$. The counterexample concerns the proposed choice $n=2$. **Any such bound is at least three.** The existence of a bound, the sufficiency of three, and the commutative first Tachikawa implication for vanishing in all positive degrees are not decided here. No global priority claim is made.

## How the example works

For the kernel $K$ of a free cover $R^3\to E$, multiply pairs of columns to get matrices whose rows and columns lie in $K$. The resulting map out of $K\otimes_R K$ must be surjective for degree one and injective for degree two. Polarized quartic blocks determine the leading multiplication. A cubic correction supplies the missing matrices in two symmetry classes. An upper bound on the actual balanced tensor square meets the target dimension $13\,297\,998$. Polynomial minors transfer the required ranks to prescribed rational powers. The definition does not require expanding the powers.

Read Lemma 2.1, §§3–8 through the proof of Theorem 1.1 and Proposition 9.1. The [coordinates](Lean/Ext12/Explicit.lean), [bijection](Lean/Ext12/Counterexample.lean), [Hilbert theorem](Lean/Ext12/Hilbert.lean) and [final theorems](Lean/Ext12/Conclusion.lean) give a shorter path through the formalization.

## What Lean checks

The [complete type](docs/STATEMENT.md) of `rational_witness` uses Mathlib objects. It obtains the witness from `Ext12.Explicit.main`. The wrapper checks the formulation and module action and shares the original proof. The earlier build, axiom audit and kernel replay apply to the byte-identical Lean inputs in this release. The final packaging pass rechecked hashes and rebuilt the papers.

The [first GitHub Actions run](https://github.com/Augenstern-Lab/ext-vanishing-counterexample/actions/runs/52285772934) for v0.1.0 (commit `60e8807`) passed the Lean proof checks, kernel replay and finite computations.

| Scope | Verification status |
|---|---|
| Fixed rational counterexample (Theorem 1.1) | Fully formalized in Lean, including both Ext vanishings and infinite self-injective dimension. |
| Generalizations and related results | Manuscript proofs. The [formalization map](FORMALIZATION_MAP.md) gives the status of higher degrees, smaller examples, families, Loewy length and the [characteristic-two supplement](paper/characteristic_two.pdf). |
| [Numerical checks](experiments/README.md) | Exact computations verify selected finite cases. They do not establish the general results. |
| Independent human expert review | Pending. The [AI audit](AUDIT_SUMMARY.md) does not constitute peer review. |

## Verify a copy

Run the first command from the repository root with Python 3.10 or later. The remaining commands require Git, elan and the pinned external packages. The cache request needs network access for a new installation.

```sh
python -B scripts/check_release.py
cd Lean
lake exe cache get
cd ..
python -B scripts/verify_lean.py --threads 4
python -B scripts/check_map.py
```

The first command checks files only. See [verification instructions](VERIFICATION.md) for the individual Lean commands, expected results, Node.js checks, paper builds and limits of the evidence.

## Citation and contact

Cite the [software project](CITATION.cff) as *ext-vanishing-counterexample*, v0.1.0. For the report, give its title, version and project name. Please preserve the [contribution statement](AI_DISCLOSURE.md) when describing the work. Use GitHub Issues for questions or corrections. Include the theorem, page or file and a reproducible example if applicable.

## License

| Material created for this project | Terms | Official text |
|---|---|---|
| Lean code, Python and JavaScript programs, build and automation code | [Apache License 2.0](LICENSE) | [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0) |
| Papers in PDF and LaTeX, READMEs, mathematical explanations and other original research documentation | [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0) | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en) |

Both licenses permit commercial use, modification and redistribution under their respective terms. Each applies to its indicated material to the extent the project can grant rights. No claim is made that purely AI-generated material is necessarily protected by copyright. These grants do not restrict the use of unprotected facts or mathematical ideas.

For the documents, credit *ext-vanishing-counterexample*, v0.1.0, and Augenstern as Experiment Organizer & Project Maintainer. Retain the [CC BY 4.0 link](https://creativecommons.org/licenses/by/4.0/), identify changes and give the source link where practicable. See [scope and third-party notices](THIRD_PARTY_NOTICES.md) for data, code excerpts, fonts and exclusions.
