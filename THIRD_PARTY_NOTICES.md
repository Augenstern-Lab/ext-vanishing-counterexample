# License scope and third-party notices

This file identifies materials and sources. The two complete license texts in the repository govern their respective grants. The project offers only rights it holds or can license. It makes no assertion that every AI-generated passage or program attracts copyright.

## Scope by material

| Material | Scope |
|---|---|
| Original software, including `*.lean`, `*.py`, `*.js`, `*.cjs`, original Lake and CI configuration, and executable code excerpts | [Apache License 2.0](LICENSE) · [Official plain text](https://www.apache.org/licenses/LICENSE-2.0.txt) |
| Papers, including typesetting source, PDFs and appendices, Markdown, mathematical exposition, original explanatory annotations and release documentation | [CC BY 4.0](LICENSE-CC-BY-4.0) · [Official plain text](https://creativecommons.org/licenses/by/4.0/legalcode.txt) |
| Numerical certificates, bibliography, citation metadata and checksum lists | Original selection, arrangement or documentation, where protected and licensable, is offered under CC BY 4.0. No exclusive rights are asserted in mathematical facts, hash values or bibliographic facts. |
| Third-party works, marks, external software, embedded fonts and the license texts themselves | Their own terms apply. Neither project license purports to relicense them. |

The two project licenses apply by subject matter. See the [README](README.md) for attribution and the [contribution record](AI_DISCLOSURE.md) for the maintainer's role. The sample notice in the Apache appendix belongs to the official text.

## Mathematical sources and numerical controls

The question and the 48-dimensional control algebra come from Bernhard Böhmler and René Marczinzik, [*Tor and Ext vanishing results for commutative Artinian rings*](https://arxiv.org/abs/2608.09701), §4 and Theorem 2.1, respectively. The [control input](experiments/bm144.json) records a normalized basis for the rational space of quadratic relations. The coordinates in [the second calculation](experiments/bm_resolution.py) describe the same mathematical example. The programs use those data to test the calculations. The authors' mathematical contribution is credited to them. No grant over their article, program or source presentation is made. The paper, Magma source and extracted article text are absent from this distribution. See [numerical provenance](experiments/README.md).

The reports retain their literature citations. No third-party journal template, external article, screenshot, private correspondence or external source archive is bundled.

## External software

The project imports Lean and Mathlib. The [lock file](Lean/lake-manifest.json) and [dependency list](audit/manifests/dependencies.tsv) identify the external packages, their origins and commits. They contain references only. The software and its original notices remain with each upstream distribution. This package includes no vendored Lean, Mathlib, package caches, third-party Python or Node modules, TeX classes or GitHub Action sources. The [manual workflow](.github/workflows/verify.yml) references an external checkout action.

## Embedded font subsets

The PDFs contain document subsets. No standalone font software is bundled. Copyright and license information in the embedded fonts is retained. The document license does not apply to the font programs.

| Font in the supplied PDFs | Rights and source |
|---|---|
| Noto Serif CJK SC Regular 2.003 | © 2017–2024 Adobe. [Upstream Serif license](https://github.com/notofonts/noto-cjk/blob/main/Serif/LICENSE), SIL Open Font License 1.1. |
| Noto Sans CJK SC Bold 2.004 | © 2014–2021 Adobe. [Upstream Sans license](https://github.com/notofonts/noto-cjk/blob/main/Sans/LICENSE), SIL Open Font License 1.1. |
| Computer Modern outlines and mathematical symbols from AMSFonts, including CM, MSAM and MSBM | © 1997, 2009 American Mathematical Society. [AMSFonts](https://ctan.org/pkg/amsfonts), SIL Open Font License. Reserved font names are retained in the embedded notices. |
| Euler Fraktur EUFM10 | © 1997, 2009, 2011 American Mathematical Society. [AMSFonts](https://ctan.org/pkg/amsfonts), SIL Open Font License. Reserved Font Name EUFM10. |
| Latin Modern Roman, Mono and Sans 2.004 | © 2003, 2009 B. Jackowski and J. M. Nowacki on behalf of TeX users groups. [Latin Modern](https://ctan.org/pkg/lm), GUST Font License. |

See the [SIL Open Font License FAQ, §§1.10–1.15](https://openfontlicense.org/ofl-faq/) on document embedding. Rebuilders should obtain fonts from their respective distributions and retain the applicable notices.
