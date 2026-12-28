# Verifying v0.1.0

Run these commands in an extracted copy of the repository. All project inputs for the default checks are included. The Lean toolchain, Mathlib and other locked packages, interpreters and typesetting tools are external dependencies. See the [audit summary](AUDIT_SUMMARY.md) for the results of the earlier full run, reused here after a byte comparison.

## 1. Check the files offline

With Python 3.10 or newer and assertions enabled, run this from the repository root. Use `python3` in place of `python` if needed.

```sh
python -B scripts/check_release.py
```

This checks [the distribution manifest](SHA256SUMS.txt), the [119 audited core inputs](audit/manifests/core.sha256), the [two additional entry points](audit/manifests/entrypoints.sha256), the dependency inventory, local Markdown links and selected source properties. It does not execute Lean. Check the ZIP against the separate SHA-256 file before extraction. The internal manifest omits its own digest. These checks detect differences relative to the specified hashes. They do not authenticate the publisher.

## 2. Obtain dependencies

Install Git and elan. For a new installation run the following commands. A populated cache with the exact locked dependency checkouts and build products can be reused.

```sh
cd Lean
lean --version
lake --version
lake exe cache get
cd ..
```

The earlier audit used Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`), Lake `5.0.0-src+6be762c` and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Use the [toolchain pin](Lean/lean-toolchain), [lock file](Lean/lake-manifest.json) and [nine package commits](audit/manifests/dependencies.tsv). Avoid `lake update` for this version. The verification script checks the package commits and Git status. Ignored binary cache contents need their own source of trust. See the [Mathlib cache documentation](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Cache/README.md).

## 3. Check the Lean proof and paper map

```sh
python -B scripts/verify_lean.py --threads 4
python -B scripts/check_map.py
```

The first command builds the library, checks declarations and axioms, checks the witness, replays a dependency closure into an empty environment and runs the module checker. Expect `VERIFICATION PASS: all`. Lower the build worker count if memory is tight. The replay uses one worker. The earlier run used six build workers with external dependency caches and no prebuilt project objects. A warm build may compile fewer modules.

The second command checks the [correspondence table](FORMALIZATION_MAP.md), numbering, selected bilingual statements and Lean declaration names. Expect `MAP PASS` with 38 rows and 61 distinct declarations. Logs go to `.verification/`. To inspect the stages directly, the equivalent individual Lean commands inside `Lean/` are

```sh
lake build Ext12
lake env lean Audit.lean
lake env lean RationalWitness.lean
lake env lean FreshClosure.lean
lake env leanchecker -v Ext12
```

For manual replay set `LEAN_NUM_THREADS=1` using the appropriate shell environment. In a POSIX shell use `export LEAN_NUM_THREADS=1`. In PowerShell use `$env:LEAN_NUM_THREADS='1'`. The [wrapper](Lean/RationalWitness.lean) is separate from the library. After a successful library build you can also compile and replay this module separately in `Lean/`.

```sh
lake env lean -o .lake/build/lib/lean/RationalWitness.olean RationalWitness.lean
lake env leanchecker -v RationalWitness
```

See [the full witness](docs/STATEMENT.md) and [the audit summary](AUDIT_SUMMARY.md) for expected types, axiom sets and the two compiler-generated entries excluded as replay roots. All checks use one Lean implementation. There is no general inference from a clean type check to correctness of the informal interpretation.

## 4. Optional numerical checks

Run from the root with Python and Node.js. The earlier calculations used Python 3.12.16 and Node.js 24.22.2.

```sh
python -B scripts/recompute.py
python -B experiments/verify_all.py
python -B Lean/tools/check_interpolation.py
node Lean/tools/table_check.cjs
```

The commands cover independent finite calculations, nine stored comparisons, two regenerated interpolation certificates and selected coordinates of the [lookup program](experiments/quartic_table.js). The interpolation check creates `Lean/reports/interpolation.txt` locally. The separate generator writes Lean source when invoked directly, so use the check script above. No private log or extracted article is needed. See [numerical provenance](experiments/README.md).

## 5. Rebuild the reports

Install Tectonic and make the two static Noto faces in the table available to the font resolver. The files are from the [Serif](https://github.com/notofonts/noto-cjk/tree/main/Serif/OTF/SimplifiedChinese) and [Sans](https://github.com/notofonts/noto-cjk/tree/main/Sans/OTF/SimplifiedChinese) distributions. The Chinese source selects faces by name. Tectonic on the test system used Fontconfig. A system installation or a Fontconfig directory containing these two public fonts suffices. Variable fonts with similar names can fail with this driver.

| File | SHA-256 of the face used |
|---|---|
| `NotoSerifCJKsc-Regular.otf` | `2a2eae2628df83556c54018c41e20fa532c1b862c5256ae8b3f23feb918d12ca` |
| `NotoSansCJKsc-Bold.otf` | `b5f0d1a190a7f9b43c310a8850630af12553df32c4c050543f9059732d9b4c0a` |

```sh
python -B scripts/build_papers.py
```

The command writes to `.verification/paper/` and leaves the supplied PDFs intact. With an existing TeX resource cache, add `--only-cached`. The final local build used Tectonic 0.17.0+20260731 with that flag and `SOURCE_DATE_EPOCH=0`. It produced 30 English pages, 12 Chinese pages and four pages for the companion. Binary output and pagination can depend on the typesetter and fonts. See [font notices](THIRD_PARTY_NOTICES.md).

## 6. Recreate the distribution

```sh
python -B scripts/pack.py ../copy-v0.1.0.zip
```

Choose an unused file outside the project. The packer processes only manifest members and the manifest, normalizes ZIP entry metadata, then reopens the archive and verifies the member digests and CRCs. Across Python or zlib versions compare the member hashes. The [CI workflow](.github/workflows/verify.yml) is manually dispatched, with read-only repository permissions. It does not publish anything. No hosted run or cold installation on another machine is claimed.
