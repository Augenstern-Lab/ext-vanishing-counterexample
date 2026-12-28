"""Offline v0.1.0 inventory checks. Run before any build, with Python 3.10+."""
from collections import Counter
from pathlib import Path, PurePosixPath
from urllib.parse import unquote, urlsplit
import hashlib
import json
import re
import unicodedata

if not __debug__:
    raise SystemExit("Run without -O")
root = Path(__file__).resolve().parents[1]


def read(name):
    return (root / name).read_text(encoding="utf-8-sig")


def digest(name):
    return hashlib.sha256((root / name).read_bytes()).hexdigest()


def parse(manifest):
    entries = {}
    for line in read(manifest).splitlines():
        expected, name = line.split("  ", 1)
        rel = PurePosixPath(name)
        assert re.fullmatch("[0-9a-f]{64}", expected), name
        assert name and name not in entries and rel.as_posix() == name
        assert not rel.is_absolute() and ".." not in rel.parts and not re.search(r"[:\\]", name)
        file = root / name
        assert file.is_file() and file.resolve().is_relative_to(root), name
        assert not any((root / part).is_symlink() for part in [rel, *rel.parents]), name
        assert digest(name) == expected, name
        entries[name] = expected
    return entries


def local_links(files):
    targets = set(files) | {"SHA256SUMS.txt"}
    targets.update(parent.as_posix() for file in files for parent in PurePosixPath(file).parents)
    total = 0
    for name in sorted(files):
        if not name.endswith(".md"):
            continue
        body = re.sub(r"```.*?```", "", read(name), flags=re.S)
        for uri in re.findall(r"\]\(([^)\s]+)\)", body):
            link = urlsplit(uri)
            if link.scheme:
                assert link.scheme == "https" and link.hostname and not link.username, uri
            elif link.path:
                target = (root / name).parent.joinpath(unquote(link.path)).resolve()
                assert not link.netloc and target.is_relative_to(root), uri
                assert target.relative_to(root).as_posix() in targets and target.exists(), (name, uri)
                total += 1
    return total


def check():
    expected = {
        "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
        "LICENSE-CC-BY-4.0": "9ba9550ad48438d0836ddab3da480b3b69ffa0aac7b7878b5a0039e7ab429411",
        "audit/manifests/core.sha256": "be63db023c1dd4565d9cfc35c407a7847c7438fa1850a1e50f23318359b53a90",
        "audit/manifests/entrypoints.sha256": "f6347f46adf4a2e3ee2a42fd295e0f5fa25d998fd73e9d560123c301657d23f9",
    }
    for file, sha in expected.items():
        assert digest(file) == sha, file
    core = parse("audit/manifests/core.sha256")
    extra = parse("audit/manifests/entrypoints.sha256")
    files = parse("SHA256SUMS.txt")
    assert len(core) == 119 and set(extra) == {"Lean/RationalWitness.lean", "Lean/FreshClosure.lean"}
    assert (core | extra | expected).items() <= files.items()
    assert "SHA256SUMS.txt" not in files
    assert len({s.casefold() for s in files}) == len(files)
    forbidden = {".git", ".lake", ".verification", "__pycache__", "local-records", "reports"}
    for name in files:
        assert not forbidden.intersection(PurePosixPath(name).parts), name
        assert not name.lower().endswith((".zip", ".olean", ".dll", ".exe", ".key", ".log")), name
    print("Verified", len(files), "members plus the manifest, both licenses and 121 audited inputs.")
    mods = [name[5:-5].replace("/", ".") for name in core
            if name.endswith(".lean") and name != "Lean/Audit.lean"]
    assert len(mods) == 115
    assert {f.stem for f in (root / "Lean/Ext12").glob("*.lean")} == {
        n.split(".")[1] for n in mods if n != "Ext12"}
    assert Counter(re.findall(r"^public import (Ext12\.\w+)", read("Lean/Ext12.lean"), re.M)) == Counter(
        n for n in mods if n != "Ext12")
    assert {k for k in files if k.endswith(".lean")} == {k for k in core | extra if k.endswith(".lean")}
    suspect = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|"
                         r"implemented_by|extern|unsafe|partial|run_cmd|addDecl|setEnv)\b")
    for mod in mods + ["RationalWitness"]:
        source = read("Lean/" + mod.replace(".", "/") + ".lean")
        assert not suspect.search(source), mod
        assert not any(unicodedata.category(x) == "Cf" for x in source), mod
    wt = read("Lean/RationalWitness.lean")
    assert wt.split("theorem rational_witness :", 1)[1].split(" := by\n  obtain", 1)[0] in read("docs/STATEMENT.md")
    ax = re.findall(r"^#print axioms (\S+)", wt, re.M)
    assert len(ax) == 9 and all("`" + n + "`" in read("AUDIT_SUMMARY.md") for n in ax)
    pins = read("audit/manifests/dependencies.tsv").splitlines()[1:]
    lock = json.loads(read("Lean/lake-manifest.json"))["packages"]
    assert len(lock) == len(pins) == 9
    assert set(pins) == {"\t".join([pkg["name"], pkg["rev"], pkg["url"]]) for pkg in lock}
    print("115 library modules, witness type, nine axiom targets and nine dependency pins match.")
    print("Checked", local_links(files), "local Markdown links.")
    print("This static check runs no proofs. Use scripts/verify_lean.py to run Lean.")


if __name__ == "__main__":
    check()
