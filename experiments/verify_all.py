"""Offline replay of the nine main certificates. Standard Python and Node.js.

The mathematics (in particular the upper bound on the tensor square) is in
the paper. This script exercises the exact computations supporting it.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
EXP = ROOT / "experiments"
CERT = ROOT / "certificates"


def run_json(cmd):
    data = subprocess.check_output(cmd, cwd=ROOT)
    return json.loads(data.decode("utf-8-sig"))


def check(script, target, *args):
    driver = [sys.executable, "-B"] if script.endswith(".py") else ["node"]
    actual = run_json([*driver, str(EXP / script), *args])
    expected = json.loads((CERT / (target + ".json")).read_text(encoding="utf-8-sig"))
    if actual != expected:
        raise RuntimeError(f"{script} does not reproduce {target}.json")
    print("PASS", script, "->", target + ".json", flush=True)
    return actual


def arithmetic(b, sizes, n, args):
    # A separate arithmetic check using arbitrary-precision integers.
    f = sum(s*(s+1) for s in sizes)
    d = sum(s + math.comb(s+2, 3) for s in sizes)
    e, rem = divmod(b*(b+1), 3)
    y = e - 3*b
    h = b*b
    assert rem == 0 and n == 4+e+f+h and y > max(s + math.comb(s+2, 3) for s in sizes)
    assert 2*(d-f) == b*(3*b-1) and 3*e-b == h
    # The signs give two separate equalities, both necessary.
    plus = b*(b+1)//2 - 3*f
    minus = b*(b-1)//2 - f
    assert plus == 6*h - 3*e - 3*d >= 0
    assert minus == 3*h - 3*e - d >= 0
    j = 4*f + 9*h - 6*e + 21
    assert j == h + 4*d + 21
    assert b*e > 6*n and e*e > 4*n
    ext3 = b*(b*e-2*f)-2*n*b+j
    assert ext3 > 0
    m = n**4
    assert m < 10**26
    # Uniform norm check, including insertion of K_1 and K_2 bases.
    c = 10**9
    assert c > len(sizes)**5 and 8*3*c*(8*max(sizes)*c**3) < 10**41
    table = run_json(["node", str(EXP / "quartic_table.js"), *args])
    assert table["dimension"] == n and table["denominator"] == 8
    assert int(table["d0"]) == 2*m+1 and int(table["log10_z0"]) == 80*m
    assert table["parameters"] == (2*b+y)*d + 27*h*y < 2**53
    print(f"PASS blocks={len(sizes)} dim={n} dimJ={j} signs=({plus},{minus}) "
          f"Ext^3 lower bound={ext3}", flush=True)
    return j, plus, minus, ext3


def extra_tables():
    n = 2596297
    assert 6*(4*n*n-13297998)+7*13297998+5*(262080+1750329+3) < 25*n*n < 3**30
    assert 2*(4*n*n+262080+1750329+3) < 9*n*n
    assert 10**40*(72*n**2)**2 < 8*10**70
    for z in range(-2,3):
        u,v = 5*max(z,0),5*max(-z,0)
        counts = [v,32-u-3*v,3*(u+v),31-3*u-v,u]
        sizes = [i for i,m in enumerate(counts,62) for _ in range(m)]
        b,e = 1323,583884+z
        h,y = 3*e-b,e-3*b
        d = lambda s:s+math.comb(s+2,3)
        f,D = sum(s*(s+1) for s in sizes),sum(map(d,sizes))
        assert len(sizes)==63 and f==262014 and D==2886846+5*z
        assert 20*max(sizes)<b and 5*y-D==12729
        assert min(d(i)-i for i in sizes)>2*b and max(map(d,sizes))<y
        assert sum(d(s)-2*b for s in sizes[:-7])-4*y>=67738
        assert sum(d(s)-math.comb(s-2,3) for s in sizes)==504125<y
        assert math.comb(b,2)>3*f and b-1>8*max(sizes)
        domain = [b*(b+1)//2-3*f, b*(b-1)//2-f]
        target = [6*h-3*e-3*D,3*h-3*e-D]
        assert domain==[89784,612489] and target==[89784,612489+z]
        ranks = sum(map(min,domain,target))
        assert (sum(target)-ranks,sum(domain)-ranks)==(max(z,0),max(-z,0))
        prefix = ["node",str(EXP/"quartic_table.js"),"--gap="+str(z)]
        table = run_json(prefix)
        nn = 4+e+f+h
        assert table["dimension"]==nn==2596231+4*z
        assert table["parameters"]==(2*b+y)*D+27*b*b*y
        assert int(table["d0"])==2*nn**4+1 and int(table["log10_z0"])==80*nn**4
        right = f"C,{y-1},2"
        coeff = run_json(prefix + ["coefficient","q,1322,2","q,1322,2",right])
        assert max(i for term in coeff["terms"] for i in term[1:])==table["parameters"]-1
    print("PASS grid bounds and five additional explicit tables for gaps -2 through 2")


def main():
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError("Run without Python optimization so assertions remain enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bm-text", type=Path,
                        help="also compare the quadrics with local text extracted from the original PDF")
    args = parser.parse_args()
    text_args = [] if args.bm_text is None else ["--text", str(args.bm_text.resolve())]
    b1 = check("bm_exact.py", "BM_Q", *text_args)
    b2 = check("bm_resolution.py", "BM_resolution_Q")
    assert b1["ext_dims"] == b2["ext_dims"] == [0,36]
    assert b2["betti"] == [2,9,126,2028]
    assert [sum(t) for t in b2["hom_ranks"]] == [47,385,5627]
    check("check_quartic.js", "rank_checks", "--full")
    check("check_middle.js", "middle")
    check("check_eight.js", "eight_blocks")
    check("integer_minors.js", "eight_integers")
    tbl = check("test_table.js", "table_check")
    assert sum(t["triples"] for t in tbl["tiny"]) == 366540
    assert arithmetic(1323, [64]*63, 2596297, []) == (13297998,89586,612423,1014439130292)
    arithmetic(807, [61]*9+[62]*4+[65]+[66]*10, 966777, ["--middle"])
    arithmetic(387, [60]*6+[47,27], 224797, ["--eight"])
    general = check("range.py", "range")
    assert general["cases"] == 1265
    sym = check("crosscheck_table.py", "symbolic")
    assert sum(u["coefficients_tested"] for u in sym) == 232939
    assert sum(u["commutator_columns"] for u in sym) == 224890
    extra_tables()
    print("All nine stored results and the independent integer equalities agree.")


if __name__ == "__main__":
    main()
