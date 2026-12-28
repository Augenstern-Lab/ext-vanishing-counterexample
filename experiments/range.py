"""Exact parameter checks for Section 10, without constructing generic matrices.

Usage: python experiments/range.py [type a1 a2]
No arguments runs a fixed regression suite. With arguments this gives one
admissible size for the two prescribed Ext lengths, if the sufficient
progression test succeeds. Failure of that test says nothing about existence.
"""
from math import comb
import json
import sys


def pp(x):
    return x * (x+1)//2


def pm(x):
    return x * (x-1)//2


def d(s):
    return s+comb(s+2,3)


def witness(r, a1, a2):
    if r < 3 or min(a1, a2) < 0:
        raise ValueError("require type >= 3 and nonnegative lengths")
    delta = a1 - a2
    v, rem = divmod(delta, r-2)
    # Two consecutive points of the arithmetic progression straddling zero.
    if pm(r)*rem > a1:
        v += 1
    x = pm(r)*(delta-(r-2)*v)
    if not -a2 <= x <= a1:
        assert a1+a2+1 < pm(r)*(r-2) and rem
        raise ValueError("outside this sufficient test; no nonexistence claim")
    h0 = -r*delta+(r-1)**2*v
    h1 = -(r+1)**2*delta + r*(r**2-2)*v
    A, B = r**3*(r-1)*(r-2), r*(r*r-2*r-2)
    assert A > B > 0
    l = r-1
    g = r*r+1
    S = max(8, 2*l+3, 1+3*abs(h1)//(A-B))
    while True:
        b = r*(r-1)*(r-2)*S**2
        e0, err = divmod(b*(b+1), r*(r-2))
        assert not err
        L0, err = divmod(r*b*b-(r*r-2*r-2)*b, (r-1)*(r-2))
        assert not err and L0 == A*S**4-B*S**2
        e = e0+h0
        H, y = r*e-b, e-r*b
        mult = {S-1: 0, S: (A-B)*S, S+1: (4*A+2*B)*S,
                S+2: (A-B)*S, S+3: 0}
        if h1 >= 0:
            for i, u in enumerate((-1,3,-3,1)):
                mult[S+i] += u*h1
        else:
            for i, u in enumerate((1,-3,3,-1)):
                mult[S+i-1] += u*(-h1)
        assert min(mult.values()) >= 0
        mult = {s:m for s,m in mult.items() if m}
        N = sum(mult.values())
        f = sum(m*s*(s+1) for s,m in mult.items())
        D = sum(m*d(s) for s,m in mult.items())
        assert D-f == L0+h1 == sum(m*comb(s,3) for s,m in mult.items())
        assert N == 6*A*S
        # Compute a rigorous lower bound after deleting any one group.
        count = (N+g-1)//g
        ndel = count
        rows = D-N*l*b
        for s,m in sorted(mult.items(), reverse=True):
            take = min(count,m)
            rows -= take*(d(s)-l*b)
            count -= take
        assert count == 0
        bound3 = sum(m*(d(s)-comb(s-2*l+2,3)) for s,m in mult.items())
        q = max(mult)
        margins = {
            "points": N-ndel-comb(r+3,4),
            "local_columns": comb(min(mult)+2,3)-l*b-1,
            "rows_in_one_block": y-d(q)-1,
            "rho1_after_deletion": rows-(r+1)*y,
            "rho2": (r+2)*y-D,
            "low_rank": b-2-4*pp(l)*q,
            "high_rank": pm(b)-pp(l)*f-1,
            "tensor3": y-bound3-1,
            "tensor4": b-g*l*q-1,
        }
        # These use the dimensions of the actual sign spaces, independently
        # of the formula for the arithmetic progression.
        k = [pp(b)-pp(l)*f, pm(b)-pm(l)*f]
        c = [pp(r)*H-r*e-pp(l)*D, pm(r)*H-r*e-pm(l)*D]
        assert c[0]-k[0] == x and c[1]-k[1] == delta-x
        a2p = max(-x,0)
        ranks = [k[0]-a2p, k[1]-(a2-a2p)]
        if min(margins.values()) >= 0 and min(ranks) >= 0:
            break
        S *= 2
    assert all(z <= min(kj,cj) for z,kj,cj in zip(ranks,k,c))
    assert [sum(c)-sum(ranks),sum(k)-sum(ranks)] == [a1,a2]
    dimJ = l*l*f + r*r*H-2*r*e + r**3-2*r
    dimM = b*b + l*l*D + r**3-2*r
    assert dimJ-dimM == delta
    return dict(type=r,Ext=[a1,a2],S=S,blocks=N,sizes=sorted(mult.items()),
                hilbert=[1,e,f,H,r],first_syzygy_generators=b,dimension_J=dimJ,
                tensor_length=dimM,domains=k,targets=c,ranks=ranks,margins=margins)


def regression():
    cases = [(r,0,0) for r in range(3,101)]
    cases += [(3,a,b) for a in range(26) for b in range(26)]
    cases += [(3,0,10**30),(3,10**30,0),(3,10**30,10**30+1)]
    for r in range(4,65):
        step = pm(r)*(r-2)
        for x in (0,1,step//2,step-2,step-1):
            cases.append((r,x,step-1-x))
        cases += [(r,0,r-2),(r,r-2,0),(r,1,1)]
    for args in cases:
        witness(*args)
    return dict(cases=len(cases),samples=[witness(*args) for args in
                     [(3,1,0),(3,0,1),(3,27,19),(4,0,0),(5,18,11),(7,5,5)]])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without optimization")
    if len(sys.argv) not in (1,4):
        raise SystemExit("usage: python experiments/range.py [type a1 a2]")
    value = regression() if len(sys.argv) == 1 else witness(*map(int,sys.argv[1:]))
    print(json.dumps(value,indent=2))
