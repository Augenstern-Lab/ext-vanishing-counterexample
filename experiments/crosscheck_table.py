"""Independent polynomial reconstruction of the indexed multiplication law.

This file constructs all products in small versions of the abstract table.
It enumerates basis triples instead of using the index and coordinate
expressions of quartic_table.js. Products are stored as integer polynomials
for eight times the structure constants. The comparison is coefficientwise,
without choosing parameter values or computing numerical matrix ranks.
"""
from itertools import combinations_with_replacement as cwr, product, combinations
from collections import defaultdict
from pathlib import Path
from functools import lru_cache
import json
import subprocess

ROOT = Path(__file__).resolve().parent.parent

# This routine only exports the results under test.
EXPORT = """
const {makeTable} = require('./experiments/quartic_table.js');
const spec = JSON.parse(process.argv[1]);
const t = makeTable(spec.ss.length, spec.ss, spec.b, spec.y);
const basis = [...t.basis()];
const items = [];
for(let i=0;i<basis.length;i++)for(let j=i;j<basis.length;j++){
  for(let z=0;z<basis.length;z++){
    const row = t.coefficient(basis[i],basis[j],basis[z]);
    if(row.length)items.push([i,j,z,row]);
  }
}
console.log(JSON.stringify({basis,items,parameters:t.parameters}));
"""


def add(dest, src, c=1):
    for ij, val in src.items():
        x = dest.get(ij, 0) + c*val
        if x:
            dest[ij] = x
        else:
            dest.pop(ij, None)


def product_add(dest, p, q, c=1):
    for i,a in p.items():
        for j,b in q.items():
            ij = tuple(sorted(i+j))
            x = dest.get(ij, 0) + c*a*b
            if x:
                dest[ij] = x
            else:
                dest.pop(ij, None)


def proj8(i,j,k):
    # Build the full elementary map, compute both of its contractions,
    # and apply the 27-coordinate projection without sparse special cases.
    triples = list(product(range(3), repeat=3))
    F = {ix: int(ix == (k,i,j)) for ix in triples}
    r = [sum(F[a,a,m] for a in range(3)) for m in range(3)]
    s = [sum(F[a,m,a] for a in range(3)) for m in range(3)]
    G = {(a,x,y): 8*F[a,x,y] - (a==x)*(3*r[y]-s[y]) - (a==y)*(3*s[x]-r[x])
         for a,x,y in triples}
    for m in range(3):
        assert sum(G[a,a,m] for a in range(3)) == 0
        assert sum(G[a,m,a] for a in range(3)) == 0
    return {h:v for h,v in G.items() if v}


def check(ss, b, y):
    points = list(range(1,len(ss)+1))
    size = dict(zip(points,ss))
    labels = {j:(1,j,j**5) for j in points}
    planes = {j:((-j,1,0),(-j**5,0,1)) for j in points}
    W = range(3)
    q0 = [("q",v,i) for v,i in product(range(b),W)]
    Y = [("y",a) for a in range(y)]
    Q = q0+Y
    P = [(tag,j,x,z) for j in points for tag in ("p","d")
         for x,z in cwr(range(size[j]),2)]
    B = [("B",v,i,j) for v,i,j in product(range(b),W,W) if (i,j)!=(2,2)]
    B += [("C",a,i) for a,i in product(range(y),W)]
    top = [("s",i) for i in W]
    basis = [("one",)] + Q + P + B + top
    n = len(basis)
    index = {x:i for i,x in enumerate(basis)}
    assert len(index)==n

    # Enumerate the actual coordinates and label the indeterminates once.
    T = {j:list(range(size[j]))+list(cwr(range(size[j]),3)) for j in points}
    num = 0
    u, eta, Xi = {}, {}, {}
    for j in points:
        for v,h,c in product(range(b),range(2),T[j]):
            u[j,v,h,c] = num
            num += 1
    for j in points:
        for a,c in product(range(y),T[j]):
            eta[j,a,c] = num
            num += 1
    for ix in product(range(b),range(b),range(y),W,W,W):
        Xi[ix] = num
        num += 1

    coord = {}
    for j in points:
        for c in T[j]:
            for x in q0:
                coord[x,j,c] = {(u[j,x[1],h,c],): planes[j][h][x[2]]
                                for h in range(2) if planes[j][h][x[2]]}
            for a in Y:
                coord[a,j,c] = {(eta[j,a[1],c],):1}

    @lru_cache(None)
    def mu(x,z):
        out = defaultdict(dict)
        for j in points:
            for h,t in product(range(size[j]),repeat=2):
                a,c = sorted((h,t))
                product_add(out["p",j,a,c],coord[x,j,h],coord[z,j,t])
            for i,h in cwr(range(size[j]),2):
                for m in range(size[j]):
                    triple = tuple(sorted((i,h,m)))
                    product_add(out["d",j,i,h],coord[x,j,triple],coord[z,j,m])
                    product_add(out["d",j,i,h],coord[z,j,triple],coord[x,j,m])
        return out

    proj = {(i,j,k):proj8(i,j,k) for i,j,k in product(W,repeat=3)}
    for (i,j,k),p in proj.items():
        assert {(a,v,u):c for (a,u,v),c in p.items()} == proj[j,i,k]

    def cubic8(x,z,m,k):
        inp = [x,z,m]
        a = [i for i in inp if i[0]=="y"]
        if len(a)!=1:
            return {}
        (_,v,i),(_,w,j) = [i for i in inp if i[0]=="q"]
        out = {}
        for f,g,h,l in ((v,w,i,j),(w,v,j,i)):
            for ix,val in proj[h,l,k].items():
                add(out,{(Xi[(f,g,a[0][1])+ix],):val})
        return out

    # Basis elements of B as actual functions on W x Q.
    def read(Bv):
        if Bv[0]=="C":
            return Bv[2],("y",Bv[1])
        return Bv[2],("q",Bv[1],Bv[3])

    def beta(Bv):
        data = {read(Bv):1}
        if Bv[0]=="B" and Bv[2]==Bv[3]:
            data[2,("q",Bv[1],2)] = -1
        return data

    table = defaultdict(dict)
    def put(x,z,h,pol):
        if not pol:
            return
        i,j,k = index[x],index[z],index[h]
        assert k not in table[i,j]
        table[i,j][k] = pol
        table[j,i][k] = pol

    for x in basis:
        put(basis[0],x,x,{():8})
    for x,z in cwr(Q,2):
        for h,p in mu(x,z).items():
            put(x,z,h,{ij:8*v for ij,v in p.items()})
        for Bv in B:
            k,m = read(Bv)
            put(x,z,Bv,cubic8(x,z,m,k))
    for x,p in product(Q,P):
        other = ("d" if p[0]=="p" else "p",)+p[1:]
        for Bv in B:
            k,m = read(Bv)
            pol = {}
            add(pol,mu(x,m)[other],8*labels[p[1]][k])
            put(x,p,Bv,pol)
    for x,Bv in product(Q,B):
        for (k,z),v in beta(Bv).items():
            if x==z:
                put(x,Bv,top[k],{():8*v})
    for p in P:
        if p[0]=="p":
            dual = ("d",)+p[1:]
            for k in W:
                put(p,dual,top[k],{():8*labels[p[1]][k]})

    # Compare each polynomial, including zero coordinates. No truncation,
    # evaluation, hashing or modular reduction enters this comparison.
    spec = json.dumps(dict(ss=ss,b=b,y=y))
    ans = json.loads(subprocess.check_output(["node","-e",EXPORT,spec],cwd=ROOT))
    assert [tuple(x) for x in ans["basis"]]==basis and ans["parameters"]==num
    actual = {}
    for i,j,h,terms in ans["items"]:
        p={}
        for c,*inds in terms:
            assert all(0<=k<num for k in inds)
            add(p,{tuple(sorted(inds)):int(c)})
        assert (i,j,h) not in actual and p
        actual[i,j,h]=p
    expected={(i,j,h):p for (i,j),a in table.items() if i<=j for h,p in a.items()}
    assert actual==expected

    # Test all compositions of multiplications over the polynomial ring.
    # For commutative multiplication, associativity is equivalent to the
    # equality of L_i L_j and L_j L_i for every pair of basis elements.
    tests=0
    for i,j in combinations(range(n),2):
        for k in range(n):
            residual = defaultdict(dict)
            for a,b_,sign in [(i,j,1),(j,i,-1)]:
                for h,p in table[b_,k].items():
                    for l,q in table[a,h].items():
                        product_add(residual[l],p,q,sign)
            assert not any(residual.values()), (i,j,k)
            tests += 1

    # A direct test of the vanishing of the end terms on the bar chains.
    # Evaluate sum_i q_i(v) lambda_i on each basis element.
    for v,k in product(range(b),range(n)):
        rel = {}
        for i in W:
            arg = index["q",v,i]
            add(rel,table[arg,k].get(index["s",i],{}))
        assert not rel
    # Check the trace identity for the cubic perturbation itself.
    for v,x,z in product(range(b),Q,Q):
        rel={}
        for k in W:
            add(rel,cubic8(("q",v,k),x,z,k))
        assert not rel
    return dict(sizes=ss,b=b,y=y,dimension=n,parameters=num,
                coefficients_tested=n*n*(n+1)//2,
                nonzero_coefficients=len(expected),
                terms=sum(map(len, expected.values())),commutator_columns=tests,
                trace_tests=b*len(Q)**2,bar_endpoint_tests=b*n)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run without optimization")
    examples=[([1,1,1],1,2),([1,2,3],2,3),([2,2,2,2],2,3)]
    print(json.dumps([check(*args) for args in examples],indent=2))
