"""Exact checks for level polynomial quotients. Only Python stdlib.
Sparse vectors are dictionaries. All ranks over Q. E_i = Hom_k(R_{s-i}, k).
"""
from fractions import Fraction
from itertools import combinations_with_replacement as cwr, product
from pathlib import Path
import argparse, json, re, sys

def addmul(row, src, c=1):
    if not c:
        return
    for i, a in src.items():
        v = row.get(i, 0) + c*a
        if v:
            row[i] = v
        elif i in row:
            del row[i]

def norm(x, a):
    if a == 1:
        return
    if a == -1:
        for i in x:
            x[i] = -x[i]
    else:
        for i in x:
            z = Fraction(x[i], a)
            x[i] = z.numerator if z.denominator == 1 else z

class Span:
    """Echelon basis with largest-index pivots, optionally tracking lifts."""
    def __init__(self):
        self.B, self.lift = {}, {}

    def push(self, column, label=None):
        t = {} if label is None else {label: 1}
        row = dict(column)
        while row:
            i = max(row)
            a = row[i]
            if i not in self.B:
                norm(row, a)
                self.B[i] = row
                if label is not None:
                    norm(t, a)
                    self.lift[i] = t
                return None
            addmul(row, self.B[i], -a)
            if label is not None:
                addmul(t, self.lift[i], -a)
        return t

    def __len__(self):
        return len(self.B)

    def quotient(self, v):
        v = dict(v)
        r = {}
        while v:
            i = max(v)
            if i in self.B:
                addmul(v, self.B[i], -v[i])
            else:
                r[i] = v.pop(i)
        return r

def rank(cols, bound=None):
    b = Span()
    for c in cols:
        b.push(c)
        if bound is not None and len(b) == bound:
            return len(b)
    return len(b)

def kernel(cols):
    b = Span()
    result = {}
    for j, v in cols.items():
        dep = b.push(v, j)
        if dep is not None:
            result[j] = dep
    return result

def act(matrix, vec):
    out = {}
    for j, a in vec.items():
        addmul(out, matrix[j], a)
    return out

def mon(a,b):
    return tuple(sorted(a+b))

def bm_parse(source):
    """Extract coefficient arrays. No code from the PDF is executed."""
    raw = source.split('rel := rel cat [', 1)[1].split('];', 1)[0]
    names = [v+str(i) for i in range(1,10) for v in 'xy']
    polys = []
    for p in ''.join(raw.split()).split(','):
        rel = {}
        terms = re.findall(r'[+-]?[^+-]+', p)
        assert ''.join(terms) == p
        for term in terms:
            match = re.fullmatch(r'([+-]?)(?:(\d+)\*)?([xy][1-9])(?:\^2|\*([xy][1-9]))', term)
            assert match, term
            sign, num, a, b = match.groups()
            t = tuple(sorted([names.index(a), names.index(b or a)]))
            addmul(rel, {t: int(num or 1)}, -1 if sign == '-' else 1)
        polys.append(rel)
    assert len(polys) == 144
    return polys

def pack(polys):
    return [[[int(c), *m] for m,c in sorted(p.items())] for p in polys]

def reduced_relations(data):
    """Canonical primitive rows of the rational quadratic relation subspace."""
    from math import gcd, lcm
    basis={}
    for terms in data:
        row = {(i,j):Fraction(c) for c,i,j in terms}
        for key in sorted(basis):
            if key in row: addmul(row,basis[key],-row[key])
        if not row: continue
        key=min(row)
        row={k:Fraction(v,row[key]) for k,v in row.items()}
        for other in basis.values():
            if key in other:addmul(other,row,-other[key])
        basis[key]=row
    answer=[]
    for key in sorted(basis):
        row=basis[key]
        den=lcm(*(v.denominator for v in row.values()))
        coeffs={k:int(v*den) for k,v in row.items()}
        common=gcd(*coeffs.values())
        answer.append([[c//common,*k] for k,c in sorted(coeffs.items())])
    return answer

def unpack(data):
    return [{tuple(m): c for c,*m in p} for p in data]

class Algebra:
    """Compute the homogeneous parts, including the first zero part."""
    def __init__(self, n, polys, D=4):
        self.n, self.h, self.B, self.rels, self.dims = n, [], [], [], []
        assert all(p and len(set(map(len,p)))==1 for p in polys)
        gens = [(i,) for i in range(n)]
        self.gens = gens
        self.mulcache = {}
        for d in range(D+1):
            basis = list(cwr(range(n), d))
            rel = Span()
            for p in polys:
                if len(next(iter(p))) == d:
                    rel.push(p)
            if d:
                for m in gens:
                    for p in self.rels[d-1].B.values():
                        rel.push({mon(j,m):v for j,v in p.items()})
            self.rels.append(rel)
            self.dims.append([len(basis), len(rel)])
            b = [t for t in basis if t not in rel.B]
            if not b:
                break
            self.B.append(b)
            self.h.append(len(b))
        else:
            raise ValueError('last component nonzero, raise D')
        assert self.B[1] == gens
        self.s = len(self.B)-1
        self.r = self.h[-1]
        self.soc = []
        for d,B in enumerate(self.B):
            cols = [{(i,z):a for i in gens for z,a in self.mult(i,j).items()} for j in B]
            self.soc.append(len(B)-rank(cols))
        if any(self.soc[:-1]):
            raise ValueError(f'nonlevel ring, soc={self.soc}')

    def mult(self, a, b):
        if len(a)+len(b)>self.s:
            return {}
        m=mon(a,b)
        if m not in self.mulcache:
            self.mulcache[m]=self.rels[len(m)].quotient({m:1})
        return self.mulcache[m]

def analyze(A, verbose=False):
    r, s, B, h, gens = A.r, A.s, A.B, A.h, A.gens
    S = B[s]
    cover, K, KA = [], [], []
    for d in range(s+1):
        eps = {(i,m):{p:A.mult(m,p)[i] for p in B[s-d] if i in A.mult(m,p)}
               for i in S for m in B[d]}
        M = kernel(eps)
        assert len(eps)-len(M)==h[s-d]
        assert all(not act(eps,v) for v in M.values())
        cover.append(eps)
        K.append(M)
    M = {i:v for Md in K for i,v in Md.items()}
    def timesF(x,v):
        res={}
        for (i,m),a in v.items():
            addmul(res, {(i,p):c for p,c in A.mult(x,m).items()}, a)
        return res
    for x in gens:
        T = {}
        for j,v in M.items():
            u = timesF(x,v)
            coords = {l:a for l,a in u.items() if l in M}
            assert act(M,coords)==u
            T[j] = coords
        KA.append(T)
    mu = [len(K[d])-rank(T[j] for T in KA for j in K[d-1]) for d in range(s+1)]
    dims, prod, bal, tor1, tor2, crosses = [], [], [], [], [], []
    symm, alt = [], []
    def pairs(d):
        return [(x,y) for i in range(s+1) if 0<=d-i<=s for x in K[i] for y in K[d-i]]
    def times2(x,y):
        u = {}
        for (i,m),a in M[x].items():
            for (j,n),b in M[y].items():
                addmul(u, {(i,j,p):c for p,c in A.mult(m,n).items()},a*b)
        return u
    def balancing(d):
        for x,y in pairs(d-1):
            for T in KA:
                z = {(p,y):v for p,v in T[x].items()}
                addmul(z, {(x,p):v for p,v in T[y].items()}, -1)
                if z:
                    yield z
    for d in range(2*s+1):
        P = pairs(d)
        if d<=s:
            eps = cover[d]
            c = {(i,j,m):{(0,j,l):v for l,v in eps[i,m].items()} |
                            {(1,i,l):v for l,v in eps[j,m].items()}
                 for i,j,m in product(S,S,B[d])}
            J = len(c) - rank(c.values())
            for a,sign in [(symm,1),(alt,-1)]:
                rows=[]
                for (i,j,m),z in c.items():
                    if i<j:
                        t=dict(z)
                        addmul(t, c[j,i,m], sign)
                        rows.append(t)
                    if i==j and sign==1:
                        rows.append(z)
                a.append(len(rows)-rank(rows))
            assert J==alt[-1]+symm[-1]  # characteristic zero only
        else:
            J=0
        R = rank((times2(x,y) for x,y in P),J) if J else 0
        # The product kills balanced relations. Their rank is at most dim(P)-R.
        H = rank(balancing(d),len(P)-R) if len(P)>R else 0
        assert 0<=R<=J and R+H<=len(P)
        dims.append(len(P))
        crosses.append(J)
        prod.append(R)
        bal.append(H)
        tor1.append(J-R)
        tor2.append(len(P)-H-R)
        if verbose:
            print(d,len(P),J,R,H,tor1[-1],tor2[-1], file=sys.stderr,flush=True)
    E2 = [r*r*h[i]-2*r*len(K[i])+crosses[i] for i in range(s+1)]
    homE = sum(E2)
    homK = sum(tor1)+r*sum(h)-homE
    return dict(poly_dim_rank=A.dims,h=h, socle=A.soc, E=h[::-1],
                K=[len(z) for z in K], generators_K=mu, kk_ground=dims,
                balancing_rank=bal, J=crosses,J_symmetric=symm,J_alternating=alt,
                product_rank=prod,tor1=tor1,tor2=tor2,ext_dims=[sum(tor1),sum(tor2)],
                EE=E2,hom_E_F_K_to_R=[homE,r*sum(h),homK])

def tests():
    assert rank([{1:2,2:3},{1:1,2:2}])==2
    assert rank([{1:2,2:3},{1:4,2:6}])==1
    for n in range(1,5):
        sqzero=Algebra(n,[{t:1} for t in cwr(range(n),2)])
        v=analyze(sqzero)
        expected=[(n*n-1)*n-n, (n*n-1)*(n*n-1)] if n>1 else [0,0]
        assert v['ext_dims']==expected
    a=Algebra(2,[{(0,0):1},{(1,1):1}])
    assert a.h==[1,2,1] and analyze(a)['ext_dims']==[0,0]

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--text',type=Path)
    parser.add_argument('--extract',action='store_true')
    parser.add_argument('--verbose',action='store_true')
    args=parser.parse_args()
    tests()
    path=Path(__file__).resolve().parent/'bm144.json'
    if args.text:
        v=reduced_relations(pack(bm_parse(args.text.read_text(encoding='utf-8'))))
        if args.extract:
            print('[\n'+',\n'.join(json.dumps(z,separators=(',',':')) for z in v)+'\n]')
            sys.exit(0)
        assert v == json.loads(path.read_text())
    A=Algebra(18,unpack(json.loads(path.read_text())))
    z=analyze(A,args.verbose)
    print(json.dumps(z,indent=2))
