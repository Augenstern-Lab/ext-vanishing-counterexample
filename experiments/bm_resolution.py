"""Independent verification of BM via five symmetric tensors and four free terms.
Python 3.10+, stdlib only. Uses fraction-free integer echelon steps.
No dependency on bm_exact. Run the two checks over the same input bm144.json.
"""
from itertools import combinations_with_replacement as multisets
from math import gcd
from pathlib import Path
import json

# A string ijk represents the symmetric coordinate on the unordered triple.
G = [set(r.split()) for r in [
    '159 228 234 256 469 788', '155 168 235 378 445 479 599',
    '117 156 247 268 389', '124 133 368 566 679', '115 137 258 269 448 577']]

def triple(i,j,k):
    """Coordinates at the two elements dual to canonical generators."""
    key=''.join(str(h//2+1) for h in sorted([i,j,k]))
    p=sum(h%2 for h in (i,j,k))
    return (int(key in G[p+1]),int(key in G[p]))

def primitive(x, y):
    if not x:
        return
    d=0
    for z in (x,y):
        for a in z.values():
            d=gcd(d,a)
            if d==1:
                return
    if d>1:
        for z in (x,y):
            for k in z:
                z[k]//=d

def linear(x,u,y,v):
    z={i:a*u for i,a in x.items()}
    for i,b in y.items():
        n=z.get(i,0)+v*b
        if n:
            z[i]=n
        elif i in z:
            del z[i]
    return z

def eliminate(vectors, deps=False):
    """Return the rank, and optional Q-basis of the kernel with integral entries."""
    piv={}
    ker=[]
    for j,col in enumerate(vectors):
        x,y=col,({j:1} if deps else {})
        while x:
            i=min(x)
            if i not in piv:
                piv[i]=(x,y)
                break
            b,c=piv[i]
            d=gcd(x[i],b[i])
            u,v=b[i]//d,-x[i]//d
            x=linear(x,u,b,v)
            if deps:
                y=linear(y,u,c,v)
            if abs(u)>1 or abs(v)>1:
                primitive(x,y)
        else:
            if deps:
                ker.append(y)
    return len(piv),ker

def rank(cols):
    return eliminate(cols)[0]

def nonzero(values):
    return {j:a for j,a in enumerate(values) if a}

def check_tensors():
    polys=json.loads((Path(__file__).parent/'bm144.json').read_text())
    assert len(polys)==144
    assert rank(({(i,j):a for a,i,j in p} for p in polys))==144
    for p in polys:
        for k in range(18):
            assert all(sum(a*triple(i,j,k)[r] for a,i,j in p)==0 for r in range(2))
    # Products x_i x_j, x_i y_j, y_i y_j are coordinates in three copies of k^9.
    products={}
    for i,j in multisets(range(18),2):
        d=9*((i%2)+(j%2))
        # The entire three-block vector uses G at successive offsets.
        products[i,j]={9*b+u:1 for b in range(3) for u in range(9)
                       if ''.join(map(str,sorted((i//2+1,j//2+1,u+1)))) in G[d//9+b]}
    assert rank(products.values())==27
    return products

h=[1,18,27,2]
def by_var(i,d,j):
    """Left multiplication by variable i on basis vector j of degree d."""
    if d==0:
        return {i:1}
    if d==1:
        return products[min(i,j),max(i,j)]
    if d==2 and i//2==j%9:
        return {k:1 for k in range(2) if j//9==i%2+1-k}
    return {}

def op(col,d,j):
    v={}
    for (a,i),b in col.items():
        for u,c in by_var(i,d,j).items():
            idx=(a,u)
            v[idx]=v.get(idx,0)+b*c
    return {idx:c for idx,c in v.items() if c}

def apply_map(A,d,x):
    z={}
    for (i,j),u in x.items():
        z=linear(z,1,op(A[i],d,j),u)
    return z

def blocks(A,d):
    return (op(col,d,j) for col in A for j in range(h[d]))
def dual_blocks(A,d,n):
    # Rows of the transpose as an R-matrix, preserving multiplication on R.
    B=[{} for _ in range(n)]
    for a,col in enumerate(A):
        for (j,i),v in col.items():
            B[j][a,i]=v
    return blocks(B,d)

def differential(A):
    # Kernel in the next degree. Certify generation by its linear part below.
    rk,dep=eliminate(blocks(A,1),True)
    return [{divmod(j,18):a for j,a in y.items()} for y in dep]

def verify():
    D1=[{(0,2*i):1,(1,2*i+1):-1} for i in range(9)]
    # x_i u - y_i v = 0 follows from the rule for the two coordinates of a triple.
    assert all(triple(2*i,j,k)[0]==triple(2*i+1,j,k)[1]
               for i in range(9) for j in range(18) for k in range(18))
    assert rank(nonzero(triple(i,j,k)[a] for j,k in multisets(range(18),2) for a in range(2))
                for i in range(18))==18
    # The socle is concentrated at the top by construction. R^2 therefore covers E.
    D2=differential(D1)
    D3=differential(D2)
    maps=[D1,D2,D3]
    betti=[2]+list(map(len,maps))
    assert betti==[2,9,126,2028],betti
    direct=[]
    dual=[]
    for i,A in enumerate(maps):
        if i:
            assert all(not apply_map(maps[i-1],1,col) for col in A)
        ranks=[rank(blocks(A,d)) for d in range(4)]
        for d in range(3):
            if i==0:
                assert ranks[d]+h[2-d]==2*h[d+1]
            else:
                assert ranks[d]+direct[i-1][d+1]==betti[i]*h[d+1]
        trans=[rank(dual_blocks(A,d,betti[i])) for d in range(4)]
        direct.append(ranks)
        dual.append(trans)
    hom=[betti[i]*sum(h)-sum(dual[i]) for i in range(3)]
    ext=[hom[i]+hom[i-1]-betti[i-1]*sum(h) for i in [1,2]]
    return dict(betti=betti,differential_ranks=direct,hom_ranks=dual,
                hom_to_R=hom,ext_dims=ext)

if __name__=='__main__':
    products=check_tensors()
    print(json.dumps(verify(),indent=2))
