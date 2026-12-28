"""Independent finite checks for Ext12. Python >=3.10, no external data or project imports.
The assertions test formulas and small matrices, not the full large Ext complexes.
"""
from fractions import Fraction as Q
from math import comb as C, prod, isqrt
from itertools import product, combinations, combinations_with_replacement as multisets
from collections import Counter

if not __debug__:
    raise RuntimeError("Turn off Python's -O option")

p=1000003
assert all(p%i for i in range(2,isqrt(p)+1))
def rows(a,limit=8,aux=False):
    for j in range(1,limit+1):
        w=(1,j,j**5)
        left=((-j,1,0),(-j**5,0,1))
        if aux:
            mix=left if j<6 else [tuple(x+(2**(j-1))*y for x,y in zip(*left))]
        else:
            mix=[None]
        for coeff in mix:
            for tests in product(left,repeat=a):
                factors=([coeff] if aux else [])+[w,*tests]
                yield [prod(entry) for entry in product(*factors)]

def minor(M):
    # Use the appendix's fixed row order to identify the minor, then compute
    # its determinant over Z by fraction-free elimination from the original entries.
    pivots={}
    keep=[]
    for row_id,row in enumerate(M):
        v=[z%p for z in row]
        for col,prev in pivots.items():
            if v[col]:
                v=[(a-v[col]*b)%p for a,b in zip(v,prev)]
        if any(v):
            k=next(i for i,a in enumerate(v) if a)
            inv=pow(v[k],-1,p)
            pivots[k]=[(x*inv)%p for x in v]
            keep.append(row_id)
    B=[[M[i][j] for j in pivots] for i in keep]
    n=len(B)
    last=1
    for k in range(n-1):
        d=B[k][k]
        assert d%p != 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                q,r=divmod(B[i][j]*d-B[i][k]*B[k][j],last)
                assert r==0
                B[i][j]=q
        last=d
    determinant=B[-1][-1]
    assert determinant%p
    return n,determinant

for a,t,aux,rank,residue in [(0,8,False,3,180),(1,8,False,8,617856),
        (2,8,False,21,686322),(3,8,False,54,22646),
        (2,8,True,52,783759),(2,6,True,44,874620)]:
    M=list(rows(a,t,aux))
    n,det=minor(M)
    assert n==rank and det%p==residue
    print(f"Interpolation: {len(M)}x{len(M[0])}, rank {n}, det mod {p} = {det%p}, integer det = {det}")
assert minor(list(rows(2,6)))[0]==21

def d(s): return s+C(s+2,3)
def type_three(b,sizes,z=0):
    N=len(sizes)
    e,rem=divmod(b*(b+1),3)
    assert rem==0
    e+=z
    H=3*e-b
    y=e-3*b
    D=sum(map(d,sizes))
    f=sum(s*(s+1) for s in sizes)
    n=sum((1,e,f,H,3))
    assert D-f==sum(C(s,3) for s in sizes)==b*(3*b-1)//2+5*z
    assert 8*b+3*y==H and 21*b+8*y==3*H-e
    assert all(2*b<d(s)-s and d(s)<y for s in sizes)
    k=(C(b+1,2)-3*f,C(b,2)-f)
    c=(6*H-3*e-3*D,3*H-3*e-D)
    assert k[0]==c[0] and k[1]+z==c[1] and min(*c,*k)>=0
    J=(4*f,9*H-6*e,21)
    K=(b,2*f,3*H-e,8)
    T=b*b+4*D+21
    assert sum(K)==2*n and sum(J)-T==z
    sample=sum(d(s)-C(s-2,3) for s in sizes)
    assert sample<y
    if N!=8:
        assert C(b,2)>3*f and b-1>8*max(sizes) and D<=5*y
        for r in range(1,2*b):
            a=r//2
            assert (b-a)*(r-a)+C(a,2)>min(3*f,2*max(sizes)*r)
    else:
        for eps in (-1,1):
            cap=(3 if eps==1 else 1)*f
            for r in range(1,2*b+1):
                a=r//2
                loss=(b-a)*(r-a)+a*(a+eps)//2
                cost=2*max(sizes)*r-Q(r*r,4*N)+Q(eps*r,2)
                assert loss>min(cap,cost)
            assert b*(b+eps)//2>cap
    assert b*e>6*n and e**2>4*n
    assert n**4<10**26 and max(sizes)<=66 and N**5<10**9
    print(f"N={N},z={z},H_R={(1,e,f,H,3)},dimR={n},D={D},y={y},K={K},J={J},dimJ={sum(J)},dimTensor={T},sample={sample},k={k},c={c}")
    if z==0:
        print("  beta2 lower, Ext3 lower",b*e-2*f,b*(b*e-2*f)-2*n*b+T)
    if N==63 and len(set(sizes))==1:
        assert (N-9)*(d(64)-2*b)>=4*y and 14*64<b
        print("  deletion slack, five-label slack",(N-9)*(d(64)-2*b)-4*y,5*y-D)
        m=n**4
        print("  M, 2M+1, 80M",m,2*m+1,80*m)
        print("  U, Y, Xi variable counts, total",2*b*D,y*D,27*b*b*y,(2*b+y)*D+27*b*b*y)
        deg=6*(4*n*n-T)+7*T+5*(f+H+3)
        assert deg<25*n*n<3**30 and 2*(4*n*n+f+H+3)<9*n*n
        assert 10**40*(72*n*n)**2<8*10**70
        print("  polynomial degree cap, 25n^2, 3^30",deg,25*n*n,3**30)
        assert 8*3*10**9*8*66*10**27 <10**41
    return y,D

type_three(1323,[64]*63)
mids=[[61,62,66,66]]*4+[[61,61,66,66],[61,61,61,65]]
y,D=type_three(807,sorted(sum(mids,[])))
assert 2*sum(max(g) for g in mids)==790<807
assert min(sum(d(s)-2*807 for i,group in enumerate(mids) if i!=exclude for s in group)
           for exclude in range(6))-4*y==776 and 5*y-D==13
small=[60]*6+[47,27]
y,D=type_three(387,small)
assert D-5*y==382*13+11 and 382+1<=387
remaining=[d(s)-382*(2 if j<=5 else 1)-(2 if j<=5 else int(j==6)) for j,s in enumerate(small,1)]
assert max(remaining)<y and sum(remaining)==5*y
print("  reserved row check",remaining)
for z in range(-2,3):
    u,v=5*max(z,0),5*max(-z,0)
    counts=(v,32-u-3*v,3*(u+v),31-3*u-v,u)
    sizes=[s for s,num in enumerate(counts,62) for _ in range(num)]
    assert min(counts)>=0 and len(sizes)==63
    y,D=type_three(1323,sizes,z)
    assert sum(d(s)-2646 for s in sizes[:-7])-4*y>=67738 and 5*y-D==12729

def triples(s): return C(s,3)
for i,(a,b,c) in enumerate(multisets(range(64),3)):
    idx=64+triples(66)-triples(66-a)+(b-a)*(129-a-b)//2+c-b
    assert idx==64+i
assert idx==45823
print("Lexicographic cubic indices: all 45760 distinct, 64 through 45823.")
# Check the six-row labels and the marking argument without precomputed certificates.
mark_counts=[]
for s in (60,47,27):
    def marked(A):
        co=Counter(i%3 for i in A)
        return len(co)==1 or any(co[t]>=2 and co[(t-1)%3] for t in range(3))
    m=sum(marked(t) for t in multisets(range(s),3))
    assert m <= d(s)-2*387
    mark_counts.append(m)
    assert all(any(marked(v) for v in combinations(t,3)) for t in multisets(range(s),4))
assert mark_counts==[17220,8448,1710]
for selected,labels,multiplicity in ((True,23838,6),(False,25053,4)):
    sets=[set() for _ in range(labels)]
    i=0
    for j,(s,cut) in enumerate(zip(small,[21000]*6+[15000,2028])):
        assert cut>={60:17220,47:8448,27:1710}[s]
        size=cut if selected else d(s)-774-cut
        assert 0<=size<=labels
        for k in range(size):
            sets[i%labels].add(j)
            i+=1
    assert i==labels*multiplicity
    assert all(len(b)==multiplicity for b in sets)
print("Marked triples, coverage of every multiset of four, cyclic six/four-block labels:",mark_counts)

# Coordinate norms of the trace projection (8 times), all 27 input matrix units.
def project8(F):
    r=[sum(F[i,j,i] for i in range(3)) for j in range(3)]
    s=[sum(F[i,j,j] for j in range(3)) for i in range(3)]
    return {(i,j,h):8*F[i,j,h]-(i==h)*(3*r[j]-s[j])-(j==h)*(3*s[i]-r[i])
        for i,j,h in F}
norms=[]
for entry in product(range(3),repeat=3):
    A=project8({coord:int(coord==entry) for coord in product(range(3),repeat=3)})
    AA=project8(A)
    assert all(AA[e]==8*A[e] for e in A)
    assert all(sum(A[i,j,i] for i in range(3))==sum(A[j,i,i] for i in range(3))==0 for j in range(3))
    norms.append(sum(abs(x) for x in A.values()))
assert max(norms)<=32
print("Projection: max l1 norm on ordinary units =",Q(max(norms),8))

# Exact finite stress tests for the integer construction in arbitrary type.
# These are sanity checks of identities, not a proof of the asymptotic assertion.
count=0
for r in range(3,42):
    A=r**3*(r-1)*(r-2)
    B=r*(r*r-2*r-2)
    assert A>B>0
    for S in (4,17,101):
        b=r*(r-1)*(r-2)*S*S
        e0=b*(b+1)//(r*(r-2))
        L0=A*S**4-B*S*S
        assert L0==sum(n*C(s,3) for n,s in zip([(A-B)*S,(4*A+2*B)*S,(A-B)*S],(S,S+1,S+2)))
        assert C(S+3,3)+3*C(S+1,3)-C(S,3)-3*C(S+2,3)==1
        assert C(S-1,3)+3*C(S+1,3)-3*C(S,3)-C(S+2,3)==-1
        for delta,v in product((-17,-1,0,1,23),(-3,0,2,11)):
            e=e0-r*delta+(r-1)**2*v
            L=L0-(r+1)**2*delta+r*(r*r-2)*v
            H=r*e-b
            dp=C(r+1,2)*H-r*e-C(r,2)*L-C(b+1,2)
            dm=C(r,2)*H-r*e-C(r-1,2)*L-C(b,2)
            assert dp+dm==delta and dp==C(r,2)*(delta-(r-2)*v)
            count+=1
print("Arbitrary type: tested integer identities",count)

# Supplement: growth inequality on a finite grid and the two tight endpoints.
def growth(a):
    n=(1+isqrt(8*a+1))//2
    r=a-C(n,2)
    return C(n+1,3)+C(r+1,2)
for a in range(1,4001):
    n=(1+isqrt(8*a+1))//2
    r=a-C(n,2)
    for D in range(1,n):
        slack=growth(a)-growth(a-D)-C(D+1,2)
        assert slack==(D*(r-D) if D<=r else (D-r)*(n-1-D))>=0
    if a<20: assert 2*growth(a)<5*a
    if a>=21: assert growth(a)<=Q((n+2)*a,3)<=Q(a*a,7)
print("Macaulay degrees 1..20:",[growth(a) for a in range(1,21)])
for t in range(3,501):
    c=Q(t,2)-Q(1,t+1)
    assert c==Q((t-1)*(t+2),2*(t+1))
    assert 40*c>t*(t-1)/c+Q(t+1,t-1)
    if t>=4:
        assert (c/t)**2-Q(1,7)>Q(1,17)
        a=max(t*t,21)
        assert Q(a*a,17)>a+t
assert Q(31,112)*21**2-Q(19,4)*21-22==Q(5,16)
print("Characteristic 2: endpoint t=3,a=21 slack =",Q(5,16))
print("PASS; only the finite checks documented above.")

