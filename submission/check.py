"""PC-5411. Exact entropy bounds and fixed-level polynomial evaluation."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def log_bounds(x, n=24):
    # ln x with x positive rational. Reduce to [1,2) first.
    def series(z):
        a=(z-1)/(z+1)
        lo=2*sum(a**j/j for j in range(1,2*n,2))
        return lo,lo+2*a**(2*n+1)/((2*n+1)*(1-a*a))
    assert x>0
    t=0
    while x<1: x*=2;t-=1
    while x>=2: x/=2;t+=1
    l,u=series(x)
    v,w=series(Q(2))
    return t+l/w,t+u/v


def entropy(*ps):
    assert sum(ps)==1
    b=[log_bounds(1/p) for p in ps]
    return [sum(p*pair[i] for p,pair in zip(ps,b)) for i in range(2)]


def bounds():
    def h(x): return entropy(x,1-x)
    a,b,c=Q(19,200),Q(3439,20000),Q(19,125)
    assert h(Q(1,9))[0]>Q(1,2)
    assert h(c)[0]>Q(61,100)
    assert h(b)[0]+Q(8,9)*(1-2*h(a)[1])>Q(37,50)
    assert entropy(1-b,c,b-c)[0]>Q(37,50)
    print("All four rational enclosures passed.")


def partitions(n,p=()):
    if len(p)==n:
        yield p
    else:
        for i in range(max(p,default=-1)+2):
            yield from partitions(n,p+(i,))


def diagrams(m):
    for k,l in product(partitions(m*m),repeat=2):
        pairs=list(zip(k,l))
        if all(len(set(pairs[m*i:m*(i+1)]))==m and
               len(set(pairs[i::m]))==m for i in range(m)):
            yield [(i//m,i%m,k[i],l[i]) for i in range(m*m)]


def add(p,q,a=1):
    r=defaultdict(Q,p)
    for k,v in q.items(): r[k]+=v*a
    return {k:v for k,v in r.items() if v}


def mul(p,q):
    r=defaultdict(Q)
    for i,a in p.items():
        for j,b in q.items():
            r[tuple(u+v for u,v in zip(i,j))]+=a*b
    return {k:v for k,v in r.items() if v}


def integral(p,m):
    def moment(a):
        return Q(factorial(m-1)*prod(map(factorial,a)),factorial(m-1+sum(a)))
    return sum(v*moment(k[:m])*moment(k[m:]) for k,v in p.items())


def evaluate(m,s,x,y,z):
    # Parameters may be integers or fractions. Expansion is only practical
    # at the smallest levels. No floating point arithmetic is used.
    assert m>=2 and s>=1
    one={(0,)*(2*m):Q(1)}
    ell=sum(Q(1,2**i*i) for i in range(1,s+1))
    target=(Q(1,2),Q(1,2),x,x,z,z,z,z,y)
    M=m*m+1
    total=Q(0)
    count=0
    for diagram in diagrams(m):
        count+=1
        K=one
        for cols,h in zip([(0,),(1,),(2,),(3,),(0,2),(0,3),(1,2),(1,3),(2,3)],target):
            groups=defaultdict(dict)
            for row in diagram:
                atom=tuple(row[j] for j in cols)
                exp=tuple(int(i==row[0] or i==m+row[1]) for i in range(2*m))
                groups[atom][exp]=Q(1)
            err=add({},one,-ell*h)
            for g in groups.values():
                v=g
                for i in range(1,s+1):
                    v=mul(v,add(one,g,-1))
                    err=add(err,v,Q(1,i))
            K=add(K,mul(err,err),Q(-1,144*M*M))
        power=one
        for _ in range(s): power=mul(power,K)
        total+=integral(power,m)
    return count,2*8**(2*m)*s**(4*m)*total


if __name__=='__main__':
    bounds()
    # Normalized integral of the product of two independent simplex coordinates.
    assert integral({(1,0,0,1):Q(1)},2)==Q(1,4)
    n,value=evaluate(2,1,Q(1,4),Q(1,2),Q(3,4))
    print(n,"diagrams at m=2")
    print("Scaled level (2,1) on the excluded endpoint =",value)
    assert value>1  # A single passing level cannot certify membership.
