"""Independent smoke tests for the published formulas, external to the Lean proof."""
from collections import defaultdict
from itertools import product
from math import log2,fsum
from random import Random
def entropy(values):return -fsum(v*log2(v) for v in values if v>0)
def B(p):return entropy([p,1-p])
def matrix(a,b,F):
 grids=[defaultdict(float) for _ in range(16)]
 for i,j in product(range(len(a)),range(len(b))):
  x=(i,j,*F(i,j))
  for mask,u in enumerate(grids):
   u[tuple(x[l] for l in range(4) if mask & (1<<l))]+=a[i]*b[j]
 return [entropy(u.values()) for u in grids]
def shift(v,c):
 return v[1|c]+v[2|c]-v[1]-v[2]-v[c]
def test(v):
 s,t=shift(v,4),shift(v,8)
 d=abs(s-t)
 R=v[1]+v[2]-v[12]
 g=(R-s-t)/2
 if d>1 or g< -1e-10:return 0,0
 lo,hi=0.,.5
 for _ in range(64):
  p=(lo+hi)/2
  if 2*B(p)-B(2*p*(1-p))<d:lo=p
  else:hi=p
 assert abs(2*B(p)-B(2*p*(1-p))-d)<1e-12
 a=[p,1-p]
 c=matrix(a,a,lambda i,j:(i^j,0) if s<=t else (0,i^j))
 w=[u+z for u,z in zip(v,c)]
 A,D,u,l,m,n=[w[i] for i in [1,2,5,9,6,10]]
 left=max(m+n-A-2*D,u+l-2*A-D)
 right=.5-2*(A+D-min(u,l,m,n))
 if left>right+1e-10:return 0,0
 for k in (left,(left+right)/2,right):
  h=w[:]
  for mask,f in zip([13,14,5,6,9,10],[k-m-n+A+2*D,k-u-l+2*A+D]+[.25-k/2-A-D+y for y in [n,l,m,u]]):
   assert f>=-1e-10
   h=[z+f if i&mask else z for i,z in enumerate(h)]
  y=1-R-d
  x=y/2+k+g
  z=.75+k/2
  assert max(abs(v-u) for v,u in zip(h,[0,.5,.5,1,x,z,z,1,x,z,z,1,y,1,1,1]))<1e-10
 return 1,int(d>1e-9)
rng=Random(5411)
count=asym=0
for _ in range(700):
 a,b=[rng.uniform(.00025,.033) for _ in range(2)]
 colors=rng.choice([[(0,0),(0,1),(0,1),(1,1)],[(0,0),(0,1),(0,1),(0,0)],[(0,0),(1,0),(1,0),(0,0)],[(0,0),(0,1),(1,0),(1,1)]])
 n,j=test(matrix([1-a,a],[1-b,b],lambda i,j:colors[2*i+j]))
 count+=n
 asym+=j
assert asym>0
print(count,asym,3*count)
