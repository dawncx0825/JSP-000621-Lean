"""Exploratory only. A specific two-contact block on the F-minus-row exterior.
Nothing is imported from Python into Lean.
"""
from collections import Counter
from itertools import combinations
V=frozenset(range(14))
def edges(*rows):return frozenset(map(frozenset,rows))
R=edges([0,1,2],[0,3,4],[0,5,6],[1,3,5])
B=edges([2,7,8],[0,7,9],[7,10,11],[8,10,12],[8,11,13],[9,12,13])
A=edges([9,4,6],[2,12,4])
H=R|A|B
I=frozenset(range(7,14))
def support(K):return frozenset().union(*K)
def covers(K,T):return all(T&e for e in K)
def minima(K):
    for k in range(len(V)+1):
        c=[T for T in map(frozenset,combinations(support(K),k)) if covers(K,T)]
        if c:return c
def linear(K):return all(len(e&f)<=1 for e,f in combinations(K,2))
def sparse(K):
    return all(len(support(J))>=k+2 for k in range(1,len(K)+1) for J in combinations(K,k))
def avoid(K,k):
    # Necessary degree sequences for F (k=5) and Q (k=6), sufficient here to rule both out.
    return all(sorted(Counter(x for e in J for x in e).values()) != [2]*6+[3]*(k-4)
               for J in combinations(K,k))
assert __debug__ and len(H)==12 and support(H)==V
assert linear(H) and sparse(H) and avoid(H,5) and avoid(H,6)
assert {e for e in H if not e&I}==R
assert sum(len(e&I) for e in H-B)==2
assert {frozenset([2,7,8]),frozenset([0,7,9])}<=B
hs=minima(H)
rs=minima(R)
assert len(hs[0])==6 and len(rs[0])==2
assert all(len(minima(H-{e})[0])==5 for e in H)
assert all(any(set(pair)<=T for T in hs) for pair in combinations(V,2))
U=V-I-frozenset().union(*rs)
assert U=={2,4,6}
assert linear(R|{U}) and sparse(R|{U})
assert R|{U}==edges([0,1,2],[0,3,4],[0,5,6],[1,3,5],[2,4,6])
print('Exploratory finite example only. H in Q, 14 vertices, 12 edges, critical and pair-compatible.')
print('Minimum covers of H:',len(hs),'of size 6. Exterior R has',len(rs),'of size 2.')
print('Two extra incidences. Unavailable exterior vertices:',sorted(U))
print('The unique candidate is linear and sparse and completes F. 9*6 = 4*14-2.')
