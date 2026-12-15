"""Exhaustive checks for the local configurations in Sections 2–4. Python 3."""
from itertools import combinations, permutations, product
from collections import Counter

def family(spec):
    return frozenset(map(frozenset, spec.split()))

F = family("h01 h23 h45 024 135")
Q = family("601 712 623 734 645 750")
B = [family(s) for s in (
    "134 235 367 468 479 589",
    "134 235 367 468 569 789",
    "183 284 856 879 357 469",
)]

def vertices(E):
    return frozenset().union(*E)

def tau(E):
    for k in range(len(vertices(E))+1):
        if any(all(e.intersection(t) for e in E)
               for t in combinations(sorted(vertices(E)), k)):
            return k

def components(E):
    pending = set(E)
    count = 0
    while pending:
        seen = set(pending.pop())
        while True:
            hit = {e for e in pending if not e.isdisjoint(seen)}
            if not hit:
                break
            pending -= hit
            seen.update(*hit)
        count += 1
    return count

def check():
    assert components(F) == 1 and tau(F) == 3
    assert all(tau(F-{e}) == 2 for e in F)
    assert all(len(e & f) <= 1 for e,f in combinations(F,2))
    assert all(len(vertices(E)) >= len(E)+2 for k in range(1,6)
               for E in combinations(F,k))
    assert 9*tau(F)-2*len(vertices(F))-2*len(F)-1 == 2
    for E in (F,Q):
        for v in vertices(E):
            R = {e for e in E if v not in e}
            assert vertices(R) == vertices(E)-{v}
            assert components(R) == 1 + (E == F and v == 'h')
    print("F: tau 3, all five edge deletions have tau 2. F and Q: 15 vertex deletions checked.")
    for block in B:
        d = Counter(v for e in block for v in e)
        assert d['1'] == d['2'] == 1 and sum(d[str(i)] for i in range(3,10)) == 16
        assert all(d[str(i)] >= 2 for i in range(3,10))
        assert all(max(d[v] for v in e) > 2 or min(d[v] for v in e) >= 2 for e in block)
    counts = Counter()
    for p in sorted(F,key=sorted):
        assert all(any(x in e and p & e for e in F-{p}) for x in vertices(F)-p)
        for a,b in permutations(combinations(sorted(p),2),2):
            E = (F-{p}) | {frozenset(('x',*a)),frozenset(('y',*b))}
            kind = 2 if 'h' not in p else (3 if 'h' in a and 'h' in b else 1)
            for ends,perm in product(("xy","yx"), permutations("h012345")):
                image = dict(zip("123456789",ends+''.join(perm)))
                if {frozenset(image[v] for v in e) for e in B[kind-1]} == E:
                    counts[kind] += 1
                    break
            else:
                raise AssertionError((p,a,b))
    assert counts == {1:12,2:12,3:6}
    print("Ordered expansions by block type:", dict(sorted(counts.items())))

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check()
