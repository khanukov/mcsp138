"""Finite regression models. Explicit lists replace oracle queries."""
from itertools import product, combinations_with_replacement
from fractions import Fraction

def search(v, t):
    pool = sorted(v)
    k = 0
    if not pool:
        return None, k
    c = pool[len(pool)//2]
    k += 1
    for i, b in enumerate(t):
        if c[i] != b:
            new = [d for d in v if d[:i] == c[:i] and d[i] == b]
            assert new == [d for d in v if d[:i+1] == t[:i+1]]
            assert 2*len(new) <= len(pool)
            if not new:
                return None, k
            pool = sorted(new)
            c = pool[len(pool)//2]
            k += 1
    return c, k

cases = 0
tables = list(product(range(2), repeat=3))
for m in range(7):
    for v in combinations_with_replacement(tables, m):
        for t in tables:
            result, count = search(v,t)
            assert result == (t if t in v else None)
            assert count <= m.bit_length()
            cases += 1
print("stream cases", cases)

def deepest(v, keys, K):
    lo, hi = 0, K+1
    def bucket(k):
        return [x for x in v if keys[x] >> (K-k) == 0]
    while hi-lo > 1:
        mid = (hi+lo)//2
        if bucket(mid):
            lo = mid
        else:
            hi = mid
    a = bucket(lo)
    return a[0] if len(a)==1 else None

for L in (1,2,3):
    K = L+1
    n = 1<<L
    hits = [[0]*n for _ in range(1<<n)]
    sets = [[x for x in range(n) if mask>>x&1] for mask in range(1<<n)]
    for seed in range(1<<(K+L-1)):
        rows = [(seed>>i)&(n-1) for i in range(K)]
        vals = [sum((((x&r).bit_count()&1)<<i) for i,r in enumerate(rows)) for x in range(n)]
        for shift in range(1<<K):
            keys = [x^shift for x in vals]
            for mask,v in enumerate(sets):
                if not mask: continue
                x = deepest(v, keys,K)
                if x is not None:
                    hits[mask][x] += 1
    worst = Fraction(1)
    for mask,v in enumerate(sets):
        if not mask: continue
        m = len(v)
        good = [x for j,x in enumerate(v) if 4*max(j,m-1-j)<=3*m]
        # Worst assignment of central ranks to code identities
        prob = Fraction(sum(sorted(hits[mask][x] for x in v)[:len(good)]),1<<(2*K+L-1))
        worst = min(worst,prob)
    assert worst >= Fraction(3,32)
    print("L",L,"minimum central mass",worst)
for m in range(1,1000):
    for u in range(m,(16*m+14)//15):
        M=(2*u+2)//3
        assert 16*(m//2)<=15*M and 4*(M-1)<3*m
assert 2*15**16 <= 16**16
for L in range(512):
    t = 128*(L+1)
    assert 4*(t*L+1)<2**(8*(L+1))
print("rounding and amplification constants OK")

def block_merge(v, t, width):
    # Relaxed MMW block schedule with explicit feasible witnesses.
    c = ()
    merges = 0
    for i in range(0, len(t), width):
        block = t[i:i+width]
        merges += 1
        c = next((d for d in v if d[:i]==c[:i] and d[i:i+width]==block),None)
        if c is None:
            return None, merges
    return c, merges

for m in range(1,5):
    for v in combinations_with_replacement(tables,m):
        for t in tables:
            for width in (1,2,3):
                assert block_merge(v,t,width)[0] == search(v,t)[0]
# A realizable family with 256 variable prefix labels and a long fixed tail.
family = [x+(0,)*1016 for x in product(range(2),repeat=8)]
print("1024 bits, block width 8, max merges",max(block_merge(family,t,8)[1] for t in family),
      "max median selections",max(search(family,t)[1] for t in family))
