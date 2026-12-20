"""Independent local incidence checks across every labelled tournament through six vertices."""
from itertools import combinations
from math import comb


def check(m):
    total = tight = 0
    edges = list(combinations(range(m), 2))
    for mask in range(1 << len(edges)):
        incoming = [0]*m
        for i, (a,b) in enumerate(edges):
            if (mask >> i) & 1:
                a,b = b,a
            incoming[b] |= 1 << a
        pools = [(1 << m) - 1]
        minima = [m]*(m+1)
        for s in range(1, 1 << m):
            v = (s & -s).bit_length()-1
            pools.append(pools[s & (s-1)] & incoming[v])
            k = s.bit_count()
            minima[k] = min(minima[k], pools[-1].bit_count())
        for n in range(1,m+1):
            if minima[n] == 0:
                break
            for t in range(1,minima[n]+1):
                for s,d in enumerate(pools):
                    if s.bit_count() >= n:
                        continue
                    p = d.bit_count()
                    left = comb(p,n)*t
                    right = (m-p)*comb(p-t,n) + p*comb(p-t-1,n)
                    if left > right:
                        raise ValueError((m,mask,n,t,s,left,right))
                    total += 1
                    tight += left == right
    return total, tight


if __name__ == "__main__":
    print(tuple(map(sum,zip(*(check(m) for m in range(1,7))))))
