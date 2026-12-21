"""Independent arithmetic checks. Lean does not import any generated data."""
from itertools import combinations


def possible(n, t, N):
    # Test pool sizes directly, without the Lean transport lemma or its certificates.
    level = {n: t}
    for s in range(n-1, 0, -1):
        h = level[s+1]
        for p in range(max(n+t, 2*h+1), (N+1)//(2**s)):
            c = t
            for j in range(n-1, -1, -1):
                degree = p-h-j
                if degree <= 0:
                    break
                extra = p if j == 0 else h if j == 1 else 0
                c = max(level.get(j, 0), -(-((p-j)*c+extra)//degree))
            else:
                if c+s <= N:
                    level[s] = p
                    break
        else:
            return False
    return True


def pairing():
    trials = 0
    for h in range(4, 201):
        for k in range((h-4)//2 + 1):
            P = 2*h+k
            for j in range(k+1):
                x, y = P-h-j, P-h-(2*k+2-j)
                if h*(x+h)*(y+h) < 4*(h+1)*x*y:
                    raise ValueError((h,k,j))
                trials += 1
    print(trials, "opposite pairs")


def paley(q, d):
    squares = {x*x % q for x in range(1,q)}
    masks = [sum(1 << ((y-x) % q) for x in squares) for y in range(q)]
    # Translation permits anchoring the first target at zero.
    for n in range(2, d+1):
        t = q
        for rest in combinations(range(1,q), n-1):
            w = masks[0]
            for i in rest:
                w &= masks[i]
            t = min(t, w.bit_count())
        if t <= 0:
            raise ValueError((q,n))
        H = max(n+t, 2*t+1)
        if (2*H+n-4)*2**(n-2) > q+1 or not possible(n,t,q):
            raise ValueError((q,n,t))
        print("Paley", q, n, t)


if __name__ == "__main__":
    pairing()
    for q,d in ((7,2),(19,3),(67,4)):
        paley(q,d)
    targets = [(i,1,v) for i,v in enumerate(
        (122,282,666,1498,3418,7495,16607,35974,78584),5)]
    for n,t,m in targets + [(7,5,1050)]:
        if possible(n,t,m-1) or not possible(n,t,m):
            raise ValueError((n,t,m))
        print("First order surviving these tests",n,t,m)
