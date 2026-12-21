"""Independent exact-rational tests of Odd.lean. Run with python3 -O."""
from fractions import Fraction as Q


def box(x, y, n):
    if not x >= y > 0:
        raise ValueError((x, y))
    t = (x-y)/(x+y)
    low = sum(2*t**i/i for i in range(1, 2*n, 2))
    return low, low+2*t**(2*n+1)/(1-t*t)


def check(row, n):
    a, b, c, d, v, r, s = map(Q, row.split())
    p = (a-1)/(4*a*r)
    q = (a-b-1)/(4*(a-b)*s)
    if not (1 < b <= d < a-1 and c <= b and b*b >= c*a and p >= a):
        raise ValueError("geometric conditions")

    def major(m, k, h):
        if not (m > 1 and k > 1 and k-1+h >= 0):
            raise ValueError("support range")
        return (Q(1, 10**10) + box(2*k,m,n)[1] +
                (k-1+h)*box(k,k-1,n)[1] - (m-1)*box(m,m-1,n)[0])

    margins = [-major(a, a-d, 0)]
    for w in (b, d):
        tangent = (b-c)*(1/(a-v)+(w-v)/(a-v)**2)-b/a
        upper = p*major(w,v-c,w-v) + q*major(a,a-v,v-w) + (r+s)/2
        margins.append(tangent-upper)
    return min(margins)


cases = [
    ("5.66419 2.562183 1 2.571183 2.566807 0.031620 0.020365", 9),
    ("24.18689 11.839412 5.66419 11.844412 11.840132 0.0055233 0.0051130", 4),
    ("98.25464 48.87636 24.18689 48.87736 48.876523 0.0012766 0.0012557", 3),
]

for row, n in cases:
    margin = check(row, n)
    if margin <= 0:
        raise ArithmeticError("endpoint failed")
    print("minimum margin in trillionths >=", int(margin*10**12))
if check(cases[0][0], 1) > 0:
    raise ArithmeticError("one-term negative control unexpectedly passed")
