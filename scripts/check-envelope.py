"""Exact checks for the four seeds and the independent continuation."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

box = run_path(str(Path(__file__).with_name("check-ten.py")))["box"]


def entropy(m, u, side):
    if not 0 <= u <= m:
        raise ValueError("infeasible marked cell")
    if u == 0 or u == m:
        return Q(0)
    return u*box(m,u,230)[side]+(m-u)*box(m,m-u,230)[side]


def check(x, b, c, u):
    L = box(Q(2),Q(1),20)[0]
    first = L+entropy(b,u,0)+entropy(x-b,1-u,0)+entropy(b-c,1,0)
    second = L+entropy(b-c,u,0)+entropy(x-2*b+c,1-u,0)
    return min(first-entropy(b,1,1),second)-entropy(x,1,1)


b, c = Q(1), Q(0)
for point in ["2.565 .639", "5.69 .4574", "11.9 .5032", "24.45 .4867"]:
    x, u = map(Q,point.split())
    margin = check(x,b,c,u)
    if margin <= 0:
        raise ArithmeticError("seed failed")
    print("seed margin in millionths >=", int(margin*10**6))
    c, b = b, x

if check(b,c,Q("5.69"),Q(".65")) >= 0:
    raise ArithmeticError("perturbed fraction passed")
for i in range(5,101):
    x = 2*b+Q("1.15")
    t = b*b/x
    if not (c <= t <= b-1 and b+Q("1.15") == Q(4,5)*2**i):
        raise ArithmeticError(f"chain failed at {i}")
    for m,k in [(b,b-t),(x,x-b)]:
        if not (k > 1 and (2*k-m)/(2*k)+1/(2*m) >= 1/(2*k-1)):
            raise ArithmeticError("logarithm bound failed")
    c,b = b,x
print("continuation verified through depth 100")
