"""Independent interval check of Patel, Two counts (15 Dec 2026), pp. 2–4.

Decimal.ln is correctly rounded to nearest. Enclose it by adjacent
decimals, then do all subsequent arithmetic with exact fractions.
This checks the numerical inputs only, not the combinatorial argument.
"""
from fractions import Fraction as Q
from decimal import Decimal, getcontext
from functools import lru_cache

ctx = getcontext()
ctx.prec = 64


def require(test, label):
    if not test:
        raise ArithmeticError(label)


@lru_cache(None)
def log_bound(x, sign):
    require(x > 0, x)
    # Enclose the input division too. Log is increasing.
    z = Decimal(x.numerator) / Decimal(x.denominator)
    step = ctx.next_plus if sign == 1 else ctx.next_minus
    return Q(step(step(z).ln()))


def entropy(x, sign):
    return x*log_bound(x, sign) - (x-1)*log_bound(x-1, -sign)


def slope(x, sign):
    return log_bound(x/(x-1), sign)


def e(x):
    return (x-1)/(2*x)


levels = list(map(Q, "0 1 2.562183 5.66419 11.839412 24.18689 48.87636 98.25464 197.00990".split()))
tangents = {
    3: "2.566807 .031620 .020365 .01",
    5: "11.840132 .0055233 .0051130 .01",
    7: "48.876523 .0012766 .0012557 .001",
}
L = log_bound(Q(2), 1)
for i in range(2, 9):
    c, b, x = levels[i-2:i+1]
    if i % 2 == 0:
        gap = entropy(x, -1) - entropy(x-b, 1) - L
        require(gap > 0, i)
        print("chain", i, "margin in trillionths >=", int(gap*10**12))
        continue
    y, r, s, width = map(Q, tangents[i].split())
    require(b < y < b+width and x-b-width > 1 and b-c > 1, i)
    require(b*b > c*x and e(x) > 2*r*x and min(r, s) > 0, i)
    require(entropy(x, -1) - entropy(x-b-width, 1) > L, i)
    for t in (b, b+width):
        d = t-y
        sign = 1 if d > 0 else -1
        # Enclose both entropy tangents from above, reversing the
        # derivative enclosure on the left of the point of contact.
        u = L - entropy(y, -1) + entropy(y-c, 1)
        u += d*(slope(y-c, sign)-slope(y, -sign))
        v = L - entropy(x, -1) + entropy(x-y, 1) - d*slope(x-y, -sign)
        g = (b*y/x-c)/(x-y) + d*(b-c)/(x-y)**2
        gap = g - (e(x)*u+r*r)/(2*r) - (e(x-b)*v+s*s)/(2*s)
        require(gap > 0, (i, t))
        print("overlap", i, t, "margin in trillionths >=", int(gap*10**12))

old = (levels[8]+Q(1, 2))/256
gain = Q(7715233, 10**7)
require(old == Q(1975099, 2560000) < gain < Q(79003988, 102400000), "comparison")
require(levels[8] > Q(19700989, 100000), "rounding slack")
for t in range(10, 100010):
    a = 25325*t//10000+6
    b = 55778*t//10000+7
    for m, h, k, nxt in [(t+4,t+6,5325*t//10000-3,a),
                         (t+3,a,5128*t//10000-3,b),
                         (t+2,b,5058*t//10000-3,0),
                         (t+2,19700989*t//100000,50016*t//100000-3,0)]:
        require(2*h+k+1 >= nxt and 9*k <= 5*m, t)
        require(46*h*(2*k+5)+3 <= 3*m*m+46*h*m, t)
    require(4*b+2*(5058*t//10000-3)+t >= 243228*t//10000+16, t)
print("400000 split checks passed")
