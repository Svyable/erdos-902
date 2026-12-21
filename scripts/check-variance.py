"""Check the variance argument by exact backward integer recurrence."""
from math import prod


def check(s, h, k):
    m = s + 2
    if not (m <= h and 0 <= 9*k <= 5*m and 46*h*(2*k+5)+3 <= 3*m*m+46*h*m):
        raise ValueError((s, h, k))
    c = h
    for j in reversed(range(m)):
        x = h+k-j
        c = ((h+x)*c+x-1)//x
    if c < (h+m)*2**m or (h+m)*4 < 4*h+2*k+s:
        raise ArithmeticError((s, h, k, c))


count = 0
for s in range(4, 201):
    check(s, s+4, (49*s-138)//92)
    for h in range(s+2, 4*s+10):
        k = min(5*(s+2)//9, (s-3)//2 + (3*(s+2)**2-3)//(92*h))
        check(s, h, k)
        count += 1

# A split with too large a threshold need not force the small-pool bound.
m = h = 20
k = m
if prod(2*(h+k-j) for j in range(m)) <= prod(2*h+k-j for j in range(m)):
    raise ArithmeticError("expected expansion outside the allowed budget")
print(f"Checked {count} multiplicity cases and 197 single-witness cases")
