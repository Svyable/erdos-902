"""Exact rational cross-check of the shared entropy certificate and its tail."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("check-ten.py")))
box, check = helpers["box"], helpers["check"]
slack = Q(1, 10**10)
cells = [
    tuple(map(Q, "0.1888666533 1.6667140512 0.209322816".split())),
    tuple(map(Q, "0.166369144 1.7935462006 0.1819645935".split())),
    tuple(map(Q, "0.30976581 1.1719387188 0.3707243333".split())),
    tuple(map(Q, "0.3361592284 1.0901703374 0.4097129602".split())),
]
for p, A, B in cells:
    if box(1,p,90)[1] > A or box(1,1-p,24)[1] > B:
        raise ArithmeticError("invalid cross entropy coefficient")

a, b, d, v = map(Q, "5.664255 2.56218338 2.5701 2.56682".split())
log2 = box(2,1,20)[1]
base = Q("2.640194106")
if box(a,1,64)[0]+(a-1)*box(a,a-1,12)[0] < base:
    raise ArithmeticError("invalid base value")


def major(m, k, h, terms):
    return (slack + box(2*k,m,terms)[1] + (k-1+h)*box(k,k-1,terms)[1]
            - (m-1)*box(m,m-1,terms)[0])


def loss(y):
    return Q(".00001215")+Q(".522973")*(y-b)


def margin(x, y, z, t, u, w):
    def cell(i, size, marked):
        _, A, B = cells[i]
        return marked*A+(size-marked)*B
    lower = base-Q(".21")*(a-x)
    first = loss(y)-(t-1)+cell(0,z,u)+cell(1,x-z,1-u)
    second = Q(".693147181")+slack+cell(2,z-t,w)+cell(3,x-y-z+t,1-w)
    return Q(".783176")*(lower-first)+lower-second


if log2 > Q(".693147181") or max(major(a,a-d,0,8), major(Q("5.5"),Q("5.5")-b,0,8)) >= 0:
    raise ArithmeticError("invalid range")
for y in (b,d):
    if major(y,v-1,y-v,15) > loss(y):
        raise ArithmeticError("loss chord failed")
# This larger rectangular box contains the feasible set.
gap = min(margin(x,y,z,t,u,u) for x in (Q("5.5"),a) for y in (b,d)
          for z in (b,a) for t in (1,d-1) for u in (0,1))
if gap <= 0 or margin(a,b,b,1,0,1) > 0:
    raise ArithmeticError("shared variable check failed")
print("shared margin in trillionths >=", int(gap*10**12))

levels = [
    ("11.839542316", 6),
    ("24.187157911 11.839542316 5.664255 11.840939955 11.840264359 0.005531493 0.005120624", 5),
    ("48.876899809", 4),
    ("98.255726705 48.876899809 24.187157911 48.877224023 48.877063177 0.001292825 0.00126969", 4),
    ("197.012089481", 3),
    ("394.524655338 197.012089481 98.255726705 197.012169109 197.012129394 0.000318111 0.000316677", 3),
    ("789.549468999", 3),
]
for level, (row, n) in enumerate(levels,4):
    x, *params = map(Q,row.split())
    if params and params[:2] != [a,b]:
        raise ArithmeticError("broken chain")
    gap = check(row,n) if params else -major(x,x-a,0,n)
    if gap <= 0:
        raise ArithmeticError(f"failed at level {level}")
    print(level, "margin in trillionths >=", int(gap*10**12))
    b,a = a,x
if (2*a+1-2048*Q(".77153268"))*5*10**12 < 14:
    raise ArithmeticError("transfer budget exhausted")
