"""Independent exact-rational tests of Ten.lean. Run with python3 -O."""
from fractions import Fraction as Q


def box(x, y, n):
    if not x >= y > 0:
        raise ValueError((x, y))
    t = (x-y)/(x+y)
    low = sum(2*t**i/i for i in range(1, 2*n, 2))
    return low, low+2*t**(2*n+1)/(1-t*t)


def check(row, n, bounds=None):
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
    for w in bounds or (b, d):
        tangent = (b-c)*(1/(a-v)+(w-v)/(a-v)**2)-b/a
        upper = p*major(w,v-c,w-v) + q*major(a,a-v,v-w) + (r+s)/2
        margins.append(tangent-upper)
    return min(margins)


if __name__ == '__main__':
    levels = [
        ("2.56218338", 15),
        ("5.664203 2.56218338 1 2.569954 2.566812 0.0316363 0.02037629", 11),
        ("11.83943841", 5),
        ("24.1869492 11.83943841 5.664203 11.840836049 11.840160453 0.005531493 0.005120624", 5),
        ("48.8764824", 4),
        ("98.2548889 48.8764824 24.1869492 48.876806614 48.876645768 0.001292825 0.00126969", 3),
        ("197.01041386", 3),
        ("394.5212972 197.01041386 98.2548889 197.010493488 197.010453773 0.000318111 0.000316677", 3),
        ("789.54275266", 2),
    ]

    prev = Q(1)
    for level, (row, terms) in enumerate(levels, 2):
        a = Q(row.split()[0])
        if level % 2 == 0:
            k = a-prev
            margin = (a-1)*box(a,a-1,terms)[0] - (k-1)*box(k,k-1,terms)[1]
            margin -= box(2*k,a,terms)[1] + Q(1,10**10)
        else:
            if list(map(Q,row.split()[1:3])) != [prev, earlier]:
                raise ArithmeticError("broken level chain")
            if level == 3:
                if check(row, terms) > 0:
                    raise ArithmeticError("unsplit middle radius unexpectedly passed")
                edges = [prev, Q("2.566"), Q("2.5676"), Q(row.split()[3])]
                radii = ["0.02189904", "0.02037629", "0.01884336"]
                margin = min(check(row.rsplit(" ",1)[0]+" "+radius, terms, edges[i:i+2])
                             for i, radius in enumerate(radii))
            else:
                margin = check(row, terms)
        if margin <= 0:
            raise ArithmeticError(f"level {level} failed")
        print(level, "minimum margin in trillionths >=", int(margin*10**12))
        earlier, prev = prev, a

    threshold = 5*10**12
    if Q(12,2**40) + Q(12*27+88,threshold) > Q(1,10**10):
        raise ArithmeticError("rate budget exceeded")
    if (2*prev+1-2048*Q("0.7715261"))*threshold < 14:
        raise ArithmeticError("rounding budget exceeded")
