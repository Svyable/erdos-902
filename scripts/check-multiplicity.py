"""Exhaust all labelled tournaments through order six, independently of Lean."""

from itertools import combinations


def minima(order, edges, orientation):
    """Minimum common indegree at each level, indexed by subset size."""
    incoming = [0] * order
    for index, (a, b) in enumerate(edges):
        if (orientation >> index) & 1:
            a, b = b, a
        incoming[b] |= 1 << a
    # The empty intersection is the entire vertex set.
    common = [(1 << order) - 1]
    result = [order] * (order + 1)
    for subset in range(1, 1 << order):
        vertex = (subset & -subset).bit_length() - 1
        rest = subset & (subset - 1)
        common.append(common[rest] & incoming[vertex])
        level = subset.bit_count()
        result[level] = min(result[level], common[-1].bit_count())
    return result


def main():
    total = comparisons = equalities = 0
    for order in range(1, 7):
        edges = list(combinations(range(order), 2))
        for orientation in range(1 << len(edges)):
            total += 1
            low = minima(order, edges, orientation)
            for n, t in enumerate(low):
                if t == 0:
                    break
                if n and order + 1 < (n + t + 1) * 2 ** (n - 1):
                    raise ValueError(("Szekeres", order, orientation, low, n))
                for size in range(n):
                    if low[size] < n + t:
                        raise ValueError(("fresh", order, orientation, low, n, size))
                    bound = (t + 1) * 2 ** (n - size) - 1
                    if low[size] < bound:
                        raise ValueError((order, orientation, low, size, n))
                    comparisons += 1
                    equalities += low[size] == bound
    residues = {i * i % 19 for i in range(1, 19)}
    triples = list(combinations(range(19), 3))
    if min(sum(all((x-y) % 19 in residues for x in triple)
               for y in range(19)) for triple in triples) != 1:
        raise ValueError("Paley tournament failed")
    print(len(triples), "triples in the 19-vertex tournament")
    counts = total, comparisons, equalities
    if counts != (33867, 27362, 26):
        raise ValueError(counts)
    print(total, "tournaments,", comparisons, "comparisons,", equalities, "equalities")


if __name__ == "__main__":
    main()
