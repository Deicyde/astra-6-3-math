#!/usr/bin/env python3
"""Small exact regression tests for Lemma 5 and Proposition 9.

The proofs in the manuscript cover arbitrary countable families. This file
does not test a manifold, the extension of an isotopy or a smoothing.
"""
from itertools import product

P = 7


def check(condition, message):
    if not condition:
        raise ValueError(message)


def multiply(a, b, modulus=None):
    rows = [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in zip(*b, strict=True)] for row in a]
    return rows if modulus is None else [[z % modulus for z in row] for row in rows]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def linear():
    levels = (0, 0, 1)
    n = len(levels)
    count = 0
    for lam in product(range(P), repeat=n):
        eligible = [[j for j in range(n) if levels[j] <= t and lam[j]]
                    for t in levels]
        indicator = [int(bool(s)) for s in eligible]
        a, b = identity(n), identity(n)
        for i, c in enumerate(lam):
            if c:
                a[i][i], b[i][i] = pow(c, -1, P), c
            elif eligible[i]:
                j = eligible[i][0]
                a[j][i], b[j][i] = pow(lam[j], -1, P), P - 1
        for matrix in (a, b):
            check(all(levels[i] <= levels[j] or matrix[i][j] == 0
                      for i in range(n) for j in range(n)), "flag")
        check(multiply(a, b, P) == multiply(b, a, P) == identity(n), "inverse")
        check(multiply([lam], a, P) == [indicator], "normalized value")
        count += 1
    print(f"{count} functionals with one repeated level passed.")


def scaled(r, source, target):
    factors = [1 if j == source else P for j in range(2)]
    divisors = [1 if i == target else P for i in range(2)]
    nums = [[r[i][j]*factors[j] for j in range(2)] for i in range(2)]
    if any(nums[i][j] % divisors[i] for i in range(2) for j in range(2)):
        return None
    return [[nums[i][j] // divisors[i] for j in range(2)] for i in range(2)]


def lattice():
    group, yes, no, units = 0, 0, 0, 0
    for a, b, c, d in product(range(P), repeat=4):
        det = a*d-b*c
        if det % P == 0:
            continue
        group += 1
        r = [[a, b], [c, d]]
        adj = [[d, -b], [-c, a]]
        for source, target in product(range(2), repeat=2):
            image = {(a*k % P, c*k % P) if source == 0 else (b*k % P, d*k % P)
                     for k in range(P)}
            wanted = {(k, 0) if target == 0 else (0, k) for k in range(P)}
            h = scaled(r, source, target)
            inverse_numerator = scaled(adj, target, source)
            if image != wanted:
                check(h is None and inverse_numerator is None, "foreign flag accepted")
                no += 1
                continue
            check(h is not None and inverse_numerator is not None, "legal flag rejected")
            check(multiply(h, inverse_numerator) == multiply(inverse_numerator, h)
                  == [[det, 0], [0, det]], "wrong lattice products")
            yes += 1
            if abs(det) == 1:
                units += 1
    check((group, yes, no) == (2016, 1008, 7056), "coverage")
    check(units > 0, "no integral automorphism tested")
    print(f"{group} invertible residue matrices, {yes} flag matches "
          f"({units} matches with a unimodular representative), "
          f"{no} mismatches rejected.")


if __name__ == "__main__":
    linear()
    lattice()
