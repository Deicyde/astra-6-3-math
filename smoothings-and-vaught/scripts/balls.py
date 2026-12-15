#!/usr/bin/env python3
"""Exact last step of Appendix C, given the list of local zero faces.

The algorithm generating the triangulation is in the paper. This program
accepts its finite geometric output, or any finite list of rational simplices.
A JSON request is {"center":[...], "radius":..., "zero_faces":[[point,...],...]}.
Use integers or strings such as "7/9". Every face must be nonempty and have
affinely independent vertices. The caller supplies all faces relevant to
the minimum, in the same dimension as the center (11 for the projected test).
"""

from fractions import Fraction as Q
from itertools import combinations
import argparse
import json
import sys


def scalar(x):
    if type(x) not in (str, int, Q):
        raise ValueError("expected an exact rational")
    return Q(x)


def point(x):
    if not isinstance(x, (list, tuple)) or not x:
        raise ValueError("expected a nonempty point")
    return tuple(map(scalar, x))


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Q())


def solve(gram, rhs):
    a = [row + [v] for row, v in zip(gram, rhs, strict=True)]
    for j in range(len(a)):
        # For independent edges all leading principal minors are positive.
        pivot = a[j][j]
        if not pivot:
            raise ValueError("affinely dependent vertices")
        a[j] = [v/pivot for v in a[j]]
        for i, row in enumerate(a):
            if i != j and row[j]:
                a[i] = [v - row[j]*w for v, w in zip(row, a[j], strict=True)]
    return [row[-1] for row in a]


def affine_projection(u, vertices):
    p = vertices[0]
    edges = [minus(v, p) for v in vertices[1:]]
    gram = [[dot(v, w) for w in edges] for v in edges]
    x = solve(gram, [dot(v, minus(u, p)) for v in edges])
    if any(t < 0 for t in x) or sum(x) > 1:
        return None
    return tuple(p[j] + sum((t*v[j] for t, v in zip(x, edges, strict=True)), Q())
                 for j in range(len(u)))


def decide(center, radius, zero_faces):
    u = point(center)
    r = scalar(radius)
    if r <= 0:
        raise ValueError("expected a positive radius")
    best = None
    for face in zero_faces:
        vertices = tuple(map(point, face))
        if not 1 <= len(vertices) <= len(u) + 1 or any(len(v) != len(u) for v in vertices):
            raise ValueError("bad simplex dimensions")
        for size in range(len(vertices), 0, -1):
            for subface in combinations(vertices, size):
                p = affine_projection(u, subface)
                if p is not None:
                    v = minus(u, p)
                    best = min(best, (dot(v, v), p)) if best is not None else (dot(v, v), p)
        # Continue over the full input even at distance zero, checking each simplex.
    if best is None:
        raise ValueError("empty zero set supplied")
    d, closest = best
    return {"squared_distance": str(d), "closest": list(map(str, closest)),
            "open_contained": d >= r*r, "closed_contained": d > r*r}


def self_test():
    triangle = [[0, 0], [1, 0], [0, 1]]
    line = [[0, 0], [1, 0]]
    examples = [
        ([1, 1], 1, [triangle], "1/2", False, False),
        ([2, 0], 1, [triangle], "1", True, False),
        (["1/3", "1/3"], "1/100", [triangle], "0", False, False),
        (["2/3", "1/7"], "1/7", [line], "1/49", True, False),
        ([0, 0], "1/2", [[[0, 2]], [[0, 1]]], "1", True, True),
        ([0, 0], 5, [[[3, 4]]], "25", True, False),
        ([0]*11, 1, [[[-1, 1]+[0]*9, [1, 1]+[0]*9]], "1", True, False),
        ([0]*21, 1, [[[-1, 1]+[0]*19, [1, 1]+[0]*19]], "1", True, False),
        ([0, 0, 0], 1, [[[1, 0, 0], [0, 1, 0], [0, 0, 1]]], "1/3", False, False),
    ]
    for u, r, faces, d, op, cl in examples:
        ans = decide(u, r, faces)
        w = minus(point(u), point(ans["closest"]))
        if ((ans["squared_distance"], ans["open_contained"], ans["closed_contained"])
                != (d, op, cl) or dot(w, w) != Q(d)):
            raise ArithmeticError((u, r, faces, ans))
    bad = [([0], 1, []), ([0], 0, [[[2]]]), ([0], 1, [[[0, 1]]]),
           ([0], 1, [[[1], [1]]]), ([0.1], 1, [[[1]]]),
           ([0, 0], 1, [[[0, 0], [1, 1], [2, 2]]])]
    for args in bad:
        try:
            decide(*args)
        except ValueError:
            continue
        raise ArithmeticError("invalid input accepted")
    print(f"{len(examples)} distance and tangency cases passed, {len(bad)} bad inputs rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        print(json.dumps(decide(**json.load(sys.stdin)), sort_keys=True))
