#!/usr/bin/env python3
"""Exact last step of Appendix C, given the list of local zero faces.

The algorithm generating the triangulation is in the paper. This program
accepts its finite geometric output, or any finite list of rational simplices.
A JSON request is {"center":[...], "radius":..., "zero_faces":[[point,...],...]}.
Use JSON integers or strings such as "7/9". Quoted decimals and scientific
notation are exact. Returned rationals are reduced decimal integer strings
or pairs of these joined by "/". Every face must be nonempty and have
affinely independent vertices. The caller supplies all faces relevant to
the minimum, in the same dimension as the center (11 for the projected test).
"""

from fractions import Fraction as Q
from itertools import combinations
import argparse
import json
import re
import sys


# Keep the interpreter's limit on integer/string conversion in force.
# Only short base-10 chunks ever go through int() or decimal formatting.
_DIGITS = r"\d+(?:_\d+)*"
_RATIONAL = re.compile(
    rf"(?P<sign>[-+]?)(?=\d|\.\d)(?P<whole>{_DIGITS})?"
    rf"(?:\s*/\s*(?P<den>{_DIGITS})|"
    rf"(?:\.(?P<frac>{_DIGITS})?)?(?:[Ee](?P<exp>[-+]?{_DIGITS}))?)"
)
_WIDTH = 9
_BASE = 10**_WIDTH


def read_integer(s):
    """Read a validated sequence of digits with optional sign and underscores."""
    digits = s.lstrip("+-").replace("_", "")
    value = 0
    for start in range(0, len(digits), _WIDTH):
        chunk = digits[start:start+_WIDTH]
        value = value * 10**len(chunk) + int(chunk)
    return -value if s.startswith("-") else value


def integer_text(n):
    if n < 0:
        return "-" + integer_text(-n)
    tail = []
    while n >= _BASE:
        n, limb = divmod(n, _BASE)
        tail.append(str(limb).zfill(_WIDTH))
    return str(n) + "".join(reversed(tail))


def rational_text(x):
    num = integer_text(x.numerator)
    if x.denominator == 1:
        return num
    return num + "/" + integer_text(x.denominator)


def scalar(x):
    if type(x) in (int, Q):
        return Q(x)
    m = _RATIONAL.fullmatch(x.strip()) if type(x) is str else None
    if not m:
        raise ValueError("expected an exact rational")
    whole = m["whole"] or "0"
    frac = (m["frac"] or "").replace("_", "")
    num = read_integer(m["sign"] + whole + frac)
    if m["den"] is not None:
        den = read_integer(m["den"])
        if den == 0:
            raise ValueError("zero denominator")
        return Q(num, den)
    if not num:
        return Q()
    power = read_integer(m["exp"] or "0") - len(frac)
    return Q(num * 10**power) if power >= 0 else Q(num, 10**(-power))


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
    return {"squared_distance": rational_text(d), "closest": list(map(rational_text, closest)),
            "open_contained": d >= r*r, "closed_contained": d > r*r}


def read_request(stream):
    return json.load(stream, parse_int=read_integer)


def long_decimal_test():
    from io import StringIO

    # The input here fits the default 4,300 digit limit. The square does not.
    small = "1/1" + "0"*2200
    ans = decide([small]+[0]*10, small, [[[0]*11]])
    if ans != {"squared_distance": "1/1" + "0"*4400, "closest": ["0"]*11,
               "open_contained": True, "closed_contained": False}:
        raise ArithmeticError("long squared denominator")
    # Exercise the actual JSON reader, quoted fractions and signed output.
    big = "1" + "0"*4600
    data = ('{"center":[' + big + ',"-1/' + big + '"],"radius":"' + big
            + '","zero_faces":[[[0,"-1/' + big + '"]]]}')
    ans = decide(**read_request(StringIO(data)))
    if ans != {"squared_distance": "1" + "0"*9200, "closest": ["0", "-1/" + big],
               "open_contained": True, "closed_contained": False}:
        raise ArithmeticError("long integer or fraction")
    ans = decide(["-1e4600"], ".0_5e+1", [[["-" + big]]])
    if ans != {"squared_distance": "0", "closest": ["-" + big],
               "open_contained": False, "closed_contained": False}:
        raise ArithmeticError("long signed coordinate")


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
           ([0, 0], 1, [[[0, 0], [1, 1], [2, 2]]]),
           (["1/0"], 1, [[[0]]]), (["."], 1, [[[0]]]),
           ([True], 1, [[[0]]]), (["1_"], 1, [[[0]]])]
    for args in bad:
        try:
            decide(*args)
        except ValueError:
            continue
        raise ArithmeticError("invalid input accepted")
    long_decimal_test()
    print(f"{len(examples)} distance and tangency cases and 3 long-number cases passed, "
          f"{len(bad)} bad inputs rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        print(json.dumps(decide(**read_request(sys.stdin)), sort_keys=True))
