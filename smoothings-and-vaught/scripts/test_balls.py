#!/usr/bin/env python3
"""Reproducible supplementary checks for the finite distance program (CPython 3.12)."""

from decimal import Decimal
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random
import runpy
import subprocess
import sys

PROGRAM = Path(__file__).with_name("balls.py").resolve()
functions = runpy.run_path(str(PROGRAM))
decide = functions["decide"]
scalar = functions["scalar"]
render = functions["rational_text"]


def require(test, message):
    if not test:
        raise AssertionError(message)


def barycentric(vertices, point):
    """Solve for affine weights by rows of vertex coordinates and a row of ones."""
    m = len(vertices)
    rows = [list(column) + [q] for column, q in zip(zip(*vertices), point, strict=True)]
    rows.append([Q(1)] * (m + 1))
    for j in range(m):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [u / scale for u in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [u - row[j]*v for u, v in zip(row, rows[j], strict=True)]
    if any(row[-1] for row in rows[m:]):
        return None
    return [row[-1] for row in rows[:m]]


def check_projection(vertices, center, radius):
    result = decide(center, radius, [vertices])
    q = tuple(map(Q, result["closest"]))
    weights = barycentric(vertices, q)
    require(weights is not None and min(weights) >= 0 and sum(weights) == 1,
            "point outside simplex")
    # The variational inequality at all vertices suffices by convexity.
    normal = [x - y for x, y in zip(center, q, strict=True)]
    for v in vertices:
        value = sum(a*(x-y) for a, x, y in zip(normal, v, q, strict=True))
        require(value <= 0, "point not closest")
    d = sum(a*a for a in normal)
    require(Q(result["squared_distance"]) == d, "distance")
    require(result["open_contained"] is (d >= radius**2), "open containment")
    require(result["closed_contained"] is (d > radius**2), "closed containment")
    return d, q


def geometry():
    rng = Random(1760447)

    def number():
        return Q(rng.randrange(-17, 18), rng.randrange(1, 10))

    trials = ties = rejected = 0
    for n in (1, 2, 3, 4, 5, 11, 21):
        for _ in range(70 if n <= 5 else 15):
            m = rng.randint(1, min(n+1, 5))
            while True:
                vertices = [tuple(number() for _ in range(n)) for _ in range(m)]
                if barycentric(vertices, vertices[0]) is not None:
                    break
            center = [number() for _ in range(n)]
            radius = abs(number()) or Q(1, 11)
            answer = check_projection(vertices, center, radius)
            require(answer == check_projection(vertices[::-1], center, radius), "vertex order")
            trials += 1
            # Reaching distance zero must not suppress checks on later faces.
            zero = [Q(0)]*n
            try:
                decide(zero, radius, [[zero], [zero, zero]])
            except ValueError:
                rejected += 1
            else:
                raise AssertionError("duplicate vertex in a later face")
            if n > 1:
                flat = [v[:-1] + (Q(0),) for v in vertices[:min(m, n)]]
                if barycentric(flat, flat[0]) is not None:
                    center = [sum(col)/len(flat) for col in zip(*flat)]
                    center[-1] = radius
                    require(check_projection(flat, center, radius)[0] == radius**2, "tangency")
                    ties += 1
    print(f"{trials} simplices in both orders, {ties} tangencies, {rejected} late errors rejected.")


def scalars():
    rng = Random(3340591)
    valid = invalid = 0

    def compare(token):
        nonlocal valid, invalid
        try:
            expected = Q(token)
        except (ValueError, ZeroDivisionError):
            expected = None
        try:
            got = scalar(token)
        except ValueError:
            got = None
        require(got == expected, f"parse {token!r}")
        if got is None:
            invalid += 1
        else:
            require(render(got) == str(expected), f"format {token!r}")
            valid += 1

    for n in range(5):
        for chars in product("02/-+_.E ", repeat=n):
            compare("".join(chars))
    for _ in range(5000):
        n, d = rng.randrange(10**20), rng.randrange(1, 10**20)
        compare(rng.choice(["", "+", "-"]) + rng.choice([
            f"{n:_} / {d:_}", str(n), f"{n:_}.{d:_}e{rng.randrange(-200, 200):+}",
            f".{d}", str(n)+"e+0_2"]))
    for token in ["   .1  ", "1.e1", "2/ 3 ", "1/2e1", "1e+01_2", " -\u0661_\u0662.\u0663e-1 ",
                  " 3   /    1_2", "1 /+2", "\u06f1\u06f2/\u06f3", "-0e-230", "00/0"]:
        compare(token)
    print(f"Matched Fraction on {valid} valid and {invalid} invalid short strings.")

    lengths = (9, 10, 30, 639, 640, 641, 4300, 4301, 4302, 4900, 9001, 15321)
    for length in lengths:
        s = "-" + "".join(rng.choice("234098761") for _ in range(length))
        k = int(Decimal(s))
        require(scalar(s) == k and render(Q(k)) == str(Decimal(k)), "long integer")
        require(scalar(s+"/9") == scalar(render(Q(k, 9))) == Q(k, 9), "long fraction")
        require(scalar(s+"e-73") == Q(k, 10**73), "long decimal")
    print(f"Checked {len(lengths)} signed lengths up to {max(lengths)} digits against Decimal.")


def command_line():
    small = "1/1" + "0"*2200
    original = json.dumps(dict(center=[small]+[0]*10, radius=small, zero_faces=[[[0]*11]]))
    digits = "4" + "8"*4900
    bare = '{"center":[' + digits + '],"radius":"' + digits + '","zero_faces":[[[0]]]}'
    for request, d, q in [(original, "1/1"+"0"*4400, ["0"]*11),
                          (bare, str(Decimal(int(Decimal(digits))**2)), ["0"])]:
        for limit in (4300, 640):
            process = subprocess.run(
                [sys.executable, "-IB", "-X", f"int_max_str_digits={limit}", str(PROGRAM)],
                input=request, text=True, capture_output=True, check=True)
            require(json.loads(process.stdout) == dict(
                squared_distance=d, closest=q, open_contained=True, closed_contained=False),
                "long command-line result")
    print("Four complete JSON requests passed at limits 4300 and 640.")


if __name__ == "__main__":
    geometry()
    scalars()
    command_line()
