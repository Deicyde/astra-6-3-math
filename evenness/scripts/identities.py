#!/usr/bin/env python3
"""Supplementary exact checks for the evenness manuscript, using only Python.

A coefficient is a finite set of words in free noncommuting variables over
F_2. A matrix is sparse, indexed by fixed ordered pairs of block names.
The same name on successive edges is the only allowed contraction.
Nothing here tests an infinite group action or a forcing assertion.
"""
from __future__ import annotations

from itertools import product

Word = tuple[str, ...]
Matrix = dict[tuple[str, str], set[Word]]
ONE: Word = ()


def add(*args: Matrix) -> Matrix:
    out: Matrix = {}
    for matrix in args:
        for pair, words in matrix.items():
            out.setdefault(pair, set()).symmetric_difference_update(words)
    return {pair: words for pair, words in out.items() if words}


def mul(a: Matrix, b: Matrix, *tail: Matrix) -> Matrix:
    out: Matrix = {}
    for (i, j), left in a.items():
        for (k, h), right in b.items():
            if j == k:
                dest = out.setdefault((i, h), set())
                for u in left:
                    for v in right:
                        dest.symmetric_difference_update({u + v})
    result = {pair: words for pair, words in out.items() if words}
    for factor in tail:
        result = mul(result, factor)
    return result


def entry(i: str, j: str, *word: str) -> Matrix:
    return {(i, j): {tuple(word)}}


def diag(*slots: str) -> Matrix:
    return {(i, i): {ONE} for i in slots}


def check(actual: Matrix, expected: Matrix, name: str) -> None:
    delta = add(actual, expected)
    if delta:
        raise ArithmeticError(f"{name}, nonzero difference {delta!r}")


def main() -> None:
    # The middle slot in the path rule can be a whole paired module.
    e = entry
    eye = diag("a", "b", "c")
    x = add(eye, e("a", "b", "X"))
    y = add(eye, e("b", "c", "Y"))
    xy = e("a", "c", "X", "Y")
    check(mul(x, y, x, y), add(eye, xy), "successive edges")
    # In the elementary generation lemma g and g^{-1} cancel. Use
    # opposite unit shears for the last factor, the block swap.
    plane = diag("a", "b")
    up = add(plane, e("a", "b"))
    down = add(plane, e("b", "a"))
    check(mul(up, down, up), add(e("a", "b"), e("b", "a")), "swap")

    # High entries. t, y, s in the text are a, b, c here.
    # D represents the whole coefficient cd. Bits are independent.
    z = e("a", "c", "D")

    def at(bit: int, strict: Matrix) -> Matrix:
        return add(eye, strict) if bit else eye

    rows = 0
    for T, g in ((e("b", "c", "D"), e("a", "b")),
                 (e("a", "b", "D"), e("b", "c"))):
        check(mul(at(1, g), at(1, T), at(1, g)),
              mul(at(1, z), at(1, T)), "high comparison")
        for w, u, v, w1, u1, v1 in product((0, 1), repeat=6):
            left = mul(at(v, T), at(u, g), at(w, z))
            right = mul(at(w1, z), at(u1, g), at(v1, T))
            actual = mul(left, right)
            b = (w ^ w1) ^ ((u ^ u1) * v1)
            expected = mul(at(v ^ v1, T), at(u ^ u1, g), at(b, z))
            check(actual, expected, "high relative map")
            # The row witness pulls back a unit column by the inverse.
            inv = mul(at(v1, T), at(u1, g), at(w1, z),
                      at(w, z), at(u, g), at(v, T))
            check(mul(actual, inv), eye, "high inverse")
            if ("a", "b") in T:
                check(mul(inv, e("c", "c")),
                      add(e("c", "c"), g if u != u1 else {}, z if b else {}),
                      "row witness pullback")
            else:
                check(mul(e("a", "a"), actual),
                      add(e("a", "a"), g if u != u1 else {}, z if b else {}),
                      "column witness pullback")
            rows += 1
    if rows != 128:
        raise RuntimeError("incomplete high comparison check")

    # The block M represents all old linear slots in the gluing lemma.
    # The block 0 is the affine column. j,h are the column/row endpoints
    # common to both selections, p,q are private endpoints. k,l are
    # independent high test slots. The step endpoints x,y are distinct.
    eye = diag("M", "0", "j", "h", "p", "q", "k", "l", "x", "y")
    A0 = e("M", "j", "A")
    B0 = add(e("h", "M", "B"), e("h", "0", "b"))
    Ap = e("M", "p", "P")
    Bp = add(e("q", "M", "Q"), e("q", "0", "q0"))
    Cp = e("k", "l", "C")
    A, B = add(A0, Ap), add(B0, Bp)
    d = add(eye, A, B, Cp)
    inv = add(d, mul(B, A))
    check(mul(d, inv), eye, "right inverse")
    check(mul(inv, d), eye, "left inverse")
    check(mul(add(eye, A), add(eye, B), add(eye, Cp)), d, "ordering")
    column = e("M", "x", "a")
    row = add(e("y", "M", "r"), e("y", "0", "v"))
    check(mul(inv, add(eye, column), d),
          add(eye, column, mul(B, column)), "column conjugation")
    check(mul(inv, add(eye, row), d),
          add(eye, row, mul(row, A)), "row conjugation")
    inv0 = add(eye, A0, B0, mul(B0, A0))
    difference = mul(inv0, d)
    check(difference, add(eye, Ap, Bp, Cp, mul(B0, Ap)), "deletion")
    # A deliberately incorrect equation must be detected.
    try:
        check(difference, add(eye, Ap, Bp, Cp), "missing cross term")
    except ArithmeticError:
        check(add(difference, eye, Ap, Bp, Cp), e("h", "p", "B", "P"),
              "specific witness to failure")
    else:
        raise RuntimeError("the negative control was accepted")

    # Commutative determinant in the copy lemma. Monomials are
    # encoded as words sorted after multiplication for this check only.
    def scalar(*words: str) -> set[str]:
        return set(words)

    def times(a: set[str], b: set[str]) -> set[str]:
        result: set[str] = set()
        for i in a:
            for j in b:
                result.symmetric_difference_update({"".join(sorted(i + j))})
        return result

    determinant = times(scalar("", "cc"), scalar("d")) ^ times(
        scalar("", "dd"), scalar("c"))
    expected_det = times(scalar("d", "c"), scalar("", "cd"))
    if determinant != expected_det or determinant != {"d", "c", "ccd", "cdd"}:
        raise ArithmeticError("copy determinant")
    print("Path, swap, high comparison, gluing and copy determinant passed.")
    print(f"High relative maps and pullbacks passed for {rows} cases (2 x 64).")
    print("Rejected the deletion formula without the cross term B_shared A_private.")


if __name__ == "__main__":
    main()
