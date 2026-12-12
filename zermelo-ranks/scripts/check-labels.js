// Exhaustive local checks for "Bi-interpretability in Zermelo set theory with ranks".
// Run with node scripts/check-labels.js. All arguments below are bits in F_2.
// The checked scope is the displayed algebra over the field with two elements.
"use strict";

function check(assertion, statement, values) {
  if (!assertion) throw new Error(statement + " failed at " + JSON.stringify(values));
}

function vectors(n, test) {
  for (let i = 0; i < (1 << n); i++) {
    test(...Array.from({length: n}, (_, j) => (i >> j) & 1));
  }
  return 1 << n;
}

// t = theta, e is the shift of a, k is the shift of d, and u is
// the top shift at d=0. Equations (5.2) and (5.6) determine the other shift.
const shift = (t, d, e, u) => u ^ (t * e * d);
const mask = (t, a, d, e, k, q) => (t * a * d) ^ q ^ (t * (a ^ e) * (d ^ k));
// Deliberate mutation drops k*e. The harness requires failure of (5.5).
const negative = process.argv[2] === "--negative-control";
const top = (a, d, e, k) => (d * e) ^ (k * (negative ? a : (a ^ e)));

const local = vectors(6, (t, a, d, e, k, u) => {
  const at = b => mask(t, a, b, e, k, shift(t, b, e, u));
  const args = {t, a, d, e, k, u};
  check(at(d) === at(d ^ 1), "common translation (5.9)", args);
  check(((d * a) ^ top(a, d, e, k)) === (d ^ k) * (a ^ e), "top (5.5)", args);
  check((top(a, 0, e, k) ^ top(a, 1, e, k)) === e, "sum (5.4)", args);
});

const composition = vectors(9, (t, a, d, e, k, u, f, h, v) => {
  // The second action is indexed at the image of the first.
  const q = shift(t, d, e, u), r = shift(t, d ^ k, f, v);
  const args = {t, a, d, e, k, u, f, h, v};
  check(mask(t, a, d, e ^ f, k ^ h, q ^ r) ===
    (mask(t, a, d, e, k, q) ^ mask(t, a ^ e, d ^ k, f, h, r)),
    "composition for (5.9)", args);
  check(top(a, d, e ^ f, k ^ h) ===
    (top(a, d, e, k) ^ top(a ^ e, d ^ k, f, h)), "composition for (5.5)", args);
});

const paired = vectors(4, (t, a, b, c) => {
  const args = {t, a, b, c};
  const allowed = (b ^ c) === t * a;
  // For the swap b,c are the two actual entry bits.
  const fixed = (c ^ (t * a)) === b && (b ^ (t * a)) === c;
  check(fixed === allowed, "swap in Proposition 8.5", args);
  // In (10.1) b,c are the two representative parities, a is the tested half.
  const hostTest = t === 0 ? b === c : (b ^ a ^ c) === 0;
  check(hostTest === allowed, "transfer (10.1)", args);
  // In (10.2) b,c name the entries at d=0,1, respectively.
  check(((b ^ (c ^ a)) === (t ^ 1) * a) === allowed, "transfer (10.2)", args);
});

console.log("Passed: " + local + " local, " + composition + " composition, " +
  paired + " swap and transfer assignments.");
