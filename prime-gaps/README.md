# Prime gaps of at most 158 under a hybrid sieve estimate

**Proposed conditional result.** Assuming the hybrid large sieve estimate (7.5), infinitely many pairs of consecutive primes differ by at most 158.

[Read the paper · 132 pages](manuscript/prime-gaps.pdf) · [TeX](manuscript/main.tex) · [Proof inventory](verification/CLAIMS.md) · [Findings](verification/FINDINGS.md) · [Release record](verification/RELEASE.md)

The proof uses 35 shifts between 0 and 158. It gives a signed score to a prime hit and bounds the contribution from a single hit by a separate sum of squares. This makes it possible to improve the comparison on the side that averages over all integers. The final lower bound for the normalized excess is 245.614 millionths before an arbitrarily small approximation loss. A positive excess forces two primes among the shifts.

The [hybrid estimate](manuscript/chapters/hybrid.tex) enters on eight rows, S74–S81. Lemma 7.2 deduces it from the **statement** of [Young’s Theorem 1.1](https://doi.org/10.4064/aa230213-1-1). We leave questions about the proof of that theorem open. The [source check](verification/YOUNG.md) explains the distinction and records the specific passages.

## Status and reproduction

**[Protocol_A tracked author verification](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)** applies to the conditional implication. This release claims no independent acceptance, formal verification or unconditional record.

### AI usage

GPT-6.3 Astra produced the proposed argument, manuscript and computations. Codex assisted with revisions and verification. Elliot Glazer directed the project and claims no mathematical credit. GPT-6.3 Astra (same family) and Claude Fable 5.2 commented on earlier drafts. These model checks do not constitute human expert review. The result remains conditional on (7.5).

### Verification files

- [Scope, assumptions and commands](PROJECT.md)
- [Source applications](verification/SOURCES.md) and [computations](verification/COMPUTATIONS.md)
- [Replay output](verification/REPLAY.txt) and [file digests](SHA256SUMS)
