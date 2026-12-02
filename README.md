# math

Mathematical results checked in Lean 4 with Mathlib. Each folder is a Lake project that builds by itself, with its own pinned Lean and library versions, a statement file in Mathlib's vocabulary, and a short README saying what is proved and what a reader has to trust.

## Results

- [five-five-r/](five-five-r/): $x^5 + y^5 = z^r$, with the exponents in any order, has no non-trivial primitive solution for every prime $r \ge 7$ that passes five finite tests (computations modulo $r$ and $r^2$). It assumes three theorems from the literature and one consequence of a 1958 paper, each entered as a named hypothesis. Exactly 372 primes below 10,000 pass the tests, 365 of them not settled by any earlier refereed paper. Lean evaluates the tests itself for all 372, so for these primes the theorem needs only those four hypotheses; two independent programs recompute the tests as a cross-check.
- [three-j-four-p/](three-j-four-p/): $x^{3J} + y^4 = z^p$ has no solution in coprime integers with $xyz \ne 0$ for every $J \ge 2$ and every prime $p \ge 37$ with $p \equiv 13 \pmod{24}$. For odd $J$ (the exponents $(9, 4, p)$, $(15, 4, p)$, …, for which we know of no earlier proof) this holds in every sign arrangement and every order of the exponents. It assumes published results of Freitas, Naskręcki and Stoll and of the papers they rest on, as named hypotheses; every finite computation the proof uses is checked in Lean.

## Author

Wil Gieseler. The results were developed with AI assistance; what each folder claims is what Lean checks, from the published theorems it names.

## Licence

Apache License 2.0; see [LICENSE](LICENSE).
