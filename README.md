# math

Mathematical results checked in Lean 4 with Mathlib. Each folder is a Lake project that builds by itself, with its own pinned Lean and library versions, a statement file in Mathlib's vocabulary, and a short README saying what is proved and what a reader has to trust.

## Results

- [five-five-r/](five-five-r/): $x^5 + y^5 = z^r$, with the exponents in any order, has no non-trivial primitive solution for 372 primes $r$ below 10,000, 365 of them not settled by any earlier refereed paper. In general the theorem covers every prime $r \ge 7$ that passes five tests, which are finite computations modulo $r$ and $r^2$. It assumes three theorems from the literature and one consequence of a 1958 paper, each entered as a named hypothesis.

## Author

Wil Gieseler. The results were developed with AI assistance; what each folder claims is what Lean checks, from the published theorems it names.

## Licence

Apache License 2.0; see [LICENSE](LICENSE).
