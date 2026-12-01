# $x^{3J} + y^4 = z^p$ for the primes $p \equiv 13 \pmod{24}$

**Theorem** (Lean: `ThreeJFourP.main_theorem` in [Proof.lean](Proof.lean)). Assume the two published theorems `Known.FNS23pTablesAndSymplectic` and `Known.FNS23pSplitCartanCM` listed below. Let $J \ge 2$, and let $p \ge 37$ be a prime with $p \equiv 13 \pmod{24}$ (so $p = 37, 61, 109, 157, 181, 229, \dots$). Then every solution of $x^{3J} + y^4 = z^p$ in integers with $\gcd(x, y, z) = 1$ has $xyz = 0$. If $J$ is odd, this covers every sign arrangement $\pm x^{3J} \pm y^4 = \pm z^p$, and none of the six equations $A^u + B^v = C^w$, with $(u, v, w)$ an arrangement of $(3J, 4, p)$, has a solution in pairwise coprime positive integers (bases equal to $1$ allowed). For example, $x^9 + y^4 = z^{37}$ has no solution with $xyz \ne 0$ (`ThreeJFourP.nine_four_thirty_seven`).

**Also proved** (same file, same kind of hypotheses):

- `congruence_theorem`: for every prime $p \ge 11$, every solution of $x^3 + y^4 = z^p$ in coprime integers with $xyz \ne 0$ has $z$ prime to $6$; if $p \equiv 17 \pmod{24}$ then $24 \mid x$ and $y$ is odd; if $p \equiv 13 \pmod{24}$ and $p \ge 37$ then $x \equiv 2$ or $6 \pmod 8$, $3 \mid x$ and $y$ is odd. (The main theorem follows: a $J$-th power with $J \ge 2$ is never $\equiv 2, 6 \pmod 8$.)
- `cube_fourth_theorem`: for every prime $p \ge 5$, the same solutions of $x^3 + y^4 = z^p$ have $z$ prime to $6$, and in each of the six orders of the exponents $3, 4, p$ the base carrying $p$ is prime to $6$.
- `three_divisibility_theorem`: for $J, K \ge 2$ and every prime $p \ge 11$, no solution of $x^{3J} + y^{2K} = z^p$ in coprime integers with $xyz \ne 0$ has $3 \mid z$ (and, for odd $J$, the same in all six orders).

## What you have to trust

1. **Lean 4 and [Mathlib](https://github.com/leanprover-community/mathlib4)**, at the versions pinned in [lean-toolchain](lean-toolchain) (`v4.37.0-rc1`) and [lake-manifest.json](lake-manifest.json). The proof also uses the 11 modules in `GenFermat/`; Lean checks those, and you need not read them.
2. **[Statements.lean](Statements.lean)**, about 430 lines that import only Mathlib: the equations, the objects of the analysis of $a^2 + b^3 = c^p$ by Freitas, Naskręcki and Stoll (seven elliptic curves, point-count traces over $\mathbb{Z}/q$, their Tables 1–3, the local symplectic conditions at 2 and 3), the five published theorems, and the four propositions that [Proof.lean](Proof.lean) proves.
3. **Five published theorems**, which enter as hypotheses of the propositions (never as axioms):

   | Lean hypothesis | Source | Used by |
   |---|---|---|
   | `Known.FNS23pTables` | Freitas, Naskręcki and Stoll, [Compos. Math. 156 (2020) 77–113](https://doi.org/10.1112/S0010437X19007693) ([arXiv:1703.05058](https://arxiv.org/abs/1703.05058)), Lemma 2.3, Proposition 2.4, Lemma 8.1, Theorem 3.1 and Tables 1–3: for a primitive solution of $a^2 + b^3 = c^p$, $p \ge 11$, $abc \ne 0$, a twist of the Frey curve has the same mod-$p$ representation as one of seven curves, on the local lines of Tables 1–3, with the resulting trace congruences | `three_divisibility_theorem` |
   | `Known.FNS23pTablesAndSymplectic` | the same, with the symplectic criteria at 2 and 3: Theorem 4.1 (= Kraus and Oesterlé, [Math. Ann. 293 (1992) 259–275](https://doi.org/10.1007/BF01444715), Proposition 2), Theorems 4.6–4.7 and Lemmas 5.2–5.3, which rest on Freitas and Kraus, [Mem. Amer. Math. Soc. 277 (2022), no. 1361](https://doi.org/10.1090/memo/1361) ([arXiv:1607.01218](https://arxiv.org/abs/1607.01218)), Theorems 8–11 | the other three |
   | `Known.FNS23pSplitCartanCM` | Freitas, Naskręcki and Stoll, Lemma 6.1 (resting on Bilu, Parent and Rebolledo, [Ann. Inst. Fourier 63 (2013) 957–984](https://doi.org/10.5802/aif.2781), [arXiv:1104.4641](https://arxiv.org/abs/1104.4641), Corollary 1.2) and Lemma 8.2: the two curves with complex multiplication give only trivial solutions when $p \equiv 1 \pmod 3$, respectively $p \equiv 1 \pmod 4$ | `main_theorem`, `congruence_theorem` |
   | `Known.SiksekStoll345` | Siksek and Stoll, [Bull. Lond. Math. Soc. 44 (2012) 151–166](https://doi.org/10.1112/blms/bdr086) ([arXiv:1103.1979](https://arxiv.org/abs/1103.1979)), Theorem 1.1: the primitive solutions of $x^3 + y^4 + z^5 = 0$ | `cube_fourth_theorem` ($p = 5$) |
   | `Known.PSS237` | Poonen, Schaefer and Stoll, [Duke Math. J. 137 (2007) 103–158](https://doi.org/10.1215/S0012-7094-07-13714-1) ([arXiv:math/0508174](https://arxiv.org/abs/math/0508174)), Theorem 1.1: the primitive solutions of $x^2 + y^3 = z^7$ | `cube_fourth_theorem` ($p = 7$) |

   Page references are in the docstrings of [Statements.lean](Statements.lean). Everything else in the argument (the local congruences of squares, the trace comparisons at $q = 5, 7, \dots, 23$, the Legendre symbols modulo 24, the 2-adic valuation of a $J$-th power) is proved in Lean. [Proof.lean](Proof.lean) also proves that Catalan's solutions $(\pm 3)^2 + (-2)^3 = 1^p$, the only non-trivial primitive solutions of $a^2 + b^3 = c^p$ known for $p \ge 11$, satisfy the conclusion of `Known.FNS23pTablesAndSymplectic` for every prime $p \ge 11$, every clause included (`catalan_satisfies_known`).

## Build and check

```bash
lake exe cache get   # Mathlib's compiled files
lake build
```

The build ends with the 17 `#print axioms` lines of [Proof.lean](Proof.lean). Each names at most `propext`, `Classical.choice` and `Quot.sound`; the first four are

```
'ThreeJFourP.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeJFourP.congruence_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeJFourP.cube_fourth_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeJFourP.three_divisibility_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No Lean file uses `sorry`, `axiom` or `native_decide`.

## Related work

For even $J$ the equation is solved in print, in every sign arrangement: $x^{6m} + y^4 = z^n$ is a case of $a^2 + b^6 = c^n$ (Bennett and Chen, [Algebra Number Theory 6 (2012) 707–730](https://doi.org/10.2140/ant.2012.6.707)), and the other two arrangements are cases of $a^2 + b^n = c^6$ (Bennett, Chen, Dahmen and Yazdani, [Int. J. Number Theory 11 (2015) 1–28](https://doi.org/10.1142/S179304211530001X), Theorem 1). The new case is odd $J$, that is, the exponents $(9, 4, p)$, $(15, 4, p)$, $(21, 4, p)$, …; we know of no earlier proof for it. For $x^3 + y^4 = z^p$, the exponents $p = 5$ and $7$ have no solution with $xyz \ne 0$ (Siksek and Stoll 2012; Poonen, Schaefer and Stoll 2007). Two 2026 preprints, not refereed, are close: Kumar ([doi:10.5281/zenodo.24520569](https://doi.org/10.5281/zenodo.24520569)) applies the same specialisation of the method of Freitas, Naskręcki and Stoll to prove that $x^4 + y^3 = z^{17}$ has no non-trivial primitive solution, and lists without proof what the method leaves for the other primes up to 31; Jaswal ([doi:10.5281/zenodo.23088579](https://doi.org/10.5281/zenodo.23088579)) solves $x^2 + y^3 = z^n$ for $n = 11, 17, 19$, which would make the statements about $x^3 + y^4 = z^p$ empty at those three primes. Freitas, Mocanu and Sánchez-Rodríguez ([arXiv:2512.10781](https://arxiv.org/abs/2512.10781), 2025) revisit $x^2 + y^3 = z^p$.

The argument in outline, the exact statements, the departures from the usual statement and the sources in full: [DETAILS.md](DETAILS.md). Licence: Apache 2.0 ([LICENSE](LICENSE)).

Author: Wil Gieseler. Developed with AI assistance ([DETAILS.md](DETAILS.md), section 8).
