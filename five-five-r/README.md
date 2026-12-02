# $x^5 + y^5 = z^r$ for every prime $r$ passing five finite tests

**Theorem** (Lean: `FiveFiveR.main_theorem` and `FiveFiveR.main_theorem_372_complete` in [Proof.lean](Proof.lean)). Assume the four published theorems listed below. Then, for every prime $r \ge 7$ passing tests (C1)–(C5), none of $A^5 + B^5 = C^r$, $A^5 + B^r = C^5$, $A^r + B^5 = C^5$ has a solution in pairwise coprime positive integers, and every solution of $x^5 + y^5 = z^r$ in integers with $\gcd(x, y, z) = 1$ is one of the six trivial ones $(\pm 1, \mp 1, 0)$, $(\pm 1, 0, \pm 1)$, $(0, \pm 1, \pm 1)$. The tests are finite computations modulo $r$ and $r^2$, defined in [Statements.lean](Statements.lean). Below 10,000 exactly 372 primes pass them ([Covered372.lean](Covered372.lean)); 365 of these are at least 59, where no proof is in print. Lean checks the tests for all 372, so for them the theorem needs only the four published theorems.

## What you have to trust

1. **Lean 4 and [Mathlib](https://github.com/leanprover-community/mathlib4)**, at the versions pinned in [lean-toolchain](lean-toolchain) (`v4.37.0-rc1`) and [lake-manifest.json](lake-manifest.json). The proof also uses [Tau Ceti](https://github.com/TauCetiProject/TauCeti), and the 104 modules in `GenFermat/`; Lean checks those, and you need not read them.
2. **[Statements.lean](Statements.lean) and [Covered372.lean](Covered372.lean)**, about 360 lines that import only Mathlib: the equations, the five tests, the four published theorems, and the two propositions `MainTheorem` and `MainTheorem372` that [Proof.lean](Proof.lean) proves.
3. **Four published theorems**, which enter as hypotheses of `MainTheorem` (never as axioms):

   | Lean hypothesis | Source |
   |---|---|
   | `Known.DahmenSiksekFiveDvd` | Dahmen and Siksek, [Acta Arith. 164 (2014) 65–100](https://doi.org/10.4064/aa164-1-5) ([arXiv:1309.4030](https://arxiv.org/abs/1309.4030)), Proposition 3.3, p. 70: no solution of $x^5 + y^5 = z^l$, $l \ge 2$, in coprime integers with $xyz \ne 0$ and $5 \mid z$ |
   | `Known.BCDFSecondCase` | Billerey, Chen, Dieulefait and Freitas, [Trans. Amer. Math. Soc. 371 (2019) 8651–8677](https://doi.org/10.1090/tran/7477), Theorem 3 ([arXiv:1703.06530v4](https://arxiv.org/abs/1703.06530v4), p. 3): the same for $x^5 + y^5 = z^p$, $p$ prime, with $p \mid z$ |
   | `Known.LeopoldtReflectionZeroGalois` | Leopoldt, [J. reine angew. Math. 199 (1958) 165–174](https://doi.org/10.1515/crll.1958.199.165), Satz 1, p. 170 (the reflection inequality), used where the mirror eigenspaces of the units and of the class group are trivial |
   | `Known.KummerRadicalClassGalois` | a consequence of the same paper, not printed there as one statement: Hilfssatz 2 (p. 169), the Artin isomorphism (p. 170) and relation (9) (p. 171) |

4. **No computation outside Lean.** `MainTheorem372` takes as a hypothesis that the 372 listed primes pass the tests. Lean's kernel checks this for all 372 (`FiveFiveR.passesFiveTests_of_mem_covered372`), and `FiveFiveR.main_theorem_372_complete` is the theorem for them from the four published theorems alone. Two separately written programs remain as an independent cross-check: they recompute all five tests for every prime below 10,000 and find exactly the listed primes (the Python one compares them with [Covered372.lean](Covered372.lean) entry by entry). That no other prime below 10,000 passes rests on them alone; no theorem here uses it.

   ```bash
   python3 programs/check_tests.py   # Python standard library only, about two minutes
   gp -q programs/tests.gp           # PARI/GP, about two minutes
   ```

## Build and check

```bash
lake exe cache get   # Mathlib's compiled files
lake build
```

The build ends with the 22 `#print axioms` lines of [Proof.lean](Proof.lean). Each names at most `propext`, `Classical.choice` and `Quot.sound`; the first four are

```
'FiveFiveR.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveFiveR.main_theorem_372' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveFiveR.main_theorem_372_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveFiveR.passesFiveTests_of_mem_covered372' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No Lean file uses `sorry`, `axiom` or `native_decide`.

## Related work

The exponents 7 and 13 are in print without conditions (7: [Dahmen and Siksek 2014](https://doi.org/10.4064/aa164-1-5), Theorem 1; 13: Stoll, [*Chabauty without the Mordell–Weil group*](https://doi.org/10.1007/978-3-319-70566-8_28), 2017, Theorem 8.8, [arXiv:1506.04286](https://arxiv.org/abs/1506.04286)), and 23, 37, 43, 47 and 53 under the generalized Riemann hypothesis (Stoll, Theorem 8.8). The unrefereed preprint [arXiv:2509.18275](https://arxiv.org/abs/2509.18275) (Mihăilescu, 2025) claims a theorem that contains this one; we could not verify two of its lemmas (Lemma 5, p. 8, and Lemma 6, p. 9).

The argument in outline, the exact statements, the departures from the usual statement and the sources in full: [DETAILS.md](DETAILS.md). Licence: Apache 2.0 ([LICENSE](LICENSE)).

Author: Wil Gieseler. Developed with AI assistance ([DETAILS.md](DETAILS.md), section 8).
