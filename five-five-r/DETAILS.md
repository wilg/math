# Details: $x^5 + y^5 = z^r$ for the primes $r$ passing five finite tests

The short account is [README.md](README.md). This page gives the argument in outline, the exact Lean statements, what Lean checks, what a reader has to trust, the inputs from the literature, the prior work, and the programs.

---

## 1. What is proved

For every prime $r \ge 7$ passing the five finite tests `(C1)`–`(C5)`, assuming four published theorems:

- the equations $A^5 + B^5 = C^r$, $A^5 + B^r = C^5$ and $A^r + B^5 = C^5$ have no solution in pairwise coprime positive integers $A, B, C$ (bases equal to $1$ allowed);
- every solution of $x^5 + y^5 = z^r$ in integers with $\gcd(x, y, z) = 1$ has $xyz = 0$, and is one of the six trivial ones $(\pm 1, \mp 1, 0)$, $(\pm 1, 0, \pm 1)$, $(0, \pm 1, \pm 1)$.

Below $10{,}000$ exactly **372 primes** pass the five tests (`7, 13, 23, 37, 43, 47, 53, 83, 97, 103, …, 9973`; listed in full in [Covered372.lean](Covered372.lean)).

The argument has two stages, joined at the residue-disc property `DiscOne r` of the affine curve $5Y^2 = 4X^r + 1$:

1. **Stage 1** (`FiveFiveR.stage1_theorem` in [Proof.lean](Proof.lean)). Assuming the two modular-method theorems (`DahmenSiksekFiveDvd`, which excludes solutions with $5 \mid z$, and `BCDFSecondCase`, which excludes solutions with $r \mid z$), cyclotomic descent in $\mathbb{Z}[\zeta_5]$ under test `(C1)` gives $r^2 \mid x$ or $r^2 \mid y$ for a hypothetical coprime solution with $xyz \ne 0$, and maps it to a rational point $(X, Y)$ with $X \ne 1$ on $5Y^2 = 4X^r + 1$ inside the $r$-adic residue disc $v_r(X - 1) \ge 1$, $v_r(Y - 1) \ge 1$. So `DiscOne r` rules out all such solutions, in signed integers and in the three positive placements.
2. **Stage 2** (`FiveFiveR.discOne_of_passesFiveTests` in [Proof.lean](Proof.lean), which is `GenFermat.Bridge.discOne_of_covered` in [GenFermat/FiveFiveMain.lean](GenFermat/FiveFiveMain.lean)). `DiscOne r` holds for every prime passing the tests, given Leopoldt's two theorems. On the twisted curve $y^2 = x^r + A_r$ ($A_r = 4^{r-1} 5^r$): global and local $(1 - \zeta_r)$-descent over $\mathbb{Q}(\zeta_r)$ and $\mathbb{Q}_r(\zeta_r)$; a construction of the $r$-adic logarithm on the Jacobian with its finite-index $\mathbb{Z}_r^g$ subgroup of $J(\mathbb{Q}_r)$ ([GenFermat/FiveFiveLogMattuck.lean](GenFermat/FiveFiveLogMattuck.lean)) and its level-two filtration ([GenFermat/FiveFiveLogLevelTwo2.lean](GenFermat/FiveFiveLogLevelTwo2.lean)); Stickelberger annihilation; Kummer–Voronoi congruences for Bernoulli numbers under `(C2)` and `(C4)`; Leopoldt's 1958 theorems (`KummerRadicalClassGalois`, `LeopoldtReflectionZeroGalois`); and a two-level $r$-adic Chabauty–Coleman linear-algebra argument under `(C3)` and `(C5)`. Stage 2 does not use `(C1)`.
3. **The 372 listed primes** (`FiveFiveR.main_theorem_372_complete` in [Proof.lean](Proof.lean)). For every entry of `covered372`, Lean's kernel evaluates all five tests (`decide +kernel`, through the checkers of [GenFermat/FiveFiveTestsFast.lean](GenFermat/FiveFiveTestsFast.lean); `FiveFiveR.passesFiveTests_of_mem_covered372`), so the theorem holds for them from the four published theorems alone, with no computation outside Lean.

### The five finite tests on a prime $r \ge 7$

Defined in Mathlib's vocabulary in [Statements.lean](Statements.lean) (`FiveFiveR.PassesFiveTests r`):

- **`(C1)` `CyclotomicTest r`:** in $(\mathbb{Z}/r^2\mathbb{Z})[X]/(X^4 + X^3 + X^2 + X + 1)$ with $M = r^f - 1$ ($f = \operatorname{ord}_5(r)$), the only points $(x : y) \in \mathbb{P}^1(\mathbb{Z}/r^2\mathbb{Z})$ on the affine charts $(t : 1)$ and $(1 : s)$ with $r \nmid x^5 + y^5$ satisfying $(x + \zeta_5 y)^M = (x + y)^M ((1 + \zeta_5)^M)^j$ for some $0 \le j < r$ are $(0 : 1)$ and $(1 : 0)$.
- **`(C2)` `NonResidueFive r`:** $r \equiv 2$ or $3 \pmod{5}$ (so $5$ is a quadratic non-residue modulo $r$ and $r$ is inert in $\mathbb{Q}(\zeta_5)$).
- **`(C3)` `¬Wieferich r`:** $r^2 \nmid 2^{r-1} - 1$.
- **`(C4)` `BernoulliTest r`:** for every even $n$ with $2 \le n \le r - 1$, $r$ does not divide the reduced numerator of the generalized Bernoulli number $B_{n, \chi_5} = 5^{n-1} \sum_{a=1}^5 \chi_5(a) B_n(a/5)$.
- **`(C5)` `Delta r ≠ 0`:** the $2 \times 2$ Chabauty determinant $\Delta(r) = T_2(g - 1) T_2(g - 2) - T_1(g - 1) T_3(g - 2) \in \mathbb{Z}/r\mathbb{Z}$, with $g = (r - 1)/2$ and $T_k(j) = \sum_{i=0}^j \binom{j}{i} 4^i (i + 1)^{-k}$, is nonzero.

---

## 2. The exact Lean statements

[Statements.lean](Statements.lean) imports **only Mathlib modules and [Covered372.lean](Covered372.lean)** (no proof modules, no Tau Ceti). Its target declarations:

```lean
def GcdOne (x y z : ℤ) : Prop :=
  Int.gcd (Int.gcd x y : ℤ) z = 1

def NoNontrivialCoprimeSolution (r : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ r → GcdOne x y z → x * y * z = 0

def OnlyTrivialCoprimeSolutions (r : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ r → GcdOne x y z →
    (x, y, z) ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1),
      (0, 1, 1), (0, -1, -1)]

def NoPrimitiveFiveFiveR (r : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C →
    A ^ 5 + B ^ 5 ≠ C ^ r ∧ A ^ 5 + B ^ r ≠ C ^ 5 ∧ A ^ r + B ^ 5 ≠ C ^ 5

def MainTheorem : Prop :=
  Known.DahmenSiksekFiveDvd →
  Known.BCDFSecondCase →
  Known.KummerRadicalClassGalois →
  Known.LeopoldtReflectionZeroGalois →
  ∀ r : ℕ, PassesFiveTests r →
    NoPrimitiveFiveFiveR r ∧ NoNontrivialCoprimeSolution r ∧ OnlyTrivialCoprimeSolutions r

def MainTheorem372 : Prop :=
  Known.DahmenSiksekFiveDvd →
  Known.BCDFSecondCase →
  Known.KummerRadicalClassGalois →
  Known.LeopoldtReflectionZeroGalois →
  (∀ r ∈ covered372, PassesFiveTests r) →
  ∀ r ∈ covered372,
    NoPrimitiveFiveFiveR r ∧ NoNontrivialCoprimeSolution r ∧ OnlyTrivialCoprimeSolutions r
```

`OnlyTrivialCoprimeSolutions r` is the right list only for odd `r` (at `r = 2`, `(1, 0, -1)` is a further coprime solution); every `r` passing the tests is an odd prime. `MainTheorem372` has a fifth hypothesis: that every entry of `covered372` passes the tests. Lean checks it (`passesFiveTests_of_mem_covered372`), and `main_theorem_372_complete` states the theorem without it.

The theorems in [Proof.lean](Proof.lean):

```lean
theorem main_theorem : FiveFiveR.MainTheorem
theorem main_theorem_372 : FiveFiveR.MainTheorem372
theorem passesFiveTests_of_mem_covered372 :
    ∀ r ∈ FiveFiveR.covered372, FiveFiveR.PassesFiveTests r
theorem main_theorem_372_complete :
    FiveFiveR.Known.DahmenSiksekFiveDvd →
    FiveFiveR.Known.BCDFSecondCase →
    FiveFiveR.Known.KummerRadicalClassGalois →
    FiveFiveR.Known.LeopoldtReflectionZeroGalois →
    ∀ r ∈ FiveFiveR.covered372,
      NoPrimitiveFiveFiveR r ∧ NoNontrivialCoprimeSolution r ∧ OnlyTrivialCoprimeSolutions r
theorem stage1_theorem : FiveFiveR.Stage1Theorem
theorem discOne_of_passesFiveTests
    (hKRC : FiveFiveR.Known.KummerRadicalClassGalois)
    (hLeo : FiveFiveR.Known.LeopoldtReflectionZeroGalois)
    {r : ℕ} (hPass : FiveFiveR.PassesFiveTests r) : FiveFiveR.DiscOne r
theorem eight_small_exponents
    (hDS : FiveFiveR.Known.DahmenSiksekFiveDvd) (hBCDF : FiveFiveR.Known.BCDFSecondCase)
    (hKRC : FiveFiveR.Known.KummerRadicalClassGalois)
    (hLeo : FiveFiveR.Known.LeopoldtReflectionZeroGalois)
    {r : ℕ} (hr : r ∈ [7, 13, 23, 37, 43, 47, 53, 83]) :
    NoPrimitiveFiveFiveR r ∧ NoNontrivialCoprimeSolution r ∧ OnlyTrivialCoprimeSolutions r
```

`main_theorem` takes the positive placements from `GenFermat.Bridge.no_solution_of_covered` ([GenFermat/FiveFiveMain.lean](GenFermat/FiveFiveMain.lean)) and the two signed forms from Stage 1 applied to `discOne_of_passesFiveTests`. [Proof.lean](Proof.lean) also proves `FiveFiveR.PassesFiveTests r ↔ GenFermat.FiveFive.Covered r` (through a ring isomorphism between the `AdjoinRoot` model of `Statements.lean` and the coordinate ring used in `GenFermat/`), and checks by `Iff.rfl` that the four `Known` propositions and `DiscOne` of `Statements.lean` are definitionally the library's.

---

## 3. What Lean checks, and how to rebuild

### Checked

- **No banned constructs:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `partial def` or `#eval` in any `.lean` file of this directory.
- **Standard axioms only:** the 22 `#print axioms` lines at the end of [Proof.lean](Proof.lean) (for `main_theorem`, `main_theorem_372`, `main_theorem_372_complete`, `passesFiveTests_of_mem_covered372`, `eight_small_exponents`, `discOne_of_passesFiveTests`, `stage1_theorem`, `passesFiveTests_iff_covered`, `ringModSqEquiv` and the 13 guard theorems) each list a subset of `[propext, Classical.choice, Quot.sound]`.
- **Guard theorems** ([Proof.lean](Proof.lean), section 4), checked in Lean's kernel: `covered372` has length 372, is strictly increasing and duplicate-free, and consists of primes $7 \le r < 10{,}000$ with $r \equiv \pm 2 \pmod 5$; `7, 13, 23, 37, 43, 47, 53, 83` pass all five tests; near misses fail the expected test (`11` and `59` fail `(C2)`, `17` fails `(C4)` at $n = 14$, `1093` fails `(C3)`, `941` fails `(C1)` at $(443 : 1)$); $(1, \pm 1)$ lie on $5Y^2 = 4X^r + 1$; the six trivial triples are coprime solutions for every odd $r$; positive non-coprime solutions exist for every $r \ge 1$ with $5 \nmid r$; and $(1, -1, 0)$ meets every hypothesis of the two modular-method statements.

### How to rebuild from nothing

1. Install [elan](https://github.com/leanprover/elan). It reads [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.37.0-rc1`).
2. From inside `five-five-r/`, fetch the dependencies pinned in [lake-manifest.json](lake-manifest.json) (Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, Tau Ceti commit `e85c449aa89ed1149d5093b6fd093330b579bdb1`) with Mathlib's compiled files, then build:

   ```bash
   lake exe cache get
   lake build
   ```

3. The build ends with the 22 `#print axioms` lines of `Proof.lean`; each names only `propext`, `Classical.choice` and `Quot.sound` (one, for `guard_covered372_length`, says "does not depend on any axioms"). None names `sorryAx`.
4. Optionally, replay the compiled declarations of `Proof` through the toolchain's separate checker:

   ```bash
   lake env leanchecker Proof
   ```

---

## 4. What a reader has to trust, and departures from the usual statement

### What a reader has to trust

A reader does not need to read `GenFermat/` (104 proof modules) to know what has been proved. The trusted part is:

1. **Lean's kernel and Mathlib**, at the pinned versions.
2. **The definitions in [Statements.lean](Statements.lean) and [Covered372.lean](Covered372.lean)** (about 360 lines, importing Mathlib only).
3. **The four published theorems in `FiveFiveR.Known`** (section 5): that the Lean statements say what was proved in print, and the printed proofs.
4. **No computation outside Lean.** Lean's kernel checks `∀ r ∈ covered372, PassesFiveTests r` for all 372 entries (`passesFiveTests_of_mem_covered372`). The programs of section 7 remain an independent cross-check; only the claim that no other prime below $10{,}000$ passes rests on them, and no theorem uses it.

### Departures from the usual printed statement

1. **Signed and positive forms, and the order of exponents.** Papers on signature $(5, 5, r)$ usually state $x^5 + y^5 = z^r$ in nonzero coprime integers. Because $5$ is odd, negating a fifth-power base moves it across the equality, so the signed statement covers all three positive placements $A^5 + B^5 = C^r$, $A^5 + B^r = C^5$, $A^r + B^5 = C^5$; both forms are stated and proved.
2. **Zero and $1$ as bases.** Setting one variable to $0$ gives the six coprime triples $(\pm 1, \mp 1, 0)$, $(\pm 1, 0, \pm 1)$, $(0, \pm 1, \pm 1)$ (`guard_trivial_solutions_exist`). `NoNontrivialCoprimeSolution` concludes $xyz = 0$; `OnlyTrivialCoprimeSolutions` lists the six triples; `NoPrimitiveFiveFiveR` requires $A, B, C > 0$ and allows bases equal to $1$.
3. **$\gcd(x, y, z) = 1$ versus pairwise coprimality.** `GcdOne x y z` is $\gcd(\gcd(x, y), z) = 1$, while `NoPrimitiveFiveFiveR` assumes pairwise coprimality. On a solution of $x^5 + y^5 = z^r$ with $r \ge 1$, a prime dividing two of the terms divides the third, so the two agree. Without coprimality the statement is false for every $r \ge 1$ with $5 \nmid r$ (`guard_coprime_needed`: $2^{5a} + 2^{5a} = 2^{rm}$ when $5a + 1 = rm$).
4. **Affine residue disc.** `DiscOne r` speaks of affine rational points $(X, Y) \in \mathbb{Q}^2$ of $5Y^2 = 4X^r + 1$. This odd-degree model has one rational point at infinity, which corresponds under the Stage 1 map to $x + y = 0$, that is $z = 0$.
5. **Hypotheses as arguments, never `axiom`.** The literature inputs are arguments of `MainTheorem`, not global axioms.

---

## 5. Inputs from the literature

### Published theorems entered in `FiveFiveR.Known` ([Statements.lean](Statements.lean), section 4)

| Lean hypothesis | Source and place | Read | Match with the printed statement |
|---|---|---|---|
| `Known.DahmenSiksekFiveDvd` | S. R. Dahmen and S. Siksek, *Perfect powers expressible as sums of two fifth or seventh powers*, Acta Arith. 164 (2014), no. 1, 65–100, **Proposition 3.3**, p. 70 ([doi:10.4064/aa164-1-5](https://doi.org/10.4064/aa164-1-5); [arXiv:1309.4030v2](https://arxiv.org/abs/1309.4030v2), p. 7): for every $l \ge 2$, no coprime integer solution of $x^5 + y^5 = z^l$ with $xyz \ne 0$ has $5 \mid z$. | Journal version and arXiv v2 | Unconditional; used at $l = r$. |
| `Known.BCDFSecondCase` | N. Billerey, I. Chen, L. Dieulefait and N. Freitas, *A multi-Frey approach to Fermat equations of signature $(r, r, p)$*, Trans. Amer. Math. Soc. 371 (2019), no. 12, 8651–8677, **Theorem 3** ([doi:10.1090/tran/7477](https://doi.org/10.1090/tran/7477); [arXiv:1703.06530v4](https://arxiv.org/abs/1703.06530v4), p. 3; proof in section 6): for every prime $p$, $x^5 + y^5 = d z^p$ ($d \in \{1, 2\}$) has no non-trivial coprime solution with $p \mid z$. | arXiv v4 (the journal text was not read; v4 is a post-publication revision with the published numbering) | Unconditional; used with $d = 1$, $p = r$. For $d = 1$, "non-trivial" ($\lvert xyz \rvert > 1$) is the same as $xyz \ne 0$. |
| `Known.LeopoldtReflectionZeroGalois` | H.-W. Leopoldt, *Zur Struktur der $l$-Klassengruppe galoisscher Zahlkörper*, J. reine angew. Math. 199 (1958), 165–174 ([doi:10.1515/crll.1958.199.165](https://doi.org/10.1515/crll.1958.199.165)), standing hypotheses `(0)` on p. 165 and **Satz 1** on p. 170 ("Insbesondere ist demnach $e_{\bar\Phi} \ge e_\Phi - \delta_{\bar\Phi}$"), in the case $e_{\bar\Phi} = 0$ and the whole $\bar\Phi$-part of the units trivial, which gives $e_\Phi = 0$. | Journal scan, pp. 165–172 | Unconditional. The Lean statement assumes more than Satz 1 needs (all unit classes, not only the primary ones), so it is weaker than Satz 1. |
| `Known.KummerRadicalClassGalois` | **A consequence of** the same paper, not a statement printed there: under `(0)` (p. 165), Hilfssatz 2 (p. 169), the Artin isomorphism (p. 170) and relation `(9)` (p. 171), specialised to an abelian Galois group and characters with values in $(\mathbb{Z}/l)^\times$. | Journal scan, pp. 165–171 | Derived, not quoted. The Kummer–Hensel criterion that produces `IsUnramifiedKummerExt` is proved in Lean ([GenFermat/FiveFiveBridgeG09.lean](GenFermat/FiveFiveBridgeG09.lean)). |

Both Leopoldt statements are applied to $K = \mathbb{Q}(\zeta_r, \sqrt{A_r})$, of degree $2(r - 1)$, with $l = r$.

### Proved in Lean, with no `Known` hypothesis

Stickelberger's theorem (from Tau Ceti); the Kummer–Voronoi congruence $B_{1, \chi_5 \omega^{n-1}} \equiv B_{n, \chi_5}/n \pmod r$ for even $2 \le n \le r - 1$ ([GenFermat/FiveFiveBridgeG12.lean](GenFermat/FiveFiveBridgeG12.lean)); injectivity of the global and local $(1 - \zeta_r)$-descent maps ([GenFermat/FiveFiveBridgeDescentKernel.lean](GenFermat/FiveFiveBridgeDescentKernel.lean)); the finite-index $\mathbb{Z}_r^g$ subgroup of $J(\mathbb{Q}_r)$ and the $r$-adic logarithm on the Jacobian of $y^2 = x^r + A$ for $r \nmid A\, q_r(A)$ ([GenFermat/FiveFiveLogMattuck.lean](GenFermat/FiveFiveLogMattuck.lean)); the level-two filtration of that logarithm ([GenFermat/FiveFiveLogLevelTwo2.lean](GenFermat/FiveFiveLogLevelTwo2.lean)); the unit structure of the CM field $\mathbb{Q}(\zeta_r, \sqrt{A_r})$; and the class number $1$ of $\mathbb{Q}(\sqrt{5})$.

---

## 6. Prior work

Among the 372 primes $r < 10{,}000$ of `covered372`:

- **$r = 7, 13$: in print without conditions.** $r = 7$: Dahmen and Siksek, Acta Arith. 164 (2014), Theorem 1, and M. Stoll, *Chabauty without the Mordell–Weil group* ([arXiv:1506.04286v2](https://arxiv.org/abs/1506.04286v2); in *Algorithmic and Experimental Methods in Algebra, Geometry, and Number Theory*, Springer, 2017, 623–663, [doi:10.1007/978-3-319-70566-8_28](https://doi.org/10.1007/978-3-319-70566-8_28)), Theorem 8.8. $r = 13$: Stoll, Theorem 8.8 (Dahmen and Siksek have it under GRH, Theorem 3). Outside the list, $r = 19$ is in Dahmen–Siksek Theorem 1 and $r = 11, 17$ in Stoll Theorem 8.8; $11$ and $19$ fail `(C2)`, and $17$ fails `(C4)` at $n = 14$.
- **$r = 23, 37, 43, 47, 53$: in print only under GRH.** Stoll's Theorem 8.8 proves $x^5 + y^5 = z^p$ for primes $7 \le p \le 53$ "assuming GRH when $p \ge 23$". No GRH is used here.
- **The 365 primes $59 \le r < 10{,}000$ of the list (the smallest is 83): no proof found in print.** Partial results cover restricted cases for every prime $r$: no solutions with $5 \mid z$ (Dahmen–Siksek 2014, Prop. 3.3), with $r \mid z$, or with $z$ even (Billerey–Chen–Dieulefait–Freitas 2019, Theorems 3 and 4). For sufficiently large $p$, with no explicit bound, there are results conditional on unproved conjectures: Billerey–Chen–Dieulefait–Freitas (J. reine angew. Math., 2025, [arXiv:2205.15861](https://arxiv.org/abs/2205.15861), Cor. 1.9) and Kara–Mocanu–Özman (Indag. Math., 2025, [doi:10.1016/j.indag.2025.11.001](https://doi.org/10.1016/j.indag.2025.11.001), Thm 1.3).
- **An unrefereed preprint.** P. Mihăilescu, *The strong Fermat–Catalan equation*, [arXiv:2509.18275v1](https://arxiv.org/abs/2509.18275v1) (22 September 2025), Theorem 1, states that $x^p + y^p = z^q$ has no coprime solutions for distinct odd primes $p, q$ with $p > 3$, which would contain all 372 exponents here. It continues a claim withdrawn between v3 and v4 of Bartolomé–Mihăilescu, [arXiv:2108.08572](https://arxiv.org/abs/2108.08572). Nothing here relies on it. We could not follow two of its steps as written: **Lemma 5** (p. 8) concludes $\prod_i \beta(t_i) \mid \chi$ from the separate divisibilities $\beta(t_i) \mid \chi$ without showing that the $\beta(t_i)$ are pairwise coprime (they can share prime-ideal factors), and **Lemma 6** (p. 9) concludes $D_{\mathfrak{r}} \subset G'$ inside a direct product $G = G' \times H'$ from $D_{\mathfrak{r}} \cap H' = \{1\}$ (a subgroup meeting one factor trivially need not lie in the other, e.g. the diagonal of $C_q \times C_q$).

---

## 7. Programs for the five tests

Two independent programs in [programs/](programs/) compute `(C1)`–`(C5)` for all $1{,}226$ primes $7 \le r < 10{,}000$ and produce the list of 372; they are an independent cross-check of Lean's evaluation:

- **Python 3, standard library only** (about two minutes):

  ```bash
  python3 programs/check_tests.py
  ```

  It checks its fast algorithms against the definitions on small primes (`(C1)` by brute force over $\mathbb{P}^1(\mathbb{Z}/r^2\mathbb{Z})$ for $7 \le r \le 31$; `(C4)` against exact rational $B_{n, \chi_5}$ for $7 \le r \le 83$; `(C5)` from both the $\Omega_1/\Omega_2$ pairings and the closed-form $T_k$ sums), and compares the result entry by entry with `FiveFiveR.covered372` in [Covered372.lean](Covered372.lean). Its output ends:

  ```
    (C1) CyclotomicTest failures (candidates + known near-misses): [941, 1093, 3511]
    (C3) Wieferich primes in [7, 9999]:        [1093, 3511]
    (C5) Delta(r) == 0 among r == +-2 mod 5:   []
    Covered primes in [7, 9999]:               372
      < 59  (7):  [7, 13, 23, 37, 43, 47, 53]
      >= 59 (365): first 8 = [83, 97, 103, 113, 157, 173, 193, 197], last = 9973
    [PASS] Exact element-for-element match with Covered372.lean (372 primes).
  ```

- **PARI/GP** (about two minutes):

  ```bash
  gp -q programs/tests.gp
  ```

  A second implementation of all five tests. It prints the number of covered primes (372) and the `(C1)` and `(C3)` failure lists (`[941, 1093, 3511]` and `[1093, 3511]`).

---

## 8. Provenance and licence

The mathematical argument, the Lean formalization, the programs and this documentation were developed with AI assistance. What is checked is what Lean checks (section 3), given the four published theorems.

Released under the Apache License 2.0; see [LICENSE](LICENSE).
