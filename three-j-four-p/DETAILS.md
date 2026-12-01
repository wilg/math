# Details: $x^{3J} + y^4 = z^p$ for the primes $p \equiv 13 \pmod{24}$

The short account is [README.md](README.md). This page gives the argument in outline, the exact Lean statements, what Lean checks, what a reader has to trust, the inputs from the literature, and the prior work.

---

## 1. What is proved

Assuming the published theorems named in each case (section 5):

- **Main theorem** (`ThreeJFourP.main_theorem`; `Known.FNS23pTablesAndSymplectic`, `Known.FNS23pSplitCartanCM`). Let $J \ge 2$ and let $p \ge 37$ be a prime with $p \equiv 13 \pmod{24}$. Every solution of $x^{3J} + y^4 = z^p$ in integers with $\gcd(x, y, z) = 1$ has $xyz = 0$. If $J$ is odd, none of the six equations $A^u + B^v = C^w$ with $(u, v, w)$ an arrangement of $(3J, 4, p)$ has a solution in pairwise coprime positive integers.
- **Local conditions** (`ThreeJFourP.congruence_theorem`; the same two). For every prime $p \ge 11$ and every solution of $x^3 + y^4 = z^p$ in integers with $xyz \ne 0$ and $\gcd(x, y, z) = 1$: $2 \nmid z$ and $3 \nmid z$; if $p \equiv 17 \pmod{24}$, then $8 \mid x$, $3 \mid x$ and $y$ is odd; if $p \equiv 13 \pmod{24}$ and $p \ge 37$, then $2 \mid x$, $4 \nmid x$, $3 \mid x$ and $y$ is odd.
- **$z$ prime to 6** (`ThreeJFourP.cube_fourth_theorem`; `Known.FNS23pTablesAndSymplectic`, `Known.SiksekStoll345`, `Known.PSS237`). For every prime $p \ge 5$, the same solutions of $x^3 + y^4 = z^p$ have $2 \nmid z$ and $3 \nmid z$; and for positive pairwise coprime $A, B, C$ solving any of the six equations with exponents $3, 4, p$ in some order, the base carrying the exponent $p$ is prime to $6$. For $p = 5$ and $p = 7$ this holds because there is no solution with $xyz \ne 0$ at all.
- **$3 \nmid z$** (`ThreeJFourP.three_divisibility_theorem`; `Known.FNS23pTables`). For $J, K \ge 2$ and every prime $p \ge 11$, no solution of $x^{3J} + y^{2K} = z^p$ in integers with $xyz \ne 0$ and $\gcd(x, y, z) = 1$ has $3 \mid z$; if $J$ is odd, the same holds in all six orders of the exponents $3J, 2K, p$ for the base carrying $p$.

### The argument in outline

A solution of $x^3 + y^4 = z^p$ gives the solution $(a, b, c) = (y^2, x, z)$ of $a^2 + b^3 = c^p$, with the square term itself a square. Freitas, Naskręcki and Stoll [FNS] attach to $(a, b, c)$ the Frey curve $E_{(a,b,c)} : Y^2 = X^3 + 3bX - 2a$ and show, for $p \ge 11$, that a quadratic twist $E^{(d)}_{(a,b,c)}$, $d \in \{\pm 1, \pm 2, \pm 3, \pm 6\}$, has the same mod-$p$ representation as one of the seven curves 27a1, 54a1, 96a1, 288a1, 864a1, 864b1, 864c1, where $(a, b, c, d)$ and the curve are tied together by the 2-adic and 3-adic conditions of their Tables 1–3. The proof in `GenFermat/ThreeJFour.lean` then runs:

1. **Squares.** A square is never $2 \pmod 4$ and never $\pm 3 \pmod 9$, so $a = y^2$ reaches only some lines of Tables 1 and 2, and only some twists.
2. **Traces.** Comparing the point counts of the Frey curve (with $a$ a square) and of each candidate twist at $q = 5, 7, 11, 13, 17, 19, 23$ gives integer congruences. Lean's kernel evaluates the finite lists of possible traces over $\mathbb{Z}/q$, so the comparisons hold for every $p \ge 11$ at once (or outside an explicit finite set of $p$). This removes 54a1 for every $p \ge 11$ (so $z$ is odd), 96a1 with $d = -6$ for every $p \ge 11$ and with $d = 6$ for $p \ne 13, 17$, and, for $p \ge 17$, every twist of the three curves of conductor 864 except $(864a1, -3)$, $(864b1, -6)$ and $(864c1, 2)$, which no trace comparison can remove.
3. **Symplectic types.** The symplectic criteria at 2 and 3 [FNS, FK, KO] give each remaining case a sign condition in terms of $(2/p)$, $(3/p)$, $(-2/p)$ and $(-6/p)$, which are fixed by $p \bmod 24$ (proved in Lean by quadratic reciprocity). The two signs must agree. This removes 96a1 with $d = 6$ at $p = 13, 17$, where $(-6/p) = -1$ (so $3 \nmid z$ for every $p \ge 11$). For $p \equiv 13 \pmod{24}$, where $(2/p) = -1$ and $(3/p) = 1$, it removes $(864a1, -3)$, and $(864b1, -6)$ on the 2-adic line 2; for $p \equiv 17 \pmod{24}$, where $(2/p) = 1$ and $(3/p) = -1$, it removes all three.
4. **Complex multiplication.** For $p \equiv 1 \pmod 3$, 27a1 gives only trivial solutions, and for $p \equiv 1 \pmod 4$ so does 288a1 [FNS, Lemmas 6.1 and 8.2, resting on BPR]. Both congruences hold when $p \equiv 13 \pmod{24}$; the second holds when $p \equiv 17 \pmod{24}$.
5. **What is left.** For $p \equiv 13 \pmod{24}$, $p \ge 37$, only 864b1 with $d = -6$ on the 2-adic line 6 and 864c1 with $d = 2$ on line 5 remain, and both force $x \equiv 2$ or $6 \pmod 8$, $3 \mid x$ and $y$ odd. For $p \equiv 17 \pmod{24}$ only 27a1 remains, which forces $8 \mid x$, $3 \mid x$, $y$ odd.
6. **Higher powers.** In $x^{3J} + y^4 = z^p$ the cube term is $(x^J)^3$, and a $J$-th power with $J \ge 2$ has 2-adic valuation $0$ or at least $2$, never $1$; so for $p \equiv 13 \pmod{24}$, $p \ge 37$, there is no solution with $xyz \ne 0$. For odd $J$ the exponents $3J$ and $p$ are odd, so a sign can be moved across the equation, which gives the other sign arrangements and the six positive orders.

For the third proposition, $p = 5$ and $p = 7$ come from [SS] and [PSS] (no solution with $xyz \ne 0$). For the fourth, Table 3 alone suffices: $3 \mid c$ forces the curve 96a1, on 2-adic lines 3 or 5, which needs $v_2(a) = 1$ or $v_2(b) = 1$; with $a = y^K$ and $b = x^J$, $J, K \ge 2$, neither can hold.

---

## 2. The exact Lean statements

[Statements.lean](Statements.lean) imports **only Mathlib modules**. Its target declarations:

```lean
def GcdOne (x y z : ℤ) : Prop :=
  Int.gcd (Int.gcd x y : ℤ) z = 1

def OnlyTrivialSigned (J p : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ (3 * J) + y ^ 4 = z ^ p → GcdOne x y z → x * y * z = 0

def NoPrimitiveAnyOrder (J p : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C →
    A ^ (3 * J) + B ^ 4 ≠ C ^ p ∧
    A ^ 4 + B ^ (3 * J) ≠ C ^ p ∧
    A ^ (3 * J) + B ^ p ≠ C ^ 4 ∧
    A ^ p + B ^ (3 * J) ≠ C ^ 4 ∧
    A ^ 4 + B ^ p ≠ C ^ (3 * J) ∧
    A ^ p + B ^ 4 ≠ C ^ (3 * J)

def CubeFourthConditions (p : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ 3 + y ^ 4 = z ^ p → x * y * z ≠ 0 → GcdOne x y z →
    (¬(2 : ℤ) ∣ z ∧ ¬(3 : ℤ) ∣ z) ∧
    (p % 24 = 17 → (8 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ∧ ¬(2 : ℤ) ∣ y) ∧
    (p % 24 = 13 → 37 ≤ p → (2 : ℤ) ∣ x ∧ ¬(4 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ∧ ¬(2 : ℤ) ∣ y)

def ZPrimeToSix (p : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ 3 + y ^ 4 = z ^ p → x * y * z ≠ 0 → GcdOne x y z →
    ¬(2 : ℤ) ∣ z ∧ ¬(3 : ℤ) ∣ z

def ZPrimeToSixAnyOrder (p : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C →
    (A ^ 3 + B ^ 4 = C ^ p → C.Coprime 6) ∧
    (A ^ 4 + B ^ 3 = C ^ p → C.Coprime 6) ∧
    (A ^ 3 + B ^ p = C ^ 4 → B.Coprime 6) ∧
    (A ^ p + B ^ 3 = C ^ 4 → A.Coprime 6) ∧
    (A ^ 4 + B ^ p = C ^ 3 → B.Coprime 6) ∧
    (A ^ p + B ^ 4 = C ^ 3 → A.Coprime 6)

def NoThreeDvdZ (J K p : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ (3 * J) + y ^ (2 * K) = z ^ p → x * y * z ≠ 0 → GcdOne x y z →
    ¬(3 : ℤ) ∣ z

-- NoThreeDvdZAnyOrder J K p: as ZPrimeToSixAnyOrder, with exponents (3 J, 2 K, p)
-- and conclusion ¬ 3 ∣ (the base carrying p).

def MainTheorem : Prop :=
  Known.FNS23pTablesAndSymplectic →
  Known.FNS23pSplitCartanCM →
  ∀ J p : ℕ, 2 ≤ J → p.Prime → 37 ≤ p → p % 24 = 13 →
    OnlyTrivialSigned J p ∧ (Odd J → NoPrimitiveAnyOrder J p)

def CongruenceTheorem : Prop :=
  Known.FNS23pTablesAndSymplectic →
  Known.FNS23pSplitCartanCM →
  ∀ p : ℕ, p.Prime → 11 ≤ p → CubeFourthConditions p

def CubeFourthTheorem : Prop :=
  Known.FNS23pTablesAndSymplectic →
  Known.SiksekStoll345 →
  Known.PSS237 →
  ∀ p : ℕ, p.Prime → 5 ≤ p → ZPrimeToSix p ∧ ZPrimeToSixAnyOrder p

def ThreeDivisibilityTheorem : Prop :=
  Known.FNS23pTables →
  ∀ J K p : ℕ, 2 ≤ J → 2 ≤ K → p.Prime → 11 ≤ p →
    NoThreeDvdZ J K p ∧ (Odd J → NoThreeDvdZAnyOrder J K p)
```

The five `Known` propositions, and the definitions they use (`FNSCurve` with its Weierstrass models, `weierstrassTrace`, `FNSCurve.trace`, `freyTrace`, `fnsTable1Cond`, `fnsTable2Cond`, `fnsTable3`, `fnsTraceCongruence`, `fnsSymp2`, `fnsSymp3`), are in [Statements.lean](Statements.lean), sections 2 and 3; section 5 below says what each one states.

The theorems in [Proof.lean](Proof.lean):

```lean
theorem main_theorem : ThreeJFourP.MainTheorem
theorem congruence_theorem : ThreeJFourP.CongruenceTheorem
theorem cube_fourth_theorem : ThreeJFourP.CubeFourthTheorem
theorem three_divisibility_theorem : ThreeJFourP.ThreeDivisibilityTheorem
theorem known_tables_iff : Known.FNS23pTables ↔ GenFermat.Known.FNS23pTables
theorem known_tablesAndSymplectic_iff :
    Known.FNS23pTablesAndSymplectic ↔ GenFermat.Known.FNS23pTablesAndSymplectic
theorem nine_four_thirty_seven (hFNS : Known.FNS23pTablesAndSymplectic)
    (hCM : Known.FNS23pSplitCartanCM) :
    OnlyTrivialSigned 3 37 ∧ NoPrimitiveAnyOrder 3 37
theorem catalan_satisfies_known (p : ℕ) [Fact p.Prime] (_hp11 : 11 ≤ p) {a : ℤ}
    (ha : a = 3 ∨ a = -3) : ...  -- the hypotheses and the conclusion of
                                 -- Known.FNS23pTablesAndSymplectic at (a, -2, 1)
```

`main_theorem` is `GenFermat.threeJFour_ge_two_J_signed` (signed form) and the six theorems `GenFermat.not_isPrimitiveSolution_*_threeMulOdd_*` (positive orders) of [GenFermat/ThreeJFour.lean](GenFermat/ThreeJFour.lean); `congruence_theorem` is `GenFermat.threeJFour_statement_A`; `cube_fourth_theorem` is `GenFermat.cubeFourth_coprime_six_of_prime_ge_five` and `GenFermat.cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five`; `three_divisibility_theorem` is `GenFermat.threeJFour_statement_C_signed` and `GenFermat.threeJFour_statement_C_odd_J_all_orders`. [Proof.lean](Proof.lean) sends the curves, lines, tables, trace congruences and symplectic conditions of `Statements.lean` to those of the library and proves that the two `Known` propositions built on them are equivalent to the library's; the other three are the library's by `Iff.rfl`.

---

## 3. What Lean checks, and how to rebuild

### Checked

- **No banned constructs:** no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `partial def` or `#eval` in any `.lean` file of this directory.
- **Standard axioms only:** the 17 `#print axioms` lines at the end of [Proof.lean](Proof.lean) each list a subset of `[propext, Classical.choice, Quot.sound]`.
- **Checks** ([Proof.lean](Proof.lean), section 3):
  - `nine_four_thirty_seven`: the main theorem at $(9, 4, 37)$;
  - `catalan_satisfies_known`: for every prime $p \ge 11$, Catalan's solutions $(\pm 3, -2, 1)$ of $a^2 + b^3 = c^p$ meet the hypotheses of `Known.FNS23pTablesAndSymplectic`, and its conclusion holds for them in full: the twist $d = \mp 2$, lines 6 and 3, the curve 864b1, the sign $s = 1$, and the trace congruences at every prime $q \ge 5$ (the twisted Frey curve is 864b1 itself; Lean proves the twist formula $a_q(E^{(d)}) = (d/q)\, a_q(E)$ for short Weierstrass models);
  - `guard_cm_listed`, `guard_ss_listed`, `guard_pss_listed`: every triple listed in `Known.FNS23pSplitCartanCM`, `Known.SiksekStoll345` and `Known.PSS237` is a primitive solution (each list is exact, not only complete);
  - `guard_trivial_solutions`: $(1, 0, 1)$, and for odd $J$ also $(-1, 1, 0)$, are coprime solutions, so the conclusion $xyz = 0$ cannot be strengthened to "no solution";
  - `guard_coprimality_needed`: $16^9 + 512^4 = 2^{37}$, so coprimality is needed;
  - `guard_curve_traces`: the seven Weierstrass models give, by point counting in Lean's kernel, the traces $a_q$ listed in Cremona's tables at a few primes.

### How to rebuild from nothing

1. Install [elan](https://github.com/leanprover/elan). It reads [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.37.0-rc1`).
2. From inside `three-j-four-p/`, fetch Mathlib at the commit pinned in [lake-manifest.json](lake-manifest.json) (`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`) with its compiled files, then build:

   ```bash
   lake exe cache get
   lake build
   ```

3. The build ends with the 17 `#print axioms` lines of `Proof.lean`; each names only some of `propext`, `Classical.choice` and `Quot.sound`. None names `sorryAx`.

### Checking the curves outside Lean

The Weierstrass models in `FNSCurve.weierstrass` are those printed in [FNS], Lemma 2.3. That they are the minimal models of the curves with these Cremona labels can be checked with PARI/GP (with its `elldata` package):

```
L = [[0,0,1,0,-7], [1,-1,0,12,8], [0,1,0,-2,0], [0,0,0,3,0], [0,0,0,-3,6], [0,0,0,-24,48], [0,0,0,24,-16]];
for (i = 1, #L, E = ellinit(L[i]); print(ellidentify(E)[1][1], "  ", ellminimalmodel(E)[1..5] == L[i]))
```

It prints `27a1`, `54a1`, `96a1`, `288a1`, `864a1`, `864b1`, `864c1`, each with `1`.

---

## 4. What a reader has to trust, and departures from the usual statement

### What a reader has to trust

A reader does not need to read `GenFermat/` (11 proof modules) to know what has been proved. The trusted part is:

1. **Lean's kernel and Mathlib**, at the pinned versions.
2. **The definitions in [Statements.lean](Statements.lean)** (about 430 lines, importing Mathlib only).
3. **The five published theorems in `ThreeJFourP.Known`** (section 5): that the Lean statements say what was proved in print, and the printed proofs.

No computation outside Lean is needed: the trace comparisons and all other finite checks of the argument are evaluated by Lean's kernel.

### Departures from the usual printed statement

1. **Signs and orders.** For odd $J$ both $3J$ and $p$ are odd, so negating a base moves its term across the equation, and the signed statement `OnlyTrivialSigned` covers every arrangement $\pm x^{3J} \pm y^4 = \pm z^p$ and every one of the six positive orders, which `NoPrimitiveAnyOrder` states separately. For even $J$ the signed statement covers only $x^{3J} + y^4 = z^p$ (neither $3J$ nor $4$ can absorb a sign); the other arrangements are not stated here (they are in print, section 6).
2. **Zero and $1$ as bases.** `OnlyTrivialSigned` concludes $xyz = 0$; `guard_trivial_solutions` shows that coprime solutions with $xyz = 0$ exist. The positive forms require $A, B, C > 0$ and allow bases equal to $1$.
3. **$\gcd(x, y, z) = 1$ versus pairwise coprimality.** `GcdOne x y z` is $\gcd(\gcd(x, y), z) = 1$; the positive forms assume pairwise coprimality. On a solution of any of these equations a prime dividing two of the terms divides the third, so the two agree.
4. **Exponent multiples are not stated.** A solution with exponents $(r, s, t)$ where $3J \mid r$, $4 \mid s$ and $t$ has a prime factor $p \equiv 13 \pmod{24}$, $p \ge 37$, gives one of $x^{3J} + y^4 = z^p$ by grouping powers; that reduction is not stated in Lean here.
5. **Hypotheses as arguments, never `axiom`.** The literature inputs are premises of the four propositions, not global axioms.
6. **One further theorem in the library is not part of the claims.** [GenFermat/ThreeJFour.lean](GenFermat/ThreeJFour.lean) also contains `cubeFourth_isPrimitiveSolution_all_orders_ge_three`, for composite exponents $n$, which assumes a further published statement (on $x^3 + y^3 = z^n$, in [GenFermat/Known/ThreeThreeP.lean](GenFermat/Known/ThreeThreeP.lean)). Nothing in [Statements.lean](Statements.lean) or [Proof.lean](Proof.lean) uses it.

---

## 5. Inputs from the literature

### Published theorems entered in `ThreeJFourP.Known` ([Statements.lean](Statements.lean), section 3)

Page numbers refer to [arXiv:1703.05058v3](https://arxiv.org/abs/1703.05058v3) for [FNS] and to [arXiv:1607.01218v5](https://arxiv.org/abs/1607.01218v5) for [FK].

| Lean hypothesis | Source and place | Read | Match with print |
|---|---|---|---|
| `Known.FNS23pTables` | [FNS], Lemma 2.3 (pp. 5–6), Proposition 2.4 (p. 6), Lemma 8.1 (p. 36), Theorem 3.1 and Tables 1–3 (pp. 7–10) | arXiv v3 | Tables 1–3 transcribed entry by entry (line 7 of Table 1, "impossible", left out). That one twist meets both tables is a consequence of print: the twist has the inertial fields of the target curve at 2 and at 3 (p. 9). The trace congruences are not one printed lemma; they are the standard consequence of $E^{(d)}_{(a,b,c)}[p] \cong E[p]$, used in [FNS], §7. The tables, the exclusion of the level-864 newforms with coefficients in $\mathbb{Q}(\sqrt{13})$ in Lemma 2.3, and Lemma 8.1 rest on the authors' Magma computations. Unconditional (the generalized Riemann hypothesis enters [FNS] only in §7, for $p = 11$, not used here). |
| `Known.FNS23pTablesAndSymplectic` | in addition: [FNS], Theorem 4.1 (p. 12; it is [KO], Proposition 2) in the proof of Theorem 5.1 (pp. 16–17), Lemma 4.2 (p. 12), Theorems 4.6–4.7 (pp. 14–15), Lemmas 5.2–5.3 (pp. 18–19); [FK], Theorems 8–11 and Tables 3–4 (pp. 16–17) | arXiv v3 of [FNS] and v5 of [FK]; [KO] as quoted in [FNS], Theorem 4.1 | Each case of `fnsSymp2` and `fnsSymp3` is the printed criterion, or weaker (no condition for 27a1 at 2 and for 288a1 at 3). One sign for both primes: the type of an isomorphism with non-abelian inertia image is unique ([FNS], p. 14 and Lemma 4.2). The extension step of Lemmas 5.2–5.3 rests on Magma computations. Unconditional; [BPR] not used. |
| `Known.FNS23pSplitCartanCM` | [FNS], Lemma 6.1 (p. 21; $p \ge 17$; rests on [BPR], Corollary 1.2) and Lemma 8.2 (p. 37; $p = 13$; Magma), combined with Lemma 2.3 and Table 3 | arXiv v3; [BPR] as cited in [FNS], §6 | The hypothesis is the local locus (2-adic line 4, respectively 3-adic lines 2, 6, 8), which by Table 3 forces 27a1, respectively 288a1; the printed lemmas then leave only the listed trivial solutions, which are exactly the trivial primitive solutions in each locus (`guard_cm_listed`). Unconditional. |
| `Known.SiksekStoll345` | [SS], Theorem 1.1 (arXiv p. 2) | arXiv v1 and the authors' revised version of July 2011 | Exact. Unconditional. |
| `Known.PSS237` | [PSS], Theorem 1.1 (arXiv p. 1) | arXiv v1 and the authors' copy of July 2006 | Exact; $\pm(0, 1, 1)$ is read as $(0, 1, 1)$ and $(0, -1, -1)$, which the count of sixteen forces. Unconditional. |

`Known.FNS23pTablesAndSymplectic` is checked in Lean on the known non-trivial primitive solutions for $p \ge 11$, Catalan's (`catalan_satisfies_known`, section 3).

### Proved in Lean, with no `Known` hypothesis

The congruences of squares modulo 4, 8 and 9; the lists of traces of the Frey curve with $a$ a square at $q = 5, 7, 11, 13, 17, 19, 23$ (kernel evaluation over $\mathbb{Z}/q$) and the elimination of the candidate twists from them; the values of $(2/p)$, $(3/p)$, $(-2/p)$, $(-6/p)$ from $p \bmod 24$; the 2-adic valuation of a $J$-th power; the moves between signed and positive forms.

### Sources

- [FNS] N. Freitas, B. Naskręcki and M. Stoll, *The generalized Fermat equation with exponents 2, 3, n*, Compos. Math. 156 (2020), no. 1, 77–113, [doi:10.1112/S0010437X19007693](https://doi.org/10.1112/S0010437X19007693), [arXiv:1703.05058](https://arxiv.org/abs/1703.05058).
- [FK] N. Freitas and A. Kraus, *On the symplectic type of isomorphisms of the p-torsion of elliptic curves*, Mem. Amer. Math. Soc. 277 (2022), no. 1361, [doi:10.1090/memo/1361](https://doi.org/10.1090/memo/1361), [arXiv:1607.01218](https://arxiv.org/abs/1607.01218).
- [KO] A. Kraus and J. Oesterlé, *Sur une question de B. Mazur*, Math. Ann. 293 (1992), no. 2, 259–275, [doi:10.1007/BF01444715](https://doi.org/10.1007/BF01444715).
- [BPR] Yu. Bilu, P. Parent and M. Rebolledo, *Rational points on $X_0^+(p^r)$*, Ann. Inst. Fourier 63 (2013), no. 3, 957–984, [doi:10.5802/aif.2781](https://doi.org/10.5802/aif.2781), [arXiv:1104.4641](https://arxiv.org/abs/1104.4641).
- [SS] S. Siksek and M. Stoll, *Partial descent on hyperelliptic curves and the generalized Fermat equation $x^3 + y^4 + z^5 = 0$*, Bull. Lond. Math. Soc. 44 (2012), 151–166, [doi:10.1112/blms/bdr086](https://doi.org/10.1112/blms/bdr086), [arXiv:1103.1979](https://arxiv.org/abs/1103.1979).
- [PSS] B. Poonen, E. F. Schaefer and M. Stoll, *Twists of $X(7)$ and primitive solutions to $x^2 + y^3 = z^7$*, Duke Math. J. 137 (2007), no. 1, 103–158, [doi:10.1215/S0012-7094-07-13714-1](https://doi.org/10.1215/S0012-7094-07-13714-1), [arXiv:math/0508174](https://arxiv.org/abs/math/0508174).

---

## 6. Prior work

- **Even $J$: in print, in every sign arrangement.** With $J = 2m$, the arrangement $x^{6m} + y^4 = z^n$ is $(y^2)^2 + (x^m)^6 = z^n$, a case of M. A. Bennett and I. Chen, *Multi-Frey $\mathbb{Q}$-curves and the Diophantine equation $a^2 + b^6 = c^n$*, Algebra Number Theory 6 (2012), no. 4, 707–730, [doi:10.2140/ant.2012.6.707](https://doi.org/10.2140/ant.2012.6.707), Theorem 1 (no solution in coprime positive integers for $n \ge 3$). For odd $n$ the arrangements $y^4 = x^{6m} + z^n$ and $x^{6m} = y^4 + z^n$ are cases of $a^2 + b^n = c^6$, settled in coprime nonzero integers by M. A. Bennett, I. Chen, S. R. Dahmen and S. Yazdani, *Generalized Fermat equations: a miscellany*, Int. J. Number Theory 11 (2015), no. 1, 1–28, [doi:10.1142/S179304211530001X](https://doi.org/10.1142/S179304211530001X), Theorem 1. Bennett and Chen's theorem also covers the fourth proposition for even $J$: $x^{6m} + y^{2K} = z^n$ is $(y^K)^2 + (x^m)^6 = z^n$, which has no solution in coprime integers with $xyz \ne 0$. For $3 \mid K$ and $J \ge 2$ the equation $x^{3J} + y^{2K} = z^n$ has exponents of the shape $(3j, 3k, n)$ with $j, k \ge 2$, a case the survey of Bennett, Chen, Dahmen and Yazdani attributes to Kraus (their Table 1).
- **Odd $J$: no earlier proof found.** The exponents $(9, 4, p)$, $(15, 4, p)$, $(21, 4, p)$, … for $p \equiv 13 \pmod{24}$, $p \ge 37$, are not among the solved cases listed in A. Ratcliffe and B. Grechuk, *Generalised Fermat equation: a survey of solved cases*, Expo. Math. (2025), [doi:10.1016/j.exmath.2025.125688](https://doi.org/10.1016/j.exmath.2025.125688), [arXiv:2412.11933](https://arxiv.org/abs/2412.11933), Table 1.
- **$x^3 + y^4 = z^p$.** $p = 5$: no solution with $xyz \ne 0$ [SS]. $p = 7$: none, since among the solutions of $x^2 + y^3 = z^7$ [PSS] the only ones whose first term is a positive square are $(1, -1, 0)$ and $(1, 0, 1)$. Two 2026 preprints, not refereed: A. Kumar, *The generalized Fermat equation $x^4 + y^3 = z^{17}$*, Zenodo, 25 November 2026, [doi:10.5281/zenodo.24520569](https://doi.org/10.5281/zenodo.24520569), proves that equation has no non-trivial primitive solution by the same specialisation of [FNS] (the square term a square), and lists without proof what the method leaves for the other primes $p \le 31$; M. Jaswal, *New exponents for the generalized Fermat equation $x^2 + y^3 = z^n$*, Zenodo, 1 October 2026, [doi:10.5281/zenodo.23088579](https://doi.org/10.5281/zenodo.23088579), solves $x^2 + y^3 = z^n$ for $n = 11, 17, 19$ without conditions, which would make the statements about $x^3 + y^4 = z^p$ empty at those three primes. N. Freitas, D. Mocanu and I. Sánchez-Rodríguez, *Revisiting the equation $x^2 + y^3 = z^p$*, [arXiv:2512.10781](https://arxiv.org/abs/2512.10781) (2025), removes further cases of $x^2 + y^3 = z^p$ for some $p \equiv 19 \pmod{24}$; it does not treat square or cube bases.

---

## 7. Programs

None are needed: every finite computation the proof uses is evaluated by Lean's kernel. The one-line PARI/GP check of the curves is in section 3.

---

## 8. Provenance and licence

The mathematical argument, the Lean formalization and this documentation were developed with AI assistance. What is checked is what Lean checks (section 3), given the five published theorems.

Released under the Apache License 2.0; see [LICENSE](LICENSE).
