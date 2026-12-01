/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Cases
public import GenFermat.Known.SmallSignatures
public import GenFermat.Known.ThreeThreeP
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# `(3J, 4, p)` for odd `J ≥ 3` and `(3, 4, p)` divisibility

This file formalizes `x ^ (3 * J) + y ^ 4 = z ^ p` (with target **odd `J`**, `Odd J`, `3 ≤ J`, since even
`J` is already in print by Bennett–Chen 2012 and Bennett–Chen–Dahmen–Yazdani 2015) and derives
the `(3, 4, p)` divisibility statement as a corollary of Statement (A).

## Architecture

1. **Concrete curve models and Frobenius traces (`FNSCurve`, `weierstrassTrace`, `freyTrace`):**
   * The seven candidate elliptic curves `27a1, 54a1, 96a1, 288a1, 864a1, 864b1, 864c1` with their
     globally minimal Weierstrass equations printed in Freitas–Naskręcki–Stoll (2020), Lemma 2.3,
     page 6 (`arXiv:1703.05058v3`), and their affine point-count Frobenius traces over `ZMod q`.
   * The Frey curve `E_{(a,b,c)} : Y^2 = X^3 + 3 b X - 2 a` and its affine Frobenius trace
     `freyTrace q α β` over `ZMod q`.

2. **Published theorems entered in `GenFermat.Known` (`def Known.<Name> : Prop`, never postulated):**
   Every `Known` proposition is stated for general coprime integer solutions `(a, b, c)` of
   `a ^ 2 + b ^ 3 = c ^ p` (`a = y ^ 2` and `b = x ^ J` are NEVER baked into any `Known`!):
   * `Known.FNS23pTables`: Freitas–Naskręcki–Stoll Lemma 2.3, Proposition 2.4, Lemma 8.1, and
     Section 3 (Tables 1–3). Suffices alone for Statement (C) and the `2 ∤ z` half of Statement (A).
   * `Known.FNS23pTablesAndSymplectic`: adds the 2-adic and 3-adic symplectic criteria of FNS
     Theorem 4.1 (Kraus–Oesterlé, Prop. 2), Theorems 4.6–4.7, proof of Theorem 5.1, and
     Lemmas 5.2–5.3 (Freitas–Kraus Theorems 9 and 11). Suffices without any Cartan/CM input for
     Statement (A) part (1) (`gcd(z, 6) = 1` for all primes `p ≥ 11`) and the `(3, 4, p)` divisibility statement.
   * `Known.FNS23pSplitCartanCM`: FNS Lemma 6.1 (resting on Bilu–Parent–Rebolledo 2013,
     Corollary 1.2 for `p ≥ 17`) and FNS Lemma 8.2 (`p = 13`), ruling out non-trivial solutions on
     `27a1` when `p ≡ 1 (mod 3)` and on `288a1` when `p ≡ 1 (mod 4)`.

3. **Unconditional Lean proofs of all project steps:**
   * Local congruences modulo `4`, `8`, `9`, and `27` for squares `a = y ^ 2` and higher powers.
   * Kernel-checked Frobenius trace sieve (`decide`) at `q ∈ {5, 7, 11, 13, 17, 19, 23}`.
   * Mod-24 quadratic-reciprocity / Legendre-symbol proofs for `(2 / p)`, `(3 / p)`, `(-2 / p)`,
     and `(-6 / p)`.
   * **Statement (A)** (`threeJFour_statement_A`), **Statement (B) for odd `J ≥ 3`** in signed integer
     form and in all six `GenFermat.IsPrimitiveSolution` exponent orders, **Statement (C) for odd `J`**,
     and **the `(3, 4, p)` divisibility statement** for all primes `p ≥ 5` (and composite `n ≥ 3`).
-/

@[expose] public section

namespace GenFermat

/-! ### 1. Concrete elliptic curves, Frobenius traces, and FNS Tables 1–3 -/

/-- The seven Cremona reference elliptic curves of Freitas–Naskręcki–Stoll, Lemma 2.3. -/
inductive FNSCurve : Type
  | c27a1
  | c54a1
  | c96a1
  | c288a1
  | c864a1
  | c864b1
  | c864c1
  deriving DecidableEq, Repr

/-- Globally minimal Weierstrass coefficients `(a₁, a₂, a₃, a₄, a₆)` of the seven candidate curves,
copied verbatim from Freitas–Naskręcki–Stoll (arXiv:1703.05058v3, Lemma 2.3, page 6):
* `27a1  : y^2 + y = x^3 - 7`
* `54a1  : y^2 + x y = x^3 - x^2 + 12 x + 8`
* `96a1  : y^2 = x^3 + x^2 - 2 x`
* `288a1 : y^2 = x^3 + 3 x`
* `864a1 : y^2 = x^3 - 3 x + 6`
* `864b1 : y^2 = x^3 - 24 x + 48`
* `864c1 : y^2 = x^3 + 24 x - 16`.
Each model has discriminant supported only on `{2, 3}`, hence good reduction at every prime
`q ≥ 5`. -/
def FNSCurve.weierstrass (E : FNSCurve) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  match E with
  | .c27a1  => (0, 0, 1, 0, -7)
  | .c54a1  => (1, -1, 0, 12, 8)
  | .c96a1  => (0, 1, 0, -2, 0)
  | .c288a1 => (0, 0, 0, 3, 0)
  | .c864a1 => (0, 0, 0, -3, 6)
  | .c864b1 => (0, 0, 0, -24, 48)
  | .c864c1 => (0, 0, 0, 24, -16)

/-- Affine point-count Frobenius trace `(q : ℤ) - #E_aff(𝔽_q)` of a general Weierstrass equation
`Y^2 + a₁ X Y + a₃ Y = X^3 + a₂ X^2 + a₄ X + a₆` over `ZMod q` (valid at every prime `q` of good
reduction, since `#E(𝔽_q) = 1 + #E_aff(𝔽_q)` and `a_q = q + 1 - #E(𝔽_q) = q - #E_aff(𝔽_q)`). -/
def weierstrassTrace (q : ℕ) [Fintype (ZMod q)] [DecidableEq (ZMod q)]
    (a₁ a₂ a₃ a₄ a₆ : ZMod q) : ℤ :=
  (q : ℤ) - (((Finset.univ ×ˢ Finset.univ).filter fun pt : ZMod q × ZMod q =>
    pt.2 ^ 2 + a₁ * pt.1 * pt.2 + a₃ * pt.2 =
      pt.1 ^ 3 + a₂ * pt.1 ^ 2 + a₄ * pt.1 + a₆).card : ℤ)

/-- Frobenius trace `a_q(E)` of one of the seven FNS candidate curves at a prime `q ≥ 5`, computed
directly from its globally minimal Weierstrass equation over `ZMod q`. -/
def FNSCurve.trace (E : FNSCurve) (q : ℕ) [NeZero q] : ℤ :=
  let (a₁, a₂, a₃, a₄, a₆) := E.weierstrass
  weierstrassTrace q (a₁ : ZMod q) (a₂ : ZMod q) (a₃ : ZMod q) (a₄ : ZMod q) (a₆ : ZMod q)

/-- Concrete Frobenius trace `(q : ℤ) - #{(X, Y) ∈ (ZMod q)^2 : Y^2 = X^3 + 3 β X - 2 α}` of the
FNS Frey curve `E_{(a, b, c)} : Y^2 = X^3 + 3 b X - 2 a` modulo `q`. -/
def freyTrace (q : ℕ) [NeZero q] (α β : ZMod q) : ℤ :=
  (q : ℤ) - (((Finset.univ ×ˢ Finset.univ).filter fun pt : ZMod q × ZMod q =>
    pt.2 ^ 2 = pt.1 ^ 3 + 3 * β * pt.1 - 2 * α).card : ℤ)

/-- Reachable 2-adic line indices `1..6` of FNS Table 1 (line 7, `b ≡ 4 mod 8` with `a` odd, is
marked `"impossible"` in Table 1 / Corollary 3.2). -/
inductive FNSLine2 : Type
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq, Repr

/-- 3-adic line indices `1..8` of FNS Table 2. -/
inductive FNSLine3 : Type
  | l1 | l2 | l3 | l4 | l5 | l6 | l7 | l8
  deriving DecidableEq, Repr

/-- The eight quadratic twist parameters `d ∈ {±1, ±2, ±3, ±6}` of FNS Lemma 2.3. -/
def fnsAllowedTwists : List ℤ := [1, -1, 2, -2, 3, -3, 6, -6]

/-- Exact 2-adic congruence and twist condition for row `i₂` of FNS Table 1
(`arXiv:1703.05058v3`, page 9, lines 378–398 of `fns.txt`). Note that for `x : ℤ`, Lean's `%`
returns the canonical representative in `[0, m)`, so `-1 mod 4` is `3`, `-1 mod 8` is `7`,
`-3 mod 8` is `5`, and `-2 mod 8` is `6`. -/
def fnsTable1Cond (i₂ : FNSLine2) (a b c d : ℤ) : Prop :=
  match i₂ with
  | .l1 =>
      (2 : ℤ) ∣ c ∧ b % 8 = 7 ∧
        ((a % 4 = 1 ∧ (d = 1 ∨ d = -3)) ∨ (a % 4 = 3 ∧ (d = -1 ∨ d = 3)))
  | .l2 =>
      ¬(2 : ℤ) ∣ c ∧ a % 4 = 0 ∧
        (((b % 8 = 1 ∨ b % 8 = 5) ∧ d ∈ ([1, -1, 3, -3] : List ℤ)) ∨
          ((b % 8 = 3 ∨ b % 8 = 7) ∧ d ∈ ([2, -2, 6, -6] : List ℤ)))
  | .l3 =>
      ¬(2 : ℤ) ∣ c ∧ a % 4 = 2 ∧
        (((b % 8 = 1 ∨ b % 8 = 5) ∧ d ∈ ([1, -1, 3, -3] : List ℤ)) ∨
          ((b % 8 = 3 ∨ b % 8 = 7) ∧ d ∈ ([2, -2, 6, -6] : List ℤ)))
  | .l4 =>
      ¬(2 : ℤ) ∣ c ∧ b % 8 = 0 ∧
        ((a % 4 = 1 ∧ (d = -2 ∨ d = 6)) ∨ (a % 4 = 3 ∧ (d = 2 ∨ d = -6)))
  | .l5 =>
      ¬(2 : ℤ) ∣ c ∧ (a % 4 = 1 ∨ a % 4 = 3) ∧ b % 8 = 2 ∧
        d ∈ ([2, -2, 6, -6] : List ℤ)
  | .l6 =>
      ¬(2 : ℤ) ∣ c ∧ (a % 4 = 1 ∨ a % 4 = 3) ∧ b % 8 = 6 ∧
        d ∈ ([2, -2, 6, -6] : List ℤ)

/-- Exact 3-adic congruence and twist condition for row `i₃` of FNS Table 2
(`arXiv:1703.05058v3`, page 9, lines 424–440 of `fns.txt`). Modulo `9`, `±1` is `{1, 8}`,
`±2` is `{2, 7}`, `±3` is `{3, 6}`, `±4` is `{4, 5}`, and modulo `3`, `-1` is `2`. -/
def fnsTable2Cond (i₃ : FNSLine3) (a b c d : ℤ) : Prop :=
  match i₃ with
  | .l1 =>
      (3 : ℤ) ∣ c ∧ b % 3 = 2 ∧
        ((a % 9 = 1 ∧ (d = -3 ∨ d = 6)) ∨ (a % 9 = 8 ∧ (d = 3 ∨ d = -6)))
  | .l2 =>
      ¬(3 : ℤ) ∣ c ∧ a % 9 = 0 ∧ (b % 3 = 1 ∨ b % 3 = 2) ∧ d ∈ fnsAllowedTwists
  | .l3 =>
      ¬(3 : ℤ) ∣ c ∧ (a % 9 = 3 ∨ a % 9 = 6) ∧ b % 3 = 1 ∧ d ∈ fnsAllowedTwists
  | .l4 =>
      ¬(3 : ℤ) ∣ c ∧ (a % 9 = 3 ∨ a % 9 = 6) ∧ b % 3 = 2 ∧ d ∈ fnsAllowedTwists
  | .l5 =>
      ¬(3 : ℤ) ∣ c ∧ (a % 9 = 1 ∨ a % 9 = 8 ∨ a % 9 = 2 ∨ a % 9 = 7) ∧ b % 3 = 0 ∧
        d ∈ fnsAllowedTwists
  | .l6 =>
      ¬(3 : ℤ) ∣ c ∧ (a % 9 = 4 ∨ a % 9 = 5) ∧ b % 3 = 0 ∧ d ∈ fnsAllowedTwists
  | .l7 =>
      ¬(3 : ℤ) ∣ c ∧ (a % 9 = 1 ∨ a % 9 = 8 ∨ a % 9 = 4 ∨ a % 9 = 5) ∧ b % 3 = 1 ∧
        d ∈ fnsAllowedTwists
  | .l8 =>
      ¬(3 : ℤ) ∣ c ∧ (a % 9 = 2 ∨ a % 9 = 7) ∧ b % 3 = 1 ∧ d ∈ fnsAllowedTwists

/-- Exact curve assignment `(i₂, i₃) ↦ E'` of FNS Table 3 (`arXiv:1703.05058v3`, page 9,
lines 443–448 of `fns.txt`), returning `none` for impossible `(i₂, i₃)` pairs (`-` in Table 3). -/
def fnsTable3 (i₂ : FNSLine2) (i₃ : FNSLine3) : Option FNSCurve :=
  match i₂, i₃ with
  | .l1, .l4 | .l1, .l7 => some .c54a1
  | .l2, .l2 | .l2, .l6 | .l2, .l8
  | .l6, .l2 | .l6, .l6 | .l6, .l8 => some .c288a1
  | .l2, .l3 | .l2, .l5 | .l6, .l3 | .l6, .l5 => some .c864b1
  | .l2, .l4 | .l2, .l7 | .l6, .l4 | .l6, .l7 => some .c864a1
  | .l3, .l1 | .l5, .l1 => some .c96a1
  | .l3, .l3 | .l3, .l5 | .l5, .l3 | .l5, .l5 => some .c864c1
  | .l4, .l3 | .l4, .l5 => some .c27a1
  | _, _ => none

/-- Standard mod-`p` trace consequences of a `G_ℚ`-module isomorphism `E_{(a,b,c)}^{(d)}[p] ≃ E[p]`
at every auxiliary prime `q ≥ 5` with `q ≠ p` (FNS Lemma 2.3 / Poonen–Schaefer–Stoll Lemma 6.1 /
Ribet's level-lowering theorem):
* if `q ∤ c`, both curves have good reduction at `q` and `a_q(E_{(a,b,c)}^{(d)}) = (d/q) a_q(E_{(a,b,c)})`,
  giving `a_q(E_{(a,b,c)}) ≡ (d/q) a_q(E) (mod p)`;
* if `q ∣ c`, `E_{(a,b,c)}^{(d)}` has multiplicative reduction at `q` while `E` has good reduction at `q`,
  giving `a_q(E)^2 ≡ (q + 1)^2 (mod p)`. -/
def fnsTraceCongruence (p : ℕ) (E : FNSCurve) (a b c d : ℤ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q → q ≠ p →
    (¬(q : ℤ) ∣ c →
      freyTrace q (a : ZMod q) (b : ZMod q) ≡
        legendreSym q d * E.trace q [ZMOD (p : ℤ)]) ∧
    ((q : ℤ) ∣ c →
      E.trace q ^ 2 ≡ ((q : ℤ) + 1) ^ 2 [ZMOD (p : ℤ)])

/-- Local 2-adic symplectic sign constraint on `s ∈ {1, -1}` (`s = 1` symplectic, `s = -1`
anti-symplectic) for a `G_ℚ`-module isomorphism `E_{(a,b,c)}^{(d)}[p] ≃ E[p]`, from FNS Theorem 4.1
(Kraus–Oesterlé, Prop. 2, applied to `54a1` on page 16: `v₂(Δ_min) ≡ -6 (mod p)` vs `v₂(Δ_{54a1}) = 3`,
giving `(-2/p)`), FNS Theorem 4.6(1), and FNS Lemma 5.2 (page 18, lines 813–833 of `fns.txt`,
relying on Freitas–Kraus Theorem 9 for `(2/p) = -1`). For `27a1` (`v₂(N) = 0`), no 2-adic
symplectic condition is imposed (`True`). -/
def fnsSymp2 (p : ℕ) [Fact p.Prime] (E : FNSCurve) (i₂ : FNSLine2) (d s : ℤ) : Prop :=
  match E with
  | .c27a1 => True
  | .c54a1 => s = legendreSym p (-2)
  | .c96a1 | .c864c1 =>
      if i₂ = .l3 ∧ (2 : ℤ) ∣ d then s = legendreSym p 2 else s = 1
  | .c288a1 | .c864b1 =>
      if i₂ = .l2 ∧ (2 : ℤ) ∣ d then s = legendreSym p 2 else s = 1
  | .c864a1 =>
      if i₂ = .l6 ∨ (i₂ = .l2 ∧ ¬(2 : ℤ) ∣ d) then s = legendreSym p 2 else s = 1

/-- Local 3-adic symplectic sign constraint on `s ∈ {1, -1}` for a `G_ℚ`-module isomorphism
`E_{(a,b,c)}^{(d)}[p] ≃ E[p]`, from FNS Theorem 4.1 (Kraus–Oesterlé, Prop. 2, applied to `96a1` on
page 16: `v₃(Δ_min) ≡ -3 (mod p)` vs `v₃(Δ_{96a1}) = 2`, giving `(-6/p)`), FNS Theorem 4.7(1),
and FNS Lemma 5.3 (page 19, lines 874–894 of `fns.txt`, relying on Freitas–Kraus Theorem 11 for
`(3/p) = -1`). For `288a1` (`v₃(N) = 2`, cyclic inertia of order `4`), no 3-adic condition is
imposed (`True`). -/
def fnsSymp3 (p : ℕ) [Fact p.Prime] (E : FNSCurve) (_i₃ : FNSLine3) (d s : ℤ) : Prop :=
  match E with
  | .c288a1 => True
  | .c96a1 => s = legendreSym p (-6)
  | .c27a1 | .c54a1 | .c864c1 =>
      if ¬(3 : ℤ) ∣ d then s = legendreSym p 3 else s = 1
  | .c864a1 | .c864b1 =>
      if (3 : ℤ) ∣ d then s = legendreSym p 3 else s = 1

/-! ### 2. Published theorems entered as `Known` propositions -/

namespace Known

/-- **Freitas–Naskręcki–Stoll (2020), §§2–3 & §8.1 (level lowering, irreducibility, and Tables 1–3).**
N. Freitas, B. Naskręcki, and M. Stoll, *The generalized Fermat equation with exponents `2, 3, n`*,
Compositio Math. 156 (2020), no. 1, 77–113 (`doi:10.1112/s0010437x19007693`; read from
`arXiv:1703.05058v3`, 14 June 2019, the arXiv version):
* Lemma 2.3 (pages 5–6, lines 223–257): modular level lowering to `E ∈ {27a1..864c1}` via a twist
  `d ∈ {±1, ±2, ±3, ±6}`, excluding the `ℚ(√13)` newforms at level `864` via inertia at `3`.
* Proposition 2.4 (page 6, lines 261–282) and Lemma 8.1 (page 36, lines 1701–1703, covering
  `p = 13`): irreducibility of `E_{(a,b,c)}[p]` for every non-trivial (`a * b * c ≠ 0`) primitive
  (`gcd(a, b, c) = 1`) integer solution of `a^2 + b^3 = c^p` with `p ≥ 11` prime.
* Theorem 3.1 and Section 3, Tables 1, 2, and 3 (pages 7–9, lines 311–458): exact 2-adic and
  3-adic congruence and twist conditions matching the inertial fields of the seven curves.

Audit record:
* Ring: `ℤ`. Equation: `a^2 + b^3 = c^p` (`(2.1)` on page 5; for odd `p`, `(1.1)` `a^2 + b^3 = ±c^p`
  absorbs the sign into `c`).
* Primitive: `gcd(a, b, c) = 1` (`GcdOne a b c`, page 5 line 212).
* Non-trivial: `a * b * c ≠ 0` (page 5 line 211; Catalan `(±3, -2, 1)` IS non-trivial and lands on
  `(864b1, i₂ = 6, i₃ = 3, d = ∓2)`).
* Excluded primes: `p < 11` (`p = 2, 3, 5, 7`). Unconditional (FNS's GRH assumption enters only in
  Section 7 for solving `p = 11` completely, which is NOT used here). Relies on modularity of
  elliptic curves over `ℚ`, Ribet's level-lowering theorem, Mazur's isogeny theorem, and Magma
  computations (`section3.magma`, `section8.magma`) for the inertial-field identifications and
  `p = 13` irreducibility. Stated as a `Prop` definition, never postulated. -/
def FNS23pTables : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p → ∀ a b c : ℤ,
    a ^ 2 + b ^ 3 = c ^ p → a * b * c ≠ 0 → GcdOne a b c →
    ∃ (d : ℤ) (i₂ : FNSLine2) (i₃ : FNSLine3) (E : FNSCurve),
      d ∈ fnsAllowedTwists ∧
      fnsTable1Cond i₂ a b c d ∧
      fnsTable2Cond i₃ a b c d ∧
      fnsTable3 i₂ i₃ = some E ∧
      fnsTraceCongruence p E a b c d

/-- **Freitas–Naskręcki–Stoll (2020), §§2–5 & §8.1 (Tables 1–3 together with the 2-adic and 3-adic
symplectic criteria).** Combines `FNS23pTables` with Sections 4 and 5 of
`arXiv:1703.05058v3` (the arXiv version, pages 10–19, lines 462–904):
* Theorem 4.1 (page 12, lines 519–523, citing Kraus–Oesterlé 1992, Proposition 2), applied in the
  proof of Theorem 5.1 (page 16, lines 750–770) to `54a1` at `ℓ = 2` and `96a1` at `ℓ = 3`.
* Theorems 4.6 and 4.7 (pages 14–15, lines 640–701) and Lemmas 5.2 and 5.3 (pages 18–19,
  lines 813–904), relying on Freitas–Kraus (`arXiv:1607.01218v5`, Theorems 8–11 and Tables 3–4,
  the arXiv version, pages 15–17, lines 733–803): a single global `G_ℚ`-module
  isomorphism `φ : E_{(a,b,c)}^{(d)}[p] ≃ E[p]` has a well-defined global symplectic sign
  `s ∈ {1, -1}` whose restrictions to `I₂ ⊂ G_{ℚ₂}` and `I₃ ⊂ G_{ℚ₃}` (unchanged by unramified
  quadratic twists since `H₈` and `Dic₁₂` are non-abelian, Lemma 4.2) satisfy `fnsSymp2` and
  `fnsSymp3`.

Audit record: same domain, primitivity, non-triviality, and `p ≥ 11` scope as `FNS23pTables`;
unconditional (no GRH, and NO dependence on Bilu–Parent–Rebolledo). -/
def FNS23pTablesAndSymplectic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p → ∀ a b c : ℤ,
    a ^ 2 + b ^ 3 = c ^ p → a * b * c ≠ 0 → GcdOne a b c →
    ∃ (d : ℤ) (i₂ : FNSLine2) (i₃ : FNSLine3) (E : FNSCurve) (s : ℤ),
      d ∈ fnsAllowedTwists ∧
      s ∈ ([1, -1] : List ℤ) ∧
      fnsTable1Cond i₂ a b c d ∧
      fnsTable2Cond i₃ a b c d ∧
      fnsTable3 i₂ i₃ = some E ∧
      fnsTraceCongruence p E a b c d ∧
      fnsSymp2 p E i₂ d s ∧
      fnsSymp3 p E i₃ d s

/-- `FNS23pTablesAndSymplectic` immediately implies `FNS23pTables` by forgetting the symplectic
sign `s`. -/
theorem FNS23pTablesAndSymplectic.toTables (h : FNS23pTablesAndSymplectic) : FNS23pTables := by
  intro p hp hp11 a b c heq hne hgcd
  obtain ⟨d, i₂, i₃, E, _s, hd, _hs, ht1, ht2, ht3, htr, _, _⟩ := h p hp11 a b c heq hne hgcd
  exact ⟨d, i₂, i₃, E, hd, ht1, ht2, ht3, htr⟩

/-- **Freitas–Naskręcki–Stoll (2020), Lemma 6.1 and Lemma 8.2 (split-Cartan / CM exclusion).**
From `arXiv:1703.05058v3`, Section 6, Lemma 6.1 (page 21, lines 972–992 of `fns.txt`, resting on
Y. Bilu, P. Parent, and M. Rebolledo, *Rational points on `X₀⁺(p^r)`*, Ann. Inst. Fourier 63
(2013), Corollary 1.2, `doi:10.5802/aif.2781`, for `p ≥ 17`) together with Section 8.2, Lemma 8.2
(page 36, lines 1704–1760 of `fns.txt`, settling `p = 13` unconditionally by 2-Selmer and Siksek
Chabauty over `ℚ(ω)` and `ℚ(i)`):
1. For prime `p ≥ 13` with `p ≡ 1 (mod 3)`, any primitive integer solution `(a, b, c)` of
   `a^2 + b^3 = c^p` in the `27a1` local locus (`2 ∤ c` and `8 ∣ b`, i.e. `i₂ = 4` in Table 3) is
   one of the trivial solutions `(±1, 0, 1)`.
2. For prime `p ≥ 13` with `p ≡ 1 (mod 4)`, any primitive integer solution `(a, b, c)` of
   `a^2 + b^3 = c^p` in the `288a1` local locus (`3 ∤ c` and `i₃ ∈ {2, 6, 8}` in Table 3) is one of
   the trivial solutions `(0, 1, 1)` or `(0, -1, -1)`.

Audit record: Ring `ℤ`, primitive `GcdOne a b c`, `p ≥ 13` prime (`p = 11` has `11 % 3 = 2` and
`11 % 4 = 3`, so neither clause applies at `p = 11` anyway). Unconditional (no GRH). Note that
Bilu–Parent–Rebolledo 2013 itself was read through FNS Section 6 and verified in Crossref
(`doi:10.5802/aif.2781`), not opened directly as a separate PDF. -/
def FNS23pSplitCartanCM : Prop :=
  (∀ (p : ℕ), p.Prime → 13 ≤ p → p % 3 = 1 → ∀ a b c : ℤ,
    a ^ 2 + b ^ 3 = c ^ p → GcdOne a b c → ¬(2 : ℤ) ∣ c → (8 : ℤ) ∣ b →
    (a, b, c) ∈ ([((1 : ℤ), (0 : ℤ), (1 : ℤ)), (-1, 0, 1)] : List (ℤ × ℤ × ℤ))) ∧
  (∀ (p : ℕ), p.Prime → 13 ≤ p → p % 4 = 1 → ∀ a b c : ℤ,
    a ^ 2 + b ^ 3 = c ^ p → GcdOne a b c → ¬(3 : ℤ) ∣ c →
    ((a % 9 = 0 ∧ (b % 3 = 1 ∨ b % 3 = 2)) ∨
      ((a % 9 = 4 ∨ a % 9 = 5) ∧ b % 3 = 0) ∨
      ((a % 9 = 2 ∨ a % 9 = 7) ∧ b % 3 = 1)) →
    (a, b, c) ∈ ([((0 : ℤ), (1 : ℤ), (1 : ℤ)), (0, -1, -1)] : List (ℤ × ℤ × ℤ)))

/-- Consistency check (analogous to `siksekStoll345_listed` and `pss237_listed`): the listed
trivial triples `(±1, 0, 1)` and `(0, ±1, ±1)` satisfy the equation and local conditions for every
odd `p ≥ 1`. -/
theorem fns23pSplitCartanCM_listed {p : ℕ} (hp : Odd p) :
    (∀ t ∈ ([((1 : ℤ), (0 : ℤ), (1 : ℤ)), (-1, 0, 1)] : List (ℤ × ℤ × ℤ)),
      t.1 ^ 2 + t.2.1 ^ 3 = t.2.2 ^ p ∧ GcdOne t.1 t.2.1 t.2.2 ∧
        ¬(2 : ℤ) ∣ t.2.2 ∧ (8 : ℤ) ∣ t.2.1) ∧
    (∀ t ∈ ([((0 : ℤ), (1 : ℤ), (1 : ℤ)), (0, -1, -1)] : List (ℤ × ℤ × ℤ)),
      t.1 ^ 2 + t.2.1 ^ 3 = t.2.2 ^ p ∧ GcdOne t.1 t.2.1 t.2.2 ∧ ¬(3 : ℤ) ∣ t.2.2 ∧
        (t.1 % 9 = 0 ∧ (t.2.1 % 3 = 1 ∨ t.2.1 % 3 = 2))) := by
  constructor
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> norm_num [GcdOne]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · norm_num [GcdOne]
    · refine ⟨by rw [hp.neg_pow]; norm_num, ?_, by norm_num, by norm_num⟩
      norm_num [GcdOne]

end Known

/-! ### 3. Unconditional local congruence lemmas (mod 4, mod 8, mod 9) -/

/-- A square in `ℤ` is `0` or `1` modulo `4` (never `2` or `3` modulo `4`). -/
theorem sq_emod_four_eq_zero_or_one (y : ℤ) : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
  have key : (y % 4) ^ 2 % 4 = y ^ 2 % 4 := (Int.mod_modEq y 4).pow 2
  have h0 : 0 ≤ y % 4 := by omega
  have h1 : y % 4 < 4 := by omega
  generalize y % 4 = r at key h0 h1
  interval_cases r <;> norm_num at key <;> omega

/-- Specifically, `y ^ 2` is never congruent to `2` modulo `4` (kills 2-adic line `i₂ = 3`). -/
theorem sq_not_modEq_two_four (y : ℤ) : ¬(y ^ 2 ≡ 2 [ZMOD 4]) := by
  change y ^ 2 % 4 ≠ 2 % 4
  rcases sq_emod_four_eq_zero_or_one y with h | h <;> omega

/-- Parity characterization of `y ^ 2 % 4`: `y ^ 2 % 4 = 0` iff `2 ∣ y`, and `y ^ 2 % 4 = 1` iff
`¬ 2 ∣ y`. -/
theorem sq_emod_four_iff (y : ℤ) :
    (y ^ 2 % 4 = 0 ↔ (2 : ℤ) ∣ y) ∧ (y ^ 2 % 4 = 1 ↔ ¬(2 : ℤ) ∣ y) := by
  have key : (y % 4) ^ 2 % 4 = y ^ 2 % 4 := (Int.mod_modEq y 4).pow 2
  have h2 : ((2 : ℤ) ∣ y) ↔ y % 4 = 0 ∨ y % 4 = 2 := by omega
  have h0 : 0 ≤ y % 4 := by omega
  have h1 : y % 4 < 4 := by omega
  rw [h2]
  generalize y % 4 = r at key h0 h1
  interval_cases r <;> norm_num at key <;> omega

/-- A square in `ℤ` lies in `{0, 1, 4, 7}` modulo `9` (so is never `±3`, i.e. `3` or `6`, nor `±2`,
nor `5` or `8` modulo `9`; kills 3-adic lines `i₃ = 3` and `i₃ = 4`, and restricts `i₃ = 1`). -/
theorem sq_emod_nine (y : ℤ) :
    y ^ 2 % 9 = 0 ∨ y ^ 2 % 9 = 1 ∨ y ^ 2 % 9 = 4 ∨ y ^ 2 % 9 = 7 := by
  have key : (y % 9) ^ 2 % 9 = y ^ 2 % 9 := (Int.mod_modEq y 9).pow 2
  have h0 : 0 ≤ y % 9 := by omega
  have h1 : y % 9 < 9 := by omega
  generalize y % 9 = r at key h0 h1
  interval_cases r <;> norm_num at key <;> omega

/-- `y ^ 2` is never `±3` modulo `9` (kills 3-adic lines `i₃ = 3` and `i₃ = 4`). -/
theorem sq_not_modEq_pm_three_nine (y : ℤ) :
    ¬(y ^ 2 ≡ 3 [ZMOD 9]) ∧ ¬(y ^ 2 ≡ -3 [ZMOD 9]) := by
  change y ^ 2 % 9 ≠ 3 % 9 ∧ y ^ 2 % 9 ≠ (-3 : ℤ) % 9
  rcases sq_emod_nine y with h | h | h | h <;> omega

/-- Exact 2-divisibility consequences of `b % 8 = 2` or `b % 8 = 6`: `2 ∣ b` and `¬ 4 ∣ b`
(`v₂(b) = 1`). -/
theorem two_dvd_and_not_four_dvd_of_emod_eight {b : ℤ} (h : b % 8 = 2 ∨ b % 8 = 6) :
    (2 : ℤ) ∣ b ∧ ¬(4 : ℤ) ∣ b := by
  omega

/-- No `J`-th power (`2 ≤ J`) can have `2 ∣ u ^ J` and `¬ 4 ∣ u ^ J` (nor for `-u ^ J`). -/
theorem not_two_dvd_and_not_four_dvd_pow {u : ℤ} {J : ℕ} (hJ : 2 ≤ J)
    (h2 : (2 : ℤ) ∣ u ^ J) (h4 : ¬(4 : ℤ) ∣ u ^ J) : False := by
  have hu2 : (2 : ℤ) ∣ u := Int.prime_two.dvd_of_dvd_pow h2
  obtain ⟨k, rfl⟩ := hu2
  obtain ⟨m, rfl⟩ : ∃ m, J = 2 + m := ⟨J - 2, by omega⟩
  apply h4
  refine ⟨k ^ 2 * (2 * k) ^ m, ?_⟩
  rw [pow_add]
  ring

/-! ### 4. Fast kernel-checked Frobenius trace sieve at `q ∈ {5, 7, 11, 13, 17, 19, 23}` -/

/-- 1D square-root count over `ZMod q`. -/
def zmodSqCard (q : ℕ) [Fintype (ZMod q)] [DecidableEq (ZMod q)] (r : ZMod q) : ℕ :=
  (Finset.univ.filter fun y : ZMod q => y ^ 2 = r).card

/-- Fiberwise decomposition of `freyTrace`: counting `(X, Y)` with `Y^2 = f(X)` equals summing
`zmodSqCard q (f X)` over `X : ZMod q`. -/
theorem freyTrace_eq_sum (q : ℕ) [NeZero q] (α β : ZMod q) :
    freyTrace q α β =
      (q : ℤ) - ∑ x : ZMod q, (zmodSqCard q (x ^ 3 + 3 * β * x - 2 * α) : ℤ) := by
  unfold freyTrace zmodSqCard
  congr 1
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  rfl

/-- Fast Euler-criterion formula for `(zmodSqCard q r : ℤ)` at odd primes `q`. -/
def fastSqCard (q : ℕ) (r : ZMod q) : ℤ :=
  if r = 0 then 1 else if r ^ ((q - 1) / 2) = 1 then 2 else 0

/-- Fast 1D Frobenius trace formula over `ZMod q` using `fastSqCard`, proved equal to `freyTrace`
at each odd prime `q ∈ {5, 7, 11, 13, 17, 19, 23}` via a tiny `q`-element `decide` check. -/
def fastFreyTrace (q : ℕ) [NeZero q] (α β : ZMod q) : ℤ :=
  (q : ℤ) - ∑ x : ZMod q, fastSqCard q (x ^ 3 + 3 * β * x - 2 * α)

private theorem zmodSqCard_eq_fast_5 (r : ZMod 5) : (zmodSqCard 5 r : ℤ) = fastSqCard 5 r := by
  revert r; decide

private theorem zmodSqCard_eq_fast_7 (r : ZMod 7) : (zmodSqCard 7 r : ℤ) = fastSqCard 7 r := by
  revert r; decide

private theorem zmodSqCard_eq_fast_11 (r : ZMod 11) : (zmodSqCard 11 r : ℤ) = fastSqCard 11 r := by
  revert r; decide

private theorem zmodSqCard_eq_fast_13 (r : ZMod 13) : (zmodSqCard 13 r : ℤ) = fastSqCard 13 r := by
  revert r; decide

private theorem zmodSqCard_eq_fast_17 (r : ZMod 17) : (zmodSqCard 17 r : ℤ) = fastSqCard 17 r := by
  revert r; decide

private theorem zmodSqCard_eq_fast_19 (r : ZMod 19) : (zmodSqCard 19 r : ℤ) = fastSqCard 19 r := by
  revert r; decide

private theorem zmodSqCard_eq_fast_23 (r : ZMod 23) : (zmodSqCard 23 r : ℤ) = fastSqCard 23 r := by
  revert r; decide

theorem freyTrace_eq_fast_5 (α β : ZMod 5) : freyTrace 5 α β = fastFreyTrace 5 α β := by
  simp [freyTrace_eq_sum, fastFreyTrace, zmodSqCard_eq_fast_5]

theorem freyTrace_eq_fast_7 (α β : ZMod 7) : freyTrace 7 α β = fastFreyTrace 7 α β := by
  simp [freyTrace_eq_sum, fastFreyTrace, zmodSqCard_eq_fast_7]

theorem freyTrace_eq_fast_11 (α β : ZMod 11) : freyTrace 11 α β = fastFreyTrace 11 α β := by
  simp [freyTrace_eq_sum, fastFreyTrace, zmodSqCard_eq_fast_11]

theorem freyTrace_eq_fast_13 (α β : ZMod 13) : freyTrace 13 α β = fastFreyTrace 13 α β := by
  simp [freyTrace_eq_sum, fastFreyTrace, zmodSqCard_eq_fast_13]

theorem freyTrace_eq_fast_17 (α β : ZMod 17) : freyTrace 17 α β = fastFreyTrace 17 α β := by
  simp [freyTrace_eq_sum, fastFreyTrace, zmodSqCard_eq_fast_17]

theorem freyTrace_eq_fast_19 (α β : ZMod 19) : freyTrace 19 α β = fastFreyTrace 19 α β := by
  simp [freyTrace_eq_sum, fastFreyTrace, zmodSqCard_eq_fast_19]

theorem freyTrace_eq_fast_23 (α β : ZMod 23) : freyTrace 23 α β = fastFreyTrace 23 α β := by
  simp [freyTrace_eq_sum, fastFreyTrace, zmodSqCard_eq_fast_23]

/-- Set of squares in `ZMod q`, computed once so `decide` checks `(q + 1) / 2` values of `α = y^2`. -/
def zmodSquares (q : ℕ) [Fintype (ZMod q)] [DecidableEq (ZMod q)] : Finset (ZMod q) :=
  Finset.univ.image fun y : ZMod q => y ^ 2

/-- Decidable check at an auxiliary prime `q`: every square `α = y^2` and `β` in `ZMod q` with
`α^2 + β^3 ≠ 0` has `|t - fastFreyTrace q α β|` dividing `M` (meaning `M % (t - trace) = 0`, or
more directly `(p : ℤ) ∤ (t - trace)` whenever every prime factor of `M` is `< B`). Even simpler:
we check the exact finite list `T_q` of square-restricted traces! -/
def sqTraceList5 : List ℤ := [-4, -2, 0, 1, 2, 3, 4]
def sqTraceList7 : List ℤ := [-5, -3, 0, 1, 2, 4]
def sqTraceList11 : List ℤ := [-6, -5, -4, -3, -2, 0, 1, 2, 3, 4]
def sqTraceList13 : List ℤ := [-6, -5, -4, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7]
def sqTraceList17 : List ℤ := [-8, -7, -6, -4, -3, -2, -1, 0, 2, 3, 4, 5, 8]
def sqTraceList19 : List ℤ := [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 8]
def sqTraceList23 : List ℤ := [-9, -8, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8]

private theorem fastFreyTrace_mem_5 :
    ∀ α ∈ zmodSquares 5, ∀ β : ZMod 5, α ^ 2 + β ^ 3 ≠ 0 →
      fastFreyTrace 5 α β ∈ sqTraceList5 := by decide

private theorem fastFreyTrace_mem_7 :
    ∀ α ∈ zmodSquares 7, ∀ β : ZMod 7, α ^ 2 + β ^ 3 ≠ 0 →
      fastFreyTrace 7 α β ∈ sqTraceList7 := by decide

private theorem fastFreyTrace_mem_11 :
    ∀ α ∈ zmodSquares 11, ∀ β : ZMod 11, α ^ 2 + β ^ 3 ≠ 0 →
      fastFreyTrace 11 α β ∈ sqTraceList11 := by decide

private theorem fastFreyTrace_mem_13 :
    ∀ α ∈ zmodSquares 13, ∀ β : ZMod 13, α ^ 2 + β ^ 3 ≠ 0 →
      fastFreyTrace 13 α β ∈ sqTraceList13 := by decide

private theorem fastFreyTrace_mem_17 :
    ∀ α ∈ zmodSquares 17, ∀ β : ZMod 17, α ^ 2 + β ^ 3 ≠ 0 →
      fastFreyTrace 17 α β ∈ sqTraceList17 := by decide

private theorem fastFreyTrace_mem_19 :
    ∀ α ∈ zmodSquares 19, ∀ β : ZMod 19, α ^ 2 + β ^ 3 ≠ 0 →
      fastFreyTrace 19 α β ∈ sqTraceList19 := by decide

private theorem fastFreyTrace_mem_23 :
    ∀ α ∈ zmodSquares 23, ∀ β : ZMod 23, α ^ 2 + β ^ 3 ≠ 0 →
      fastFreyTrace 23 α β ∈ sqTraceList23 := by decide

theorem freyTrace_sq_mem_5 (y β : ZMod 5) (h : (y ^ 2) ^ 2 + β ^ 3 ≠ 0) :
    freyTrace 5 (y ^ 2) β ∈ sqTraceList5 := by
  rw [freyTrace_eq_fast_5]
  exact fastFreyTrace_mem_5 (y ^ 2) (Finset.mem_image_of_mem _ (Finset.mem_univ y)) β h

theorem freyTrace_sq_mem_7 (y β : ZMod 7) (h : (y ^ 2) ^ 2 + β ^ 3 ≠ 0) :
    freyTrace 7 (y ^ 2) β ∈ sqTraceList7 := by
  rw [freyTrace_eq_fast_7]
  exact fastFreyTrace_mem_7 (y ^ 2) (Finset.mem_image_of_mem _ (Finset.mem_univ y)) β h

theorem freyTrace_sq_mem_11 (y β : ZMod 11) (h : (y ^ 2) ^ 2 + β ^ 3 ≠ 0) :
    freyTrace 11 (y ^ 2) β ∈ sqTraceList11 := by
  rw [freyTrace_eq_fast_11]
  exact fastFreyTrace_mem_11 (y ^ 2) (Finset.mem_image_of_mem _ (Finset.mem_univ y)) β h

theorem freyTrace_sq_mem_13 (y β : ZMod 13) (h : (y ^ 2) ^ 2 + β ^ 3 ≠ 0) :
    freyTrace 13 (y ^ 2) β ∈ sqTraceList13 := by
  rw [freyTrace_eq_fast_13]
  exact fastFreyTrace_mem_13 (y ^ 2) (Finset.mem_image_of_mem _ (Finset.mem_univ y)) β h

theorem freyTrace_sq_mem_17 (y β : ZMod 17) (h : (y ^ 2) ^ 2 + β ^ 3 ≠ 0) :
    freyTrace 17 (y ^ 2) β ∈ sqTraceList17 := by
  rw [freyTrace_eq_fast_17]
  exact fastFreyTrace_mem_17 (y ^ 2) (Finset.mem_image_of_mem _ (Finset.mem_univ y)) β h

theorem freyTrace_sq_mem_19 (y β : ZMod 19) (h : (y ^ 2) ^ 2 + β ^ 3 ≠ 0) :
    freyTrace 19 (y ^ 2) β ∈ sqTraceList19 := by
  rw [freyTrace_eq_fast_19]
  exact fastFreyTrace_mem_19 (y ^ 2) (Finset.mem_image_of_mem _ (Finset.mem_univ y)) β h

theorem freyTrace_sq_mem_23 (y β : ZMod 23) (h : (y ^ 2) ^ 2 + β ^ 3 ≠ 0) :
    freyTrace 23 (y ^ 2) β ∈ sqTraceList23 := by
  rw [freyTrace_eq_fast_23]
  exact fastFreyTrace_mem_23 (y ^ 2) (Finset.mem_image_of_mem _ (Finset.mem_univ y)) β h

/-! ### 5. Uniform auxiliary-prime trace knockouts and mod-24 quadratic characters -/

/-- Primitivity (`Known.GcdOne`) is preserved under taking powers and permuting/negating bases. -/
theorem gcdOne_pow_swap {x y z : ℤ} {J K : ℕ} (hg : Known.GcdOne x y z) :
    Known.GcdOne (y ^ K) (x ^ J) z := by
  unfold Known.GcdOne at hg ⊢
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro ℓ hℓ hℓd
  have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hdZ : (ℓ : ℤ) ∣ (Int.gcd (Int.gcd (y ^ K) (x ^ J) : ℤ) z : ℤ) :=
    Int.natCast_dvd_natCast.mpr hℓd
  have hd12 : (ℓ : ℤ) ∣ (Int.gcd (y ^ K) (x ^ J) : ℤ) := hdZ.trans (Int.gcd_dvd_left _ _)
  have hdz : (ℓ : ℤ) ∣ z := hdZ.trans (Int.gcd_dvd_right _ _)
  have hdy : (ℓ : ℤ) ∣ y := hℓZ.dvd_of_dvd_pow (hd12.trans (Int.gcd_dvd_left _ _))
  have hdx : (ℓ : ℤ) ∣ x := hℓZ.dvd_of_dvd_pow (hd12.trans (Int.gcd_dvd_right _ _))
  have hdxy : (ℓ : ℤ) ∣ (Int.gcd x y : ℤ) := Int.dvd_coe_gcd hdx hdy
  have hdall : (ℓ : ℤ) ∣ (Int.gcd (Int.gcd x y : ℤ) z : ℤ) := Int.dvd_coe_gcd hdxy hdz
  rw [hg] at hdall
  exact hℓ.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hdall))

theorem gcdOne_sq_swap {x y z : ℤ} (hg : Known.GcdOne x y z) :
    Known.GcdOne (y ^ 2) x z := by
  have h := gcdOne_pow_swap (J := 1) (K := 2) hg
  rwa [pow_one] at h

theorem gcdOne_pow_left {x y z : ℤ} {J : ℕ} (hg : Known.GcdOne x y z) :
    Known.GcdOne (x ^ J) y z := by
  have hg' : Known.GcdOne y x z := by
    unfold Known.GcdOne at hg ⊢
    rwa [Int.gcd_comm y x]
  have h := gcdOne_pow_swap (J := 1) (K := J) hg'
  rwa [pow_one] at h

/-- List of nonzero trace differences `((q + 1)^2 - a_q(E)^2)` and `(d/q) a_q(E) - s` (`s ∈ L`)
whose divisibility by `p` is forced by `fnsTraceCongruence` when `q ≠ p`. -/
def traceDiffs (q : ℕ) [Fact q.Prime] (E : FNSCurve) (d : ℤ) (L : List ℤ) : List ℤ :=
  (((q : ℤ) + 1) ^ 2 - E.trace q ^ 2) :: L.map fun s => legendreSym q d * E.trace q - s

/-- Core auxiliary-prime elimination step: for `a = y ^ 2` with `(y ^ 2) ^ 2 + b ^ 3 = c ^ p`,
if `q ≠ p` and every difference in `traceDiffs q E d L` divides `K`, then `(p : ℤ) ∣ K`. -/
theorem dvd_of_fnsTraceCongruence_sq {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hq5 : 5 ≤ q) (hqp : q ≠ p) {E : FNSCurve} {y b c d K : ℤ} {L : List ℤ}
    (heq : (y ^ 2) ^ 2 + b ^ 3 = c ^ p)
    (htr : fnsTraceCongruence p E (y ^ 2) b c d)
    (hL : ∀ η β : ZMod q, (η ^ 2) ^ 2 + β ^ 3 ≠ 0 → freyTrace q (η ^ 2) β ∈ L)
    (hdiv : ∀ m ∈ traceDiffs q E d L, m ∣ K) :
    (p : ℤ) ∣ K := by
  obtain ⟨hnotdvd, hdvd⟩ := htr q hq5 hqp
  by_cases hqc : (q : ℤ) ∣ c
  · have hcng := hdvd hqc
    have hp_diff : (p : ℤ) ∣ ((q : ℤ) + 1) ^ 2 - E.trace q ^ 2 :=
      Int.modEq_iff_dvd.mp hcng
    exact hp_diff.trans (hdiv _ (List.mem_cons_self ..))
  · have hcng := hnotdvd hqc
    have hp_diff :
        (p : ℤ) ∣ legendreSym q d * E.trace q - freyTrace q ((y ^ 2 : ℤ) : ZMod q) (b : ZMod q) :=
      Int.modEq_iff_dvd.mp hcng
    have hne0 : (((y : ZMod q) ^ 2) ^ 2 + (b : ZMod q) ^ 3) ≠ 0 := by
      intro h0
      have hcast : (((y : ZMod q) ^ 2) ^ 2 + (b : ZMod q) ^ 3) = (c : ZMod q) ^ p := by
        simpa [Int.cast_pow, Int.cast_add] using congr_arg (Int.cast : ℤ → ZMod q) heq
      rw [h0] at hcast
      have hc0 : (c : ZMod q) = 0 := eq_zero_of_pow_eq_zero hcast.symm
      exact hqc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp hc0)
    have hmem : freyTrace q ((y ^ 2 : ℤ) : ZMod q) (b : ZMod q) ∈ L := by
      rw [Int.cast_pow]
      exact hL (y : ZMod q) (b : ZMod q) hne0
    have hmem_diff :
        legendreSym q d * E.trace q - freyTrace q ((y ^ 2 : ℤ) : ZMod q) (b : ZMod q) ∈
          traceDiffs q E d L :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    exact hp_diff.trans (hdiv _ hmem_diff)

/-- Smooth `{2, 3, 5, 7}` envelope `2^12 * 3^8 * 5^4 * 7^4`, large enough to absorb all `{2,3,5,7}`
powers in `traceDiffs` up to `|m| ≤ (23 + 1)^2 = 576`. -/
def smooth2357 : ℤ := 2 ^ 12 * 3 ^ 8 * 5 ^ 4 * 7 ^ 4

private theorem not_dvd_smooth2357 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    ¬(p : ℤ) ∣ smooth2357 := by
  intro hd
  unfold smooth2357 at hd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_mul.mp hd with hd123 | hd7
  · rcases hpZ.dvd_mul.mp hd123 with hd12 | hd5
    · rcases hpZ.dvd_mul.mp hd12 with hd2 | hd3
      · have : p ∣ 2 := Int.ofNat_dvd.mp (hpZ.dvd_of_dvd_pow hd2)
        have := Nat.le_of_dvd (by norm_num) this; omega
      · have : p ∣ 3 := Int.ofNat_dvd.mp (hpZ.dvd_of_dvd_pow hd3)
        have := Nat.le_of_dvd (by norm_num) this; omega
    · have : p ∣ 5 := Int.ofNat_dvd.mp (hpZ.dvd_of_dvd_pow hd5)
      have := Nat.le_of_dvd (by norm_num) this; omega
  · have : p ∣ 7 := Int.ofNat_dvd.mp (hpZ.dvd_of_dvd_pow hd7)
    have := Nat.le_of_dvd (by norm_num) this; omega

private theorem eq_of_dvd_mul_prime_sq {p r : ℕ} (hp : p.Prime) (hr : r.Prime) {M : ℤ}
    (h : (p : ℤ) ∣ M * (r : ℤ) ^ 2) : (p : ℤ) ∣ M ∨ p = r := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_mul.mp h with hM | hr2
  · exact Or.inl hM
  · have hpr : p ∣ r := Int.ofNat_dvd.mp (hpZ.dvd_of_dvd_pow hr2)
    rcases hr.eq_one_or_self_of_dvd p hpr with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact Or.inr rfl

section AuxPrimeInstances

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- `(54a1, d = 1)` and `(54a1, d = -3)` are killed by traces at `q = 7` and `q = 5` for every
prime `p ≥ 11`. -/
theorem kill_trace_c54a1 {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) {y b c d : ℤ}
    (heq : (y ^ 2) ^ 2 + b ^ 3 = c ^ p) (hd : d = 1 ∨ d = -3)
    (htr : fnsTraceCongruence p .c54a1 (y ^ 2) b c d) : False := by
  have hp : p.Prime := Fact.out
  rcases hd with rfl | rfl
  · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide)
    exact not_dvd_smooth2357 hp hp11 hdvd
  · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 5) (K := smooth2357)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_5 (by decide)
    exact not_dvd_smooth2357 hp hp11 hdvd

/-- `(96a1, d = -6)` is killed at `q = 7` for every prime `p ≥ 11`, while `(96a1, d = 6)` is killed
at `q = 17` for every prime `p ≥ 11` except `p ∈ {13, 17}`. -/
theorem kill_trace_c96a1 {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) {y b c d : ℤ}
    (heq : (y ^ 2) ^ 2 + b ^ 3 = c ^ p) (hd : d = -6 ∨ d = 6)
    (htr : fnsTraceCongruence p .c96a1 (y ^ 2) b c d) :
    d = 6 ∧ (p = 13 ∨ p = 17) := by
  have hp : p.Prime := Fact.out
  rcases hd with rfl | rfl
  · exfalso
    have hdvd := dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide)
    exact not_dvd_smooth2357 hp hp11 hdvd
  · refine ⟨rfl, ?_⟩
    by_cases hp17 : p = 17
    · exact Or.inr hp17
    · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 17) (K := smooth2357 * 13 ^ 2)
        (by norm_num) (Ne.symm hp17) heq htr freyTrace_sq_mem_17 (by decide)
      rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
      · exact absurd h0 (not_dvd_smooth2357 hp hp11)
      · exact Or.inl rfl

/-- Trace sieve on `864a1`: for every `d ∈ fnsAllowedTwists` and prime `p ≥ 11`, either `d = -3`
(the trace-ghost), or `p = 11`, or `(d = 2 ∧ p = 13)`. In particular, for `p ≥ 17`, ONLY `d = -3`
survives! -/
theorem kill_trace_c864a1 {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) {y b c d : ℤ}
    (heq : (y ^ 2) ^ 2 + b ^ 3 = c ^ p) (hd : d ∈ fnsAllowedTwists)
    (htr : fnsTraceCongruence p .c864a1 (y ^ 2) b c d) :
    d = -3 ∨ p = 11 ∨ (d = 2 ∧ p = 13) := by
  have hp : p.Prime := Fact.out
  unfold fnsAllowedTwists at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    exact not_dvd_smooth2357 hp hp11 (dvd_of_fnsTraceCongruence_sq (q := 5) (K := smooth2357)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_5 (by decide))
  · exfalso
    exact not_dvd_smooth2357 hp hp11 (dvd_of_fnsTraceCongruence_sq (q := 5) (K := smooth2357)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_5 (by decide))
  · -- d = 2: killed at q = 19 and q = 23 outside p ∈ {11, 13}
    have h19 : p = 11 ∨ p = 13 ∨ p = 19 := by
      by_cases hp19 : p = 19
      · exact Or.inr (Or.inr hp19)
      · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 19)
          (K := smooth2357 * 11 ^ 2 * 13 ^ 2)
          (by norm_num) (Ne.symm hp19) heq htr freyTrace_sq_mem_19 (by decide)
        rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h1 | rfl
        · rcases eq_of_dvd_mul_prime_sq hp (by norm_num) h1 with h0 | rfl
          · exact absurd h0 (not_dvd_smooth2357 hp hp11)
          · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    have h23 : p = 11 ∨ p = 13 ∨ p = 23 := by
      by_cases hp23 : p = 23
      · exact Or.inr (Or.inr hp23)
      · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 23)
          (K := smooth2357 * 11 ^ 2 * 13 ^ 2)
          (by norm_num) (Ne.symm hp23) heq htr freyTrace_sq_mem_23 (by decide)
        rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h1 | rfl
        · rcases eq_of_dvd_mul_prime_sq hp (by norm_num) h1 with h0 | rfl
          · exact absurd h0 (not_dvd_smooth2357 hp hp11)
          · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    omega
  · -- d = -2: q = 7 leaves only p = 11
    have hdvd := dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357 * 11 ^ 2)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide)
    rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
    · exact absurd h0 (not_dvd_smooth2357 hp hp11)
    · exact Or.inr (Or.inl rfl)
  · -- d = 3: q = 7 leaves only p = 11
    have hdvd := dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357 * 11 ^ 2)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide)
    rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
    · exact absurd h0 (not_dvd_smooth2357 hp hp11)
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exfalso
    exact not_dvd_smooth2357 hp hp11 (dvd_of_fnsTraceCongruence_sq (q := 5) (K := smooth2357)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_5 (by decide))
  · exfalso
    exact not_dvd_smooth2357 hp hp11 (dvd_of_fnsTraceCongruence_sq (q := 5) (K := smooth2357)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_5 (by decide))

/-- Trace sieve on `864b1`: for every `d ∈ fnsAllowedTwists` and prime `p ≥ 11`, either `d = -6`
(the trace-ghost) or `p = 11`. In particular, for `p ≥ 13`, ONLY `d = -6` survives! -/
theorem kill_trace_c864b1 {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) {y b c d : ℤ}
    (heq : (y ^ 2) ^ 2 + b ^ 3 = c ^ p) (hd : d ∈ fnsAllowedTwists)
    (htr : fnsTraceCongruence p .c864b1 (y ^ 2) b c d) :
    d = -6 ∨ p = 11 := by
  have hp : p.Prime := Fact.out
  unfold fnsAllowedTwists at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 1: q = 13, 19, 23 intersect in {11}
    have h13 : p = 11 ∨ p = 13 ∨ p = 17 := by
      by_cases hp13 : p = 13
      · exact Or.inr (Or.inl hp13)
      · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 13)
          (K := smooth2357 * 11 ^ 2 * 17 ^ 2)
          (by norm_num) (Ne.symm hp13) heq htr freyTrace_sq_mem_13 (by decide)
        rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h1 | rfl
        · rcases eq_of_dvd_mul_prime_sq hp (by norm_num) h1 with h0 | rfl
          · exact absurd h0 (not_dvd_smooth2357 hp hp11)
          · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    have h19 : p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
      by_cases hp19 : p = 19
      · exact Or.inr (Or.inr (Or.inl hp19))
      · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 19)
          (K := smooth2357 * 11 ^ 2 * 17 ^ 2 * 23 ^ 2)
          (by norm_num) (Ne.symm hp19) heq htr freyTrace_sq_mem_19 (by decide)
        rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h2 | rfl
        · rcases eq_of_dvd_mul_prime_sq hp (by norm_num) h2 with h1 | rfl
          · rcases eq_of_dvd_mul_prime_sq hp (by norm_num) h1 with h0 | rfl
            · exact absurd h0 (not_dvd_smooth2357 hp hp11)
            · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
    have h23 : p = 11 ∨ p = 13 ∨ p = 23 := by
      by_cases hp23 : p = 23
      · exact Or.inr (Or.inr hp23)
      · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 23)
          (K := smooth2357 * 11 ^ 2 * 13 ^ 2)
          (by norm_num) (Ne.symm hp23) heq htr freyTrace_sq_mem_23 (by decide)
        rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h1 | rfl
        · rcases eq_of_dvd_mul_prime_sq hp (by norm_num) h1 with h0 | rfl
          · exact absurd h0 (not_dvd_smooth2357 hp hp11)
          · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    omega
  · -- d = -1: q = 7 -> p = 11
    have hdvd := dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357 * 11 ^ 2)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide)
    rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
    · exact absurd h0 (not_dvd_smooth2357 hp hp11)
    · exact Or.inr rfl
  · -- d = 2: q = 11 -> p = 11
    by_cases hp11' : p = 11
    · exact Or.inr hp11'
    · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 11) (K := smooth2357 * 11 ^ 2)
        (by norm_num) (Ne.symm hp11') heq htr freyTrace_sq_mem_11 (by decide)
      rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
      · exact absurd h0 (not_dvd_smooth2357 hp hp11)
      · exact Or.inr rfl
  · -- d = -2: q = 7 -> p = 11
    have hdvd := dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357 * 11 ^ 2)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide)
    rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
    · exact absurd h0 (not_dvd_smooth2357 hp hp11)
    · exact Or.inr rfl
  · -- d = 3: q = 7 -> p = 11
    have hdvd := dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357 * 11 ^ 2)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide)
    rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
    · exact absurd h0 (not_dvd_smooth2357 hp hp11)
    · exact Or.inr rfl
  · -- d = -3: q = 11 -> p = 11
    by_cases hp11' : p = 11
    · exact Or.inr hp11'
    · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 11) (K := smooth2357 * 11 ^ 2)
        (by norm_num) (Ne.symm hp11') heq htr freyTrace_sq_mem_11 (by decide)
      rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
      · exact absurd h0 (not_dvd_smooth2357 hp hp11)
      · exact Or.inr rfl
  · -- d = 6: q = 7 -> p = 11
    have hdvd := dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357 * 11 ^ 2)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide)
    rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
    · exact absurd h0 (not_dvd_smooth2357 hp hp11)
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- Trace sieve on `864c1` (where `i₂ = 5` restricts `d ∈ {2, -2, 6, -6}`): either `d = 2` (the
trace-ghost) or `(d = -6 ∧ p = 13)`. In particular, for `p ≥ 17`, ONLY `d = 2` survives! -/
theorem kill_trace_c864c1 {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) {y b c d : ℤ}
    (heq : (y ^ 2) ^ 2 + b ^ 3 = c ^ p) (hd : d ∈ ([2, -2, 6, -6] : List ℤ))
    (htr : fnsTraceCongruence p .c864c1 (y ^ 2) b c d) :
    d = 2 ∨ (d = -6 ∧ p = 13) := by
  have hp : p.Prime := Fact.out
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso
    exact not_dvd_smooth2357 hp hp11 (dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide))
  · exfalso
    exact not_dvd_smooth2357 hp hp11 (dvd_of_fnsTraceCongruence_sq (q := 7) (K := smooth2357)
      (by norm_num) (by omega) heq htr freyTrace_sq_mem_7 (by decide))
  · -- d = -6: q = 17 gives {13, 17}, q = 23 gives {11, 13, 23}, intersection is {13}
    have h17 : p = 13 ∨ p = 17 := by
      by_cases hp17 : p = 17
      · exact Or.inr hp17
      · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 17) (K := smooth2357 * 13 ^ 2)
          (by norm_num) (Ne.symm hp17) heq htr freyTrace_sq_mem_17 (by decide)
        rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h0 | rfl
        · exact absurd h0 (not_dvd_smooth2357 hp hp11)
        · exact Or.inl rfl
    have h23 : p = 11 ∨ p = 13 ∨ p = 23 := by
      by_cases hp23 : p = 23
      · exact Or.inr (Or.inr hp23)
      · have hdvd := dvd_of_fnsTraceCongruence_sq (q := 23)
          (K := smooth2357 * 11 ^ 2 * 13 ^ 2)
          (by norm_num) (Ne.symm hp23) heq htr freyTrace_sq_mem_23 (by decide)
        rcases eq_of_dvd_mul_prime_sq hp (by norm_num) hdvd with h1 | rfl
        · rcases eq_of_dvd_mul_prime_sq hp (by norm_num) h1 with h0 | rfl
          · exact absurd h0 (not_dvd_smooth2357 hp hp11)
          · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    omega

/-- Concrete Legendre symbols `(-6 / 13) = -1` and `(-6 / 17) = -1` killing `(96a1, d = 6)` at its
two trace-surviving primes `13` and `17`. -/
theorem legendreSym_neg_six_13_and_17 :
    legendreSym 13 (-6) = -1 ∧ legendreSym 17 (-6) = -1 := by decide

end AuxPrimeInstances

private theorem legendreSym_three_one : @legendreSym 3 ⟨by norm_num⟩ 1 = 1 := by decide
private theorem legendreSym_three_two : @legendreSym 3 ⟨by norm_num⟩ 2 = -1 := by decide

/-- Mod-24 Legendre symbol values `(2 / p) = -1` and `(3 / p) = 1` for every prime
`p ≡ 13 (mod 24)`. -/
theorem legendreSym_two_and_three_of_mod24_eq_13 {p : ℕ} [Fact p.Prime] (hp24 : p % 24 = 13) :
    legendreSym p 2 = -1 ∧ legendreSym p 3 = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hp8 : ¬(p % 8 = 1 ∨ p % 8 = 7) := by omega
  have hp3_mod : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by omega
  have h2nsq : ¬IsSquare ((2 : ℤ) : ZMod p) := by
    simpa using (ZMod.exists_sq_eq_two_iff (p := p) hp2).not.mpr hp8
  have hleg2 : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff p).mpr h2nsq
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hrec := (legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hp4
    (by norm_num)).symm
  rw [legendreSym.mod 3 p, hp3_mod] at hrec
  exact ⟨hleg2, hrec.trans legendreSym_three_one⟩

/-- Mod-24 Legendre symbol values `(2 / p) = 1`, `(3 / p) = -1`, and `(-6 / p) = -1` for every
prime `p ≡ 17 (mod 24)`. -/
theorem legendreSym_two_and_three_of_mod24_eq_17 {p : ℕ} [Fact p.Prime] (hp24 : p % 24 = 17) :
    legendreSym p 2 = 1 ∧ legendreSym p 3 = -1 ∧ legendreSym p (-6) = -1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hp8 : p % 8 = 1 ∨ p % 8 = 7 := by omega
  have hp8_neg2 : p % 8 = 1 ∨ p % 8 = 3 := by omega
  have hp3_mod : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
  have h2sq : IsSquare ((2 : ℤ) : ZMod p) := by
    simpa using (ZMod.exists_sq_eq_two_iff (p := p) hp2).mpr hp8
  have h2ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0
    have : p ∣ 2 := Int.ofNat_dvd.mp hd
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hleg2 : legendreSym p 2 = 1 := (legendreSym.eq_one_iff p h2ne0).mpr h2sq
  have hm2sq : IsSquare ((-2 : ℤ) : ZMod p) := by
    simpa using (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mpr hp8_neg2
  have hm2ne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    simpa using neg_ne_zero.mpr h2ne0
  have hleg_neg2 : legendreSym p (-2) = 1 := (legendreSym.eq_one_iff p hm2ne0).mpr hm2sq
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hrec := (legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hp4
    (by norm_num)).symm
  rw [legendreSym.mod 3 p, hp3_mod] at hrec
  have hleg3 : legendreSym p 3 = -1 := hrec.trans legendreSym_three_two
  have hleg_neg6 : legendreSym p (-6) = -1 := by
    rw [show (-6 : ℤ) = (-2) * 3 by norm_num, legendreSym.mul, hleg_neg2, hleg3]
    norm_num
  exact ⟨hleg2, hleg3, hleg_neg6⟩

/-! ### 6. Statement (C): `3 ∣ c` forces `v₂(a) = 1 ∨ v₂(b) = 1`, closing `3 ∣ z` for `x^(3J) + y^(2K) = z^p` -/

/-- **General `(2, 3, p)` 3-divisibility obstruction (from `Known.FNS23pTables` alone, no traces
or symplectic criteria needed).** For every prime `p ≥ 11` and coprime nonzero integers `a, b, c`
with `a ^ 2 + b ^ 3 = c ^ p`, if `3 ∣ c`, then either `2 ∣ a ∧ ¬ 4 ∣ a` (`v₂(a) = 1`, line `i₂ = 3`)
or `2 ∣ b ∧ ¬ 4 ∣ b` (`v₂(b) = 1`, line `i₂ = 5`). -/
theorem fns_three_dvd_c_imp_v2_eq_one (hTab : Known.FNS23pTables) {p : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) {a b c : ℤ} (heq : a ^ 2 + b ^ 3 = c ^ p) (hne : a * b * c ≠ 0)
    (hgcd : Known.GcdOne a b c) (h3c : (3 : ℤ) ∣ c) :
    ((2 : ℤ) ∣ a ∧ ¬(4 : ℤ) ∣ a) ∨ ((2 : ℤ) ∣ b ∧ ¬(4 : ℤ) ∣ b) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, i₂, i₃, E, _hd, ht1, ht2, ht3, _htr⟩ := hTab p hp11 a b c heq hne hgcd
  have hi3 : i₃ = .l1 := by
    cases i₃ <;> simp only [fnsTable2Cond] at ht2
    · rfl
    all_goals exact absurd h3c ht2.1
  subst hi3
  cases i₂ <;> simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3
  · -- i₂ = .l3: a % 4 = 2
    simp only [fnsTable1Cond] at ht1
    have ha4 : a % 4 = 2 := ht1.2.1
    exact Or.inl ⟨by omega, by omega⟩
  · -- i₂ = .l5: b % 8 = 2
    simp only [fnsTable1Cond] at ht1
    have hb8 : b % 8 = 2 := ht1.2.2.1
    exact Or.inr ⟨by omega, by omega⟩

/-- **Statement (C) (general integer form, `2 ≤ J`, `2 ≤ K`).** Under `Known.FNS23pTables`
alone, for any `2 ≤ J`, `2 ≤ K`, prime `p ≥ 11`, and coprime nonzero integers `x, y, z` with
`x ^ (3 * J) + y ^ (2 * K) = z ^ p`, `3` does not divide `z`.
*(Literature note: even `J` is already covered in print by Bennett–Chen 2012 and
Bennett–Chen–Dahmen–Yazdani 2015, and `3 ∣ K` by Kraus's `(3j, 3k, n)` theorem; the new content is
**odd `J` with `3 ≤ J` and `¬ 3 ∣ K`**, stated explicitly in `threeJFour_statement_C_odd_J` below.)* -/
theorem threeJFour_statement_C_signed (hTab : Known.FNS23pTables) {J K p : ℕ}
    (hJ : 2 ≤ J) (hK : 2 ≤ K) (hp : p.Prime) (hp11 : 11 ≤ p)
    {x y z : ℤ} (heq : x ^ (3 * J) + y ^ (2 * K) = z ^ p)
    (hne : x * y * z ≠ 0) (hgcd : Known.GcdOne x y z) :
    ¬(3 : ℤ) ∣ z := by
  intro h3z
  have hx0 : x ≠ 0 := fun h => hne (by simp [h])
  have hy0 : y ≠ 0 := fun h => hne (by simp [h])
  have hz0 : z ≠ 0 := fun h => hne (by simp [h])
  have heq' : (y ^ K) ^ 2 + (x ^ J) ^ 3 = z ^ p := by
    have e1 : (y ^ K) ^ 2 = y ^ (2 * K) := by rw [← pow_mul, mul_comm]
    have e2 : (x ^ J) ^ 3 = x ^ (3 * J) := by rw [← pow_mul, mul_comm]
    linarith
  have hne' : y ^ K * (x ^ J) * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero K hy0) (pow_ne_zero J hx0)) hz0
  rcases fns_three_dvd_c_imp_v2_eq_one hTab hp hp11 heq' hne' (gcdOne_pow_swap hgcd) h3z with
    ⟨h2a, h4a⟩ | ⟨h2b, h4b⟩
  · exact not_two_dvd_and_not_four_dvd_pow hK h2a h4a
  · exact not_two_dvd_and_not_four_dvd_pow hJ h2b h4b

/-- **Statement (C) for odd `J` (`Odd J`, `3 ≤ J`, `2 ≤ K`, `¬ 3 ∣ K` new slice).**
For odd `J ≥ 3`, `K ≥ 2`, and prime `p ≥ 11`, no coprime nonzero integer solution of
`x ^ (3 * J) + y ^ (2 * K) = z ^ p` has `3 ∣ z`; and because both `3 * J` and `p` are odd, this
covers all six positive `GenFermat.IsPrimitiveSolution` arrangements of `(3 * J, 2 * K, p)` (tracking
whichever base carries exponent `p`). -/
theorem threeJFour_statement_C_odd_J (hTab : Known.FNS23pTables) {J K p : ℕ}
    (_hJodd : Odd J) (hJ3 : 3 ≤ J) (hK2 : 2 ≤ K) (hp : p.Prime) (hp11 : 11 ≤ p)
    {x y z : ℤ} (heq : x ^ (3 * J) + y ^ (2 * K) = z ^ p)
    (hne : x * y * z ≠ 0) (hgcd : Known.GcdOne x y z) :
    ¬(3 : ℤ) ∣ z :=
  threeJFour_statement_C_signed hTab (by omega) hK2 hp hp11 heq hne hgcd

/-- **Statement (C) for odd `J` in all six positive `IsPrimitiveSolution` exponent orders:**
whichever base carries the prime exponent `p ≥ 11` is not divisible by `3`. -/
theorem threeJFour_statement_C_odd_J_all_orders (hTab : Known.FNS23pTables) {J K p : ℕ}
    (hJodd : Odd J) (hJ3 : 3 ≤ J) (hK2 : 2 ≤ K) (hp : p.Prime) (hp11 : 11 ≤ p) (A B C : ℕ) :
    (IsPrimitiveSolution (3 * J) (2 * K) p A B C → ¬3 ∣ C) ∧
    (IsPrimitiveSolution (2 * K) (3 * J) p A B C → ¬3 ∣ C) ∧
    (IsPrimitiveSolution (3 * J) p (2 * K) A B C → ¬3 ∣ B) ∧
    (IsPrimitiveSolution p (3 * J) (2 * K) A B C → ¬3 ∣ A) ∧
    (IsPrimitiveSolution (2 * K) p (3 * J) A B C → ¬3 ∣ B) ∧
    (IsPrimitiveSolution p (2 * K) (3 * J) A B C → ¬3 ∣ A) := by
  have h3Jodd : Odd (3 * J) := Odd.mul (by decide) hJodd
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have h1 : ∀ A B C : ℕ, IsPrimitiveSolution (3 * J) (2 * K) p A B C → ¬3 ∣ C := by
    intro A B C hs h3
    have heq : (A : ℤ) ^ (3 * J) + (B : ℤ) ^ (2 * K) = (C : ℤ) ^ p := by exact_mod_cast hs.eq
    have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
    have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
    have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
    exact threeJFour_statement_C_odd_J hTab hJodd hJ3 hK2 hp hp11 heq
      (mul_ne_zero (mul_ne_zero hA.ne' hB.ne') hC.ne')
      (Known.GcdOne.of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hs.coprime_AB))
      (Int.natCast_dvd_natCast.mpr h3)
  have h2 : ∀ A B C : ℕ, IsPrimitiveSolution (3 * J) p (2 * K) A B C → ¬3 ∣ B := by
    intro A B C hs h3
    have heq0 : (A : ℤ) ^ (3 * J) + (B : ℤ) ^ p = (C : ℤ) ^ (2 * K) := by exact_mod_cast hs.eq
    have heq : (-(A : ℤ)) ^ (3 * J) + (C : ℤ) ^ (2 * K) = (B : ℤ) ^ p := by
      rw [h3Jodd.neg_pow]; linarith
    have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
    have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
    have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
    exact threeJFour_statement_C_odd_J hTab hJodd hJ3 hK2 hp hp11 heq
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA.ne') hC.ne') hB.ne')
      (Known.GcdOne.of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hs.coprime_AC).neg_left)
      (Int.natCast_dvd_natCast.mpr h3)
  have h3 : ∀ A B C : ℕ, IsPrimitiveSolution (2 * K) p (3 * J) A B C → ¬3 ∣ B := by
    intro A B C hs h3d
    have heq0 : (A : ℤ) ^ (2 * K) + (B : ℤ) ^ p = (C : ℤ) ^ (3 * J) := by exact_mod_cast hs.eq
    have heq : (-(C : ℤ)) ^ (3 * J) + (A : ℤ) ^ (2 * K) = (-(B : ℤ)) ^ p := by
      rw [h3Jodd.neg_pow, hpodd.neg_pow]; linarith
    have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
    have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
    have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
    exact threeJFour_statement_C_odd_J hTab hJodd hJ3 hK2 hp hp11 heq
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hC.ne') hA.ne') (neg_ne_zero.mpr hB.ne'))
      (Known.GcdOne.of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hs.coprime_AC.symm).neg_left)
      (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr h3d))
  exact ⟨h1 A B C, fun hs => h1 B A C hs.symm, h2 A B C, fun hs => h2 B A C hs.symm,
    h3 A B C, fun hs => h3 B A C hs.symm⟩

/-! ### 7. Statement (A) and Statement (B) for odd `J` in all six exponent orders -/

/-- **First half of Statement (A) Part (1) (from `Known.FNS23pTables` alone):** for every prime
`p ≥ 11` and coprime nonzero integers `x, y, z` with `x ^ 3 + y ^ 4 = z ^ p`, `z` is odd
(`¬ (2 : ℤ) ∣ z`). -/
theorem threeJFour_statement_A_not_two_dvd (hTab : Known.FNS23pTables) {p : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) {x y z : ℤ} (heq : x ^ 3 + y ^ 4 = z ^ p)
    (hne : x * y * z ≠ 0) (hgcd : Known.GcdOne x y z) :
    ¬(2 : ℤ) ∣ z := by
  intro h2z
  have : Fact p.Prime := ⟨hp⟩
  have hx0 : x ≠ 0 := fun h => hne (by simp [h])
  have hy0 : y ≠ 0 := fun h => hne (by simp [h])
  have hz0 : z ≠ 0 := fun h => hne (by simp [h])
  have heq' : (y ^ 2) ^ 2 + x ^ 3 = z ^ p := by linarith [show (y ^ 2) ^ 2 = y ^ 4 by ring]
  have hne' : y ^ 2 * x * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy0) hx0) hz0
  obtain ⟨d, i₂, i₃, E, _hd, ht1, _ht2, ht3, htr⟩ :=
    hTab p hp11 (y ^ 2) x z heq' hne' (gcdOne_sq_swap hgcd)
  have hi2 : i₂ = .l1 := by
    cases i₂ <;> simp only [fnsTable1Cond] at ht1
    · rfl
    all_goals exact absurd h2z ht1.1
  subst hi2
  have hE : E = .c54a1 := by
    cases i₃ <;> simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> exact ht3.symm
  subst hE
  simp only [fnsTable1Cond] at ht1
  have hy4 : y ^ 2 % 4 ≠ 3 := by rcases sq_emod_four_eq_zero_or_one y with h | h <;> omega
  have hd13 : d = 1 ∨ d = -3 := by
    rcases ht1.2.2 with ⟨_, hd'⟩ | ⟨h3, _⟩
    · exact hd'
    · exact absurd h3 hy4
  exact kill_trace_c54a1 hp11 heq' hd13 htr

/-- **Full Statement (A) Part (1) (from `Known.FNS23pTablesAndSymplectic`, with ZERO Cartan/CM
dependence):** for every prime `p ≥ 11` and coprime nonzero integers `x, y, z` with
`x ^ 3 + y ^ 4 = z ^ p`, `¬ (2 : ℤ) ∣ z`, `¬ (3 : ℤ) ∣ z`, and `Int.gcd z 6 = 1`. -/
theorem threeJFour_statement_A_coprime_six (hFNS : Known.FNS23pTablesAndSymplectic) {p : ℕ}
    (hp : p.Prime) (hp11 : 11 ≤ p) {x y z : ℤ} (heq : x ^ 3 + y ^ 4 = z ^ p)
    (hne : x * y * z ≠ 0) (hgcd : Known.GcdOne x y z) :
    ¬(2 : ℤ) ∣ z ∧ ¬(3 : ℤ) ∣ z ∧ Int.gcd z 6 = 1 := by
  have hnot2 : ¬(2 : ℤ) ∣ z :=
    threeJFour_statement_A_not_two_dvd hFNS.toTables hp hp11 heq hne hgcd
  have hnot3 : ¬(3 : ℤ) ∣ z := by
    intro h3z
    have : Fact p.Prime := ⟨hp⟩
    have hx0 : x ≠ 0 := fun h => hne (by simp [h])
    have hy0 : y ≠ 0 := fun h => hne (by simp [h])
    have hz0 : z ≠ 0 := fun h => hne (by simp [h])
    have heq' : (y ^ 2) ^ 2 + x ^ 3 = z ^ p := by linarith [show (y ^ 2) ^ 2 = y ^ 4 by ring]
    have hne' : y ^ 2 * x * z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy0) hx0) hz0
    obtain ⟨d, i₂, i₃, E, s, _hd, _hs, ht1, ht2, ht3, htr, hsym2, hsym3⟩ :=
      hFNS p hp11 (y ^ 2) x z heq' hne' (gcdOne_sq_swap hgcd)
    have hi3 : i₃ = .l1 := by
      cases i₃ <;> simp only [fnsTable2Cond] at ht2
      · rfl
      all_goals exact absurd h3z ht2.1
    subst hi3
    have hy4 : y ^ 2 % 4 ≠ 2 := by rcases sq_emod_four_eq_zero_or_one y with h | h <;> omega
    have hi2_E : i₂ = .l5 ∧ E = .c96a1 := by
      cases i₂ <;> simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3
      · simp only [fnsTable1Cond] at ht1
        exact absurd ht1.2.1 hy4
      · exact ⟨rfl, ht3.symm⟩
    rcases hi2_E with ⟨rfl, rfl⟩
    simp only [fnsTable1Cond, fnsTable2Cond] at ht1 ht2
    have hy9 : y ^ 2 % 9 ≠ 8 := by rcases sq_emod_nine y with h | h | h | h <;> omega
    have hd6 : d = -6 ∨ d = 6 := by
      rcases ht2.2.2 with ⟨_, hd'⟩ | ⟨h8, _⟩
      · have hd2 := ht1.2.2.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd2
        omega
      · exact absurd h8 hy9
    obtain ⟨rfl, hp13_or_17⟩ := kill_trace_c96a1 hp11 heq' hd6 htr
    simp only [fnsSymp2, reduceCtorEq, false_and, ↓reduceIte, fnsSymp3] at hsym2 hsym3
    have hs_eq : (1 : ℤ) = legendreSym p (-6) := hsym2.symm.trans hsym3
    rcases hp13_or_17 with rfl | rfl
    · rw [legendreSym_neg_six_13_and_17.1] at hs_eq; norm_num at hs_eq
    · rw [legendreSym_neg_six_13_and_17.2] at hs_eq; norm_num at hs_eq
  have hgcd6 : Int.gcd z 6 = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro ℓ hℓ hℓd
    have hℓZ : (ℓ : ℤ) ∣ (Int.gcd z 6 : ℤ) := Int.natCast_dvd_natCast.mpr hℓd
    have hℓz : (ℓ : ℤ) ∣ z := hℓZ.trans (Int.gcd_dvd_left z 6)
    have hℓ6 : ℓ ∣ 6 := Int.ofNat_dvd.mp (hℓZ.trans (Int.gcd_dvd_right z 6))
    have hle : ℓ ≤ 6 := Nat.le_of_dvd (by norm_num) hℓ6
    have hge : 2 ≤ ℓ := hℓ.two_le
    interval_cases ℓ
    · exact hnot2 hℓz
    · exact hnot3 hℓz
    · norm_num at hℓ
    · norm_num at hℓ6
    · norm_num at hℓ
  exact ⟨hnot2, hnot3, hgcd6⟩

/-- **Statement (A) (`threeJFour_statement_A`).** Let `p ≥ 11` be prime and `(x, y, z)` a coprime
nonzero integer solution of `x ^ 3 + y ^ 4 = z ^ p`. Under `Known.FNS23pTablesAndSymplectic` and
`Known.FNS23pSplitCartanCM`:
1. `¬ (2 : ℤ) ∣ z`, `¬ (3 : ℤ) ∣ z`, and `Int.gcd z 6 = 1`;
2. If `p % 24 = 17`, then `(8 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ∧ ¬ (2 : ℤ) ∣ y`;
3. If `p % 24 = 13` and `37 ≤ p`, then `(2 : ℤ) ∣ x ∧ ¬ (4 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ∧ ¬ (2 : ℤ) ∣ y`. -/
theorem threeJFour_statement_A (hFNS : Known.FNS23pTablesAndSymplectic)
    (hCM : Known.FNS23pSplitCartanCM) {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {x y z : ℤ} (heq : x ^ 3 + y ^ 4 = z ^ p) (hne : x * y * z ≠ 0)
    (hgcd : Known.GcdOne x y z) :
    (¬(2 : ℤ) ∣ z ∧ ¬(3 : ℤ) ∣ z ∧ Int.gcd z 6 = 1) ∧
    (p % 24 = 17 → (8 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ∧ ¬(2 : ℤ) ∣ y) ∧
    (p % 24 = 13 → 37 ≤ p → (2 : ℤ) ∣ x ∧ ¬(4 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ∧ ¬(2 : ℤ) ∣ y) := by
  have hpart1 := threeJFour_statement_A_coprime_six hFNS hp hp11 heq hne hgcd
  obtain ⟨hnot2, hnot3, hgcd6⟩ := hpart1
  have : Fact p.Prime := ⟨hp⟩
  have hx0 : x ≠ 0 := fun h => hne (by simp [h])
  have hy0 : y ≠ 0 := fun h => hne (by simp [h])
  have hz0 : z ≠ 0 := fun h => hne (by simp [h])
  have heq' : (y ^ 2) ^ 2 + x ^ 3 = z ^ p := by linarith [show (y ^ 2) ^ 2 = y ^ 4 by ring]
  have hne' : y ^ 2 * x * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy0) hx0) hz0
  have hgcd' : Known.GcdOne (y ^ 2) x z := gcdOne_sq_swap hgcd
  have hy4_ne2 : y ^ 2 % 4 ≠ 2 := by rcases sq_emod_four_eq_zero_or_one y with h | h <;> omega
  have hy9_ne36 : y ^ 2 % 9 ≠ 3 ∧ y ^ 2 % 9 ≠ 6 := by
    rcases sq_emod_nine y with h | h | h | h <;> omega
  refine ⟨⟨hnot2, hnot3, hgcd6⟩, ?_, ?_⟩
  · -- Part (2): p % 24 = 17
    intro hp24
    have hp17 : 17 ≤ p := by omega
    obtain ⟨hleg2, hleg3, _⟩ := legendreSym_two_and_three_of_mod24_eq_17 (p := p) hp24
    obtain ⟨d, i₂, i₃, E, s, hd, _hs, ht1, ht2, ht3, htr, hsym2, hsym3⟩ :=
      hFNS p hp11 (y ^ 2) x z heq' hne' hgcd'
    -- Rule out i₂ = .l1 (2 ∣ z) and i₂ = .l3 (y^2 % 4 = 2), and i₃ ∈ {.l1, .l3, .l4}
    have hi2_ne1 : i₂ ≠ .l1 := by rintro rfl; exact hnot2 ht1.1
    have hi2_ne3 : i₂ ≠ .l3 := by rintro rfl; exact hy4_ne2 ht1.2.1
    have hi3_ne1 : i₃ ≠ .l1 := by rintro rfl; exact hnot3 ht2.1
    have hi3_ne3 : i₃ ≠ .l3 := by
      rintro rfl; simp only [fnsTable2Cond] at ht2
      rcases ht2.2.1 with h | h <;> [exact hy9_ne36.1 h; exact hy9_ne36.2 h]
    have hi3_ne4 : i₃ ≠ .l4 := by
      rintro rfl; simp only [fnsTable2Cond] at ht2
      rcases ht2.2.1 with h | h <;> [exact hy9_ne36.1 h; exact hy9_ne36.2 h]
    -- Case-split on the curve E via Table 3
    cases E with
    | c27a1 =>
      -- Table 3 forces i₂ = .l4 and i₃ = .l5 (since i₃ ≠ .l3)
      have hi24 : i₂ = .l4 ∧ i₃ = .l5 := by
        cases i₂ <;> cases i₃ <;>
          simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;>
          tauto
      rcases hi24 with ⟨rfl, rfl⟩
      simp only [fnsTable1Cond, fnsTable2Cond] at ht1 ht2
      have hx8 : (8 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero ht1.2.1
      have hx3 : (3 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero ht2.2.2.1
      have hy_odd : ¬(2 : ℤ) ∣ y := by
        rcases ht1.2.2 with ⟨hy1, _⟩ | ⟨hy3, _⟩
        · exact (sq_emod_four_iff y).2.mp hy1
        · rcases sq_emod_four_eq_zero_or_one y with h | h <;> omega
      exact ⟨hx8, hx3, hy_odd⟩
    | c54a1 =>
      exfalso
      cases i₂ <;> cases i₃ <;>
        simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
    | c96a1 =>
      exfalso
      cases i₂ <;> cases i₃ <;>
        simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
    | c288a1 =>
      -- Killed by FNS23pSplitCartanCM part 2 since p % 4 = 1 and p ≥ 17 ≥ 13
      exfalso
      have hi3_268 : i₃ = .l2 ∨ i₃ = .l6 ∨ i₃ = .l8 := by
        cases i₂ <;> cases i₃ <;>
          simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
      have hcond288 :
          ((y ^ 2) % 9 = 0 ∧ (x % 3 = 1 ∨ x % 3 = 2)) ∨
            (((y ^ 2) % 9 = 4 ∨ (y ^ 2) % 9 = 5) ∧ x % 3 = 0) ∨
            (((y ^ 2) % 9 = 2 ∨ (y ^ 2) % 9 = 7) ∧ x % 3 = 1) := by
        rcases hi3_268 with rfl | rfl | rfl <;> simp only [fnsTable2Cond] at ht2
        · exact Or.inl ⟨ht2.2.1, ht2.2.2.1⟩
        · exact Or.inr (Or.inl ⟨ht2.2.1, ht2.2.2.1⟩)
        · exact Or.inr (Or.inr ⟨ht2.2.1, ht2.2.2.1⟩)
      have hm := hCM.2 p hp (by omega) (by omega) (y ^ 2) x z heq' hgcd' hnot3 hcond288
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨hy2_0, _, _⟩ | ⟨hy2_0, _, _⟩ <;> exact pow_ne_zero 2 hy0 hy2_0
    | c864a1 =>
      exfalso
      have hd_m3 : d = -3 := by
        rcases kill_trace_c864a1 hp11 heq' hd htr with rfl | rfl | ⟨_, rfl⟩ <;> omega
      subst hd_m3
      simp only [fnsSymp2, hleg2, ite_self, fnsSymp3, show (3 : ℤ) ∣ (-3 : ℤ) by norm_num,
        ↓reduceIte, hleg3] at hsym2 hsym3
      omega
    | c864b1 =>
      exfalso
      have hd_m6 : d = -6 := by
        rcases kill_trace_c864b1 hp11 heq' hd htr with rfl | rfl <;> omega
      subst hd_m6
      simp only [fnsSymp2, hleg2, ite_self, fnsSymp3, show (3 : ℤ) ∣ (-6 : ℤ) by norm_num,
        ↓reduceIte, hleg3] at hsym2 hsym3
      omega
    | c864c1 =>
      exfalso
      have hi25 : i₂ = .l5 := by
        cases i₂ <;> cases i₃ <;>
          simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
      subst hi25
      simp only [fnsTable1Cond] at ht1
      have hd_2 : d = 2 := by
        rcases kill_trace_c864c1 hp11 heq' ht1.2.2.2 htr with rfl | ⟨_, rfl⟩ <;> omega
      subst hd_2
      simp only [fnsSymp2, fnsSymp3, reduceCtorEq, not_false_eq_true, false_and, ↓reduceIte,
        show ¬(3 : ℤ) ∣ (2 : ℤ) by norm_num, hleg3] at hsym2 hsym3
      omega
  · -- Part (3): p % 24 = 13 and 37 ≤ p
    intro hp24 hp37
    obtain ⟨hleg2, hleg3⟩ := legendreSym_two_and_three_of_mod24_eq_13 (p := p) hp24
    obtain ⟨d, i₂, i₃, E, s, hd, _hs, ht1, ht2, ht3, htr, hsym2, hsym3⟩ :=
      hFNS p hp11 (y ^ 2) x z heq' hne' hgcd'
    have hi2_ne1 : i₂ ≠ .l1 := by rintro rfl; exact hnot2 ht1.1
    have hi2_ne3 : i₂ ≠ .l3 := by rintro rfl; exact hy4_ne2 ht1.2.1
    have hi3_ne1 : i₃ ≠ .l1 := by rintro rfl; exact hnot3 ht2.1
    have hi3_ne3 : i₃ ≠ .l3 := by
      rintro rfl; simp only [fnsTable2Cond] at ht2
      rcases ht2.2.1 with h | h <;> [exact hy9_ne36.1 h; exact hy9_ne36.2 h]
    have hi3_ne4 : i₃ ≠ .l4 := by
      rintro rfl; simp only [fnsTable2Cond] at ht2
      rcases ht2.2.1 with h | h <;> [exact hy9_ne36.1 h; exact hy9_ne36.2 h]
    cases E with
    | c27a1 =>
      -- Killed by FNS23pSplitCartanCM part 1 since p % 3 = 1 and p ≥ 37 ≥ 13
      exfalso
      have hi24 : i₂ = .l4 := by
        cases i₂ <;> cases i₃ <;>
          simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
      subst hi24
      simp only [fnsTable1Cond] at ht1
      have hx8 : (8 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero ht1.2.1
      have hm := hCM.1 p hp (by omega) (by omega) (y ^ 2) x z heq' hgcd' hnot2 hx8
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨_, hx_0, _⟩ | ⟨_, hx_0, _⟩ <;> exact hx0 hx_0
    | c54a1 =>
      exfalso
      cases i₂ <;> cases i₃ <;>
        simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
    | c96a1 =>
      exfalso
      cases i₂ <;> cases i₃ <;>
        simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
    | c288a1 =>
      -- Killed by FNS23pSplitCartanCM part 2 since p % 4 = 1 and p ≥ 37 ≥ 13
      exfalso
      have hi3_268 : i₃ = .l2 ∨ i₃ = .l6 ∨ i₃ = .l8 := by
        cases i₂ <;> cases i₃ <;>
          simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
      have hcond288 :
          ((y ^ 2) % 9 = 0 ∧ (x % 3 = 1 ∨ x % 3 = 2)) ∨
            (((y ^ 2) % 9 = 4 ∨ (y ^ 2) % 9 = 5) ∧ x % 3 = 0) ∨
            (((y ^ 2) % 9 = 2 ∨ (y ^ 2) % 9 = 7) ∧ x % 3 = 1) := by
        rcases hi3_268 with rfl | rfl | rfl <;> simp only [fnsTable2Cond] at ht2
        · exact Or.inl ⟨ht2.2.1, ht2.2.2.1⟩
        · exact Or.inr (Or.inl ⟨ht2.2.1, ht2.2.2.1⟩)
        · exact Or.inr (Or.inr ⟨ht2.2.1, ht2.2.2.1⟩)
      have hm := hCM.2 p hp (by omega) (by omega) (y ^ 2) x z heq' hgcd' hnot3 hcond288
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨hy2_0, _, _⟩ | ⟨hy2_0, _, _⟩ <;> exact pow_ne_zero 2 hy0 hy2_0
    | c864a1 =>
      -- Trace sieve leaves only d = -3 (since p ≥ 37); d = -3 has ¬ 2 ∣ (-3), so on both i₂ = .l2
      -- and i₂ = .l6 we get s = legendreSym p 2 = -1, while at 3 we get s = legendreSym p 3 = 1!
      exfalso
      have hd_m3 : d = -3 := by
        rcases kill_trace_c864a1 hp11 heq' hd htr with rfl | rfl | ⟨_, rfl⟩ <;> omega
      subst hd_m3
      have hi2_26 : i₂ = .l2 ∨ i₂ = .l6 := by
        cases i₂ <;> cases i₃ <;>
          simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
      rcases hi2_26 with rfl | rfl
      · simp only [fnsSymp2, fnsSymp3, reduceCtorEq, not_false_eq_true, true_and, false_or,
          ↓reduceIte, show ¬(2 : ℤ) ∣ (-3 : ℤ) by norm_num,
          show (3 : ℤ) ∣ (-3 : ℤ) by norm_num, hleg2, hleg3] at hsym2 hsym3
        omega
      · simp only [fnsSymp2, fnsSymp3, true_or, ↓reduceIte,
          show (3 : ℤ) ∣ (-3 : ℤ) by norm_num, hleg2, hleg3] at hsym2 hsym3
        omega
    | c864b1 =>
      -- Trace sieve leaves only d = -6; on i₂ = .l2, 2 ∣ (-6) gives s = (2/p) = -1 vs s = (3/p) = 1!
      -- So ONLY i₂ = .l6 (and i₃ = .l5) survives, giving x % 8 = 6, 3 ∣ x, and y odd!
      have hd_m6 : d = -6 := by
        rcases kill_trace_c864b1 hp11 heq' hd htr with rfl | rfl <;> omega
      subst hd_m6
      have hi23 : (i₂ = .l2 ∨ i₂ = .l6) ∧ i₃ = .l5 := by
        cases i₂ <;> cases i₃ <;>
          simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
      rcases hi23 with ⟨hi2_26, rfl⟩
      rcases hi2_26 with rfl | rfl
      · exfalso
        simp only [fnsSymp2, true_and, show (2 : ℤ) ∣ (-6 : ℤ) by norm_num, ↓reduceIte, hleg2,
          fnsSymp3, show (3 : ℤ) ∣ (-6 : ℤ) by norm_num, hleg3] at hsym2 hsym3
        omega
      · simp only [fnsTable1Cond, fnsTable2Cond] at ht1 ht2
        have hx24 := two_dvd_and_not_four_dvd_of_emod_eight (Or.inr ht1.2.2.1)
        have hx3 : (3 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero ht2.2.2.1
        have hy_odd : ¬(2 : ℤ) ∣ y := by
          rcases ht1.2.1 with hy1 | hy3
          · exact (sq_emod_four_iff y).2.mp hy1
          · rcases sq_emod_four_eq_zero_or_one y with h | h <;> omega
        exact ⟨hx24.1, hx24.2, hx3, hy_odd⟩
    | c864c1 =>
      -- Surviving ghost (864c1, d = 2) on (i₂ = .l5, i₃ = .l5): gives x % 8 = 2, 3 ∣ x, and y odd!
      have hi25 : i₂ = .l5 ∧ i₃ = .l5 := by
        cases i₂ <;> cases i₃ <;>
          simp only [fnsTable3, Option.some.injEq, reduceCtorEq] at ht3 <;> tauto
      rcases hi25 with ⟨rfl, rfl⟩
      simp only [fnsTable1Cond, fnsTable2Cond] at ht1 ht2
      have hx24 := two_dvd_and_not_four_dvd_of_emod_eight (Or.inl ht1.2.2.1)
      have hx3 : (3 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero ht2.2.2.1
      have hy_odd : ¬(2 : ℤ) ∣ y := by
        rcases ht1.2.1 with hy1 | hy3
        · exact (sq_emod_four_iff y).2.mp hy1
        · rcases sq_emod_four_eq_zero_or_one y with h | h <;> omega
      exact ⟨hx24.1, hx24.2, hx3, hy_odd⟩

/-- **Statement (B) (general integer corollary for `2 ≤ J`).** For any `2 ≤ J`, prime `p ≥ 37`
with `p % 24 = 13`, and coprime integers `x, y, z` with `x ^ (3 * J) + y ^ 4 = z ^ p`, we have
`x * y * z = 0`.
*(Literature note: even `J` was already proved in print by Bennett–Chen 2012 and
Bennett–Chen–Dahmen–Yazdani 2015; **`Odd J` with `3 ≤ J` is the new result**, stated in
`threeJFour_odd_J_signed` and the six `IsPrimitiveSolution` theorems below.)* -/
theorem threeJFour_ge_two_J_signed (hFNS : Known.FNS23pTablesAndSymplectic)
    (hCM : Known.FNS23pSplitCartanCM) {J p : ℕ} (hJ2 : 2 ≤ J)
    (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    {x y z : ℤ} (heq : x ^ (3 * J) + y ^ 4 = z ^ p) (hgcd : Known.GcdOne x y z) :
    x * y * z = 0 := by
  by_contra hne
  have hx0 : x ≠ 0 := fun h => hne (by simp [h])
  have hy0 : y ≠ 0 := fun h => hne (by simp [h])
  have hz0 : z ≠ 0 := fun h => hne (by simp [h])
  have heq' : (x ^ J) ^ 3 + y ^ 4 = z ^ p := by
    have e1 : (x ^ J) ^ 3 = x ^ (3 * J) := by rw [← pow_mul, mul_comm]
    linarith
  have hne' : x ^ J * y * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero J hx0) hy0) hz0
  have hgcd' : Known.GcdOne (x ^ J) y z := gcdOne_pow_left hgcd
  obtain ⟨_, _, h13⟩ := threeJFour_statement_A hFNS hCM hp (by omega) heq' hne' hgcd'
  obtain ⟨h2, h4, _, _⟩ := h13 hp24 hp37
  exact not_two_dvd_and_not_four_dvd_pow hJ2 h2 h4

/-- **Statement (B) for odd `J` (signed integer form, the new result).** For odd `J ≥ 3` and
prime `p ≥ 37` with `p % 24 = 13`, `x ^ (3 * J) + y ^ 4 = z ^ p` in coprime integers forces
`x * y * z = 0`. -/
theorem threeJFour_odd_J_signed (hFNS : Known.FNS23pTablesAndSymplectic)
    (hCM : Known.FNS23pSplitCartanCM) {J p : ℕ} (_hJodd : Odd J) (hJ3 : 3 ≤ J)
    (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    {x y z : ℤ} (heq : x ^ (3 * J) + y ^ 4 = z ^ p) (hgcd : Known.GcdOne x y z) :
    x * y * z = 0 :=
  threeJFour_ge_two_J_signed hFNS hCM (by omega) hp hp37 hp24 heq hgcd

/-- **Order 1 of 6 (`(3 * J, 4; p)`):** no primitive solution to `A ^ (3 * J) + B ^ 4 = C ^ p` for
`Odd J`, `3 ≤ J`, `p.Prime`, `37 ≤ p`, `p % 24 = 13`. -/
theorem not_isPrimitiveSolution_threeMulOdd_four_p
    (hFNS : Known.FNS23pTablesAndSymplectic) (hCM : Known.FNS23pSplitCartanCM)
    {J p : ℕ} (hJodd : Odd J) (hJ3 : 3 ≤ J) (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    (A B C : ℕ) :
    ¬IsPrimitiveSolution (3 * J) 4 p A B C := by
  intro hs
  have heq : (A : ℤ) ^ (3 * J) + (B : ℤ) ^ 4 = (C : ℤ) ^ p := by exact_mod_cast hs.eq
  have hgcd : Known.GcdOne (A : ℤ) (B : ℤ) (C : ℤ) :=
    Known.GcdOne.of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hs.coprime_AB)
  have h0 := threeJFour_odd_J_signed hFNS hCM hJodd hJ3 hp hp37 hp24 heq hgcd
  have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
  have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
  have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
  exact mul_ne_zero (mul_ne_zero hA.ne' hB.ne') hC.ne' h0

/-- **Order 2 of 6 (`(4, 3 * J; p)`):** no primitive solution to `A ^ 4 + B ^ (3 * J) = C ^ p` for
`Odd J`, `3 ≤ J`, `p.Prime`, `37 ≤ p`, `p % 24 = 13`. -/
theorem not_isPrimitiveSolution_four_threeMulOdd_p
    (hFNS : Known.FNS23pTablesAndSymplectic) (hCM : Known.FNS23pSplitCartanCM)
    {J p : ℕ} (hJodd : Odd J) (hJ3 : 3 ≤ J) (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    (A B C : ℕ) :
    ¬IsPrimitiveSolution 4 (3 * J) p A B C :=
  fun hs => not_isPrimitiveSolution_threeMulOdd_four_p hFNS hCM hJodd hJ3 hp hp37 hp24 B A C hs.symm

/-- **Order 3 of 6 (`(3 * J, p; 4)`):** no primitive solution to `A ^ (3 * J) + B ^ p = C ^ 4` for
`Odd J`, `3 ≤ J`, `p.Prime`, `37 ≤ p`, `p % 24 = 13`, via `(-A) ^ (3 * J) + C ^ 4 = B ^ p`. -/
theorem not_isPrimitiveSolution_threeMulOdd_p_four
    (hFNS : Known.FNS23pTablesAndSymplectic) (hCM : Known.FNS23pSplitCartanCM)
    {J p : ℕ} (hJodd : Odd J) (hJ3 : 3 ≤ J) (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    (A B C : ℕ) :
    ¬IsPrimitiveSolution (3 * J) p 4 A B C := by
  intro hs
  have h3Jodd : Odd (3 * J) := Odd.mul (by decide) hJodd
  have heq0 : (A : ℤ) ^ (3 * J) + (B : ℤ) ^ p = (C : ℤ) ^ 4 := by exact_mod_cast hs.eq
  have heq : (-(A : ℤ)) ^ (3 * J) + (C : ℤ) ^ 4 = (B : ℤ) ^ p := by
    rw [h3Jodd.neg_pow]; linarith
  have hgcd : Known.GcdOne (-(A : ℤ)) (C : ℤ) (B : ℤ) :=
    Known.GcdOne.of_isCoprime _ ((Nat.isCoprime_iff_coprime.mpr hs.coprime_AC).neg_left)
  have h0 := threeJFour_odd_J_signed hFNS hCM hJodd hJ3 hp hp37 hp24 heq hgcd
  have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
  have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
  have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA.ne') hC.ne') hB.ne' h0

/-- **Order 4 of 6 (`(p, 3 * J; 4)`):** no primitive solution to `A ^ p + B ^ (3 * J) = C ^ 4` for
`Odd J`, `3 ≤ J`, `p.Prime`, `37 ≤ p`, `p % 24 = 13`. -/
theorem not_isPrimitiveSolution_p_threeMulOdd_four
    (hFNS : Known.FNS23pTablesAndSymplectic) (hCM : Known.FNS23pSplitCartanCM)
    {J p : ℕ} (hJodd : Odd J) (hJ3 : 3 ≤ J) (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    (A B C : ℕ) :
    ¬IsPrimitiveSolution p (3 * J) 4 A B C :=
  fun hs => not_isPrimitiveSolution_threeMulOdd_p_four hFNS hCM hJodd hJ3 hp hp37 hp24 B A C hs.symm

/-- **Order 5 of 6 (`(4, p; 3 * J)`):** no primitive solution to `A ^ 4 + B ^ p = C ^ (3 * J)` for
`Odd J`, `3 ≤ J`, `p.Prime`, `37 ≤ p`, `p % 24 = 13`, via `(-C) ^ (3 * J) + A ^ 4 = (-B) ^ p`
(using that both `3 * J` and `p` are odd!). -/
theorem not_isPrimitiveSolution_four_p_threeMulOdd
    (hFNS : Known.FNS23pTablesAndSymplectic) (hCM : Known.FNS23pSplitCartanCM)
    {J p : ℕ} (hJodd : Odd J) (hJ3 : 3 ≤ J) (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    (A B C : ℕ) :
    ¬IsPrimitiveSolution 4 p (3 * J) A B C := by
  intro hs
  have h3Jodd : Odd (3 * J) := Odd.mul (by decide) hJodd
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have heq0 : (A : ℤ) ^ 4 + (B : ℤ) ^ p = (C : ℤ) ^ (3 * J) := by exact_mod_cast hs.eq
  have heq : (-(C : ℤ)) ^ (3 * J) + (A : ℤ) ^ 4 = (-(B : ℤ)) ^ p := by
    rw [h3Jodd.neg_pow, hpodd.neg_pow]; linarith
  have hgcd : Known.GcdOne (-(C : ℤ)) (A : ℤ) (-(B : ℤ)) :=
    Known.GcdOne.of_isCoprime _ ((Nat.isCoprime_iff_coprime.mpr hs.coprime_AC.symm).neg_left)
  have h0 := threeJFour_odd_J_signed hFNS hCM hJodd hJ3 hp hp37 hp24 heq hgcd
  have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
  have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
  have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hC.ne') hA.ne') (neg_ne_zero.mpr hB.ne') h0

/-- **Order 6 of 6 (`(p, 4; 3 * J)`):** no primitive solution to `A ^ p + B ^ 4 = C ^ (3 * J)` for
`Odd J`, `3 ≤ J`, `p.Prime`, `37 ≤ p`, `p % 24 = 13`. -/
theorem not_isPrimitiveSolution_p_four_threeMulOdd
    (hFNS : Known.FNS23pTablesAndSymplectic) (hCM : Known.FNS23pSplitCartanCM)
    {J p : ℕ} (hJodd : Odd J) (hJ3 : 3 ≤ J) (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    (A B C : ℕ) :
    ¬IsPrimitiveSolution p 4 (3 * J) A B C :=
  fun hs => not_isPrimitiveSolution_four_p_threeMulOdd hFNS hCM hJodd hJ3 hp hp37 hp24 B A C hs.symm

/-- **Unified `IsRearrangement` theorem for `(3 * J, 4, p)` (`Odd J`, `3 ≤ J`).** -/
theorem not_isPrimitiveSolution_of_isRearrangement_threeMulOdd_four_p
    (hFNS : Known.FNS23pTablesAndSymplectic) (hCM : Known.FNS23pSplitCartanCM)
    {J p x y z A B C : ℕ} (hJodd : Odd J) (hJ3 : 3 ≤ J)
    (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    (hperm : IsRearrangement x y z (3 * J) 4 p) :
    ¬IsPrimitiveSolution x y z A B C := by
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact not_isPrimitiveSolution_threeMulOdd_four_p hFNS hCM hJodd hJ3 hp hp37 hp24 A B C
  · exact not_isPrimitiveSolution_threeMulOdd_p_four hFNS hCM hJodd hJ3 hp hp37 hp24 A B C
  · exact not_isPrimitiveSolution_four_threeMulOdd_p hFNS hCM hJodd hJ3 hp hp37 hp24 A B C
  · exact not_isPrimitiveSolution_four_p_threeMulOdd hFNS hCM hJodd hJ3 hp hp37 hp24 A B C
  · exact not_isPrimitiveSolution_p_threeMulOdd_four hFNS hCM hJodd hJ3 hp hp37 hp24 A B C
  · exact not_isPrimitiveSolution_p_four_threeMulOdd hFNS hCM hJodd hJ3 hp hp37 hp24 A B C

private theorem isRearrangement_of_list_perm {x y z a b c : ℕ}
    (h : List.Perm [x, y, z] [a, b, c]) : IsRearrangement x y z a b c := by
  unfold IsRearrangement
  have hx : x ∈ [a, b, c] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h2 : List.Perm [y, z] [b, c] := (List.perm_cons x).mp h
    have hy : y ∈ [b, c] := h2.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, (List.cons.inj (List.perm_singleton.mp ((List.perm_cons y).mp h2))).1⟩
    · have h3 : List.Perm [y, z] [y, b] := h2.trans (List.Perm.swap y b [])
      exact Or.inr (Or.inl ⟨rfl, rfl,
        (List.cons.inj (List.perm_singleton.mp ((List.perm_cons y).mp h3))).1⟩)
  · have h1 : List.Perm [x, y, z] [x, a, c] := h.trans (List.Perm.swap x a [c])
    have h2 : List.Perm [y, z] [a, c] := (List.perm_cons x).mp h1
    have hy : y ∈ [a, c] := h2.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
        (List.cons.inj (List.perm_singleton.mp ((List.perm_cons y).mp h2))).1⟩))
    · have h3 : List.Perm [y, z] [y, a] := h2.trans (List.Perm.swap y a [])
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
        (List.cons.inj (List.perm_singleton.mp ((List.perm_cons y).mp h3))).1⟩)))
  · have h1 : List.Perm [x, y, z] [x, a, b] :=
      (h.trans (List.Perm.cons a (List.Perm.swap x b []))).trans (List.Perm.swap x a [b])
    have h2 : List.Perm [y, z] [a, b] := (List.perm_cons x).mp h1
    have hy : y ∈ [a, b] := h2.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
        (List.cons.inj (List.perm_singleton.mp ((List.perm_cons y).mp h2))).1⟩))))
    · have h3 : List.Perm [y, z] [y, a] := h2.trans (List.Perm.swap y a [])
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl,
        (List.cons.inj (List.perm_singleton.mp ((List.perm_cons y).mp h3))).1⟩))))

/-- **Unified `Multiset` permutation theorem for `(3 * J, 4, p)` (`Odd J`, `3 ≤ J`).** -/
theorem not_isPrimitiveSolution_of_multiset_threeMulOdd_four_p
    (hFNS : Known.FNS23pTablesAndSymplectic) (hCM : Known.FNS23pSplitCartanCM)
    {J p : ℕ} (hJodd : Odd J) (hJ3 : 3 ≤ J)
    (hp : p.Prime) (hp37 : 37 ≤ p) (hp24 : p % 24 = 13)
    (A B C x y z : ℕ)
    (hperm : Multiset.ofList [x, y, z] = Multiset.ofList [3 * J, 4, p]) :
    ¬IsPrimitiveSolution x y z A B C :=
  not_isPrimitiveSolution_of_isRearrangement_threeMulOdd_four_p
    hFNS hCM hJodd hJ3 hp hp37 hp24
    (isRearrangement_of_list_perm (Multiset.coe_eq_coe.mp hperm))

/-!
### 8. The `(3, 4, p)` divisibility statement as a corollary of Statement (A) (`p ≥ 5` prime and `n ≥ 3` composite)
-/

/-- **The `(3, 4, p)` divisibility statement for primes `p ≥ 11` (`gcd(z, 6) = 1`, from `Known.FNS23pTablesAndSymplectic` alone).** -/
theorem cubeFourth_coprime_six_of_prime_ge_eleven (hFNS : Known.FNS23pTablesAndSymplectic)
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) {x y z : ℤ}
    (heq : x ^ 3 + y ^ 4 = z ^ p) (hne : x * y * z ≠ 0) (hgcd : Known.GcdOne x y z) :
    ¬(2 : ℤ) ∣ z ∧ ¬(3 : ℤ) ∣ z ∧ Int.gcd z 6 = 1 :=
  threeJFour_statement_A_coprime_six hFNS hp hp11 heq hne hgcd

/-- **Siksek–Stoll (`p = 5`) signed consequence:** `x ^ 3 + y ^ 4 = z ^ 5` in coprime integers
forces `x * y * z = 0`. -/
theorem siksekStoll345_no_cube_add_fourth (hSS : Known.SiksekStoll345) {x y z : ℤ}
    (heq : x ^ 3 + y ^ 4 = z ^ 5) (hgcd : Known.GcdOne x y z) : x * y * z = 0 := by
  have heq' : x ^ 3 + y ^ 4 + (-z) ^ 5 = 0 := by
    have : (-z) ^ 5 = -(z ^ 5) := by ring
    linarith
  have hgcd' : Known.GcdOne x y (-z) := by simpa [Known.GcdOne] using hgcd
  have hm := hSS x y (-z) heq' hgcd'
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, hz⟩ | ⟨_, _, hz⟩
  · simp
  · simp
  · simp
  · simp
  · have hz0 : z = 0 := by linarith
    simp [hz0]
  · have hz0 : z = 0 := by linarith
    simp [hz0]

/-- **Poonen–Schaefer–Stoll (`p = 7`) signed consequence:** `x ^ 3 + y ^ 4 = z ^ 7` in coprime
integers forces `x * y * z = 0` (since none of `{±3, ±71, ±2213459, ±15312283, ±21063928}` is a
square, while `0` and `±1` give `x * y * z = 0`). -/
theorem pss237_no_cube_add_fourth (hPSS : Known.PSS237) {x y z : ℤ}
    (heq : x ^ 3 + y ^ 4 = z ^ 7) (hgcd : Known.GcdOne x y z) : x * y * z = 0 := by
  by_contra hne
  have hx0 : x ≠ 0 := fun h => hne (by simp [h])
  have hy0 : y ≠ 0 := fun h => hne (by simp [h])
  have hz0 : z ≠ 0 := fun h => hne (by simp [h])
  have habs_pos : 0 < |y| := abs_pos.mpr hy0
  have habs_sq : |y| ^ 2 = y ^ 2 := sq_abs y
  have heq' : (|y| ^ 2) ^ 2 + x ^ 3 = z ^ 7 := by
    rw [habs_sq]; linarith [show (y ^ 2) ^ 2 = y ^ 4 by ring]
  have hgcd' : Known.GcdOne (|y| ^ 2) x z := by
    rw [habs_sq]
    exact gcdOne_sq_swap hgcd
  exact hPSS.no_square habs_pos hx0 hz0 heq' hgcd'

/-- **The `(3, 4, p)` divisibility statement (`3 ∤ z` for EVERY prime `p ≥ 5`).** Combining Statement (A) (`p ≥ 11`) with
`Known.SiksekStoll345` (`p = 5`) and `Known.PSS237` (`p = 7`), no coprime nonzero integer solution
of `x ^ 3 + y ^ 4 = z ^ p` for any prime `p ≥ 5` has `3 ∣ z`. -/
theorem cubeFourth_three_not_dvd_of_prime_ge_five
    (hFNS : Known.FNS23pTablesAndSymplectic) (hSS : Known.SiksekStoll345) (hPSS : Known.PSS237)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {x y z : ℤ}
    (heq : x ^ 3 + y ^ 4 = z ^ p) (hne : x * y * z ≠ 0) (hgcd : Known.GcdOne x y z) :
    ¬(3 : ℤ) ∣ z := by
  by_cases hp11 : 11 ≤ p
  · exact (cubeFourth_coprime_six_of_prime_ge_eleven hFNS hp hp11 heq hne hgcd).2.1
  · interval_cases p
    · exact absurd (siksekStoll345_no_cube_add_fourth hSS heq hgcd) hne
    · norm_num at hp
    · exact absurd (pss237_no_cube_add_fourth hPSS heq hgcd) hne
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

/-- Stronger `p ≥ 5` form: since `p = 5` and `p = 7` have no coprime nonzero solutions at all,
`¬ (2 : ℤ) ∣ z ∧ ¬ (3 : ℤ) ∣ z ∧ Int.gcd z 6 = 1` holds for EVERY prime `p ≥ 5`. -/
theorem cubeFourth_coprime_six_of_prime_ge_five
    (hFNS : Known.FNS23pTablesAndSymplectic) (hSS : Known.SiksekStoll345) (hPSS : Known.PSS237)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {x y z : ℤ}
    (heq : x ^ 3 + y ^ 4 = z ^ p) (hne : x * y * z ≠ 0) (hgcd : Known.GcdOne x y z) :
    ¬(2 : ℤ) ∣ z ∧ ¬(3 : ℤ) ∣ z ∧ Int.gcd z 6 = 1 := by
  by_cases hp11 : 11 ≤ p
  · exact cubeFourth_coprime_six_of_prime_ge_eleven hFNS hp hp11 heq hne hgcd
  · exfalso
    interval_cases p
    · exact hne (siksekStoll345_no_cube_add_fourth hSS heq hgcd)
    · norm_num at hp
    · exact hne (pss237_no_cube_add_fourth hPSS heq hgcd)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp

private theorem nat_coprime_six_of_int {N : ℕ} {z : ℤ} (hz : z = (N : ℤ) ∨ z = -(N : ℤ))
    (hg : Int.gcd z 6 = 1) : Nat.Coprime N 6 := by
  rcases hz with rfl | rfl
  · rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast] at hg
    exact hg
  · have hneg : Int.gcd (-(N : ℤ)) 6 = Int.gcd (N : ℤ) 6 := by simp [Int.gcd]
    rw [hneg, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast] at hg
    exact hg

/-- **The `(3, 4, p)` divisibility statement in all six positive `IsPrimitiveSolution` arrangements for every prime `p ≥ 5`:**
whichever base carries the exponent `p` is coprime to `6` (`¬ 2 ∣ · ∧ ¬ 3 ∣ ·`). -/
theorem cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five
    (hFNS : Known.FNS23pTablesAndSymplectic) (hSS : Known.SiksekStoll345) (hPSS : Known.PSS237)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (A B C : ℕ) :
    (IsPrimitiveSolution 3 4 p A B C → Nat.Coprime C 6) ∧
    (IsPrimitiveSolution 4 3 p A B C → Nat.Coprime C 6) ∧
    (IsPrimitiveSolution 3 p 4 A B C → Nat.Coprime B 6) ∧
    (IsPrimitiveSolution p 3 4 A B C → Nat.Coprime A 6) ∧
    (IsPrimitiveSolution 4 p 3 A B C → Nat.Coprime B 6) ∧
    (IsPrimitiveSolution p 4 3 A B C → Nat.Coprime A 6) := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have h34p : ∀ A B C : ℕ, IsPrimitiveSolution 3 4 p A B C → Nat.Coprime C 6 := by
    intro A B C hs
    have heq : (A : ℤ) ^ 3 + (B : ℤ) ^ 4 = (C : ℤ) ^ p := by exact_mod_cast hs.eq
    have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
    have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
    have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
    have hgcd := (cubeFourth_coprime_six_of_prime_ge_five hFNS hSS hPSS hp hp5 heq
      (mul_ne_zero (mul_ne_zero hA.ne' hB.ne') hC.ne')
      (Known.GcdOne.of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hs.coprime_AB))).2.2
    exact nat_coprime_six_of_int (Or.inl rfl) hgcd
  have h3p4 : ∀ A B C : ℕ, IsPrimitiveSolution 3 p 4 A B C → Nat.Coprime B 6 := by
    intro A B C hs
    have heq0 : (A : ℤ) ^ 3 + (B : ℤ) ^ p = (C : ℤ) ^ 4 := by exact_mod_cast hs.eq
    have heq : (-(A : ℤ)) ^ 3 + (C : ℤ) ^ 4 = (B : ℤ) ^ p := by linarith [show (-(A : ℤ)) ^ 3 = -(A : ℤ) ^ 3 by ring]
    have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
    have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
    have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
    have hgcd := (cubeFourth_coprime_six_of_prime_ge_five hFNS hSS hPSS hp hp5 heq
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA.ne') hC.ne') hB.ne')
      (Known.GcdOne.of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hs.coprime_AC).neg_left)).2.2
    exact nat_coprime_six_of_int (Or.inl rfl) hgcd
  have h4p3 : ∀ A B C : ℕ, IsPrimitiveSolution 4 p 3 A B C → Nat.Coprime B 6 := by
    intro A B C hs
    have heq0 : (A : ℤ) ^ 4 + (B : ℤ) ^ p = (C : ℤ) ^ 3 := by exact_mod_cast hs.eq
    have heq : (-(C : ℤ)) ^ 3 + (A : ℤ) ^ 4 = (-(B : ℤ)) ^ p := by
      rw [hpodd.neg_pow]; linarith [show (-(C : ℤ)) ^ 3 = -(C : ℤ) ^ 3 by ring]
    have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
    have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
    have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
    have hgcd := (cubeFourth_coprime_six_of_prime_ge_five hFNS hSS hPSS hp hp5 heq
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hC.ne') hA.ne') (neg_ne_zero.mpr hB.ne'))
      (Known.GcdOne.of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hs.coprime_AC.symm).neg_left)).2.2
    exact nat_coprime_six_of_int (Or.inr rfl) hgcd
  exact ⟨h34p A B C, fun hs => h34p B A C hs.symm, h3p4 A B C, fun hs => h3p4 B A C hs.symm,
    h4p3 A B C, fun hs => h4p3 B A C hs.symm⟩

/-- **The `(3, 4, p)` divisibility statement extended to ALL integer exponents `n ≥ 3` (composite included!) in all six positive
`IsPrimitiveSolution` arrangements**:
* when `4 ∣ n` (including `n = 2 ^ a ≥ 4`), `(3, 4, n)` reduces to `(3, 4, 4)` in the same order
  and is closed unconditionally by `GenFermat/Cases.lean` (`GenFermat/Quartic344.lean` for `(3, 4; 4)` and
  `(4, 3; 4)`, and `GenFermat/Lucas443.lean` for `(4, 4; 3)`, i.e. `A^4 + B^n = C^3`);
* when `3 ∣ n`, `(3, 4, n)` reduces to `(3, 3, 4)` and is closed by `Known.ChenSiksekThm2`;
* when an odd prime `p ≥ 5` divides `n`, `(3, 4, p)` gives `Nat.Coprime (base ^ k) 6`, hence
  `Nat.Coprime base 6`. -/
theorem cubeFourth_isPrimitiveSolution_all_orders_ge_three
    (hFNS : Known.FNS23pTablesAndSymplectic) (hSS : Known.SiksekStoll345)
    (hPSS : Known.PSS237) (hCS : Known.ChenSiksekThm2)
    {n : ℕ} (hn3 : 3 ≤ n) (A B C : ℕ) :
    (IsPrimitiveSolution 3 4 n A B C → Nat.Coprime C 6) ∧
    (IsPrimitiveSolution 4 3 n A B C → Nat.Coprime C 6) ∧
    (IsPrimitiveSolution 3 n 4 A B C → Nat.Coprime B 6) ∧
    (IsPrimitiveSolution n 3 4 A B C → Nat.Coprime A 6) ∧
    (IsPrimitiveSolution 4 n 3 A B C → Nat.Coprime B 6) ∧
    (IsPrimitiveSolution n 4 3 A B C → Nat.Coprime A 6) := by
  obtain ⟨s, hsred, k, rfl⟩ := exists_isReducedExponent_dvd (by omega : 2 < n)
  have hk0 : k ≠ 0 := by rintro rfl; simp at hn3
  have hcop_of_pow : ∀ {M : ℕ}, Nat.Coprime (M ^ k) 6 → Nat.Coprime M 6 :=
    fun h => (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hk0) _ _).mp h
  rcases hsred with rfl | ⟨hsprime, hs2⟩
  · -- s = 4: closed unconditionally in every order by GenFermat/Cases.lean!
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hs
    · exact False.elim (not_isPrimitiveSolution_three_four_four (A ^ 1) (B ^ 1) (C ^ k)
        (hs.of_mul (s := 3) (a := 1) (t := 4) (b := 1) (u := 4) (c := k)))
    · exact False.elim (not_isPrimitiveSolution_four_three_four (A ^ 1) (B ^ 1) (C ^ k)
        (hs.of_mul (s := 4) (a := 1) (t := 3) (b := 1) (u := 4) (c := k)))
    · exact False.elim (not_isPrimitiveSolution_three_four_four (A ^ 1) (B ^ k) (C ^ 1)
        (hs.of_mul (s := 3) (a := 1) (t := 4) (b := k) (u := 4) (c := 1)))
    · exact False.elim (not_isPrimitiveSolution_four_three_four (A ^ k) (B ^ 1) (C ^ 1)
        (hs.of_mul (s := 4) (a := k) (t := 3) (b := 1) (u := 4) (c := 1)))
    · exact False.elim (not_isPrimitiveSolution_four_four_three (A ^ 1) (B ^ k) (C ^ 1)
        (hs.of_mul (s := 4) (a := 1) (t := 4) (b := k) (u := 3) (c := 1)))
    · exact False.elim (not_isPrimitiveSolution_four_four_three (A ^ k) (B ^ 1) (C ^ 1)
        (hs.of_mul (s := 4) (a := k) (t := 4) (b := 1) (u := 3) (c := 1)))
  · by_cases hs3 : s = 3
    · -- s = 3: closed in every order by Known.ChenSiksekThm2 (n = 4)!
      subst hs3
      have h334 := noSolutions_four_or_prime hCS (n := 4) (Or.inl rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hs
      · exact False.elim (h334.2.1 (A ^ 1) (B ^ 1) (C ^ k)
          (hs.of_mul (s := 3) (a := 1) (t := 4) (b := 1) (u := 3) (c := k)))
      · exact False.elim (h334.2.2 (A ^ 1) (B ^ 1) (C ^ k)
          (hs.of_mul (s := 4) (a := 1) (t := 3) (b := 1) (u := 3) (c := k)))
      · exact False.elim (h334.1 (A ^ 1) (B ^ k) (C ^ 1)
          (hs.of_mul (s := 3) (a := 1) (t := 3) (b := k) (u := 4) (c := 1)))
      · exact False.elim (h334.1 (A ^ k) (B ^ 1) (C ^ 1)
          (hs.of_mul (s := 3) (a := k) (t := 3) (b := 1) (u := 4) (c := 1)))
      · exact False.elim (h334.2.2 (A ^ 1) (B ^ k) (C ^ 1)
          (hs.of_mul (s := 4) (a := 1) (t := 3) (b := k) (u := 3) (c := 1)))
      · exact False.elim (h334.2.1 (A ^ k) (B ^ 1) (C ^ 1)
          (hs.of_mul (s := 3) (a := k) (t := 4) (b := 1) (u := 3) (c := 1)))
    · -- s ≥ 5 prime: apply cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five at s!
      have hs5 : 5 ≤ s := by
        have := hsprime.two_le
        have hs4 : s ≠ 4 := by rintro rfl; norm_num at hsprime
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hs
      · exact hcop_of_pow ((cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five
          hFNS hSS hPSS hsprime hs5 (A ^ 1) (B ^ 1) (C ^ k)).1
          (hs.of_mul (s := 3) (a := 1) (t := 4) (b := 1) (u := s) (c := k)))
      · exact hcop_of_pow ((cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five
          hFNS hSS hPSS hsprime hs5 (A ^ 1) (B ^ 1) (C ^ k)).2.1
          (hs.of_mul (s := 4) (a := 1) (t := 3) (b := 1) (u := s) (c := k)))
      · exact hcop_of_pow ((cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five
          hFNS hSS hPSS hsprime hs5 (A ^ 1) (B ^ k) (C ^ 1)).2.2.1
          (hs.of_mul (s := 3) (a := 1) (t := s) (b := k) (u := 4) (c := 1)))
      · exact hcop_of_pow ((cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five
          hFNS hSS hPSS hsprime hs5 (A ^ k) (B ^ 1) (C ^ 1)).2.2.2.1
          (hs.of_mul (s := s) (a := k) (t := 3) (b := 1) (u := 4) (c := 1)))
      · exact hcop_of_pow ((cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five
          hFNS hSS hPSS hsprime hs5 (A ^ 1) (B ^ k) (C ^ 1)).2.2.2.2.1
          (hs.of_mul (s := 4) (a := 1) (t := s) (b := k) (u := 3) (c := 1)))
      · exact hcop_of_pow ((cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five
          hFNS hSS hPSS hsprime hs5 (A ^ k) (B ^ 1) (C ^ 1)).2.2.2.2.2
          (hs.of_mul (s := s) (a := k) (t := 4) (b := 1) (u := 3) (c := 1)))

end GenFermat

end
