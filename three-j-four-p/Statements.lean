/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Statements for `x ^ (3J) + y ^ 4 = z ^ p`, in Mathlib's vocabulary alone

Trusted statement file. It imports only `Mathlib` modules, and it declares definitions and
propositions only: no theorem, no proof, and no import of the proof library. A reader who inspects
this file sees the exact meaning of every claim and of every published theorem assumed.

## Contents

1. **The Diophantine statements** (`OnlyTrivialSigned`, `NoPrimitiveAnyOrder`,
   `CubeFourthConditions`, `ZPrimeToSix`, `ZPrimeToSixAnyOrder`, `NoThreeDvdZ`,
   `NoThreeDvdZAnyOrder`).
2. **The objects of the published analysis of `a ^ 2 + b ^ 3 = c ^ p`** by Freitas, Naskręcki and
   Stoll: the seven elliptic curves `27a1`, `54a1`, `96a1`, `288a1`, `864a1`, `864b1`, `864c1`
   with their Weierstrass models, Frobenius traces as point counts over `ZMod q`, the Frey curve
   `Y ^ 2 = X ^ 3 + 3 b X - 2 a`, the local conditions of their Tables 1–3, the trace congruences,
   and the local symplectic conditions at `2` and `3`.
3. **Five published theorems entered as explicit hypotheses** (`ThreeJFourP.Known.*`), each with
   its source.
4. **The four target propositions** (`MainTheorem`, `CongruenceTheorem`, `CubeFourthTheorem`,
   `ThreeDivisibilityTheorem`), each an implication from the published theorems it uses.

## Sources

* [FNS] N. Freitas, B. Naskręcki and M. Stoll, *The generalized Fermat equation with exponents
  2, 3, n*, Compos. Math. 156 (2020), no. 1, 77–113,
  [doi:10.1112/S0010437X19007693](https://doi.org/10.1112/S0010437X19007693),
  [arXiv:1703.05058](https://arxiv.org/abs/1703.05058). Page numbers below are those of
  arXiv:1703.05058v3.
* [FK] N. Freitas and A. Kraus, *On the symplectic type of isomorphisms of the p-torsion of
  elliptic curves*, Mem. Amer. Math. Soc. 277 (2022), no. 1361,
  [doi:10.1090/memo/1361](https://doi.org/10.1090/memo/1361),
  [arXiv:1607.01218](https://arxiv.org/abs/1607.01218). Theorem and page numbers are those of
  arXiv:1607.01218v5.
* [KO] A. Kraus and J. Oesterlé, *Sur une question de B. Mazur*, Math. Ann. 293 (1992), 259–275,
  [doi:10.1007/BF01444715](https://doi.org/10.1007/BF01444715).
* [BPR] Yu. Bilu, P. Parent and M. Rebolledo, *Rational points on `X₀⁺(p^r)`*, Ann. Inst. Fourier
  63 (2013), no. 3, 957–984, [doi:10.5802/aif.2781](https://doi.org/10.5802/aif.2781),
  [arXiv:1104.4641](https://arxiv.org/abs/1104.4641).
* [SS] S. Siksek and M. Stoll, *Partial descent on hyperelliptic curves and the generalized Fermat
  equation `x³ + y⁴ + z⁵ = 0`*, Bull. Lond. Math. Soc. 44 (2012), 151–166,
  [doi:10.1112/blms/bdr086](https://doi.org/10.1112/blms/bdr086),
  [arXiv:1103.1979](https://arxiv.org/abs/1103.1979).
* [PSS] B. Poonen, E. F. Schaefer and M. Stoll, *Twists of `X(7)` and primitive solutions to
  `x² + y³ = z⁷`*, Duke Math. J. 137 (2007), no. 1, 103–158,
  [doi:10.1215/S0012-7094-07-13714-1](https://doi.org/10.1215/S0012-7094-07-13714-1),
  [arXiv:math/0508174](https://arxiv.org/abs/math/0508174).
-/

@[expose] public section

namespace ThreeJFourP

/-! ## 1. The Diophantine statements -/

/-- Three integers `x, y, z` have greatest common divisor `1`. For the equations below, a prime
dividing two of `x, y, z` divides the third, so `GcdOne x y z` is equivalent to pairwise
coprimality. -/
def GcdOne (x y z : ℤ) : Prop :=
  Int.gcd (Int.gcd x y : ℤ) z = 1

/-- **`x ^ (3 J) + y ^ 4 = z ^ p`, signed integer form:** every integer solution with
`gcd(x, y, z) = 1` has `x * y * z = 0`. When `3 J` and `p` are both odd, a sign can be moved
across the equation through the odd powers, so this one equation covers all three sign
arrangements `± x ^ (3 J) ± y ^ 4 = ± z ^ p`. -/
def OnlyTrivialSigned (J p : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ (3 * J) + y ^ 4 = z ^ p → GcdOne x y z → x * y * z = 0

/-- **The exponents `3 J`, `4`, `p` in every order, in positive integers:** for positive pairwise
coprime natural numbers `A, B, C` (bases equal to `1` allowed), none of the six equations
`A ^ u + B ^ v = C ^ w` with `(u, v, w)` an arrangement of `(3 J, 4, p)` holds. -/
def NoPrimitiveAnyOrder (J p : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C →
    A ^ (3 * J) + B ^ 4 ≠ C ^ p ∧
    A ^ 4 + B ^ (3 * J) ≠ C ^ p ∧
    A ^ (3 * J) + B ^ p ≠ C ^ 4 ∧
    A ^ p + B ^ (3 * J) ≠ C ^ 4 ∧
    A ^ 4 + B ^ p ≠ C ^ (3 * J) ∧
    A ^ p + B ^ 4 ≠ C ^ (3 * J)

/-- **Local conditions on `x ^ 3 + y ^ 4 = z ^ p`:** for every integer solution with
`x * y * z ≠ 0` and `gcd(x, y, z) = 1`,
1. `z` is divisible neither by `2` nor by `3`;
2. if `p ≡ 17 (mod 24)`, then `8 ∣ x`, `3 ∣ x` and `y` is odd;
3. if `p ≡ 13 (mod 24)` and `p ≥ 37`, then `2 ∣ x`, `4 ∤ x`, `3 ∣ x` and `y` is odd. -/
def CubeFourthConditions (p : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ 3 + y ^ 4 = z ^ p → x * y * z ≠ 0 → GcdOne x y z →
    (¬(2 : ℤ) ∣ z ∧ ¬(3 : ℤ) ∣ z) ∧
    (p % 24 = 17 → (8 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ∧ ¬(2 : ℤ) ∣ y) ∧
    (p % 24 = 13 → 37 ≤ p → (2 : ℤ) ∣ x ∧ ¬(4 : ℤ) ∣ x ∧ (3 : ℤ) ∣ x ∧ ¬(2 : ℤ) ∣ y)

/-- **`x ^ 3 + y ^ 4 = z ^ p`, signed integer form:** every integer solution with
`x * y * z ≠ 0` and `gcd(x, y, z) = 1` has `z` divisible neither by `2` nor by `3`. -/
def ZPrimeToSix (p : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ 3 + y ^ 4 = z ^ p → x * y * z ≠ 0 → GcdOne x y z →
    ¬(2 : ℤ) ∣ z ∧ ¬(3 : ℤ) ∣ z

/-- **The exponents `3`, `4`, `p` in every order, in positive integers:** for positive pairwise
coprime natural numbers `A, B, C` (bases equal to `1` allowed) solving any of the six equations
`A ^ u + B ^ v = C ^ w` with `(u, v, w)` an arrangement of `(3, 4, p)`, the base carrying the
exponent `p` is prime to `6`. -/
def ZPrimeToSixAnyOrder (p : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C →
    (A ^ 3 + B ^ 4 = C ^ p → C.Coprime 6) ∧
    (A ^ 4 + B ^ 3 = C ^ p → C.Coprime 6) ∧
    (A ^ 3 + B ^ p = C ^ 4 → B.Coprime 6) ∧
    (A ^ p + B ^ 3 = C ^ 4 → A.Coprime 6) ∧
    (A ^ 4 + B ^ p = C ^ 3 → B.Coprime 6) ∧
    (A ^ p + B ^ 4 = C ^ 3 → A.Coprime 6)

/-- **`x ^ (3 J) + y ^ (2 K) = z ^ p`, signed integer form:** every integer solution with
`x * y * z ≠ 0` and `gcd(x, y, z) = 1` has `3 ∤ z`. -/
def NoThreeDvdZ (J K p : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ (3 * J) + y ^ (2 * K) = z ^ p → x * y * z ≠ 0 → GcdOne x y z →
    ¬(3 : ℤ) ∣ z

/-- **The exponents `3 J`, `2 K`, `p` in every order, in positive integers:** for positive
pairwise coprime natural numbers `A, B, C` solving any of the six equations `A ^ u + B ^ v = C ^ w`
with `(u, v, w)` an arrangement of `(3 J, 2 K, p)`, the base carrying the exponent `p` is not
divisible by `3`. -/
def NoThreeDvdZAnyOrder (J K p : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C →
    (A ^ (3 * J) + B ^ (2 * K) = C ^ p → ¬3 ∣ C) ∧
    (A ^ (2 * K) + B ^ (3 * J) = C ^ p → ¬3 ∣ C) ∧
    (A ^ (3 * J) + B ^ p = C ^ (2 * K) → ¬3 ∣ B) ∧
    (A ^ p + B ^ (3 * J) = C ^ (2 * K) → ¬3 ∣ A) ∧
    (A ^ (2 * K) + B ^ p = C ^ (3 * J) → ¬3 ∣ B) ∧
    (A ^ p + B ^ (2 * K) = C ^ (3 * J) → ¬3 ∣ A)

/-! ## 2. The objects of the analysis of `a ^ 2 + b ^ 3 = c ^ p` in [FNS] -/

/-- The seven elliptic curves of [FNS], Lemma 2.3, by their Cremona labels. -/
inductive FNSCurve : Type
  | c27a1 | c54a1 | c96a1 | c288a1 | c864a1 | c864b1 | c864c1
  deriving DecidableEq, Repr

/-- Weierstrass coefficients `(a₁, a₂, a₃, a₄, a₆)` of the seven curves, as printed in [FNS],
Lemma 2.3, p. 6: `27a1 : y² + y = x³ - 7`, `54a1 : y² + xy = x³ - x² + 12x + 8`,
`96a1 : y² = x³ + x² - 2x`, `288a1 : y² = x³ + 3x`, `864a1 : y² = x³ - 3x + 6`,
`864b1 : y² = x³ - 24x + 48`, `864c1 : y² = x³ + 24x - 16`. -/
def FNSCurve.weierstrass (E : FNSCurve) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  match E with
  | .c27a1  => (0, 0, 1, 0, -7)
  | .c54a1  => (1, -1, 0, 12, 8)
  | .c96a1  => (0, 1, 0, -2, 0)
  | .c288a1 => (0, 0, 0, 3, 0)
  | .c864a1 => (0, 0, 0, -3, 6)
  | .c864b1 => (0, 0, 0, -24, 48)
  | .c864c1 => (0, 0, 0, 24, -16)

/-- `q` minus the number of affine points over `ZMod q` of the Weierstrass equation
`Y² + a₁XY + a₃Y = X³ + a₂X² + a₄X + a₆`. At a prime `q` of good reduction this is the trace of
Frobenius `a_q`. -/
def weierstrassTrace (q : ℕ) [Fintype (ZMod q)] [DecidableEq (ZMod q)]
    (a₁ a₂ a₃ a₄ a₆ : ZMod q) : ℤ :=
  (q : ℤ) - (((Finset.univ ×ˢ Finset.univ).filter fun pt : ZMod q × ZMod q =>
    pt.2 ^ 2 + a₁ * pt.1 * pt.2 + a₃ * pt.2 =
      pt.1 ^ 3 + a₂ * pt.1 ^ 2 + a₄ * pt.1 + a₆).card : ℤ)

/-- The trace `a_q(E)` of one of the seven curves (each has good reduction at every prime
`q ≥ 5`). -/
def FNSCurve.trace (E : FNSCurve) (q : ℕ) [NeZero q] : ℤ :=
  let (a₁, a₂, a₃, a₄, a₆) := E.weierstrass
  weierstrassTrace q (a₁ : ZMod q) (a₂ : ZMod q) (a₃ : ZMod q) (a₄ : ZMod q) (a₆ : ZMod q)

/-- The trace `q - #{(X, Y) ∈ (ZMod q)² : Y² = X³ + 3βX - 2α}` of the Frey curve
`E_(a,b,c) : Y² = X³ + 3bX - 2a` of [FNS], p. 5, reduced modulo `q`. -/
def freyTrace (q : ℕ) [NeZero q] (α β : ZMod q) : ℤ :=
  (q : ℤ) - (((Finset.univ ×ˢ Finset.univ).filter fun pt : ZMod q × ZMod q =>
    pt.2 ^ 2 = pt.1 ^ 3 + 3 * β * pt.1 - 2 * α).card : ℤ)

/-- The six reachable 2-adic lines of [FNS], Table 1 (p. 9). -/
inductive FNSLine2 : Type
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq, Repr

/-- The eight 3-adic lines of [FNS], Table 2 (p. 10). -/
inductive FNSLine3 : Type
  | l1 | l2 | l3 | l4 | l5 | l6 | l7 | l8
  deriving DecidableEq, Repr

/-- The eight quadratic twists `d ∈ {±1, ±2, ±3, ±6}` of [FNS], Lemma 2.3. -/
def fnsAllowedTwists : List ℤ := [1, -1, 2, -2, 3, -3, 6, -6]

/-- Line `i₂` of [FNS], Table 1 (p. 9): congruences on `c mod 2`, `a mod 4`, `b mod 8`, and the
twists `d` allowed there (`%` is the non-negative remainder). Line 7 of the printed table
(`b ≡ 4 (mod 8)`) is impossible for a primitive solution and is left out. -/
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

/-- Line `i₃` of [FNS], Table 2 (p. 10): congruences on `c mod 3`, `a mod 9`, `b mod 3`, and the
twists `d` allowed there. -/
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

/-- The curve assigned to a pair of lines by [FNS], Table 3 (p. 10); `none` for the empty cells. -/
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

/-- The trace congruences implied by an isomorphism `E_(a,b,c)^(d)[p] ≅ E[p]` of mod-`p`
Galois representations: for every prime `q ≥ 5` with `q ≠ p`, if `q ∤ c` then
`a_q(E_(a,b,c)) ≡ (d/q) a_q(E) (mod p)`, and if `q ∣ c` then `a_q(E)² ≡ (q + 1)² (mod p)`. -/
def fnsTraceCongruence (p : ℕ) (E : FNSCurve) (a b c d : ℤ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q → q ≠ p →
    (¬(q : ℤ) ∣ c →
      freyTrace q (a : ZMod q) (b : ZMod q) ≡
        legendreSym q d * E.trace q [ZMOD (p : ℤ)]) ∧
    ((q : ℤ) ∣ c →
      E.trace q ^ 2 ≡ ((q : ℤ) + 1) ^ 2 [ZMOD (p : ℤ)])

/-- The local condition at `2` on the symplectic sign `s = ±1` of the isomorphism: [FNS],
Theorem 4.1 ([KO], Proposition 2) in the proof of Theorem 5.1 for `54a1`, and [FNS], Lemma 5.2
([FK], Theorem 9) for the other curves. -/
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

/-- The local condition at `3` on the symplectic sign `s = ±1`: [FNS], Theorem 4.1 ([KO],
Proposition 2) in the proof of Theorem 5.1 for `96a1`, and [FNS], Lemma 5.3 ([FK], Theorem 11)
for the other curves. -/
def fnsSymp3 (p : ℕ) [Fact p.Prime] (E : FNSCurve) (_i₃ : FNSLine3) (d s : ℤ) : Prop :=
  match E with
  | .c288a1 => True
  | .c96a1 => s = legendreSym p (-6)
  | .c27a1 | .c54a1 | .c864c1 =>
      if ¬(3 : ℤ) ∣ d then s = legendreSym p 3 else s = 1
  | .c864a1 | .c864b1 =>
      if (3 : ℤ) ∣ d then s = legendreSym p 3 else s = 1

/-! ## 3. Published theorems entered as explicit hypotheses -/

namespace Known

/-- **[FNS], level lowering with the local tables.** For every prime `p ≥ 11` and every integer
solution of `a ^ 2 + b ^ 3 = c ^ p` with `a * b * c ≠ 0` and `gcd(a, b, c) = 1`, there are a twist
`d`, a 2-adic line `i₂`, a 3-adic line `i₃` and a curve `E` such that `(a, b, c, d)` satisfies
line `i₂` of Table 1 and line `i₃` of Table 2, Table 3 assigns `E` to `(i₂, i₃)`, and the trace
congruences hold.

Source: [FNS], Lemma 2.3 (pp. 5–6: level lowering to a twist `E^(d)` of one of the seven curves,
`d ∈ {±1, ±2, ±3, ±6}`), Proposition 2.4 (p. 6) and Lemma 8.1 (p. 36, for `p = 13`)
(irreducibility of `E_(a,b,c)[p]` for every prime `p ≥ 11`), and Theorem 3.1 with Tables 1–3
(pp. 7–10). The one twist `d` meets both tables because its inertial fields at `2` and `3` are
those of `E` (p. 9). The trace congruences are the standard consequence of
`E_(a,b,c)^(d)[p] ≅ E[p]` (good reduction at `q ∤ c`, multiplicative reduction with `p ∣ v_q(Δ)`
at `q ∣ c`), as used in [FNS], §7; they are not printed there as one lemma. The tables rest on
computations the authors made in Magma. Unconditional (the generalized Riemann hypothesis enters
[FNS] only in §7, for `p = 11`, which is not used here). -/
def FNS23pTables : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p → ∀ a b c : ℤ,
    a ^ 2 + b ^ 3 = c ^ p → a * b * c ≠ 0 → GcdOne a b c →
    ∃ (d : ℤ) (i₂ : FNSLine2) (i₃ : FNSLine3) (E : FNSCurve),
      d ∈ fnsAllowedTwists ∧
      fnsTable1Cond i₂ a b c d ∧
      fnsTable2Cond i₃ a b c d ∧
      fnsTable3 i₂ i₃ = some E ∧
      fnsTraceCongruence p E a b c d

/-- **[FNS] and [FK], the local tables with the symplectic criteria at `2` and `3`.** The
conclusion of `FNS23pTables`, together with one sign `s = ±1` (the symplectic type of the
isomorphism `E_(a,b,c)^(d)[p] ≅ E[p]`) satisfying the local conditions `fnsSymp2` at `2` and
`fnsSymp3` at `3`.

Source: in addition to the sources of `FNS23pTables`: [FNS], Theorem 4.1 (p. 12, which is [KO],
Proposition 2), applied in the proof of Theorem 5.1 (pp. 16–17) to `54a1` at `2` and `96a1` at
`3`; Lemma 4.2 (p. 12) and Theorems 4.6–4.7 (pp. 14–15); Lemmas 5.2 and 5.3 (pp. 18–19), which
rest on [FK], Theorems 8–11 and Tables 3–4 (pp. 16–17 of arXiv:1607.01218v5). The type is one
sign for both primes because `E_(a,b,c)[p]` is irreducible ([FNS], p. 14, with Lemma 4.2). The
extension step in Lemmas 5.2–5.3 rests on computations in Magma. Unconditional; [BPR] is not
used. -/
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

/-- **[FNS], the two curves with complex multiplication.** For every prime `p ≥ 13`:
1. if `p ≡ 1 (mod 3)`, every integer solution of `a ^ 2 + b ^ 3 = c ^ p` with
   `gcd(a, b, c) = 1`, `c` odd and `8 ∣ b` (2-adic line 4, which by Table 3 forces the curve
   `27a1`) is `(1, 0, 1)` or `(-1, 0, 1)`;
2. if `p ≡ 1 (mod 4)`, every such solution with `3 ∤ c` and `(a mod 9, b mod 3)` on 3-adic line
   2, 6 or 8 (which by Table 3 forces the curve `288a1`) is `(0, 1, 1)` or `(0, -1, -1)`.

Source: [FNS], Lemma 6.1 (p. 21, for `p ≥ 17`, resting on [BPR], Corollary 1.2) and Lemma 8.2
(p. 37, for `p = 13`, by computations in Magma), combined with Lemma 2.3 and Table 3, which send a
non-trivial solution on these lines to `27a1`, respectively `288a1`. [BPR] was read through
[FNS], §6. Unconditional. -/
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

/-- **[SS], Theorem 1.1 (`x ^ 3 + y ^ 4 + z ^ 5 = 0`).** The only integer solutions with
`gcd(x, y, z) = 1` are `(0, ±1, -1)`, `(-1, 0, 1)`, `(1, 0, -1)`, `(-1, ±1, 0)`.

Source: [SS], Theorem 1.1 (arXiv:1103.1979, p. 2). Unconditional. -/
def SiksekStoll345 : Prop :=
  ∀ x y z : ℤ, x ^ 3 + y ^ 4 + z ^ 5 = 0 → GcdOne x y z →
    (x, y, z) ∈ ([((0 : ℤ), (1 : ℤ), (-1 : ℤ)), (0, -1, -1), (-1, 0, 1), (1, 0, -1),
      (-1, 1, 0), (-1, -1, 0)] : List (ℤ × ℤ × ℤ))

/-- **[PSS], Theorem 1.1 (`x ^ 2 + y ^ 3 = z ^ 7`).** The integer solutions with
`gcd(x, y, z) = 1` are the sixteen triples `(±1, -1, 0)`, `(±1, 0, 1)`, `±(0, 1, 1)`,
`(±3, -2, 1)`, `(±71, -17, 2)`, `(±2213459, 1414, 65)`, `(±15312283, 9262, 113)`,
`(±21063928, -76271, 17)`.

Source: [PSS], Theorem 1.1 (arXiv:math/0508174, p. 1). Unconditional. -/
def PSS237 : Prop :=
  ∀ x y z : ℤ, x ^ 2 + y ^ 3 = z ^ 7 → GcdOne x y z →
    (x, y, z) ∈ ([((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, -1, 0), (1, 0, 1), (-1, 0, 1), (0, 1, 1),
      (0, -1, -1), (3, -2, 1), (-3, -2, 1), (71, -17, 2), (-71, -17, 2), (2213459, 1414, 65),
      (-2213459, 1414, 65), (15312283, 9262, 113), (-15312283, 9262, 113),
      (21063928, -76271, 17), (-21063928, -76271, 17)] : List (ℤ × ℤ × ℤ))

end Known

/-! ## 4. The target propositions -/

/-- **The main theorem.** Assume `Known.FNS23pTablesAndSymplectic` and `Known.FNS23pSplitCartanCM`.
Let `J ≥ 2`, and let `p ≥ 37` be a prime with `p ≡ 13 (mod 24)`. Then every integer solution of
`x ^ (3 J) + y ^ 4 = z ^ p` with `gcd(x, y, z) = 1` has `x * y * z = 0`; and if `J` is odd, none of
the six equations with exponents `3 J`, `4`, `p` in any order has a solution in positive pairwise
coprime integers. -/
def MainTheorem : Prop :=
  Known.FNS23pTablesAndSymplectic →
  Known.FNS23pSplitCartanCM →
  ∀ J p : ℕ, 2 ≤ J → p.Prime → 37 ≤ p → p % 24 = 13 →
    OnlyTrivialSigned J p ∧ (Odd J → NoPrimitiveAnyOrder J p)

/-- **Local conditions on `x ^ 3 + y ^ 4 = z ^ p`.** Assume `Known.FNS23pTablesAndSymplectic` and
`Known.FNS23pSplitCartanCM`. For every prime `p ≥ 11`, `CubeFourthConditions p` holds. -/
def CongruenceTheorem : Prop :=
  Known.FNS23pTablesAndSymplectic →
  Known.FNS23pSplitCartanCM →
  ∀ p : ℕ, p.Prime → 11 ≤ p → CubeFourthConditions p

/-- **`z` is prime to `6` in `x ^ 3 + y ^ 4 = z ^ p`.** Assume `Known.FNS23pTablesAndSymplectic`,
`Known.SiksekStoll345` and `Known.PSS237`. For every prime `p ≥ 5`, `ZPrimeToSix p` and
`ZPrimeToSixAnyOrder p` hold. -/
def CubeFourthTheorem : Prop :=
  Known.FNS23pTablesAndSymplectic →
  Known.SiksekStoll345 →
  Known.PSS237 →
  ∀ p : ℕ, p.Prime → 5 ≤ p → ZPrimeToSix p ∧ ZPrimeToSixAnyOrder p

/-- **`3 ∤ z` in `x ^ (3 J) + y ^ (2 K) = z ^ p`.** Assume `Known.FNS23pTables`. For all `J ≥ 2`,
`K ≥ 2` and every prime `p ≥ 11`, `NoThreeDvdZ J K p` holds, and if `J` is odd,
`NoThreeDvdZAnyOrder J K p` holds. -/
def ThreeDivisibilityTheorem : Prop :=
  Known.FNS23pTables →
  ∀ J K p : ℕ, 2 ≤ J → 2 ≤ K → p.Prime → 11 ≤ p →
    NoThreeDvdZ J K p ∧ (Odd J → NoThreeDvdZAnyOrder J K p)

end ThreeJFourP

end
