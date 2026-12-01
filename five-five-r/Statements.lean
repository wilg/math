/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Covered372
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Statements for `x ^ 5 + y ^ 5 = z ^ r`, in Mathlib's vocabulary alone

Trusted statement file. It imports only `Mathlib` modules and the explicit prime list `Covered372`,
and it declares definitions and propositions only: no theorem, no proof, and no `GenFermat` or `TauCeti`
import. A reader who inspects this file and `Covered372.lean` sees the exact meaning of every claim
and every published theorem assumed.

## Contents

1. **The Diophantine equation** (`NoNontrivialCoprimeSolution`, `OnlyTrivialCoprimeSolutions`,
   `NoPrimitiveFiveFiveR` across all three exponent placements `(5, 5, r)`, `(5, r, 5)`,
   `(r, 5, 5)`).
2. **The five finite arithmetic tests `(C1)`–`(C5)` on a prime `r ≥ 7`** (`PassesFiveTests r`),
   selecting the 372 primes `< 10,000` listed in `FiveFiveR.covered372`:
   * `(C1)` `CyclotomicTest r`: local cyclotomic test in `(ℤ / r²ℤ)[X] / (X⁴ + X³ + X² + X + 1)`.
   * `(C2)` `NonResidueFive r`: `r ≡ 2` or `3 (mod 5)`.
   * `(C3)` `¬Wieferich r`: `2 ^ (r - 1) ≢ 1 (mod r²)`.
   * `(C4)` `BernoulliTest r`: `r` does not divide the numerator of `B_{n, χ₅}` for even
     `2 ≤ n ≤ r - 1`.
   * `(C5)` `Delta r ≠ 0`: non-vanishing of the `2 × 2` Chabauty determinant modulo `r`.
3. **The intermediate residue-disc statement** (`DiscOne r`): no rational point `(X, Y) ≠ (1, 1)`
   on `5 Y² = 4 X^r + 1` lies in the `r`-adic residue disc `v_r(X - 1) ≥ 1`, `v_r(Y - 1) ≥ 1`.
4. **The four published theorems assumed as explicit hypotheses** (`FiveFiveR.Known.*`), with exact
   bibliographic citations:
   * `DahmenSiksekFiveDvd` — Dahmen and Siksek (2014), Proposition 3.3 (solutions with `5 ∣ z`).
   * `BCDFSecondCase` — Billerey, Chen, Dieulefait, and Freitas (2019), Theorem 3 (solutions with
     `r ∣ z`).
   * `KummerRadicalClassGalois` — a consequence of Leopoldt (1958), not printed there as one
     statement: p. 165 `(0)`, Hilfssatz 2 (p. 169), the Artin isomorphism (p. 170) and
     relation `(9)` (p. 171).
   * `LeopoldtReflectionZeroGalois` — Leopoldt (1958), p. 165 `(0)` and p. 170, Satz 1.
5. **The target propositions** (`MainTheorem` for any `r` passing the five tests, and
   `MainTheorem372` for the explicit list `covered372`).
-/

@[expose] public section

namespace FiveFiveR

open Finset Polynomial NumberField IsDedekindDomain

/-! ## 1. The Diophantine equations -/

/-- Three integers `x, y, z` have greatest common divisor `1`. For `x ^ 5 + y ^ 5 = z ^ r` with
`r ≥ 1`, any prime dividing two of `x, y, z` divides the third, so `GcdOne x y z` is equivalent to
pairwise coprimality. -/
def GcdOne (x y z : ℤ) : Prop :=
  Int.gcd (Int.gcd x y : ℤ) z = 1

/-- **Signed integer form (nontriviality):** every integer solution of `x ^ 5 + y ^ 5 = z ^ r` with
`gcd(x, y, z) = 1` satisfies `x * y * z = 0`. -/
def NoNontrivialCoprimeSolution (r : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ r → GcdOne x y z → x * y * z = 0

/-- **Signed integer form (explicit trivial list), for odd `r`:** every integer solution of
`x ^ 5 + y ^ 5 = z ^ r` with `gcd(x, y, z) = 1` is one of the six trivial solutions
`(±1, ∓1, 0)`, `(±1, 0, ±1)`, `(0, ±1, ±1)`. The list is the right one only for odd `r`: for
even `r` the triple `(1, 0, -1)` is a further coprime solution (at `r = 2` the proposition is
false). Every `r` passing the five tests is an odd prime. -/
def OnlyTrivialCoprimeSolutions (r : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ r → GcdOne x y z →
    (x, y, z) ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1),
      (0, 1, 1), (0, -1, -1)]

/-- **Positive integer form across all three exponent orders:** for positive pairwise-coprime
natural numbers `A, B, C` (bases equal to `1` allowed), none of `A ^ 5 + B ^ 5 = C ^ r`,
`A ^ 5 + B ^ r = C ^ 5`, or `A ^ r + B ^ 5 = C ^ 5` holds. Since `5` is odd, negating a fifth-power
base moves it across the equality, so the signed integer form covers all three placements. -/
def NoPrimitiveFiveFiveR (r : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A.Coprime C → B.Coprime C →
    A ^ 5 + B ^ 5 ≠ C ^ r ∧ A ^ 5 + B ^ r ≠ C ^ 5 ∧ A ^ r + B ^ 5 ≠ C ^ 5

/-! ## 2. The five finite arithmetic tests `(C1)` to `(C5)` -/

/-- The quotient ring `(ℤ / r²ℤ)[X] / (X⁴ + X³ + X² + X + 1)` modeling `ℤ[ζ₅] / (r²)`. -/
abbrev RingModSq (r : ℕ) : Type :=
  AdjoinRoot (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod (r ^ 2))[X])

/-- The image of `X` (`ζ₅`) in `RingModSq r`. -/
noncomputable def zeta5ModSq (r : ℕ) : RingModSq r :=
  AdjoinRoot.root (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod (r ^ 2))[X])

/-- Residue degree `f = ord_5(r)` for primes `r ≠ 5`: `1` if `r ≡ 1 (mod 5)`, `2` if
`r ≡ 4 (mod 5)`, and `4` if `r ≡ 2, 3 (mod 5)`. -/
def resDeg (r : ℕ) : ℕ :=
  if r % 5 = 1 then 1 else if r % 5 = 4 then 2 else 4

/-- Exponent `M = r ^ f - 1` annihilating `(ℤ[ζ₅] / (r))ˣ`. -/
def expM (r : ℕ) : ℕ :=
  r ^ resDeg r - 1

/-- Multiplicative cyclotomic condition at `(x : y) ∈ ℙ¹(ℤ / r²ℤ)`:
`(x + ζ₅ y) ^ M = (x + y) ^ M · ((1 + ζ₅) ^ M) ^ j` in `RingModSq r` for some `0 ≤ j < r`. -/
def InB1Mul (r : ℕ) (x y : ZMod (r ^ 2)) : Prop :=
  let ζ := zeta5ModSq r
  let M := expM r
  ∃ j < r,
    (AdjoinRoot.of _ x + ζ * AdjoinRoot.of _ y) ^ M =
      (AdjoinRoot.of _ (x + y)) ^ M * ((1 + ζ) ^ M) ^ j

/-- **Test `(C1)`:** on the two projective charts `(t : 1)` and `(1 : s)` of `ℙ¹(ℤ / r²ℤ)`, the
only points with `r ∤ x ^ 5 + y ^ 5` satisfying `InB1Mul` are `(0 : 1)` and `(1 : 0)`. -/
def CyclotomicTest (r : ℕ) : Prop :=
  (∀ t < r ^ 2, ¬r ∣ t ^ 5 + 1 → InB1Mul r (t : ZMod (r ^ 2)) 1 → t = 0) ∧
    ∀ s < r ^ 2, ¬r ∣ 1 + s ^ 5 → InB1Mul r 1 (s : ZMod (r ^ 2)) → s = 0

/-- **Test `(C2)`:** `r ≡ 2` or `3 (mod 5)` (equivalently, `5` is not a square modulo `r` and `r`
is inert in `ℚ(ζ₅)`). -/
def NonResidueFive (r : ℕ) : Prop :=
  r % 5 = 2 ∨ r % 5 = 3

/-- `r` is a base-`2` Wieferich number: `r ^ 2 ∣ 2 ^ (r - 1) - 1`. **Test `(C3)`** is
`¬Wieferich r`. -/
def Wieferich (r : ℕ) : Prop :=
  r ^ 2 ∣ 2 ^ (r - 1) - 1

/-- The primitive quadratic Dirichlet character `χ₅` modulo `5`, written on natural numbers:
`+1` at `±1 (mod 5)`, `-1` at `±2 (mod 5)`, and `0` at multiples of `5`. -/
def chi5 (a : ℕ) : ℤ :=
  if a % 5 = 1 ∨ a % 5 = 4 then 1 else if a % 5 = 2 ∨ a % 5 = 3 then -1 else 0

/-- Generalized Bernoulli number `B_{n, χ₅} = 5 ^ (n - 1) ∑_{a=1}^5 χ₅(a) B_n(a / 5)`, defined
directly from Mathlib's Bernoulli polynomial `Polynomial.bernoulli n`. -/
noncomputable def Bchi5 (n : ℕ) : ℚ :=
  (5 : ℚ) ^ ((n : ℤ) - 1) *
    ∑ a ∈ Icc 1 5, (chi5 a : ℚ) * (Polynomial.bernoulli n).eval ((a : ℚ) / 5)

/-- **Test `(C4)`:** `r` does not divide the reduced numerator of `B_{n, χ₅}` for any even `n`
with `2 ≤ n ≤ r - 1`. -/
def BernoulliTest (r : ℕ) : Prop :=
  ∀ n, 2 ≤ n → n ≤ r - 1 → Even n → ¬(r : ℤ) ∣ (Bchi5 n).num

/-- Auxiliary finite sum `T_k(j) = ∑_{i=0}^j C(j, i) 4^i / (i + 1)^k` in `ZMod r`. -/
def Tsum (r k j : ℕ) : ZMod r :=
  ∑ i ∈ range (j + 1), (j.choose i : ZMod r) * 4 ^ i * (((i + 1 : ℕ) : ZMod r)⁻¹) ^ k

/-- The `2 × 2` Chabauty determinant `Δ(r) = T₂(g - 1) T₂(g - 2) - T₁(g - 1) T₃(g - 2)` in `ZMod r`,
where `g = (r - 1) / 2`. **Test `(C5)`** is `Delta r ≠ 0`. -/
def Delta (r : ℕ) : ZMod r :=
  Tsum r 2 ((r - 1) / 2 - 1) * Tsum r 2 ((r - 1) / 2 - 2) -
    Tsum r 1 ((r - 1) / 2 - 1) * Tsum r 3 ((r - 1) / 2 - 2)

/-- **`r` passes all five tests:** `r` is a prime `≥ 7` satisfying `(C1)` to `(C5)`. -/
def PassesFiveTests (r : ℕ) : Prop :=
  r.Prime ∧ 7 ≤ r ∧ CyclotomicTest r ∧ NonResidueFive r ∧ ¬Wieferich r ∧
    BernoulliTest r ∧ Delta r ≠ 0

/-! ## 3. The residue-disc statement on `5 Y ^ 2 = 4 X ^ r + 1` -/

/-- No rational point `(X, Y)` of `5 Y ^ 2 = 4 X ^ r + 1` with `X ≠ 1` satisfies both
`v_r(X - 1) ≥ 1` and `v_r(Y - 1) ≥ 1` (the `r`-adic residue disc of `(1, 1)` contains only
`(1, 1)`). -/
def DiscOne (r : ℕ) : Prop :=
  ∀ X Y : ℚ, 5 * Y ^ 2 = 4 * X ^ r + 1 → X ≠ 1 → 1 ≤ padicValRat r (X - 1) →
    ¬(1 ≤ padicValRat r (Y - 1))

/-! ## 4. Published theorems entered as explicit hypotheses -/

namespace Known

/-- **Dahmen and Siksek (2014), Proposition 3.3 (solutions with `5 ∣ z`).**
For every integer `l ≥ 2`, every integer solution of `x ^ 5 + y ^ 5 = z ^ l` with
`gcd(x, y, z) = 1` and `5 ∣ z` satisfies `x * y * z = 0`.

Citation: S. R. Dahmen and S. Siksek, *Perfect powers expressible as sums of two fifth or seventh
powers*, Acta Arith. 164 (2014), no. 1, 65–100, Proposition 3.3, p. 70 (`doi:10.4064/aa164-1-5`;
`arXiv:1309.4030v2`, p. 7). Unconditional. -/
def DahmenSiksekFiveDvd : Prop :=
  ∀ l : ℕ, 2 ≤ l → ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ l → GcdOne x y z →
    (5 : ℤ) ∣ z → x * y * z = 0

/-- **Billerey, Chen, Dieulefait, and Freitas (2019), Theorem 3 (solutions with `p ∣ z`, case
`d = 1`).**
For every prime `p`, every integer solution of `x ^ 5 + y ^ 5 = z ^ p` with `gcd(x, y, z) = 1` and
`p ∣ z` satisfies `x * y * z = 0`.

Citation: N. Billerey, I. Chen, L. Dieulefait, and N. Freitas, *A multi-Frey approach to Fermat
equations of signature `(r, r, p)`*, Trans. Amer. Math. Soc. 371 (2019), no. 12, 8651–8677,
Theorem 3 (`doi:10.1090/tran/7477`; `arXiv:1703.06530v4`, p. 3). Unconditional. -/
def BCDFSecondCase : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ p → GcdOne x y z →
    (p : ℤ) ∣ z → x * y * z = 0

/-- Unramifiedness of a Kummer radical extension `K(a ^ {1/l}) / K` at all finite and infinite
places: there exists a number-field extension `L / K` generated by an `l`-th root `α` of `a` with
no real embeddings (`IsEmpty (L →+* ℝ)`) such that every prime ideal `𝔓` of `𝓞 K` is unramified
in `𝓞 L`. -/
def IsUnramifiedKummerExt (K : Type u) [Field K] [NumberField K] (l : ℕ) (a : Kˣ) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (α : L),
    Algebra.adjoin K {α} = ⊤ ∧ α ^ l = algebraMap K L a ∧
      IsEmpty (L →+* ℝ) ∧
      ∀ 𝔓 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔓.asIdeal

/-- **A consequence of Leopoldt (1958): Kummer duality for unramified radical extensions of Galois
number fields.**
Let `K / ℚ` be a Galois number field with abelian automorphism group, `l` an odd prime not dividing
`[K : ℚ]`, and `ζ ∈ K` a primitive `l`-th root of unity with cyclotomic character `ω`. If `a ∈ Kˣ`
is not an `l`-th power in `Kˣ`, generates an everywhere unramified degree-`l` Kummer extension
(`IsUnramifiedKummerExt K l a`), and lies in the `Ψ`-eigenspace of `Kˣ / (Kˣ)^l`, then the
`l`-torsion of the ideal class group `ClassGroup (𝓞 K)` has a nontrivial element in the mirror
eigenspace `ω Ψ⁻¹`.

Source: H.-W. Leopoldt, *Zur Struktur der `l`-Klassengruppe galoisscher Zahlkörper*, J. reine
angew. Math. 199 (1958), 165–174 (`doi:10.1515/crll.1958.199.165`). The statement is not printed
there as one sentence; it is a consequence of what the paper proves, under its standing
hypotheses `(0)` (p. 165): Hilfssatz 2 (p. 169: the `l`-class group is `G`-isomorphic to the group
of classes of `l`-power order), the Artin isomorphism (p. 170: the `l`-class group is
`G`-isomorphic to the Galois group of the `l`-class field) and relation `(9)` (p. 171: a radical
class in the `Φ̄`-part pairs only with the `Φ`-part of that Galois group), specialised to an
abelian Galois group and characters with values in `(ℤ/l)ˣ`. -/
def KummerRadicalClassGalois : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    ¬ l ∣ Module.finrank ℚ K → ∀ ζ : K, IsPrimitiveRoot ζ l →
    (∀ f g : K ≃+* K, f * g = g * f) →
    ∀ ω Ψ : (K ≃+* K) →* (ZMod l)ˣ, (∀ f, f ζ = ζ ^ ((ω f : (ZMod l)ˣ) : ZMod l).val) →
    ∀ a : Kˣ, (¬∃ b : Kˣ, a = b ^ l) →
      IsUnramifiedKummerExt K l a →
      (∀ f : K ≃+* K, ∃ b : Kˣ, Units.map f.toMonoidHom a
        = a ^ ((Ψ f : (ZMod l)ˣ) : ZMod l).val * b ^ l) →
      ∃ c : ClassGroup (𝓞 K), c ≠ 1 ∧ c ^ l = 1 ∧ ∀ f : K ≃+* K,
        ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
          = c ^ ((ω f * (Ψ f)⁻¹ : (ZMod l)ˣ) : ZMod l).val

/-- **Leopoldt (1958), Satz 1 (reflection inequality in the rank-zero abelian Galois case).**
Let `K / ℚ` be a Galois number field with abelian automorphism group, `l` an odd prime not dividing
`[K : ℚ]`, `ζ ∈ K` a primitive `l`-th root of unity with cyclotomic character `ω`, and
`Φbar = ω Φ⁻¹`. If both `(𝓞 K)ˣ / ((𝓞 K)ˣ)^l` and `ClassGroup (𝓞 K)[l]` have trivial
`Φbar`-eigenspace, then `ClassGroup (𝓞 K)[l]` has trivial `Φ`-eigenspace (`e_Φ ≤ e_Φbar + δ_Φbar`).

Citation: H.-W. Leopoldt, *Zur Struktur der `l`-Klassengruppe galoisscher Zahlkörper*, J. reine
angew. Math. 199 (1958), 165–174 (`doi:10.1515/crll.1958.199.165`), standing hypotheses `(0)` on
p. 165 and Satz 1 ("Insbesondere ist demnach `e_Φ̄ ≥ e_Φ − δ_Φ̄`") on p. 170. -/
def LeopoldtReflectionZeroGalois : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    ¬ l ∣ Module.finrank ℚ K → ∀ ζ : K, IsPrimitiveRoot ζ l →
    (∀ f g : K ≃+* K, f * g = g * f) →
    ∀ ω Φ Φbar : (K ≃+* K) →* (ZMod l)ˣ, (∀ f, f ζ = ζ ^ ((ω f : (ZMod l)ˣ) : ZMod l).val) →
      (∀ f, Φbar f = ω f * (Φ f)⁻¹) →
      (∀ u : (𝓞 K)ˣ, (∀ f : K ≃+* K, ∃ v : (𝓞 K)ˣ,
          Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom u
            = u ^ ((Φbar f : (ZMod l)ˣ) : ZMod l).val * v ^ l) → ∃ w : (𝓞 K)ˣ, u = w ^ l) →
      (∀ c : ClassGroup (𝓞 K), c ^ l = 1 → (∀ f : K ≃+* K,
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
            = c ^ ((Φbar f : (ZMod l)ˣ) : ZMod l).val) → c = 1) →
      ∀ c : ClassGroup (𝓞 K), c ^ l = 1 → (∀ f : K ≃+* K,
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
            = c ^ ((Φ f : (ZMod l)ˣ) : ZMod l).val) → c = 1

end Known

/-! ## 5. The target propositions -/

/-- **Stage 1 (reduction to the residue disc):** from the two modular-method inputs and the
residue-disc property `DiscOne r`, any exponent `r` passing the five tests admits no nontrivial
coprime integer solution of `x ^ 5 + y ^ 5 = z ^ r` and no positive pairwise-coprime solution in
any of the three exponent placements `(5, 5, r)`, `(5, r, 5)`, `(r, 5, 5)`. -/
def Stage1Theorem : Prop :=
  Known.DahmenSiksekFiveDvd →
  Known.BCDFSecondCase →
  ∀ r : ℕ, PassesFiveTests r → DiscOne r →
    NoPrimitiveFiveFiveR r ∧ NoNontrivialCoprimeSolution r ∧ OnlyTrivialCoprimeSolutions r

/-- **The main theorem (criterion form):** assuming the four published theorems in `Known`, every
prime `r ≥ 7` passing the five finite tests `(C1)`–`(C5)` admits no positive pairwise-coprime
solution of `A ^ 5 + B ^ 5 = C ^ r`, `A ^ 5 + B ^ r = C ^ 5`, or `A ^ r + B ^ 5 = C ^ 5`, and the
only coprime integer solutions of `x ^ 5 + y ^ 5 = z ^ r` are the six trivial ones with
`x * y * z = 0`. -/
def MainTheorem : Prop :=
  Known.DahmenSiksekFiveDvd →
  Known.BCDFSecondCase →
  Known.KummerRadicalClassGalois →
  Known.LeopoldtReflectionZeroGalois →
  ∀ r : ℕ, PassesFiveTests r →
    NoPrimitiveFiveFiveR r ∧ NoNontrivialCoprimeSolution r ∧ OnlyTrivialCoprimeSolutions r

/-- **The main theorem on the explicit 372-prime list `< 10,000`:** given that every entry of
`covered372` passes the five finite tests, the same conclusion holds for all 372 primes in
`covered372`. -/
def MainTheorem372 : Prop :=
  Known.DahmenSiksekFiveDvd →
  Known.BCDFSecondCase →
  Known.KummerRadicalClassGalois →
  Known.LeopoldtReflectionZeroGalois →
  (∀ r ∈ covered372, PassesFiveTests r) →
  ∀ r ∈ covered372,
    NoPrimitiveFiveFiveR r ∧ NoNontrivialCoprimeSolution r ∧ OnlyTrivialCoprimeSolutions r

end FiveFiveR

end
