/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Known.SmallSignatures
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# The descent from `x ^ 5 + y ^ 5 = z ^ p` to the curve `5 Y ^ 2 = 4 X ^ p + 1`

A published argument (Dahmen–Siksek, arXiv:1309.4030v2, Lemma 2.2 and Lemma 3.1, pp. 5–6;
restated by Stoll, arXiv:1506.04286v2, Proposition 8.1, p. 29), written out in Lean. Nothing
here is new mathematics and nothing here proves any case of `GenFermat.Conjecture` outright: the
two closing steps are published theorems that enter as named hypotheses. Every proof in this
file is complete.

Write `H5 x y = x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4`, so that
`(x + y) * H5 x y = x ^ 5 + y ^ 5`.

## Proved outright

* `GenFermat.add_mul_H5`, `GenFermat.five_mul_sq_add_sq_sq`: the factorization and the identity
  `5 * (x ^ 2 + y ^ 2) ^ 2 = 4 * H5 x y + (x + y) ^ 4`.
* `GenFermat.dvd_five_of_dvd_add_of_dvd_H5`, `GenFermat.isCoprime_add_H5`: for coprime `x`, `y` a common
  divisor of `x + y` and `H5 x y` divides `5`, and the two are coprime when `5 ∤ x + y`.
* `GenFermat.exists_pow_of_five_five`: for odd `p`, coprime `x`, `y`, `x ^ 5 + y ^ 5 = z ^ p` and
  `5 ∤ z`: `x + y = z₁ ^ p` and `H5 x y = z₂ ^ p` with `z₁`, `z₂` coprime, `z = z₁ * z₂` and
  `z₁ ≠ 0`. No sign is lost because `p` is odd.
* `GenFermat.curve_point`, `GenFermat.exists_curve_point`: then
  `(X, Y) = (z₂ / z₁ ^ 4, (x ^ 2 + y ^ 2) / z₁ ^ (2 * p))` is a rational point of
  `5 * Y ^ 2 = 4 * X ^ p + 1`, and `GenFermat.curve_point_pos`: its `Y` is positive.

Only `Odd p` is used; that `p` is prime is not needed for the descent.

## The two published inputs (hypotheses, each a `def ... : Prop`)

* `GenFermat.Known.StollCurve p`: the affine rational points of the curve are `(1, 1)` and `(1, -1)`.
  `GenFermat.Known.Stoll88` is Stoll's Theorem 8.8 in its unconditional range, the primes
  `7 ≤ p ≤ 19`.
* `GenFermat.Known.DahmenSiksekFiveDvdAt l`: no primitive solution of `x ^ 5 + y ^ 5 = z ^ l` with
  `5 ∣ z` and `x * y * z ≠ 0`. `GenFermat.Known.DahmenSiksekFiveDvd` is Dahmen–Siksek Proposition 3.3,
  the same for every `l ≥ 2`.

## Conclusions

* `GenFermat.five_five_trivial`: for odd `p`, the two inputs at `p` give that every coprime solution of
  `x ^ 5 + y ^ 5 = z ^ p` is one of `(1, -1, 0)`, `(-1, 1, 0)`, `(1, 0, 1)`, `(-1, 0, -1)`,
  `(0, 1, 1)`, `(0, -1, -1)`; `GenFermat.five_five_listed` shows each of the six is a solution.
* `GenFermat.not_isPrimitiveSolution_five_five`: so no primitive solution in positive integers of
  signature `(5, 5; p)`, `(5, p; 5)` or `(p, 5; 5)`.
* `GenFermat.not_isPrimitiveSolution_five_five_of_stoll`: from the two published theorems, this holds
  for `p = 7, 11, 13, 17, 19`.

## Trivial solutions

The four with `x * y = 0` have `5 ∤ z` and all map to the point `(1, 1)` (the `Y` coordinate of
the descent is positive by `curve_point_pos`, so `(1, -1)` is never reached). The two with
`z = 0` have `x + y = 0`, hence `z₁ = 0` and no affine point: on the complete curve they go to
the point at infinity, which
the affine statement `Known.StollCurve` does not mention. They have `5 ∣ z` and belong to the
second input, whose conclusion `x * y * z = 0` holds for them. The `example`s at the end check
these facts and that each hypothesis is needed.
-/

@[expose] public section

namespace GenFermat

/-! ### The algebra -/

/-- The cofactor of `x + y` in `x ^ 5 + y ^ 5`. -/
def H5 (x y : ℤ) : ℤ := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4

theorem add_mul_H5 (x y : ℤ) : (x + y) * H5 x y = x ^ 5 + y ^ 5 := by
  unfold H5
  ring

/-- Dahmen–Siksek (3.4). -/
theorem five_mul_sq_add_sq_sq (x y : ℤ) :
    5 * (x ^ 2 + y ^ 2) ^ 2 = 4 * H5 x y + (x + y) ^ 4 := by
  unfold H5
  ring

/-- `H5 x y` is `5 * y ^ 4` modulo `x + y`. -/
theorem H5_eq (x y : ℤ) :
    H5 x y = 5 * y ^ 4 + (x + y) * (x ^ 3 - 2 * x ^ 2 * y + 3 * x * y ^ 2 - 4 * y ^ 3) := by
  unfold H5
  ring

private theorem prime_five_int : Prime (5 : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- Dahmen–Siksek Lemma 2.2 for the exponent `5`, first statement: for coprime `x`, `y` a common
divisor of `x + y` and `H5 x y` divides `5`. -/
theorem dvd_five_of_dvd_add_of_dvd_H5 {x y d : ℤ} (hxy : IsCoprime x y) (hs : d ∣ x + y)
    (hH : d ∣ H5 x y) : d ∣ 5 := by
  have hsy : IsCoprime (x + y) y := by simpa using hxy.add_mul_left_left 1
  have hdy : IsCoprime d (y ^ 4) := (hsy.of_isCoprime_of_dvd_left hs).pow_right
  have h5 : d ∣ 5 * y ^ 4 := by
    have := Dvd.dvd.sub hH (Dvd.dvd.mul_right hs
      (x ^ 3 - 2 * x ^ 2 * y + 3 * x * y ^ 2 - 4 * y ^ 3))
    rwa [H5_eq, add_sub_cancel_right] at this
  exact hdy.dvd_of_dvd_mul_right h5

/-- For coprime `x`, `y` with `5 ∤ x + y`, the factors `x + y` and `H5 x y` are coprime. -/
theorem isCoprime_add_H5 {x y : ℤ} (hxy : IsCoprime x y) (h5 : ¬(5 : ℤ) ∣ x + y) :
    IsCoprime (x + y) (H5 x y) := by
  have hsy : IsCoprime (x + y) y := by simpa using hxy.add_mul_left_left 1
  have hs5 : IsCoprime (x + y) 5 := (prime_five_int.coprime_iff_not_dvd.mpr h5).symm
  have h : IsCoprime (x + y) (5 * y ^ 4) := hs5.mul_right hsy.pow_right
  rw [H5_eq]
  exact h.add_mul_left_right _

/-! ### The descent -/

/-- **The descent** (Dahmen–Siksek Lemma 3.1, (3.5)). For odd `p`, coprime integers `x`, `y` and
`x ^ 5 + y ^ 5 = z ^ p` with `5 ∤ z`: the factors `x + y` and `H5 x y` are `p`-th powers of
coprime integers `z₁`, `z₂` with `z = z₁ * z₂`, and `z₁ ≠ 0`. -/
theorem exists_pow_of_five_five {p : ℕ} (hp : Odd p) {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ 5 + y ^ 5 = z ^ p) (h5 : ¬(5 : ℤ) ∣ z) :
    ∃ z₁ z₂ : ℤ, x + y = z₁ ^ p ∧ H5 x y = z₂ ^ p ∧ z = z₁ * z₂ ∧ IsCoprime z₁ z₂ ∧ z₁ ≠ 0 := by
  have hprod : (x + y) * H5 x y = z ^ p := by rw [add_mul_H5, h]
  have h5s : ¬(5 : ℤ) ∣ x + y := fun hd =>
    h5 (prime_five_int.dvd_of_dvd_pow (hprod ▸ hd.mul_right _))
  have hcop := isCoprime_add_H5 hxy h5s
  obtain ⟨z₁, hz₁⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hp hprod
  obtain ⟨z₂, hz₂⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hp hprod
  have hz : z = z₁ * z₂ := hp.strictMono_pow.injective (by
    show z ^ p = (z₁ * z₂) ^ p
    rw [mul_pow, ← hz₁, ← hz₂, hprod])
  refine ⟨z₁, z₂, hz₁, hz₂, hz, ?_, ?_⟩
  · rw [hz₁, hz₂] at hcop
    exact (IsCoprime.pow_iff hp.pos hp.pos).mp hcop
  · rintro rfl
    exact h5 (by rw [hz, zero_mul]; exact dvd_zero _)

/-- **The point on the curve.** If `x + y = z₁ ^ p` with `z₁ ≠ 0` and `H5 x y = z₂ ^ p`, then
`(X, Y) = (z₂ / z₁ ^ 4, (x ^ 2 + y ^ 2) / z₁ ^ (2 * p))` satisfies `5 * Y ^ 2 = 4 * X ^ p + 1`. -/
theorem curve_point {p : ℕ} {x y z₁ z₂ : ℤ} (hz₁ : z₁ ≠ 0) (hs : x + y = z₁ ^ p)
    (hH : H5 x y = z₂ ^ p) :
    5 * (((x ^ 2 + y ^ 2 : ℤ) : ℚ) / (z₁ : ℚ) ^ (2 * p)) ^ 2
      = 4 * ((z₂ : ℚ) / (z₁ : ℚ) ^ 4) ^ p + 1 := by
  have hq : (z₁ : ℚ) ≠ 0 := by exact_mod_cast hz₁
  have key : (5 : ℚ) * ((x ^ 2 + y ^ 2 : ℤ) : ℚ) ^ 2 = 4 * (z₂ : ℚ) ^ p + ((z₁ : ℚ) ^ p) ^ 4 := by
    have := five_mul_sq_add_sq_sq x y
    rw [hH, hs] at this
    exact_mod_cast this
  have e1 : ((z₁ : ℚ) ^ (2 * p)) ^ 2 = ((z₁ : ℚ) ^ p) ^ 4 := by ring
  have e2 : ((z₁ : ℚ) ^ 4) ^ p = ((z₁ : ℚ) ^ p) ^ 4 := by ring
  have hq4 : ((z₁ : ℚ) ^ p) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq)
  rw [div_pow, div_pow, e1, e2]
  field_simp
  linarith

/-- The `Y` coordinate of that point is positive, so the descent never reaches `(1, -1)`. -/
theorem curve_point_pos {p : ℕ} {x y z₁ : ℤ} (hz₁ : z₁ ≠ 0) (hs : x + y = z₁ ^ p) :
    0 < ((x ^ 2 + y ^ 2 : ℤ) : ℚ) / (z₁ : ℚ) ^ (2 * p) := by
  have hq : (z₁ : ℚ) ≠ 0 := by exact_mod_cast hz₁
  have hs0 : x + y ≠ 0 := hs ▸ pow_ne_zero _ hz₁
  have hnum : 0 < x ^ 2 + y ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · have hy : y ≠ 0 := by simpa using hs0
      positivity
    · positivity
  have hden : 0 < (z₁ : ℚ) ^ (2 * p) := by
    rw [pow_mul]
    positivity
  exact div_pos (by exact_mod_cast hnum) hden

/-- The descent and the point together: a coprime solution of `x ^ 5 + y ^ 5 = z ^ p` with `p`
odd and `5 ∤ z` gives an explicit rational point of `5 * Y ^ 2 = 4 * X ^ p + 1`. -/
theorem exists_curve_point {p : ℕ} (hp : Odd p) {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ 5 + y ^ 5 = z ^ p) (h5 : ¬(5 : ℤ) ∣ z) :
    ∃ z₁ z₂ : ℤ, z₁ ≠ 0 ∧ x + y = z₁ ^ p ∧ H5 x y = z₂ ^ p ∧ z = z₁ * z₂ ∧
      5 * (((x ^ 2 + y ^ 2 : ℤ) : ℚ) / (z₁ : ℚ) ^ (2 * p)) ^ 2
        = 4 * ((z₂ : ℚ) / (z₁ : ℚ) ^ 4) ^ p + 1 := by
  obtain ⟨z₁, z₂, hs, hH, hz, -, hz₁⟩ := exists_pow_of_five_five hp hxy h h5
  exact ⟨z₁, z₂, hz₁, hs, hH, hz, curve_point hz₁ hs hH⟩

/-! ### The two published inputs -/

namespace Known

/-- The curve `5 * Y ^ 2 = 4 * X ^ p + 1` has no affine rational point other than `(1, 1)` and
`(1, -1)`. A statement about one exponent `p`; whether it is a theorem depends on `p`, see
`Stoll88`. The complete curve has one more rational point, at infinity, for every odd `p`; an
affine statement cannot and does not mention it. -/
def StollCurve (p : ℕ) : Prop :=
  ∀ X Y : ℚ, 5 * Y ^ 2 = 4 * X ^ p + 1 → X = 1 ∧ (Y = 1 ∨ Y = -1)

/-- **Stoll**, *Chabauty without the Mordell–Weil group*, arXiv:1506.04286v2, Theorem 8.8
(p. 32): "For `7 ≤ p ≤ 53` prime, we have (assuming GRH when `p ≥ 23`)
`C'_p(ℚ) = {∞, (1, 1), (1, -1)}`", where `C'_p : 5 y ^ 2 = 4 x ^ p + 1` (Proposition 8.1, p. 29).
Only the part that does not assume GRH is entered: the primes `7 ≤ p ≤ 19`.

Audit record. Field: `ℚ`. The source speaks of the complete curve; its affine part is smooth, so
its rational points other than `∞` are exactly the pairs `(X, Y)` of rationals satisfying the
equation, and the source's statement gives `StollCurve p`. Signs: both `(1, 1)` and `(1, -1)` are
points. Exponents: `p = 7, 11, 13, 17, 19` only; for `23 ≤ p ≤ 53` the source assumes GRH and
those are not entered. The statement is false for `p = 1, 2, 3` (checked below) and is said by
the source to hold for `p = 5` (p. 29), which is not entered. The proof is computational (class
groups and units of `ℚ(2 ^ (1 / p))`, a 2-Selmer group computation); the computations were not
re-run here. Published version (Springer, 2017) not read. -/
def Stoll88 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 19 → StollCurve p

/-- For one exponent `l`: a solution of `x ^ 5 + y ^ 5 = z ^ l` in integers with
`gcd (x, y, z) = 1` and `5 ∣ z` has `x * y * z = 0`. See `DahmenSiksekFiveDvd`. -/
def DahmenSiksekFiveDvdAt (l : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ l → GcdOne x y z → (5 : ℤ) ∣ z → x * y * z = 0

/-- **Dahmen–Siksek**, *Perfect powers expressible as sums of two fifth or seventh powers*,
arXiv:1309.4030v2, Proposition 3.3 (p. 7): "Let `l ≥ 2` be an integer. There are no non-trivial
primitive integer solutions to (1.2) with `5 | z`", where (1.2) is `x ^ 5 + y ^ 5 = z ^ l`.

Audit record. Ring: `ℤ`, all signs. Primitive: "`x, y, z` are coprime" (p. 1), read as
`gcd (x, y, z) = 1` (`GcdOne`), the weaker reading, so the statement here is at least as strong
as either. Non-trivial: `x * y * z ≠ 0` (p. 1); the solutions `(±1, ∓1, 0)` have `5 ∣ z` and are
trivial, so the conclusion cannot be `False`. Exponents: every integer `l ≥ 2`; the proof in the
source (Section 3.2, pp. 10–12, a Frey curve and level lowering, with `l = 17` by a method of
Kraus) is for primes `l ≥ 7`; the rest is covered by the words "taking into account previously
solved small exponent cases" (p. 7), which by p. 3 are `l = 2, 3` (Poonen) and `l = 5` (Fermat).
The reduction of a composite `l` to a prime factor is immediate and is not written in the source.
The cited small cases were not read for this entry. Unconditional. The statement is false for
`l = 1` (checked below). Journal version (Acta Arith. 164 (2014) 65–100) not read. -/
def DahmenSiksekFiveDvd : Prop :=
  ∀ l : ℕ, 2 ≤ l → DahmenSiksekFiveDvdAt l

end Known

/-! ### The conclusion -/

/-- A coprime solution of `x ^ 5 + y ^ 5 = z ^ p` (`p` odd) with `x * y * z = 0` is one of the six
trivial ones. -/
theorem mem_trivial_of_mul_eq_zero {p : ℕ} (hp : Odd p) {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ 5 + y ^ 5 = z ^ p) (h0 : x * y * z = 0) :
    (x, y, z) ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1),
      (0, -1, -1)] := by
  have hinj := hp.strictMono_pow (R := ℤ) |>.injective
  have h5inj := (by decide : Odd 5).strictMono_pow (R := ℤ) |>.injective
  have hroot : ∀ u : ℤ, (u = 1 ∨ u = -1) → z ^ p = u ^ 5 → z = u := by
    rintro u (rfl | rfl) hu
    · exact hinj (by simpa using hu)
    · exact hinj (by simpa [hp.neg_one_pow] using hu)
  rcases mul_eq_zero.mp h0 with hxy0 | rfl
  · rcases mul_eq_zero.mp hxy0 with rfl | rfl
    · have hy := Int.isUnit_iff.mp (isCoprime_zero_left.mp hxy)
      have hz := hroot y hy (by rw [← h]; ring)
      rcases hy with rfl | rfl <;> simp [hz]
    · have hx := Int.isUnit_iff.mp (isCoprime_zero_right.mp hxy)
      have hz := hroot x hx (by rw [← h]; ring)
      rcases hx with rfl | rfl <;> simp [hz]
  · have hx : x = -y := h5inj (by
      show x ^ 5 = (-y) ^ 5
      rw [zero_pow hp.pos.ne'] at h
      rw [Odd.neg_pow (by decide)]
      linarith)
    subst hx
    have hy := Int.isUnit_iff.mp (isCoprime_zero_left.mp (by simpa using hxy.add_mul_left_left 1))
    rcases hy with rfl | rfl <;> simp

/-- Each of the six trivial triples is a coprime solution, for every odd `p`. -/
theorem five_five_listed {p : ℕ} (hp : Odd p) :
    ∀ t ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1),
      (0, -1, -1)], t.1 ^ 5 + t.2.1 ^ 5 = t.2.2 ^ p ∧ IsCoprime t.1 t.2.1 := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hp.neg_one_pow, zero_pow hp.pos.ne', isCoprime_zero_left, isCoprime_zero_right,
      isCoprime_one_left, isCoprime_one_right]

/-- **The two inputs give `x * y * z = 0`.** For odd `p`, if the curve
`5 * Y ^ 2 = 4 * X ^ p + 1` has only the affine rational points `(1, ±1)` and there is no
non-trivial primitive solution with `5 ∣ z`, then every coprime integer solution of
`x ^ 5 + y ^ 5 = z ^ p` has `x * y * z = 0`. -/
theorem five_five_mul_eq_zero {p : ℕ} (hp : Odd p) (hC : Known.StollCurve p)
    (hDS : Known.DahmenSiksekFiveDvdAt p) {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ 5 + y ^ 5 = z ^ p) : x * y * z = 0 := by
  by_cases h5 : (5 : ℤ) ∣ z
  · exact hDS x y z h (Known.GcdOne.of_isCoprime z hxy) h5
  · obtain ⟨z₁, z₂, hz₁, hs, hH, -, hpt⟩ := exists_curve_point hp hxy h h5
    have hq : (z₁ : ℚ) ≠ 0 := by exact_mod_cast hz₁
    have hpow : ((z₁ : ℚ) ^ (2 * p)) = (((x + y) ^ 2 : ℤ) : ℚ) := by
      rw [hs]
      push_cast
      ring
    have hY := (hC _ _ hpt).2
    rw [hpow] at hY
    have hne : (((x + y) ^ 2 : ℤ) : ℚ) ≠ 0 := by
      rw [← hpow]
      exact pow_ne_zero _ hq
    have hxy0 : x * y = 0 := by
      rcases hY with hY | hY
      · rw [div_eq_one_iff_eq hne] at hY
        have : x ^ 2 + y ^ 2 = (x + y) ^ 2 := by exact_mod_cast hY
        nlinarith
      · rw [div_eq_iff hne] at hY
        have : x ^ 2 + y ^ 2 = -1 * (x + y) ^ 2 := by exact_mod_cast hY
        have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x + y)]
        rw [hx, zero_mul]
    rw [hxy0, zero_mul]

/-- **The conclusion in the form of Stoll's Proposition 8.1.** For odd `p`, the two inputs at `p`
give that the coprime integer solutions of `x ^ 5 + y ^ 5 = z ^ p` are exactly the six trivial
ones (`five_five_listed` is the converse). -/
theorem five_five_trivial {p : ℕ} (hp : Odd p) (hC : Known.StollCurve p)
    (hDS : Known.DahmenSiksekFiveDvdAt p) {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ 5 + y ^ 5 = z ^ p) :
    (x, y, z) ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1),
      (0, -1, -1)] :=
  mem_trivial_of_mul_eq_zero hp hxy h (five_five_mul_eq_zero hp hC hDS hxy h)

/-- For this equation `gcd (x, y, z) = 1` forces `x`, `y` coprime: a prime dividing `x` and `y`
divides `z ^ p`, hence `z`. So the two readings of "primitive" agree here. -/
theorem isCoprime_of_gcdOne {p : ℕ} {x y z : ℤ} (h : x ^ 5 + y ^ 5 = z ^ p)
    (hg : Known.GcdOne x y z) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have hqg : (q : ℤ) ∣ (Int.gcd x y : ℤ) := Int.natCast_dvd_natCast.mpr hqd
  have hqx : (q : ℤ) ∣ x := hqg.trans (Int.gcd_dvd_left x y)
  have hqy : (q : ℤ) ∣ y := hqg.trans (Int.gcd_dvd_right x y)
  have hqz : (q : ℤ) ∣ z := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow
    (h ▸ dvd_add (dvd_pow hqx (by norm_num)) (dvd_pow hqy (by norm_num)))
  have h1 : (q : ℤ) ∣ ((Int.gcd (Int.gcd x y : ℤ) z : ℕ) : ℤ) := Int.dvd_coe_gcd hqg hqz
  rw [show Int.gcd (Int.gcd x y : ℤ) z = 1 from hg] at h1
  exact hq.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1))

/-- The conclusion with "primitive" read as `gcd (x, y, z) = 1`, the form of the statements in
`GenFermat/Known/SmallSignatures.lean`. -/
theorem five_five_trivial_of_gcdOne {p : ℕ} (hp : Odd p) (hC : Known.StollCurve p)
    (hDS : Known.DahmenSiksekFiveDvdAt p) {x y z : ℤ} (h : x ^ 5 + y ^ 5 = z ^ p)
    (hg : Known.GcdOne x y z) :
    (x, y, z) ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1),
      (0, -1, -1)] :=
  five_five_trivial hp hC hDS (isCoprime_of_gcdOne h hg) h

/-- **No primitive solution in positive integers.** For odd `p`, the two inputs at `p` exclude
the signatures `(5, 5; p)`, `(5, p; 5)` and `(p, 5; 5)`. -/
theorem not_isPrimitiveSolution_five_five {p : ℕ} (hp : Odd p) (hC : Known.StollCurve p)
    (hDS : Known.DahmenSiksekFiveDvdAt p) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 p A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 p 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution p 5 5 A B C := by
  have := not_isPrimitiveSolution_of_int (s := 5) (t := p) (fun x y z hs =>
    mul_ne_zero (mul_ne_zero hs.x_ne_zero hs.y_ne_zero) hs.z_ne_zero
      (five_five_mul_eq_zero hp hC hDS hs.coprime_xy hs.eq))
  exact ⟨this.1, (this.2 (by decide)).1, (this.2 (by decide)).2⟩

/-- **From the two published theorems.** Stoll's Theorem 8.8 (unconditional range) and
Dahmen–Siksek's Proposition 3.3 exclude the signatures `(5, 5; p)`, `(5, p; 5)` and `(p, 5; 5)`
for the primes `7 ≤ p ≤ 19`, that is `p = 7, 11, 13, 17, 19`. -/
theorem not_isPrimitiveSolution_five_five_of_stoll (hS : Known.Stoll88)
    (hDS : Known.DahmenSiksekFiveDvd) {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h19 : p ≤ 19) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 p A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 p 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution p 5 5 A B C :=
  not_isPrimitiveSolution_five_five (hp.odd_of_ne_two (by omega)) (hS p hp h7 h19)
    (hDS p (by omega))

/-! ### Checks (examples and near misses) -/

-- `H5`: values, and the factorization on a non-trivial pair (`2 ^ 5 + 3 ^ 5 = 275 = 5 * 55`)
example : H5 1 0 = 1 ∧ H5 0 1 = 1 ∧ H5 1 (-1) = 5 ∧ H5 2 3 = 55 := by decide
example : ((2 : ℤ) + 3) * H5 2 3 = 2 ^ 5 + 3 ^ 5 := by decide

-- `isCoprime_add_H5` needs `5 ∤ x + y`: for `(2, 3)` both factors are divisible by `5`
example : ¬IsCoprime ((2 : ℤ) + 3) (H5 2 3) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  decide

-- the points `(1, 1)` and `(1, -1)` are on the curve for every `p`, so `Known.StollCurve p` does
-- not hold for the empty reason and its conclusion cannot be strengthened to `False`
example (p : ℕ) : (5 : ℚ) * 1 ^ 2 = 4 * 1 ^ p + 1 ∧ (5 : ℚ) * (-1) ^ 2 = 4 * 1 ^ p + 1 := by
  norm_num

-- a statement of the form `Known.StollCurve p` is false where a further rational point exists:
-- `(11, 3)` for `p = 1`, `(19, 17)` for `p = 2`, `(-1/5, 11/25)` for `p = 3`
example : ¬Known.StollCurve 1 := fun h => by
  have := (h 11 3 (by norm_num)).1
  norm_num at this
example : ¬Known.StollCurve 2 := fun h => by
  have := (h 19 17 (by norm_num)).1
  norm_num at this
example : ¬Known.StollCurve 3 := fun h => by
  have := (h (-1 / 5) (11 / 25) (by norm_num)).1
  norm_num at this

-- the range in `Known.Stoll88` matters: it says nothing at `p = 3` or `p = 23`
example : ¬((3 : ℕ).Prime ∧ 7 ≤ 3 ∧ 3 ≤ 19) ∧ ¬((23 : ℕ).Prime ∧ 7 ≤ 23 ∧ 23 ≤ 19) := by
  norm_num

-- `Known.DahmenSiksekFiveDvdAt 1` is false (`2 ^ 5 + 3 ^ 5 = 275`), so the bound `l ≥ 2` in
-- `Known.DahmenSiksekFiveDvd` is needed
example : ¬Known.DahmenSiksekFiveDvdAt 1 := fun h => by
  have := h 2 3 275 (by norm_num) (by unfold Known.GcdOne; decide) (by norm_num)
  norm_num at this

-- the trivial solutions with `z = 0` satisfy the hypotheses of `Known.DahmenSiksekFiveDvdAt`
-- (so its conclusion cannot be `False`), and its conclusion holds for them
example : (1 : ℤ) ^ 5 + (-1) ^ 5 = 0 ^ 7 ∧ Known.GcdOne 1 (-1) 0 ∧ (5 : ℤ) ∣ 0 ∧
    (1 : ℤ) * (-1) * 0 = 0 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  unfold Known.GcdOne
  decide

-- the trivial solutions with `x * y = 0` have `5 ∤ z`, and the descent sends each of them to the
-- point `(1, 1)`: here `(z₁, z₂)` is `(1, 1)` for `(1, 0, 1)`, `(0, 1, 1)` and `(-1, 1)` for
-- `(-1, 0, -1)`, `(0, -1, -1)`
example {p : ℕ} : ¬(5 : ℤ) ∣ 1 ∧ (1 : ℤ) + 0 = 1 ^ p ∧ H5 1 0 = 1 ^ p ∧ (0 : ℤ) + 1 = 1 ^ p ∧
    H5 0 1 = 1 ^ p ∧ (1 : ℚ) / 1 ^ 4 = 1 ∧ (((1 : ℤ) ^ 2 + 0 ^ 2 : ℤ) : ℚ) / 1 ^ (2 * p) = 1 := by
  refine ⟨by norm_num, by simp, by simp [H5], by simp, by simp [H5], by norm_num, by simp⟩
example {p : ℕ} (hp : Odd p) : ¬(5 : ℤ) ∣ -1 ∧ (-1 : ℤ) + 0 = (-1) ^ p ∧ H5 (-1) 0 = 1 ^ p ∧
    (0 : ℤ) + -1 = (-1) ^ p ∧ H5 0 (-1) = 1 ^ p ∧ (1 : ℚ) / (-1) ^ 4 = 1 ∧
    ((((-1 : ℤ)) ^ 2 + 0 ^ 2 : ℤ) : ℚ) / (-1) ^ (2 * p) = 1 := by
  refine ⟨by norm_num, by simp [hp.neg_one_pow], by simp [H5], by simp [hp.neg_one_pow],
    by simp [H5], by norm_num, by simp⟩

-- the trivial solutions with `z = 0` have `x + y = 0`: the descent would need `z₁ = 0`, and
-- `H5 x y = 5` is not a cube, so `5 ∤ z` cannot be dropped from `exists_pow_of_five_five`
example : (1 : ℤ) + -1 = 0 ∧ IsCoprime (1 : ℤ) (-1) ∧ (1 : ℤ) ^ 5 + (-1) ^ 5 = 0 ^ 3 ∧
    ¬∃ w : ℤ, H5 1 (-1) = w ^ 3 := by
  refine ⟨by norm_num, isCoprime_one_left, by norm_num, ?_⟩
  rintro ⟨w, hw⟩
  have h5 : H5 1 (-1) = 5 := by decide
  rw [h5] at hw
  have : w ≤ 1 ∨ 2 ≤ w := by omega
  rcases this with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (by nlinarith [sq_nonneg (w + 1), sq_nonneg w] : (0 : ℤ) ≤ w ^ 2 + w + 1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (by nlinarith [sq_nonneg (w + 1)] : (0 : ℤ) ≤ w ^ 2 + 2 * w + 4)]

-- the two inputs at `p = 7` and at `p = 19` give Dahmen–Siksek's Theorem 1 as it is entered in
-- `GenFermat/Known/SmallSignatures.lean`
example (hC : Known.StollCurve 7) (hDS : Known.DahmenSiksekFiveDvdAt 7) :
    Known.DahmenSiksek557 :=
  fun _ _ _ h hg => five_five_trivial_of_gcdOne (by decide) hC hDS h hg
example (hC : Known.StollCurve 19) (hDS : Known.DahmenSiksekFiveDvdAt 19) :
    Known.DahmenSiksek5519 :=
  fun _ _ _ h hg => five_five_trivial_of_gcdOne (by decide) hC hDS h hg

end GenFermat

end
