/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveCyclotomic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Basic
import Mathlib.Tactic

/-!
# Stage 1 of the fifth-powers theorem: a solution is a rational point in one residue disc

**Conditional.** Nothing here proves any case of `GenFermat.Conjecture` outright. The closing
theorems assume two published theorems (`Known.DahmenSiksekFiveDvdAt r`,
`Known.BCDFSecondCaseAt r`) and one statement that is **our own and unproved**, `Disc r` (or the
weaker `DiscOne r`); they replace the hypothesis `Known.StollCurve r` of
`GenFermat.not_isPrimitiveSolution_five_five` (stage 0) by that statement, which stage 0's hypothesis
implies (`disc_of_stollCurve`). Every proof in this file is complete. Its statements have **not
been independently reviewed**.

Notation: `H5 x y = (x ^ 5 + y ^ 5) / (x + y)`; the descent of `GenFermat/FiveFiveDescent.lean` writes
`x + y = z₁ ^ r`, `H5 x y = z₂ ^ r`, and the point of the curve `5 Y ^ 2 = 4 X ^ r + 1` is
`X = z₂ / z₁ ^ 4`, `Y = (x ^ 2 + y ^ 2) / z₁ ^ (2 r)`.

## Proved outright

* `add_pow_four_sub_H5`: `(x + y) ^ 4 - H5 x y = 5 x y (x ^ 2 + x y + y ^ 2)`.
* `dvd_sub_of_dvd_pow_sub_pow`: Fermat's little theorem as `r ∣ a ^ r - b ^ r → r ∣ a - b`.
* `curve_point_mem_disc`: if `r` is prime, `r ∤ z`, `r ∣ x y` and `x y ≠ 0`, then `X ≠ 1`, the
  `r`-adic valuation of `X - 1` is at least `1`, and that of `X` is `0`.
* `curve_point_Y_sub_one`: `Y - 1 = -2 x y / (x + y) ^ 2`; `le_padicValRat_curve_point_Y_sub_one`:
  if `r ^ k ∣ x y` then the valuation of `Y - 1` is at least `k`;
  `padicValRat_curve_point_Y_sub_one`: for `r ≠ 2` it is exactly the valuation of `x y`.
* `exists_curve_point_mem_disc`: the same for a coprime solution of `x ^ 5 + y ^ 5 = z ^ r`.
* `sq_dvd_of_dvd_mul`: in the descent, `r ∣ x y` already forces `r ^ 2 ∣ x` or `r ^ 2 ∣ y`
  (`r ≠ 5`).

## The hypotheses (each a `def ... : Prop`; none is a published theorem)

* `Disc r`: no rational point of the curve has `X ≠ 1` and `r`-adic valuation of `X - 1` at
  least `1`. `disc_iff` gives the equivalent form "the only rational points with `X ≡ 1 (mod r)`
  are `(1, 1)` and `(1, -1)`".
* `DiscOne r`: the same with the further condition that the valuation of `Y - 1` is at least `1`
  (the residue disc of the one point `(1, 1)`). `Disc r` implies it.
* `SqDvd r`: the first conclusion of `base_theorem` at `r`. It is a theorem when
  `TestMul r` holds (`sqDvd_of_testMul`).

## Conclusions

* `five_five_mul_eq_zero_of_discOne`, `five_five_trivial_of_discOne`: from the two published
  inputs at `r`, `SqDvd r` and `DiscOne r`, every integer solution of `x ^ 5 + y ^ 5 = z ^ r`
  with `gcd (x, y, z) = 1` has `x y z = 0`, and is one of the six trivial ones.
* `GenFermat.not_isPrimitiveSolution_five_five_of_discOne`,
  `GenFermat.not_isPrimitiveSolution_five_five_of_disc`: so no primitive solution in positive integers
  of signature `(5, 5; r)`, `(5, r; 5)` or `(r, 5; 5)`.
* `GenFermat.not_isPrimitiveSolution_five_five_of_testMul`: the same with the decidable test
  `TestMul r` in place of `SqDvd r` (`r ≠ 5`).
-/

@[expose] public section

namespace GenFermat

namespace FiveFive

/-! ### Valuation of a quotient of two integers -/

/-- For a prime `r`, integers `a ≠ 0` and `b` with `r ∤ b`: the `r`-adic valuation of the
rational number `a / b` is that of `a`. -/
theorem padicValRat_intCast_div {r : ℕ} (hr : r.Prime) {a b : ℤ} (ha : a ≠ 0)
    (hb : ¬(r : ℤ) ∣ b) : padicValRat r ((a : ℚ) / (b : ℚ)) = padicValInt r a := by
  have : Fact r.Prime := ⟨hr⟩
  have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero _)
  rw [padicValRat.div (by exact_mod_cast ha) (by exact_mod_cast hb0), padicValRat.of_int,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
  simp

/-- For a prime `r`, integers `a ≠ 0` and `b` with `r ∤ b` and `r ^ k ∣ a`: the `r`-adic
valuation of `a / b` is at least `k`. -/
theorem le_padicValRat_intCast_div {r : ℕ} (hr : r.Prime) {a b : ℤ} (ha : a ≠ 0)
    (hb : ¬(r : ℤ) ∣ b) {k : ℕ} (hd : (r : ℤ) ^ k ∣ a) :
    (k : ℤ) ≤ padicValRat r ((a : ℚ) / (b : ℚ)) := by
  have : Fact r.Prime := ⟨hr⟩
  rw [padicValRat_intCast_div hr ha hb]
  rcases (padicValInt_dvd_iff k a).mp hd with h0 | h1
  · exact absurd h0 ha
  · exact_mod_cast h1

/-! ### The algebra of the disc -/

/-- disc reduction: `(x + y) ^ 4 - H5 x y = 5 x y (x ^ 2 + x y + y ^ 2)`. -/
theorem add_pow_four_sub_H5 (x y : ℤ) :
    (x + y) ^ 4 - H5 x y = 5 * (x * y) * (x ^ 2 + x * y + y ^ 2) := by
  unfold H5
  ring

/-- With the descent `x + y = z₁ ^ r`, `H5 x y = z₂ ^ r`:
`(z₁ ^ 4) ^ r - z₂ ^ r = 5 x y (x ^ 2 + x y + y ^ 2)`. -/
theorem pow_four_pow_sub_pow {r : ℕ} {x y z₁ z₂ : ℤ} (hs : x + y = z₁ ^ r)
    (hH : H5 x y = z₂ ^ r) :
    (z₁ ^ 4) ^ r - z₂ ^ r = 5 * (x * y) * (x ^ 2 + x * y + y ^ 2) := by
  rw [← hH, ← add_pow_four_sub_H5, hs]
  ring

/-- `x ^ 2 + x y + y ^ 2 ≠ 0` when `x y ≠ 0`. -/
theorem sq_add_mul_add_sq_ne_zero {x y : ℤ} (h : x * y ≠ 0) : x ^ 2 + x * y + y ^ 2 ≠ 0 := by
  intro h0
  have hy : y ≠ 0 := right_ne_zero_of_mul h
  have hy2 : 0 < y ^ 2 := by positivity
  nlinarith [sq_nonneg (2 * x + y)]

/-- **Fermat's little theorem**, in the form used: for a prime `r`, if `r ∣ a ^ r - b ^ r` then
`r ∣ a - b`. -/
theorem dvd_sub_of_dvd_pow_sub_pow {r : ℕ} (hr : r.Prime) {a b : ℤ}
    (h : (r : ℤ) ∣ a ^ r - b ^ r) : (r : ℤ) ∣ a - b := by
  have : Fact r.Prime := ⟨hr⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h ⊢
  rwa [ZMod.pow_card, ZMod.pow_card] at h

/-- In the descent, `r ∣ x y` gives `z₁ ^ 4 ≡ z₂ (mod r)`. -/
theorem dvd_pow_four_sub {r : ℕ} (hr : r.Prime) {x y z₁ z₂ : ℤ} (hdiv : (r : ℤ) ∣ x * y)
    (hs : x + y = z₁ ^ r) (hH : H5 x y = z₂ ^ r) : (r : ℤ) ∣ z₁ ^ 4 - z₂ := by
  apply dvd_sub_of_dvd_pow_sub_pow hr
  rw [pow_four_pow_sub_pow hs hH]
  exact (hdiv.mul_left 5).mul_right _

/-- In the descent, `x y ≠ 0` gives `z₂ ≠ z₁ ^ 4`. -/
theorem ne_pow_four {r : ℕ} {x y z₁ z₂ : ℤ} (hxy0 : x * y ≠ 0) (hs : x + y = z₁ ^ r)
    (hH : H5 x y = z₂ ^ r) : z₂ ≠ z₁ ^ 4 := by
  intro h
  have e := pow_four_pow_sub_pow hs hH
  rw [h, sub_self] at e
  exact mul_ne_zero (mul_ne_zero (by norm_num) hxy0) (sq_add_mul_add_sq_ne_zero hxy0) e.symm

/-! ### The point lies in the disc -/

/-- **The point is in the residue disc of `X = 1` and is not on `X = 1`.** Let `r` be prime and
`x + y = z₁ ^ r`, `H5 x y = z₂ ^ r`, `z = z₁ z₂` with `r ∤ z`, `r ∣ x y` and `x y ≠ 0`. Then
`X = z₂ / z₁ ^ 4` satisfies `X ≠ 1`, the `r`-adic valuation of `X - 1` is at least `1`, and the
`r`-adic valuation of `X` is `0`. -/
theorem curve_point_mem_disc {r : ℕ} (hr : r.Prime) {x y z z₁ z₂ : ℤ} (hxy0 : x * y ≠ 0)
    (hrz : ¬(r : ℤ) ∣ z) (hdiv : (r : ℤ) ∣ x * y) (hs : x + y = z₁ ^ r)
    (hH : H5 x y = z₂ ^ r) (hz : z = z₁ * z₂) :
    (z₂ : ℚ) / (z₁ : ℚ) ^ 4 ≠ 1 ∧ 1 ≤ padicValRat r ((z₂ : ℚ) / (z₁ : ℚ) ^ 4 - 1) ∧
      padicValRat r ((z₂ : ℚ) / (z₁ : ℚ) ^ 4) = 0 := by
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hrz₁ : ¬(r : ℤ) ∣ z₁ := fun hd => hrz (hz ▸ hd.mul_right _)
  have hrz₂ : ¬(r : ℤ) ∣ z₂ := fun hd => hrz (hz ▸ hd.mul_left _)
  have hrz₁4 : ¬(r : ℤ) ∣ z₁ ^ 4 := fun hd => hrz₁ (hp.dvd_of_dvd_pow hd)
  have hz₁ : z₁ ≠ 0 := fun h0 => hrz₁ (h0 ▸ dvd_zero _)
  have hz₂ : z₂ ≠ 0 := fun h0 => hrz₂ (h0 ▸ dvd_zero _)
  have hq4 : (z₁ : ℚ) ^ 4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hz₁)
  have hne : z₂ - z₁ ^ 4 ≠ 0 := sub_ne_zero.mpr (ne_pow_four hxy0 hs hH)
  have e4 : (z₁ : ℚ) ^ 4 = ((z₁ ^ 4 : ℤ) : ℚ) := by push_cast; rfl
  have hsub : (z₂ : ℚ) / (z₁ : ℚ) ^ 4 - 1 = ((z₂ - z₁ ^ 4 : ℤ) : ℚ) / ((z₁ ^ 4 : ℤ) : ℚ) := by
    rw [← e4, eq_div_iff hq4, sub_mul, div_mul_cancel₀ _ hq4]
    push_cast
    ring
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rw [div_eq_one_iff_eq hq4] at h
    exact ne_pow_four hxy0 hs hH (by exact_mod_cast h)
  · rw [hsub]
    have hd : (r : ℤ) ^ 1 ∣ z₂ - z₁ ^ 4 := by
      rw [pow_one]
      exact (dvd_sub_comm).mp (dvd_pow_four_sub hr hdiv hs hH)
    exact_mod_cast le_padicValRat_intCast_div hr hne hrz₁4 hd
  · rw [e4, padicValRat_intCast_div hr hz₂ hrz₁4, padicValInt.eq_zero_of_not_dvd hrz₂]
    rfl

/-- disc reduction: `Y - 1 = -2 x y / (x + y) ^ 2` for `Y = (x ^ 2 + y ^ 2) / z₁ ^ (2 r)`,
`x + y = z₁ ^ r`, `z₁ ≠ 0`. -/
theorem curve_point_Y_sub_one {r : ℕ} {x y z₁ : ℤ} (hz₁ : z₁ ≠ 0) (hs : x + y = z₁ ^ r) :
    ((x ^ 2 + y ^ 2 : ℤ) : ℚ) / (z₁ : ℚ) ^ (2 * r) - 1
      = ((-2 * (x * y) : ℤ) : ℚ) / (((x + y) ^ 2 : ℤ) : ℚ) := by
  have hden : (z₁ : ℚ) ^ (2 * r) = (((x + y) ^ 2 : ℤ) : ℚ) := by
    rw [hs]
    push_cast
    ring
  have hB : (((x + y) ^ 2 : ℤ) : ℚ) ≠ 0 := by
    rw [← hden]
    exact pow_ne_zero _ (by exact_mod_cast hz₁)
  rw [hden, eq_div_iff hB, sub_mul, div_mul_cancel₀ _ hB]
  push_cast
  ring

/-- If `r` is prime, `r ∤ z₁`, `x + y = z₁ ^ r`, `x y ≠ 0` and `r ^ k ∣ x y`, the `r`-adic
valuation of `Y - 1` is at least `k`. -/
theorem le_padicValRat_curve_point_Y_sub_one {r : ℕ} (hr : r.Prime) {x y z₁ : ℤ}
    (hxy0 : x * y ≠ 0) (hrz₁ : ¬(r : ℤ) ∣ z₁) (hs : x + y = z₁ ^ r) {k : ℕ}
    (hdiv : (r : ℤ) ^ k ∣ x * y) :
    (k : ℤ) ≤ padicValRat r (((x ^ 2 + y ^ 2 : ℤ) : ℚ) / (z₁ : ℚ) ^ (2 * r) - 1) := by
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hz₁ : z₁ ≠ 0 := fun h0 => hrz₁ (h0 ▸ dvd_zero _)
  have hb : ¬(r : ℤ) ∣ (x + y) ^ 2 := fun hd =>
    hrz₁ (hp.dvd_of_dvd_pow (hs ▸ hp.dvd_of_dvd_pow hd))
  rw [curve_point_Y_sub_one hz₁ hs]
  exact le_padicValRat_intCast_div hr (mul_ne_zero (by norm_num) hxy0) hb (hdiv.mul_left _)

/-- disc reduction: for a prime `r ≠ 2` with `r ∤ z₁`, `x + y = z₁ ^ r` and `x y ≠ 0`, the
`r`-adic valuation of `Y - 1` equals that of `x y`. -/
theorem padicValRat_curve_point_Y_sub_one {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {x y z₁ : ℤ}
    (hxy0 : x * y ≠ 0) (hrz₁ : ¬(r : ℤ) ∣ z₁) (hs : x + y = z₁ ^ r) :
    padicValRat r (((x ^ 2 + y ^ 2 : ℤ) : ℚ) / (z₁ : ℚ) ^ (2 * r) - 1)
      = padicValInt r (x * y) := by
  have : Fact r.Prime := ⟨hr⟩
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hz₁ : z₁ ≠ 0 := fun h0 => hrz₁ (h0 ▸ dvd_zero _)
  have hb : ¬(r : ℤ) ∣ (x + y) ^ 2 := fun hd =>
    hrz₁ (hp.dvd_of_dvd_pow (hs ▸ hp.dvd_of_dvd_pow hd))
  have h2 : ¬(r : ℤ) ∣ -2 := fun hd => by
    have h2' : (r : ℤ) ∣ ((2 : ℕ) : ℤ) := by simpa using (dvd_neg.mp hd)
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2'))
  rw [curve_point_Y_sub_one hz₁ hs,
    padicValRat_intCast_div hr (mul_ne_zero (by norm_num) hxy0) hb,
    padicValInt.mul (by norm_num) hxy0, padicValInt.eq_zero_of_not_dvd h2]
  simp

/-- **A solution gives a rational point in the disc** (disc reduction; step 4 of the five-test criterion).
Let `r` be an odd prime and `x`, `y` coprime integers with `x ^ 5 + y ^ 5 = z ^ r`, `x y ≠ 0`,
`5 ∤ z`, `r ∤ z` and `r ∣ x y`. Then there are integers `z₁ ≠ 0`, `z₂` with `x + y = z₁ ^ r`,
`H5 x y = z₂ ^ r`, `z = z₁ z₂`, such that `X = z₂ / z₁ ^ 4`, `Y = (x ^ 2 + y ^ 2) / z₁ ^ (2 r)`
is a point of `5 Y ^ 2 = 4 X ^ r + 1` with `X ≠ 1`, `r`-adic valuation of `X - 1` at least `1`,
of `X` equal to `0`, of `Y - 1` equal to that of `x y`, and `Y > 0`. -/
theorem exists_curve_point_mem_disc {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {x y z : ℤ}
    (hxy : IsCoprime x y) (h : x ^ 5 + y ^ 5 = z ^ r) (hxy0 : x * y ≠ 0) (h5 : ¬(5 : ℤ) ∣ z)
    (hrz : ¬(r : ℤ) ∣ z) (hdiv : (r : ℤ) ∣ x * y) :
    ∃ z₁ z₂ : ℤ, z₁ ≠ 0 ∧ x + y = z₁ ^ r ∧ H5 x y = z₂ ^ r ∧ z = z₁ * z₂ ∧
      5 * (((x ^ 2 + y ^ 2 : ℤ) : ℚ) / (z₁ : ℚ) ^ (2 * r)) ^ 2
        = 4 * ((z₂ : ℚ) / (z₁ : ℚ) ^ 4) ^ r + 1 ∧
      (z₂ : ℚ) / (z₁ : ℚ) ^ 4 ≠ 1 ∧
      1 ≤ padicValRat r ((z₂ : ℚ) / (z₁ : ℚ) ^ 4 - 1) ∧
      padicValRat r ((z₂ : ℚ) / (z₁ : ℚ) ^ 4) = 0 ∧
      padicValRat r (((x ^ 2 + y ^ 2 : ℤ) : ℚ) / (z₁ : ℚ) ^ (2 * r) - 1)
        = padicValInt r (x * y) ∧
      0 < ((x ^ 2 + y ^ 2 : ℤ) : ℚ) / (z₁ : ℚ) ^ (2 * r) := by
  obtain ⟨z₁, z₂, hs, hH, hz, -, hz₁⟩ := exists_pow_of_five_five (hr.odd_of_ne_two hr2) hxy h h5
  have hrz₁ : ¬(r : ℤ) ∣ z₁ := fun hd => hrz (hz ▸ hd.mul_right _)
  obtain ⟨hX1, hX2, hX3⟩ := curve_point_mem_disc hr hxy0 hrz hdiv hs hH hz
  exact ⟨z₁, z₂, hz₁, hs, hH, hz, curve_point hz₁ hs hH, hX1, hX2, hX3,
    padicValRat_curve_point_Y_sub_one hr hr2 hxy0 hrz₁ hs, curve_point_pos hz₁ hs⟩

/-- **In the descent `r ∣ x y` already forces `r ^ 2 ∣ x` or `r ^ 2 ∣ y`** (disc reduction:
no point of the descent has `r` exactly dividing `x y`). Let `r ≠ 5` be prime, `x`, `y` coprime,
`x + y = z₁ ^ r`, `H5 x y = z₂ ^ r` and `r ∣ x y`. Then `r ^ 2 ∣ x` or `r ^ 2 ∣ y`. -/
theorem sq_dvd_of_dvd_mul {r : ℕ} (hr : r.Prime) (hr5 : r ≠ 5) {x y z₁ z₂ : ℤ}
    (hxy : IsCoprime x y) (hdiv : (r : ℤ) ∣ x * y) (hs : x + y = z₁ ^ r)
    (hH : H5 x y = z₂ ^ r) : (r : ℤ) ^ 2 ∣ x ∨ (r : ℤ) ^ 2 ∣ y := by
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hnot : ∀ {a b : ℤ}, IsCoprime a b → (r : ℤ) ∣ a → ¬(r : ℤ) ∣ b := fun hab ha hb =>
    hp.not_isUnit (hab.isUnit_of_dvd' ha hb)
  have h2 : (r : ℤ) ^ 2 ∣ (z₁ ^ 4) ^ r - z₂ ^ r := by
    have := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := r) (dvd_pow_four_sub hr hdiv hs hH) 1
    simpa using this
  rw [pow_four_pow_sub_pow hs hH] at h2
  have h5 : ¬(r : ℤ) ∣ 5 := fun hd => by
    have h5' : (r : ℤ) ∣ ((5 : ℕ) : ℤ) := by simpa using hd
    exact hr5 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp (Int.natCast_dvd_natCast.mp h5'))
  have hq : ¬(r : ℤ) ∣ x ^ 2 + x * y + y ^ 2 := by
    intro hd
    rcases hp.dvd_or_dvd hdiv with hx | hy
    · have e : (r : ℤ) ∣ y ^ 2 := by
        rw [show y ^ 2 = x ^ 2 + x * y + y ^ 2 - x * (x + y) by ring]
        exact dvd_sub hd (hx.mul_right _)
      exact hnot hxy hx (hp.dvd_of_dvd_pow e)
    · have e : (r : ℤ) ∣ x ^ 2 := by
        rw [show x ^ 2 = x ^ 2 + x * y + y ^ 2 - y * (x + y) by ring]
        exact dvd_sub hd (hy.mul_right _)
      exact hnot hxy.symm hy (hp.dvd_of_dvd_pow e)
  have h3 : (r : ℤ) ^ 2 ∣ x * y :=
    (hp.coprime_iff_not_dvd.mpr h5).pow_left.dvd_of_dvd_mul_left
      ((hp.coprime_iff_not_dvd.mpr hq).pow_left.dvd_of_dvd_mul_right h2)
  rcases hp.dvd_or_dvd hdiv with hx | hy
  · exact Or.inl ((hp.coprime_iff_not_dvd.mpr (hnot hxy hx)).pow_left.dvd_of_dvd_mul_right h3)
  · exact Or.inr ((hp.coprime_iff_not_dvd.mpr (hnot hxy.symm hy)).pow_left.dvd_of_dvd_mul_left h3)

/-! ### The hypotheses -/

/-- **DISC(r)** (the specification). No rational point `(X, Y)` of the curve
`5 * Y ^ 2 = 4 * X ^ r + 1` has `X ≠ 1` and `r`-adic valuation of `X - 1` at least `1`: the only
rational points with `X ≡ 1 (mod r)` are `(1, 1)` and `(1, -1)` (`disc_iff`).

This is **our own statement, not a published theorem** (hence no `Known.` name). It is implied by
`Known.StollCurve r` (`disc_of_stollCurve`), which is in print only for the primes
`7 ≤ r ≤ 19`. It is false at `r = 2` and `r = 3`. For `X = 1`
Mathlib's `padicValRat r 0` is `0`, so the condition on the valuation already excludes `X = 1`;
the hypothesis `X ≠ 1` is written out so that the statement does not rest on that convention. -/
def Disc (r : ℕ) : Prop :=
  ∀ X Y : ℚ, 5 * Y ^ 2 = 4 * X ^ r + 1 → X ≠ 1 → ¬(1 ≤ padicValRat r (X - 1))

/-- **DISC(r) for the residue disc of the one point `(1, 1)`.** No rational point `(X, Y)` of the
curve `5 * Y ^ 2 = 4 * X ^ r + 1` has `X ≠ 1` and `r`-adic valuations of `X - 1` and of `Y - 1`
both at least `1`. Weaker than `Disc r` (`Disc.discOne`), which also covers the disc of
`(1, -1)`; it is what the descent needs, because its point has `Y ≡ 1`. Our own statement, not a
published theorem. -/
def DiscOne (r : ℕ) : Prop :=
  ∀ X Y : ℚ, 5 * Y ^ 2 = 4 * X ^ r + 1 → X ≠ 1 → 1 ≤ padicValRat r (X - 1) →
    ¬(1 ≤ padicValRat r (Y - 1))

theorem Disc.discOne {r : ℕ} (h : Disc r) : DiscOne r :=
  fun X Y hc hX hv _ => h X Y hc hX hv

/-- Stage 0's hypothesis implies stage 1's: if the curve has no affine rational point but
`(1, 1)` and `(1, -1)`, then in particular none in the disc. -/
theorem disc_of_stollCurve {r : ℕ} (h : Known.StollCurve r) : Disc r :=
  fun X Y hc hX _ => hX (h X Y hc).1

/-- `Disc r` in the words of the specification: the rational points of the curve with `X = 1` or `r`-adic
valuation of `X - 1` at least `1` are exactly `(1, 1)` and `(1, -1)`. -/
theorem disc_iff {r : ℕ} :
    Disc r ↔ ∀ X Y : ℚ, 5 * Y ^ 2 = 4 * X ^ r + 1 → (X = 1 ∨ 1 ≤ padicValRat r (X - 1)) →
      X = 1 ∧ (Y = 1 ∨ Y = -1) := by
  constructor
  · intro h X Y hc hX
    have hX1 : X = 1 := by
      by_contra hne
      exact h X Y hc hne (hX.resolve_left hne)
    refine ⟨hX1, ?_⟩
    rw [hX1, one_pow] at hc
    have h0 : (Y - 1) * (Y + 1) = 0 := by linear_combination hc / 5
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro h X Y hc hne hv
    exact hne (h X Y hc (Or.inr hv)).1

/-- **The conclusion  at the exponent `r`** (the first conclusion of `base_theorem`):
every pair of coprime integers `x`, `y` with `x ^ 5 + y ^ 5 = z ^ r`, `5 ∤ z` and `r ∤ z` has
`r ^ 2 ∣ x` or `r ^ 2 ∣ y`. A theorem when `TestMul r` holds (`sqDvd_of_testMul`). -/
def SqDvd (r : ℕ) : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → x ^ 5 + y ^ 5 = z ^ r → ¬(5 : ℤ) ∣ z → ¬(r : ℤ) ∣ z →
    (r : ℤ) ^ 2 ∣ x ∨ (r : ℤ) ^ 2 ∣ y

/-- the `base_theorem`, applied in `ℚ(ζ₅)`: for an odd prime `r ≠ 5` passing the test
`TestMul r`, `SqDvd r` holds. -/
theorem sqDvd_of_testMul {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hT : TestMul r) :
    SqDvd r := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  intro x y z hxy h h5 hrz
  exact (base_theorem (IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)) hr hr2 hr5 hT
    hxy h h5 hrz).1

/-! ### The conclusions -/

/-- **The disc statement empties the stratum.** Let `r` be an odd prime with `DiscOne r`. A pair
of coprime integers `x`, `y` with `x ^ 5 + y ^ 5 = z ^ r`, `5 ∤ z`, `r ∤ z` and `r ∣ x y` has
`x y = 0`. -/
theorem mul_eq_zero_of_discOne {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hD : DiscOne r)
    {x y z : ℤ} (hxy : IsCoprime x y) (h : x ^ 5 + y ^ 5 = z ^ r) (h5 : ¬(5 : ℤ) ∣ z)
    (hrz : ¬(r : ℤ) ∣ z) (hdiv : (r : ℤ) ∣ x * y) : x * y = 0 := by
  by_contra hne
  obtain ⟨z₁, z₂, hs, hH, hz, -, hz₁⟩ := exists_pow_of_five_five (hr.odd_of_ne_two hr2) hxy h h5
  have hrz₁ : ¬(r : ℤ) ∣ z₁ := fun hd => hrz (hz ▸ hd.mul_right _)
  obtain ⟨hX1, hX2, -⟩ := curve_point_mem_disc hr hne hrz hdiv hs hH hz
  have hY : ((1 : ℕ) : ℤ) ≤ _ :=
    le_padicValRat_curve_point_Y_sub_one hr hne hrz₁ hs (k := 1) (by rwa [pow_one])
  exact hD _ _ (curve_point hz₁ hs hH) hX1 hX2 (by exact_mod_cast hY)

/-- **Stage 1, integer form.** Let `r` be an odd prime. Assume the two published inputs at `r`
(`Known.DahmenSiksekFiveDvdAt r`: no non-trivial primitive solution with `5 ∣ z`;
`Known.BCDFSecondCaseAt r`: none with `r ∣ z`), the conclusion `SqDvd r` , and
`DiscOne r`. Then every integer solution of `x ^ 5 + y ^ 5 = z ^ r` with `gcd (x, y, z) = 1` has
`x y z = 0`. -/
theorem five_five_mul_eq_zero_of_discOne {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hK1 : Known.DahmenSiksekFiveDvdAt r) (hK2 : Known.BCDFSecondCaseAt r) (hCyc : SqDvd r)
    (hD : DiscOne r) {x y z : ℤ} (h : x ^ 5 + y ^ 5 = z ^ r) (hg : Known.GcdOne x y z) :
    x * y * z = 0 := by
  by_contra hne
  have h5 : ¬(5 : ℤ) ∣ z := fun hd => hne (hK1 x y z h hg hd)
  have hrz : ¬(r : ℤ) ∣ z := fun hd => hne (hK2 x y z h hg hd)
  have hxy := isCoprime_of_gcdOne h hg
  have hdiv : (r : ℤ) ∣ x * y := by
    rcases hCyc x y z hxy h h5 hrz with hd | hd
    · exact ((dvd_pow_self _ two_ne_zero).trans hd).mul_right y
    · exact ((dvd_pow_self _ two_ne_zero).trans hd).mul_left x
  exact hne (by rw [mul_eq_zero_of_discOne hr hr2 hD hxy h h5 hrz hdiv, zero_mul])

/-- **Stage 1, the list of solutions.** Under the hypotheses of
`five_five_mul_eq_zero_of_discOne`, the integer solutions of `x ^ 5 + y ^ 5 = z ^ r` with
`gcd (x, y, z) = 1` are among the six trivial ones (`GenFermat.five_five_listed` is the converse). -/
theorem five_five_trivial_of_discOne {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hK1 : Known.DahmenSiksekFiveDvdAt r) (hK2 : Known.BCDFSecondCaseAt r) (hCyc : SqDvd r)
    (hD : DiscOne r) {x y z : ℤ} (h : x ^ 5 + y ^ 5 = z ^ r) (hg : Known.GcdOne x y z) :
    (x, y, z) ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1),
      (0, -1, -1)] :=
  mem_trivial_of_mul_eq_zero (hr.odd_of_ne_two hr2) (isCoprime_of_gcdOne h hg) h
    (five_five_mul_eq_zero_of_discOne hr hr2 hK1 hK2 hCyc hD h hg)

end FiveFive

open FiveFive

/-- **Stage 1 with the one-point disc.** Let `r` be an odd prime. The two published inputs at
`r`, the conclusion `SqDvd r`  and `DiscOne r` exclude the signatures `(5, 5; r)`,
`(5, r; 5)` and `(r, 5; 5)`. -/
theorem not_isPrimitiveSolution_five_five_of_discOne {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hK1 : Known.DahmenSiksekFiveDvdAt r) (hK2 : Known.BCDFSecondCaseAt r) (hCyc : SqDvd r)
    (hD : DiscOne r) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 r A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 r 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution r 5 5 A B C := by
  have := not_isPrimitiveSolution_of_int (s := 5) (t := r) (fun x y z hs =>
    mul_ne_zero (mul_ne_zero hs.x_ne_zero hs.y_ne_zero) hs.z_ne_zero
      (five_five_mul_eq_zero_of_discOne hr hr2 hK1 hK2 hCyc hD hs.eq
        (Known.GcdOne.of_isCoprime z hs.coprime_xy)))
  exact ⟨this.1, (this.2 (by decide)).1, (this.2 (by decide)).2⟩

/-- **Stage 1** (the specification). Let `r` be an odd prime. The two published inputs at `r`, the
conclusion `SqDvd r`  and `Disc r` exclude the signatures `(5, 5; r)`, `(5, r; 5)` and
`(r, 5; 5)`. -/
theorem not_isPrimitiveSolution_five_five_of_disc {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hK1 : Known.DahmenSiksekFiveDvdAt r) (hK2 : Known.BCDFSecondCaseAt r) (hCyc : SqDvd r)
    (hDisc : Disc r) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 r A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 r 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution r 5 5 A B C :=
  not_isPrimitiveSolution_five_five_of_discOne hr hr2 hK1 hK2 hCyc hDisc.discOne

/-- **Stage 1 with the test as a decidable definition.** Let `r` be an odd prime other than `5`
for which the finite test `TestMul r` holds. The two published inputs at `r` and `DiscOne r`
exclude the signatures `(5, 5; r)`, `(5, r; 5)` and `(r, 5; 5)`. -/
theorem not_isPrimitiveSolution_five_five_of_testMul {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hr5 : r ≠ 5) (hT : TestMul r) (hK1 : Known.DahmenSiksekFiveDvdAt r)
    (hK2 : Known.BCDFSecondCaseAt r) (hD : DiscOne r) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 r A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 r 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution r 5 5 A B C :=
  not_isPrimitiveSolution_five_five_of_discOne hr hr2 hK1 hK2 (sqDvd_of_testMul hr hr2 hr5 hT) hD

end GenFermat

end
