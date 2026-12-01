/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Reductions
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# The signature `(4, 4; 3)`: `A ^ 4 + B ^ 4 = C ^ 3` has no primitive solution

A classical theorem (attributed to Lucas). No hypothesis is taken from the literature.

Everything in this file is proved in full.

## Outline

* **Step G** (`Lucas443.exists_cube_of_sq_add_sq_eq_cube`): in the Gaussian integers, coprime
  `x, y` with `x ^ 2 + y ^ 2 = z ^ 3` have `x + i y = (u + i v) ^ 3`.
* **Step F** (`Lucas443.not_pow_four_sub_pow_four_eq_sq`): Fermat's descent for
  `m ^ 4 - n ^ 4 = w ^ 2`.
* **Step S** (`Lucas443.system_S`): `c ^ 4 - 3 a ^ 4` and `c ^ 4 - 27 a ^ 4` are not both squares.
* **Step K** (`Lucas443.system_K`): `u (u ^ 2 - 3 v ^ 2)` and `v (3 u ^ 2 - v ^ 2)` are not both
  nonzero squares for coprime `u, v`.

## Main result

* `GenFermat.not_isPrimitiveSolution_four_four_three`: no primitive solution of signature `(4, 4; 3)`.
-/

@[expose] public section

namespace GenFermat

namespace Lucas443

/-! ### Small congruence facts -/

/-- Fourth powers modulo `16` are `0` or `1`, according to parity. -/
theorem pow_four_emod_sixteen (t : ℤ) :
    (t % 2 = 0 ∧ t ^ 4 % 16 = 0) ∨ (t % 2 = 1 ∧ t ^ 4 % 16 = 1) := by
  have key : (t % 16) ^ 4 % 16 = t ^ 4 % 16 := (Int.mod_modEq t 16).pow 4
  have h2 : t % 2 = t % 16 % 2 := by omega
  have h0 : 0 ≤ t % 16 := by omega
  have h1 : t % 16 < 16 := by omega
  generalize t % 16 = r at key h2 h0 h1
  interval_cases r <;> norm_num at key <;> omega

/-- Squares modulo `16`, according to parity. -/
theorem sq_emod_sixteen (t : ℤ) :
    (t % 2 = 0 ∧ (t ^ 2 % 16 = 0 ∨ t ^ 2 % 16 = 4)) ∨
      (t % 2 = 1 ∧ (t ^ 2 % 16 = 1 ∨ t ^ 2 % 16 = 9)) := by
  have key : (t % 16) ^ 2 % 16 = t ^ 2 % 16 := (Int.mod_modEq t 16).pow 2
  have h2 : t % 2 = t % 16 % 2 := by omega
  have h0 : 0 ≤ t % 16 := by omega
  have h1 : t % 16 < 16 := by omega
  generalize t % 16 = r at key h2 h0 h1
  interval_cases r <;> norm_num at key <;> omega

/-- Squares modulo `3`. -/
theorem sq_emod_three (t : ℤ) : (t % 3 = 0 ∧ t ^ 2 % 3 = 0) ∨ (t % 3 ≠ 0 ∧ t ^ 2 % 3 = 1) := by
  have key : (t % 3) ^ 2 % 3 = t ^ 2 % 3 := (Int.mod_modEq t 3).pow 2
  have h0 : 0 ≤ t % 3 := by omega
  have h1 : t % 3 < 3 := by omega
  generalize t % 3 = r at key h0 h1 ⊢
  interval_cases r <;> norm_num at key <;> omega

/-- Cubes modulo `3`. -/
theorem cube_emod_three (t : ℤ) : t ^ 3 % 3 = t % 3 := by
  have key : (t % 3) ^ 3 % 3 = t ^ 3 % 3 := (Int.mod_modEq t 3).pow 3
  have h0 : 0 ≤ t % 3 := by omega
  have h1 : t % 3 < 3 := by omega
  generalize t % 3 = r at key h0 h1 ⊢
  interval_cases r <;> norm_num at key <;> omega

/-- Fourth powers modulo `3`. -/
theorem pow_four_emod_three (t : ℤ) :
    (t % 3 = 0 ∧ t ^ 4 % 3 = 0) ∨ (t % 3 ≠ 0 ∧ t ^ 4 % 3 = 1) := by
  have key : (t % 3) ^ 4 % 3 = t ^ 4 % 3 := (Int.mod_modEq t 3).pow 4
  have h0 : 0 ≤ t % 3 := by omega
  have h1 : t % 3 < 3 := by omega
  generalize t % 3 = r at key h0 h1 ⊢
  interval_cases r <;> norm_num at key <;> omega

/-- An odd square has an odd root. -/
theorem odd_of_sq_odd {t : ℤ} (h : t ^ 2 % 2 = 1) : t % 2 = 1 :=
  Int.odd_iff.mp ((Int.odd_pow' two_ne_zero).mp (Int.odd_iff.mpr h))

/-- The square of an odd integer is odd. -/
theorem sq_odd_of_odd {t : ℤ} (h : t % 2 = 1) : t ^ 2 % 2 = 1 :=
  Int.odd_iff.mp (Int.odd_iff.mpr h).pow

/-! ### Coprimality helpers -/

/-- Integers with no common prime divisor are coprime. -/
theorem isCoprime_of_forall_prime {x y : ℤ}
    (h : ∀ p : ℤ, Prime p → p ∣ x → p ∣ y → False) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpd' : (p : ℤ) ∣ (Int.gcd x y : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  exact h p (Nat.prime_iff_prime_int.mp hp) (hpd'.trans (Int.gcd_dvd_left x y))
    (hpd'.trans (Int.gcd_dvd_right x y))

/-- An odd integer is coprime to `2`. -/
theorem isCoprime_two_of_odd {l : ℤ} (h : l % 2 = 1) : IsCoprime l 2 :=
  ⟨1, -(l / 2), by omega⟩

/-- A coprime factor of a fourth power is a fourth power up to sign. -/
theorem eq_pow_four_or_neg_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 4) :
    ∃ d : ℤ, a = d ^ 4 ∨ a = -d ^ 4 := by
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' h heq
  refine ⟨d, ?_⟩
  rcases Int.associated_iff.mp hd with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr (by rw [h1]; ring)

/-- Positive coprime integers whose product is a square are squares. -/
theorem sq_of_isCoprime_of_pos {a b c : ℤ} (hab : IsCoprime a b) (ha : 0 < a) (hb : 0 < b)
    (h : a * b = c ^ 2) : ∃ d e : ℤ, a = d ^ 2 ∧ b = e ^ 2 := by
  obtain ⟨d, hd⟩ := Int.sq_of_isCoprime hab h
  obtain ⟨e, he⟩ := Int.sq_of_isCoprime hab.symm (by rw [mul_comm]; exact h)
  refine ⟨d, e, ?_, ?_⟩
  · rcases hd with hd | hd
    · exact hd
    · exfalso; nlinarith [sq_nonneg d]
  · rcases he with he | he
    · exact he
    · exfalso; nlinarith [sq_nonneg e]

/-! ### Step G: Gaussian integers -/

/-- **Step G.** Coprime `x, y` with `x ^ 2 + y ^ 2` a cube: `x + i y` is a cube in `ℤ[i]`. -/
theorem exists_cube_of_sq_add_sq_eq_cube {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ 2 + y ^ 2 = z ^ 3) :
    ∃ u v : ℤ, x = u ^ 3 - 3 * u * v ^ 2 ∧ y = 3 * u ^ 2 * v - v ^ 3 := by
  -- `z` is odd
  have hz : z % 2 = 1 := by
    have hnot : ¬(x % 2 = 0 ∧ y % 2 = 0) := by
      rintro ⟨hx2, hy2⟩
      exact Int.prime_two.not_isUnit
        (hxy.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx2) (Int.dvd_of_emod_eq_zero hy2))
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩
      have h8 : (2 * k) ^ 3 = 8 * k ^ 3 := by ring
      rw [h8] at h
      rcases sq_emod_sixteen x with ⟨hx2, hx16 | hx16⟩ | ⟨hx2, hx16 | hx16⟩ <;>
      rcases sq_emod_sixteen y with ⟨hy2, hy16 | hy16⟩ | ⟨hy2, hy16 | hy16⟩ <;> omega
    · exact hz
  have hz3 : z ^ 3 % 2 = 1 := Int.odd_iff.mp (Int.odd_iff.mpr hz).pow
  obtain ⟨t, ht⟩ : ∃ t, z ^ 3 = 2 * t + 1 := ⟨z ^ 3 / 2, by omega⟩
  obtain ⟨r, s, hrs⟩ := hxy
  -- the two conjugate factors are coprime in `ℤ[i]` and their product is a cube
  have hprod : (⟨x, y⟩ : GaussianInt) * ⟨x, -y⟩ = ((z : ℤ) : GaussianInt) ^ 3 := by
    rw [← Int.cast_pow, ← h, Zsqrtd.intCast_val]
    ext <;> simp <;> ring
  have hco : IsCoprime (⟨x, y⟩ : GaussianInt) ⟨x, -y⟩ := by
    refine ⟨⟨x - t * r, -y + t * s⟩, ⟨-(t * r), -(t * s)⟩, ?_⟩
    ext
    · simp
      linear_combination h + ht - 2 * t * hrs
    · simp
      ring
  obtain ⟨d, e, he⟩ := exists_associated_pow_of_mul_eq_pow' hco hprod
  have hnorm : (e : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr e.isUnit
  have hre := congrArg Zsqrtd.re he
  have him := congrArg Zsqrtd.im he
  generalize (e : GaussianInt) = ε at hnorm hre him
  obtain ⟨p, q⟩ := d
  obtain ⟨e1, e2⟩ := ε
  simp [Zsqrtd.norm_def, pow_succ] at hnorm hre him
  -- the unit is `1`, `-1`, `i` or `-i`, each of which is a cube
  have hcases : (e1 = 1 ∧ e2 = 0) ∨ (e1 = -1 ∧ e2 = 0) ∨ (e1 = 0 ∧ e2 = 1) ∨
      (e1 = 0 ∧ e2 = -1) := by
    have h1 : -1 ≤ e1 ∧ e1 ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg e2]
    have h2 : -1 ≤ e2 ∧ e2 ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg e1]
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    interval_cases e1 <;> interval_cases e2 <;> simp at hnorm ⊢
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p, q, by rw [← hre]; ring, by rw [← him]; ring⟩
  · exact ⟨-p, -q, by rw [← hre]; ring, by rw [← him]; ring⟩
  · exact ⟨q, -p, by rw [← hre]; ring, by rw [← him]; ring⟩
  · exact ⟨-q, p, by rw [← hre]; ring, by rw [← him]; ring⟩

/-! ### Step F: Fermat's descent for `x ^ 4 - y ^ 4 = z ^ 2` -/

/-- Coprime positive `E` (even) and `O` (odd) with `2 * E * O` a square: `E` is twice a square and
`O` is a square. -/
theorem exists_sq_of_two_mul_mul_eq_sq {E O y : ℤ} (hE : 0 < E) (hO : 0 < O)
    (hEO : IsCoprime E O) (hE2 : E % 2 = 0) (hO2 : O % 2 = 1) (h : y ^ 2 = 2 * E * O) :
    ∃ k l : ℤ, E = 2 * k ^ 2 ∧ O = l ^ 2 ∧ k ≠ 0 ∧ l % 2 = 1 ∧ IsCoprime k l := by
  obtain ⟨E', rfl⟩ : ∃ E', E = 2 * E' := ⟨E / 2, by omega⟩
  have hy2 : (2 : ℤ) ∣ y :=
    Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * E' * O, by rw [h]; ring⟩
  obtain ⟨y', rfl⟩ := hy2
  have hprod : E' * O = y' ^ 2 := by
    have : 4 * (E' * O) = 4 * y' ^ 2 := by linear_combination -h
    exact mul_left_cancel₀ (by norm_num) this
  have hco : IsCoprime E' O := hEO.of_mul_left_right
  obtain ⟨k, l, rfl, rfl⟩ := sq_of_isCoprime_of_pos hco (by omega) hO hprod
  refine ⟨k, l, rfl, rfl, ?_, odd_of_sq_odd hO2, ?_⟩
  · rintro rfl
    simp at hE
  · exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hco

/-- First half of the descent: from `x ^ 4 - y ^ 4 = z ^ 2` with `z` odd to
`4 k ^ 4 + l ^ 4 = x ^ 2`. -/
theorem fermat_step_one {x y z : ℤ} (hy : y ≠ 0) (hz : z % 2 = 1) (hxy : IsCoprime x y)
    (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ k l : ℤ, k ≠ 0 ∧ l % 2 = 1 ∧ IsCoprime k l ∧ 4 * k ^ 4 + l ^ 4 = x ^ 2 ∧
      y ^ 2 = 4 * k ^ 2 * l ^ 2 := by
  have ht : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
    delta PythagoreanTriple
    linear_combination -h
  have hzy : IsCoprime z (y ^ 2) := by
    apply isCoprime_of_forall_prime
    intro p hp hpz hpy
    have hpy' : p ∣ y := hp.dvd_of_dvd_pow hpy
    have hpx : p ∣ x := by
      apply hp.dvd_of_dvd_pow (n := 4)
      have : x ^ 4 = z ^ 2 + y ^ 4 := by linarith
      rw [this]
      exact dvd_add (dvd_pow hpz (by norm_num)) (dvd_pow hpy' (by norm_num))
    exact hp.not_isUnit (hxy.isUnit_of_dvd' hpx hpy')
  have hy2 : 0 < y ^ 2 := by positivity
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : 0 < y ^ 4 := by positivity
    nlinarith [sq_nonneg z]
  have hx2 : 0 < x ^ 2 := by positivity
  obtain ⟨r, s, -, hr2, hr3, hrs, hpar, hr0⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hzy) hz hx2
  have hrs' : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.mpr hrs
  have hrs_pos : 0 < r * s := by nlinarith
  have hr_pos : 0 < r := by
    rcases hr0.eq_or_lt with h0 | h0
    · rw [← h0] at hrs_pos
      simp at hrs_pos
    · exact h0
  have hs_pos : 0 < s := by
    by_contra hneg
    have := not_lt.mp hneg
    nlinarith
  rcases hpar with ⟨hr2', hs2'⟩ | ⟨hr2', hs2'⟩
  · obtain ⟨k, l, rfl, rfl, hk, hl, hkl⟩ :=
      exists_sq_of_two_mul_mul_eq_sq hr_pos hs_pos hrs' hr2' hs2' hr2
    exact ⟨k, l, hk, hl, hkl, by rw [hr3]; ring, by rw [hr2]; ring⟩
  · obtain ⟨k, l, rfl, rfl, hk, hl, hkl⟩ :=
      exists_sq_of_two_mul_mul_eq_sq hs_pos hr_pos hrs'.symm hs2' hr2' (by rw [hr2]; ring)
    exact ⟨k, l, hk, hl, hkl, by rw [hr3]; ring, by rw [hr2]; ring⟩

/-- Second half of the descent: from `4 k ^ 4 + l ^ 4 = x ^ 2` with `l` odd back to
`p ^ 4 - q ^ 4 = l ^ 2`. -/
theorem fermat_step_two {k l x : ℤ} (hk : k ≠ 0) (hl : l % 2 = 1) (hkl : IsCoprime k l)
    (h : 4 * k ^ 4 + l ^ 4 = x ^ 2) :
    ∃ p q : ℤ, q ≠ 0 ∧ IsCoprime p q ∧ p ^ 4 - q ^ 4 = l ^ 2 ∧ k ^ 2 = p ^ 2 * q ^ 2 := by
  have ht : PythagoreanTriple (l ^ 2) (2 * k ^ 2) |x| := by
    delta PythagoreanTriple
    rw [abs_mul_abs_self]
    linear_combination h
  have hco : IsCoprime (l ^ 2) (2 * k ^ 2) :=
    ((isCoprime_two_of_odd hl).mul_right hkl.symm.pow_right).pow_left
  have hk2 : 0 < k ^ 2 := by positivity
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : 0 < k ^ 4 := by positivity
    have : 0 ≤ l ^ 4 := by positivity
    nlinarith
  obtain ⟨p, q, hp1, hp2, -, hpq, -, hp0⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hco) (sq_odd_of_odd hl)
      (abs_pos.mpr hx0)
  have hpq' : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hpq
  have hprod : p * q = k ^ 2 := by linarith
  have hpq_pos : 0 < p * q := by rw [hprod]; exact hk2
  have hp_pos : 0 < p := by
    rcases hp0.eq_or_lt with h0 | h0
    · rw [← h0] at hpq_pos
      simp at hpq_pos
    · exact h0
  have hq_pos : 0 < q := by
    by_contra hneg
    have := not_lt.mp hneg
    nlinarith
  obtain ⟨P, Q, rfl, rfl⟩ := sq_of_isCoprime_of_pos hpq' hp_pos hq_pos hprod
  refine ⟨P, Q, ?_, (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hpq', ?_, ?_⟩
  · rintro rfl
    simp at hq_pos
  · rw [hp1]; ring
  · rw [← hprod]

/-- **Fermat.** `x ^ 4 - y ^ 4 = z ^ 2` has no solution with `z` odd, `y ≠ 0`, `x, y` coprime. -/
theorem not_pow_four_sub_pow_four_eq_sq_of_odd {x y z : ℤ} (hy : y ≠ 0) (hz : z % 2 = 1)
    (hxy : IsCoprime x y) (h : x ^ 4 - y ^ 4 = z ^ 2) : False := by
  induction hn : y.natAbs using Nat.strong_induction_on generalizing x y z with
  | _ n ih =>
    obtain ⟨k, l, hk, hl, hkl, h1, h2⟩ := fermat_step_one hy hz hxy h
    obtain ⟨p, q, hq, hpq, h3, h4⟩ := fermat_step_two hk hl hkl h1
    refine ih q.natAbs ?_ hq hl hpq h3 rfl
    rw [← hn, Int.natAbs_lt_iff_sq_lt, h2, h4]
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at h4
      exact hk h4
    have hl0 : l ≠ 0 := by
      rintro rfl
      simp at hl
    have hp2' : 0 < p ^ 2 := by positivity
    have hl2' : 0 < l ^ 2 := by positivity
    have hp2 : 1 ≤ p ^ 2 := by omega
    have hl2 : 1 ≤ l ^ 2 := by omega
    have hq2 : 0 < q ^ 2 := by positivity
    have h5 : 1 ≤ p ^ 2 * l ^ 2 := one_le_mul_of_one_le_of_one_le hp2 hl2
    nlinarith

/-- **Step F.** `m ^ 4 - n ^ 4 = w ^ 2` has no solution with `m, n` odd and coprime, `w ≠ 0`. -/
theorem not_pow_four_sub_pow_four_eq_sq {m n w : ℤ} (hm : m % 2 = 1) (hn : n % 2 = 1)
    (hmn : IsCoprime m n) (hw : w ≠ 0) (h : m ^ 4 - n ^ 4 = w ^ 2) : False := by
  have ht : PythagoreanTriple (n ^ 2) w (m ^ 2) := by
    delta PythagoreanTriple
    linear_combination -h
  have hco : IsCoprime (n ^ 2) w := by
    apply isCoprime_of_forall_prime
    intro p hp hpn hpw
    have hpn' : p ∣ n := hp.dvd_of_dvd_pow hpn
    have hpm : p ∣ m := by
      apply hp.dvd_of_dvd_pow (n := 4)
      have : m ^ 4 = w ^ 2 + n ^ 4 := by linarith
      rw [this]
      exact dvd_add (dvd_pow hpw (by norm_num)) (dvd_pow hpn' (by norm_num))
    exact hp.not_isUnit (hmn.isUnit_of_dvd' hpm hpn')
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hm2 : 0 < m ^ 2 := by positivity
  obtain ⟨p, q, hp1, hp2, hp3, hpq, -, -⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hco) (sq_odd_of_odd hn) hm2
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hp2
    exact hw hp2
  have hmn2 : (m * n) % 2 = 1 := Int.odd_iff.mp ((Int.odd_iff.mpr hm).mul (Int.odd_iff.mpr hn))
  exact not_pow_four_sub_pow_four_eq_sq_of_odd hq hmn2 (Int.isCoprime_iff_gcd_eq_one.mpr hpq)
    (by linear_combination -(m ^ 2) * hp1 - (p ^ 2 - q ^ 2) * hp3)

/-! ### Step S -/

/-- Parities in the system (S): `a` is even and `c`, `g`, `b` are odd. -/
theorem system_S_parity {a c g b : ℤ} (hac : IsCoprime a c)
    (h1 : c ^ 4 - 3 * a ^ 4 = g ^ 2) (h2 : c ^ 4 - 27 * a ^ 4 = b ^ 2) :
    a % 2 = 0 ∧ c % 2 = 1 ∧ g % 2 = 1 ∧ b % 2 = 1 := by
  have hnot : ¬(a % 2 = 0 ∧ c % 2 = 0) := by
    rintro ⟨ha2, hc2⟩
    exact Int.prime_two.not_isUnit
      (hac.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha2) (Int.dvd_of_emod_eq_zero hc2))
  rcases pow_four_emod_sixteen a with ⟨ha2, ha16⟩ | ⟨ha2, ha16⟩ <;>
  rcases pow_four_emod_sixteen c with ⟨hc2, hc16⟩ | ⟨hc2, hc16⟩ <;>
  rcases sq_emod_sixteen g with ⟨hg2, hg16 | hg16⟩ | ⟨hg2, hg16 | hg16⟩ <;>
  rcases sq_emod_sixteen b with ⟨hb2, hb16 | hb16⟩ | ⟨hb2, hb16 | hb16⟩ <;>
  omega

/-- Step S with the signs of `g` and `b` normalized. -/
theorem system_S_normalized {a c g b : ℤ} (ha : a ≠ 0) (hac : IsCoprime a c)
    (h1 : c ^ 4 - 3 * a ^ 4 = g ^ 2) (h2 : c ^ 4 - 27 * a ^ 4 = b ^ 2) (hg : 0 < g)
    (h4 : (4 : ℤ) ∣ 3 * g + b) : False := by
  obtain ⟨ha2, hc2, hg2, hb2⟩ := system_S_parity hac h1 h2
  -- `3 ∤ c`
  have hc3 : ¬(3 : ℤ) ∣ c := by
    rintro ⟨c', rfl⟩
    have hg3 : (3 : ℤ) ∣ g :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨27 * c' ^ 4 - a ^ 4, by rw [← h1]; ring⟩
    obtain ⟨g', rfl⟩ := hg3
    have ha3 : (3 : ℤ) ∣ a :=
      Int.prime_three.dvd_of_dvd_pow (n := 4) ⟨9 * c' ^ 4 - g' ^ 2, by linarith⟩
    exact Int.prime_three.not_isUnit (hac.isUnit_of_dvd' ha3 (dvd_mul_right 3 c'))
  have h3a_c : IsCoprime (3 * a) c :=
    IsCoprime.mul_left (Int.prime_three.coprime_iff_not_dvd.mpr hc3) hac
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc2
  have hc4 : 0 < c ^ 4 := by positivity
  -- the factorization `P * Q = c ^ 4`
  obtain ⟨Q, hQ⟩ := h4
  obtain ⟨P, hP⟩ : ∃ P, 3 * g - b = 2 * P := ⟨(3 * g - b) / 2, by omega⟩
  have hg3 : 3 * g = P + 2 * Q := by linarith
  have hb : b = 2 * Q - P := by linarith
  have hPQ : P * Q = c ^ 4 := by
    have e1 : (3 * g - b) * (3 * g + b) = 8 * c ^ 4 := by linear_combination -9 * h1 + h2
    rw [hP, hQ] at e1
    linarith
  have hcoPQ : IsCoprime P Q := by
    apply isCoprime_of_forall_prime
    intro p hp hpP hpQ
    have hpc : p ∣ c := hp.dvd_of_dvd_pow (n := 4) (by rw [← hPQ]; exact hpP.mul_right Q)
    have hpb : p ∣ b := by rw [hb]; exact dvd_sub (hpQ.mul_left 2) hpP
    have hp3a : p ∣ 3 * a := by
      apply hp.dvd_of_dvd_pow (n := 4)
      have : (3 * a) ^ 4 = 3 * (c ^ 4 - b ^ 2) := by linear_combination -3 * h2
      rw [this]
      exact (dvd_sub (dvd_pow hpc (by norm_num)) (dvd_pow hpb (by norm_num))).mul_left 3
    exact hp.not_isUnit (h3a_c.isUnit_of_dvd' hp3a hpc)
  have hPpos : 0 < P := by
    by_contra hneg
    have hP0 := not_lt.mp hneg
    have hQneg : Q < 0 := by
      by_contra hQ0
      have := not_lt.mp hQ0
      nlinarith
    nlinarith
  have hQpos : 0 < Q := by
    by_contra hneg
    have := not_lt.mp hneg
    nlinarith
  obtain ⟨m, hm⟩ := eq_pow_four_or_neg_of_isCoprime hcoPQ hPQ
  obtain ⟨n, hn⟩ := eq_pow_four_or_neg_of_isCoprime hcoPQ.symm (by rw [mul_comm]; exact hPQ)
  have hm' : P = m ^ 4 := by
    rcases hm with hm | hm
    · exact hm
    · exfalso
      have : 0 ≤ m ^ 4 := by positivity
      linarith
  have hn' : Q = n ^ 4 := by
    rcases hn with hn | hn
    · exact hn
    · exfalso
      have : 0 ≤ n ^ 4 := by positivity
      linarith
  subst hm' hn'
  -- facts about `m`, `n`
  have hmn : IsCoprime m n := (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hcoPQ
  have hodd : Odd (m ^ 4 * n ^ 4) := by rw [hPQ]; exact (Int.odd_iff.mpr hc2).pow
  have hm2 : m % 2 = 1 :=
    Int.odd_iff.mp ((Int.odd_pow' (by norm_num)).mp (Int.odd_mul.mp hodd).1)
  have hn2 : n % 2 = 1 :=
    Int.odd_iff.mp ((Int.odd_pow' (by norm_num)).mp (Int.odd_mul.mp hodd).2)
  have hm3 : m % 3 ≠ 0 := by
    intro h
    exact hc3 (Int.prime_three.dvd_of_dvd_pow (n := 4)
      (by rw [← hPQ]; exact (dvd_pow (Int.dvd_of_emod_eq_zero h) (by norm_num)).mul_right _))
  have hn3 : n % 3 ≠ 0 := by
    intro h
    exact hc3 (Int.prime_three.dvd_of_dvd_pow (n := 4)
      (by rw [← hPQ]; exact (dvd_pow (Int.dvd_of_emod_eq_zero h) (by norm_num)).mul_left _))
  have han : IsCoprime a n := by
    have h := hac.pow_right (n := 4)
    rw [← hPQ] at h
    exact (IsCoprime.pow_right_iff (by norm_num)).mp h.of_mul_right_right
  -- the second factorization
  have hkey : (m ^ 4 - n ^ 4) * (4 * n ^ 4 - m ^ 4) = 27 * a ^ 4 := by
    have e : g ^ 2 - b ^ 2 = 24 * a ^ 4 := by linear_combination h2 - h1
    have e3 : (3 * g) ^ 2 - 9 * b ^ 2 = 216 * a ^ 4 := by linear_combination 9 * e
    rw [hg3, hb] at e3
    have e8 : 8 * ((m ^ 4 - n ^ 4) * (4 * n ^ 4 - m ^ 4)) = 8 * (27 * a ^ 4) := by
      linear_combination e3
    exact mul_left_cancel₀ (by norm_num) e8
  have hm43 : m ^ 4 % 3 = 1 := by
    rcases pow_four_emod_three m with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hm3
    · exact h
  have hn43 : n ^ 4 % 3 = 1 := by
    rcases pow_four_emod_three n with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hn3
    · exact h
  obtain ⟨M, hM⟩ : ∃ M, m ^ 4 - n ^ 4 = 3 * M := ⟨(m ^ 4 - n ^ 4) / 3, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, 4 * n ^ 4 - m ^ 4 = 3 * N := ⟨(4 * n ^ 4 - m ^ 4) / 3, by omega⟩
  have hMN : M * N = 3 * a ^ 4 := by
    rw [hM, hN] at hkey
    linarith
  have hsum : M + N = n ^ 4 := by linarith
  have ha4 : 0 < a ^ 4 := by positivity
  rcases Int.prime_three.dvd_or_dvd (⟨a ^ 4, hMN⟩ : (3 : ℤ) ∣ M * N) with ⟨M', rfl⟩ | ⟨N', rfl⟩
  · -- `m ^ 4 - n ^ 4 = ± 9 e ^ 4`: Fermat
    have hprod : M' * N = a ^ 4 := by linarith
    have hco : IsCoprime M' N := by
      apply isCoprime_of_forall_prime
      intro p hp hpM hpN
      have hpn : p ∣ n :=
        hp.dvd_of_dvd_pow (n := 4) (by rw [← hsum]; exact dvd_add (hpM.mul_left 3) hpN)
      have hpa : p ∣ a := hp.dvd_of_dvd_pow (n := 4) (by rw [← hprod]; exact hpM.mul_right N)
      exact hp.not_isUnit (han.isUnit_of_dvd' hpa hpn)
    obtain ⟨e, he⟩ := eq_pow_four_or_neg_of_isCoprime hco hprod
    have he0 : e ≠ 0 := by
      rintro rfl
      have hM0 : M' = 0 := by rcases he with he | he <;> simpa using he
      rw [hM0] at hprod
      simp at hprod
      linarith
    have hw : 3 * e ^ 2 ≠ 0 := by positivity
    rcases he with he | he
    · exact not_pow_four_sub_pow_four_eq_sq hm2 hn2 hmn hw (by rw [hM, he]; ring)
    · exact not_pow_four_sub_pow_four_eq_sq hn2 hm2 hmn.symm hw
        (by linear_combination -hM - 9 * he)
  · -- `4 n ^ 4 - m ^ 4 = ± 9 f ^ 4`: impossible modulo 16
    have hprod : N' * M = a ^ 4 := by linarith
    have hco : IsCoprime N' M := by
      apply isCoprime_of_forall_prime
      intro p hp hpN hpM
      have hpn : p ∣ n :=
        hp.dvd_of_dvd_pow (n := 4) (by rw [← hsum]; exact dvd_add hpM (hpN.mul_left 3))
      have hpa : p ∣ a := hp.dvd_of_dvd_pow (n := 4) (by rw [← hprod]; exact hpN.mul_right M)
      exact hp.not_isUnit (han.isUnit_of_dvd' hpa hpn)
    obtain ⟨f, hf⟩ := eq_pow_four_or_neg_of_isCoprime hco hprod
    rcases pow_four_emod_sixteen m with ⟨hm2', hm16⟩ | ⟨hm2', hm16⟩ <;>
    rcases pow_four_emod_sixteen n with ⟨hn2', hn16⟩ | ⟨hn2', hn16⟩ <;>
    rcases pow_four_emod_sixteen f with ⟨hf2, hf16⟩ | ⟨hf2, hf16⟩ <;>
    rcases hf with hf | hf <;> omega

/-- **Step S.** For coprime `a, c` with `a ≠ 0`, `c ^ 4 - 3 a ^ 4` and `c ^ 4 - 27 a ^ 4` are not
both squares. -/
theorem system_S {a c g b : ℤ} (ha : a ≠ 0) (hac : IsCoprime a c)
    (h1 : c ^ 4 - 3 * a ^ 4 = g ^ 2) (h2 : c ^ 4 - 27 * a ^ 4 = b ^ 2) : False := by
  obtain ⟨-, -, hg2, hb2⟩ := system_S_parity hac h1 h2
  have key : ∀ g' b' : ℤ, g' ^ 2 = g ^ 2 → b' ^ 2 = b ^ 2 → 0 < g' →
      (4 : ℤ) ∣ 3 * g' + b' → False := fun g' b' hg' hb' hpos h4 =>
    system_S_normalized ha hac (h1.trans hg'.symm) (h2.trans hb'.symm) hpos h4
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg2
  rcases lt_or_gt_of_ne hg0 with hneg | hpos
  · by_cases h4 : (4 : ℤ) ∣ 3 * (-g) + b
    · exact key (-g) b (by ring) rfl (by linarith) h4
    · exact key (-g) (-b) (by ring) (by ring) (by linarith) (by omega)
  · by_cases h4 : (4 : ℤ) ∣ 3 * g + b
    · exact key g b rfl rfl hpos h4
    · exact key g (-b) rfl (by ring) hpos (by omega)

/-! ### Step K -/

/-- Step K when `3 ∤ u`. -/
theorem system_K_of_not_three_dvd {u v X Y : ℤ} (huv : IsCoprime u v) (hX : X ≠ 0) (hY : Y ≠ 0)
    (h3 : ¬(3 : ℤ) ∣ u) (h1 : u * (u ^ 2 - 3 * v ^ 2) = X ^ 2)
    (h2 : v * (3 * u ^ 2 - v ^ 2) = Y ^ 2) : False := by
  have hX2 : 0 < X ^ 2 := by positivity
  have hY2 : 0 < Y ^ 2 := by positivity
  have hu3 : IsCoprime u 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
  -- `u` is a square and so is `u ^ 2 - 3 v ^ 2`
  have hco1 : IsCoprime u (u ^ 2 - 3 * v ^ 2) := by
    have h := ((hu3.mul_right (huv.pow_right (n := 2))).neg_right).add_mul_left_right u
    convert h using 1
    ring
  obtain ⟨c, hc⟩ := Int.sq_of_isCoprime hco1 h1
  obtain ⟨b, hb⟩ := Int.sq_of_isCoprime hco1.symm (by rw [mul_comm]; exact h1)
  have hu1 : u % 3 = 1 := by
    have h1' : X ^ 2 = u ^ 3 - 3 * (u * v ^ 2) := by rw [← h1]; ring
    have := cube_emod_three u
    rcases sq_emod_three X with ⟨_, hx⟩ | ⟨_, hx⟩ <;> omega
  have hc' : u = c ^ 2 := by
    rcases hc with hc | hc
    · exact hc
    · exfalso
      rcases sq_emod_three c with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hb' : u ^ 2 - 3 * v ^ 2 = b ^ 2 := by
    rcases hb with hb | hb
    · exact hb
    · exfalso
      rw [hb, hc'] at h1
      nlinarith [sq_nonneg (c * b)]
  by_cases hv3 : (3 : ℤ) ∣ v
  · -- `v = 3 w`: the system (S)
    obtain ⟨w, rfl⟩ := hv3
    have hY3 : (3 : ℤ) ∣ Y :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨3 * w * (u ^ 2 - 3 * w ^ 2), by rw [← h2]; ring⟩
    obtain ⟨Y', rfl⟩ := hY3
    have h2' : w * (u ^ 2 - 3 * w ^ 2) = Y' ^ 2 := by
      have : 9 * (w * (u ^ 2 - 3 * w ^ 2)) = 9 * Y' ^ 2 := by linear_combination h2
      exact mul_left_cancel₀ (by norm_num) this
    have hY'0 : Y' ≠ 0 := by
      rintro rfl
      simp at hY
    have hY'2 : 0 < Y' ^ 2 := by positivity
    have huw : IsCoprime u w := huv.of_mul_right_right
    have hco2 : IsCoprime w (u ^ 2 - 3 * w ^ 2) := by
      have h := (huw.symm.pow_right (n := 2)).add_mul_left_right (-(3 * w))
      convert h using 1
      ring
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h2'
      linarith
    have hw2 : 0 < w ^ 2 := by positivity
    have hpos : 0 < u ^ 2 - 3 * w ^ 2 := by nlinarith [sq_nonneg b]
    have hwpos : 0 < w := by
      by_contra hneg
      have := not_lt.mp hneg
      nlinarith
    obtain ⟨a, g, ha, hg⟩ := sq_of_isCoprime_of_pos hco2 hwpos hpos h2'
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at ha
      exact hw0 ha
    have hac : IsCoprime a c := by
      rw [hc', ha] at huw
      exact ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mp huw).symm
    refine system_S ha0 hac (g := g) (b := b) ?_ ?_
    · rw [← hg, hc', ha]; ring
    · rw [← hb', hc', ha]; ring
  · -- `3 ∤ v`: signs and congruences modulo 3
    have hv3' : IsCoprime v 3 := (Int.prime_three.coprime_iff_not_dvd.mpr hv3).symm
    have hco2 : IsCoprime v (3 * u ^ 2 - v ^ 2) := by
      have h := (hv3'.mul_right (huv.symm.pow_right (n := 2))).add_mul_left_right (-v)
      convert h using 1
      ring
    obtain ⟨e, he⟩ := Int.sq_of_isCoprime hco2 h2
    have hv2 : v % 3 = 2 := by
      have h2' : Y ^ 2 = 3 * (u ^ 2 * v) - v ^ 3 := by rw [← h2]; ring
      have := cube_emod_three v
      rcases sq_emod_three Y with ⟨_, hy⟩ | ⟨_, hy⟩ <;> omega
    have hvneg : v ≤ 0 := by
      rcases he with he | he
      · exfalso
        rcases sq_emod_three e with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · rw [he]
        nlinarith [sq_nonneg e]
    have h5 : 0 ≤ 3 * u ^ 2 - v ^ 2 := by nlinarith [sq_nonneg b, sq_nonneg v]
    nlinarith [mul_nonneg (neg_nonneg.mpr hvneg) h5]

/-- **Step K.** For coprime `u, v`, the numbers `u (u ^ 2 - 3 v ^ 2)` and `v (3 u ^ 2 - v ^ 2)`
are not both nonzero squares. -/
theorem system_K {u v X Y : ℤ} (huv : IsCoprime u v) (hX : X ≠ 0) (hY : Y ≠ 0)
    (h1 : u * (u ^ 2 - 3 * v ^ 2) = X ^ 2) (h2 : v * (3 * u ^ 2 - v ^ 2) = Y ^ 2) : False := by
  by_cases h3 : (3 : ℤ) ∣ u
  · have h3' : ¬(3 : ℤ) ∣ -v := by
      intro hv
      exact Int.prime_three.not_isUnit (huv.isUnit_of_dvd' h3 ((dvd_neg).mp hv))
    exact system_K_of_not_three_dvd (u := -v) (v := -u) (X := Y) (Y := X)
      huv.symm.neg_left.neg_right hY hX h3' (by rw [← h2]; ring) (by rw [← h1]; ring)
  · exact system_K_of_not_three_dvd huv hX hY h3 h1 h2

/-- **Lucas.** For nonzero coprime integers `x, y`, the sum `x ^ 4 + y ^ 4` is not a cube. -/
theorem pow_four_add_pow_four_ne_cube {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : IsCoprime x y) : x ^ 4 + y ^ 4 ≠ z ^ 3 := by
  intro h
  have hxy2 : IsCoprime (x ^ 2) (y ^ 2) := hxy.pow
  have h' : (x ^ 2) ^ 2 + (y ^ 2) ^ 2 = z ^ 3 := by rw [← h]; ring
  obtain ⟨u, v, hu, hv⟩ := exists_cube_of_sq_add_sq_eq_cube hxy2 h'
  have huv : IsCoprime u v := by
    apply isCoprime_of_forall_prime
    intro p hp hpu hpv
    have h1 : p ∣ x ^ 2 := by
      rw [hu]
      exact dvd_sub (dvd_pow hpu (by norm_num)) ((hpu.mul_left 3).mul_right _)
    have h2 : p ∣ y ^ 2 := by
      rw [hv]
      exact dvd_sub (hpv.mul_left _) (dvd_pow hpv (by norm_num))
    exact hp.not_isUnit (hxy2.isUnit_of_dvd' h1 h2)
  exact system_K huv hx hy (by rw [hu]; ring) (by rw [hv]; ring)

end Lucas443

/-- **The signature `(4, 4; 3)`.** `A ^ 4 + B ^ 4 = C ^ 3` has no solution in positive, pairwise
coprime integers. -/
theorem not_isPrimitiveSolution_four_four_three (A B C : ℕ) :
    ¬IsPrimitiveSolution 4 4 3 A B C := by
  intro h
  refine Lucas443.pow_four_add_pow_four_ne_cube (x := (A : ℤ)) (y := B) (z := C) ?_ ?_ ?_ ?_
  · exact_mod_cast h.A_pos.ne'
  · exact_mod_cast h.B_pos.ne'
  · exact Nat.isCoprime_iff_coprime.mpr h.coprime_AB
  · exact_mod_cast h.eq

/-! ### Sanity checks

The statement has no hypothesis other than `IsPrimitiveSolution 4 4 3 A B C`, so the checks are
that each condition inside that structure is needed, and that the structure is satisfiable for a
neighbouring signature. -/

/-- Coprimality is needed: a positive solution of `A ^ 4 + B ^ 4 = C ^ 3` with a common factor
(`17 ^ 8` times `1 ^ 4 + 2 ^ 4 = 17`). -/
example : 0 < 289 ∧ 0 < 578 ∧ 0 < 4913 ∧ (289 : ℕ) ^ 4 + 578 ^ 4 = 4913 ^ 3 ∧
    ¬Nat.Coprime 289 578 := by
  norm_num

/-- Another solution with a common factor. -/
example : (4 : ℕ) ^ 4 + 4 ^ 4 = 8 ^ 3 := by norm_num

/-- Positivity is needed: `0 ^ 4 + 1 ^ 4 = 1 ^ 3` with pairwise coprime bases. -/
example : (0 : ℕ) ^ 4 + 1 ^ 4 = 1 ^ 3 ∧ Nat.Coprime 0 1 ∧ Nat.Coprime 0 1 ∧ Nat.Coprime 1 1 := by
  norm_num

/-- The structure is satisfiable next door: `46 ^ 2 + 3 ^ 4 = 13 ^ 3` is a primitive solution of
signature `(2, 4; 3)`. So the theorem is about the exponents `(4, 4; 3)`, not an accident of the
definition. -/
example : IsPrimitiveSolution 2 4 3 46 3 13 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Step G on that solution: `46 + 9 i = (-2 + 3 i) ^ 3`. -/
example : (46 : ℤ) = (-2) ^ 3 - 3 * (-2) * 3 ^ 2 ∧ (3 : ℤ) ^ 2 = 3 * (-2) ^ 2 * 3 - 3 ^ 3 := by
  norm_num

/-- Step K needs `X, Y ≠ 0`; Step S needs `a ≠ 0`; Step F needs `w ≠ 0`. -/
example : (1 : ℤ) * (1 ^ 2 - 3 * 0 ^ 2) = 1 ^ 2 ∧ (0 : ℤ) * (3 * 1 ^ 2 - 0 ^ 2) = 0 ^ 2 ∧
    (1 : ℤ) ^ 4 - 3 * 0 ^ 4 = 1 ^ 2 ∧ (1 : ℤ) ^ 4 - 27 * 0 ^ 4 = 1 ^ 2 ∧
    (1 : ℤ) ^ 4 - 1 ^ 4 = 0 ^ 2 := by
  norm_num

/-- The theorem at a concrete triple. -/
example : ¬IsPrimitiveSolution 4 4 3 1 2 3 := not_isPrimitiveSolution_four_four_three 1 2 3

end GenFermat

end
