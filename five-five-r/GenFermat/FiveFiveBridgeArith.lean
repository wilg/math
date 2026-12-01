/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTests
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# The finite arithmetic modulo `r` of the bridge

Nothing here proves any case of `GenFermat.Conjecture`.

The constants `Ar`, `cr`, `eStar`, `IStar` are copied verbatim from section 0 of
the bridge specification (same names, same namespace `GenFermat.Bridge`): when the skeleton
imports this file it must delete its own copies.

## Results

* `G18_legendre_Ar`: `(A_r / r) = -1` under (C2).
* `G19_fermatQuotient_Ar`: `q_r(A_r) ≢ 0 (mod r)` under (C3).
* `G21_gammaA_Ar`: `γ_(A_r) = 0`.
* `G22_delta`: `Ω₁(I_⋆) Ω₂(e_⋆) - Ω₁(e_⋆) Ω₂(I_⋆)` is a non-zero constant times `Δ(r)`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal

/-! ## 0. Constants (verbatim from the skeleton) -/

/-- `A_r = 4 ^ (r - 1) * 5 ^ r`: with `x = 20 X`, `y = c_r Y` the curve `5 Y ^ 2 = 4 X ^ r + 1` is
`y ^ 2 = x ^ r + A_r` (section 2). -/
def Ar (r : ℕ) : ℤ := 4 ^ (r - 1) * 5 ^ r

/-- `c_r = 2 ^ (r - 1) * 5 ^ ((r + 1) / 2)`. -/
def cr (r : ℕ) : ℤ := 2 ^ (r - 1) * 5 ^ ((r + 1) / 2)

/-- `e_⋆ = (20 ^ (m - 1))_m`, the tangent direction at `P_⋆ = (1, 1)`, modulo `r`. -/
def eStar (r : ℕ) : ℕ → ZMod r := fun m => 20 ^ (m - 1)

/-- `I_⋆ = (20 ^ m / (m c_r))_m`, the logarithm of `[P_⋆ - ∞]` modulo `r`. -/
def IStar (r : ℕ) : ℕ → ZMod r := fun m => 20 ^ m * ((m : ZMod r) * (cr r : ZMod r))⁻¹

section Arith

variable {r : ℕ} [Fact r.Prime]

/-! ## 1. Small residues are units -/

theorem natCast_ne_zero_of_lt' {m : ℕ} (h1 : 1 ≤ m) (h2 : m < r) : (m : ZMod r) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => by have := Nat.le_of_dvd (by omega) h; omega

theorem two_ne_zero_of_seven (h7 : 7 ≤ r) : (2 : ZMod r) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt' (r := r) (m := 2) (by omega) (by omega)

theorem five_ne_zero_of_seven (h7 : 7 ≤ r) : (5 : ZMod r) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt' (r := r) (m := 5) (by omega) (by omega)

theorem not_dvd_of_ne_zero {a : ℤ} (ha : (a : ZMod r) ≠ 0) : ¬(r : ℤ) ∣ a := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha

/-! ## 2. Fermat quotients of powers -/

/-- `q_r(a ^ n) ≡ n q_r(a) (mod r)` for `r ∤ a`. -/
theorem fermatQuotient_pow {a : ℤ} (ha : ¬(r : ℤ) ∣ a) (n : ℕ) :
    (fermatQuotient r (a ^ n) : ZMod r) = n * fermatQuotient r a := by
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  induction n with
  | zero => simp [fermatQuotient]
  | succ n ih =>
    have hn : ¬(r : ℤ) ∣ a ^ n := fun h => ha (hp.dvd_of_dvd_pow h)
    rw [pow_succ, fermatQuotient_mul hn ha, ih]
    push_cast; ring

theorem fermatQuotient_Ar (h7 : 7 ≤ r) :
    (fermatQuotient r (Ar r) : ZMod r) = -2 * fermatQuotient r 2 := by
  have h2 : ¬(r : ℤ) ∣ 2 := not_dvd_of_ne_zero (by exact_mod_cast two_ne_zero_of_seven h7)
  have h5 : ¬(r : ℤ) ∣ 5 := not_dvd_of_ne_zero (by exact_mod_cast five_ne_zero_of_seven h7)
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have h4 : ¬(r : ℤ) ∣ 4 := fun h => h2 (hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact h))
  have h4n : ¬(r : ℤ) ∣ 4 ^ (r - 1) := fun h => h4 (hp.dvd_of_dvd_pow h)
  have h5n : ¬(r : ℤ) ∣ 5 ^ r := fun h => h5 (hp.dvd_of_dvd_pow h)
  unfold Ar
  rw [fermatQuotient_mul h4n h5n, fermatQuotient_pow h4, fermatQuotient_pow h5,
    show (4 : ℤ) = 2 ^ 2 by norm_num, fermatQuotient_pow h2, ZMod.natCast_self,
    Nat.cast_sub (by omega : 1 ≤ r), ZMod.natCast_self]
  push_cast; ring

/-! ## 3. The gaps -/

theorem not_isSquare_two_zmod5 : ¬IsSquare ((2 : ℤ) : ZMod 5) := by
  unfold IsSquare; decide

theorem not_isSquare_three_zmod5 : ¬IsSquare ((3 : ℤ) : ZMod 5) := by
  unfold IsSquare; decide

/-- **G18.** `(A_r / r) = -1` under (C2). -/
theorem G18_legendre_Ar (h7 : 7 ≤ r) (hC2 : NonResidueFive r) : legendreSym r (Ar r) = -1 := by
  have hpow : ∀ (a : ℤ) (n : ℕ), legendreSym r (a ^ n) = legendreSym r a ^ n := by
    intro a n
    induction n with
    | zero => simp [legendreSym.at_one]
    | succ n ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]
  have h4 : legendreSym r 4 = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact legendreSym.sq_one' r (a := 2) (by exact_mod_cast two_ne_zero_of_seven h7)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : legendreSym r 5 = -1 := by
    have hr2 : r ≠ 2 := by omega
    have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := r)
      (by norm_num) hr2
    push_cast at hrec
    rw [hrec, legendreSym.mod]
    rcases hC2 with h | h
    · rw [show (r : ℤ) % ((5 : ℕ) : ℤ) = 2 by omega, legendreSym.eq_neg_one_iff]
      exact not_isSquare_two_zmod5
    · rw [show (r : ℤ) % ((5 : ℕ) : ℤ) = 3 by omega, legendreSym.eq_neg_one_iff]
      exact not_isSquare_three_zmod5
  have hodd : Odd r := (Fact.out : r.Prime).odd_of_ne_two (by omega)
  unfold Ar
  rw [legendreSym.mul, hpow, hpow, h4, h5, one_pow, one_mul, hodd.neg_one_pow]

/-- **G19.** `q_r(A_r) ≢ 0 (mod r)` under (C3). -/
theorem G19_fermatQuotient_Ar (h7 : 7 ≤ r) (hC3 : ¬Wieferich r) :
    (fermatQuotient r (Ar r) : ZMod r) ≠ 0 := by
  rw [fermatQuotient_Ar h7]
  have hq : (fermatQuotient r 2 : ZMod r) ≠ 0 := by
    rw [wieferich_iff_fermatQuotient (by omega)] at hC3
    exact hC3
  exact mul_ne_zero (neg_ne_zero.2 (two_ne_zero_of_seven h7)) hq

/-- **G21.** `γ_(A_r) = 0`. -/
theorem G21_gammaA_Ar (h7 : 7 ≤ r) : gammaA r (Ar r) = 0 := by
  have h2 : ¬(r : ℤ) ∣ 2 := not_dvd_of_ne_zero (by exact_mod_cast two_ne_zero_of_seven h7)
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have h4 : ¬(r : ℤ) ∣ 4 := fun h => h2 (hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact h))
  have hA : ¬(r : ℤ) ∣ Ar r := not_dvd_of_ne_zero (by
    unfold Ar; push_cast
    exact mul_ne_zero (pow_ne_zero _ (by
      rw [show (4 : ZMod r) = 2 * 2 by norm_num]
      exact mul_ne_zero (two_ne_zero_of_seven h7) (two_ne_zero_of_seven h7)))
      (pow_ne_zero _ (five_ne_zero_of_seven h7)))
  unfold gammaA
  rw [fermatQuotient_mul h4 hA, fermatQuotient_Ar h7, show (4 : ℤ) = 2 ^ 2 by norm_num,
    fermatQuotient_pow h2]
  push_cast; ring

/-!
## 4. G22: the four values of `Ω₁`, `Ω₂` (Lemma 3.2)
-/

theorem sum_Icc_one_eq_sum_range' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ m ∈ Icc 1 n, f m = ∑ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem Omega1_eStar {g : ℕ} (hg : (r - 1) / 2 = g) (hg3 : 3 ≤ g) :
    Omega1 r 5 0 (eStar r) = (g : ZMod r) * 5 ^ (g - 1) * Tsum r 1 (g - 1) := by
  unfold Omega1 eStar Tsum
  rw [hg, sum_Icc_one_eq_sum_range', Nat.sub_add_cancel (by omega), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨j, rfl⟩ : ∃ j, g = k + 1 + j := ⟨g - (k + 1), by simp at hk; omega⟩
  rw [show k + 1 + j - (k + 1) = j by omega, show k + 1 + j - 1 = k + j by omega,
    show k + 1 - 1 = k by omega, pow_add, show (20 : ZMod r) = 4 * 5 by norm_num, mul_pow]
  ring

theorem Omega1_IStar {g : ℕ} (hg : (r - 1) / 2 = g) (hg3 : 3 ≤ g) :
    Omega1 r 5 0 (IStar r) =
      20 * (g : ZMod r) * 5 ^ (g - 1) * (cr r : ZMod r)⁻¹ * Tsum r 2 (g - 1) := by
  unfold Omega1 IStar Tsum
  rw [hg, sum_Icc_one_eq_sum_range', Nat.sub_add_cancel (by omega), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨j, rfl⟩ : ∃ j, g = k + 1 + j := ⟨g - (k + 1), by simp at hk; omega⟩
  rw [show k + 1 + j - (k + 1) = j by omega, show k + 1 + j - 1 = k + j by omega,
    show k + 1 - 1 = k by omega, pow_add, pow_succ, show (20 : ZMod r) = 4 * 5 by norm_num,
    mul_pow, mul_inv]
  ring

/-- The term `m = g` of `Ω₂` vanishes: `C(g - 2, g - 1) = 0`. -/
theorem Omega2_split (v : ℕ → ZMod r) {g : ℕ} (hg : (r - 1) / 2 = g) (hg3 : 3 ≤ g) :
    Omega2 r 5 0 v = ∑ k ∈ range (g - 2 + 1),
      ((g - 2).choose k : ZMod r) * 5 ^ (g - 1 - (k + 1)) * (((k + 1 : ℕ) : ZMod r) ^ 2)⁻¹ *
        v (k + 1) := by
  unfold Omega2
  rw [hg, sum_Icc_one_eq_sum_range', show g = g - 2 + 1 + 1 by omega, sum_range_succ,
    show g - 2 + 1 + 1 - 2 = g - 2 by omega, Nat.choose_eq_zero_of_lt
      (by omega : g - 2 < g - 2 + 1 + 1 - 1)]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]

theorem Omega2_eStar {g : ℕ} (hg : (r - 1) / 2 = g) (hg3 : 3 ≤ g) :
    Omega2 r 5 0 (eStar r) = 5 ^ (g - 2) * Tsum r 2 (g - 2) := by
  rw [Omega2_split _ hg hg3]
  unfold eStar Tsum
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨j, hj⟩ : ∃ j, g = k + 2 + j := ⟨g - (k + 2), by simp at hk; omega⟩
  rw [show g - 1 - (k + 1) = j by omega, show g - 2 = k + j by omega,
    show k + 1 - 1 = k by omega, pow_add, show (20 : ZMod r) = 4 * 5 by norm_num, mul_pow]
  ring

theorem Omega2_IStar {g : ℕ} (hg : (r - 1) / 2 = g) (hg3 : 3 ≤ g) :
    Omega2 r 5 0 (IStar r) = 20 * 5 ^ (g - 2) * (cr r : ZMod r)⁻¹ * Tsum r 3 (g - 2) := by
  rw [Omega2_split _ hg hg3]
  unfold IStar Tsum
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨j, hj⟩ : ∃ j, g = k + 2 + j := ⟨g - (k + 2), by simp at hk; omega⟩
  rw [show g - 1 - (k + 1) = j by omega, show g - 2 = k + j by omega,
    pow_add, pow_succ, show (20 : ZMod r) = 4 * 5 by norm_num, mul_pow, mul_inv]
  ring

/-- **G22.** `Ω₁(I_⋆) Ω₂(e_⋆) - Ω₁(e_⋆) Ω₂(I_⋆)` is a non-zero constant times `Δ(r)`; the
constant is `20 g 5 ^ (2 g - 3) / c_r`, written `20 g (5 ^ (g - 1) 5 ^ (g - 2)) / c_r`. -/
theorem G22_delta (h7 : 7 ≤ r) : ∃ c : ZMod r, c ≠ 0 ∧
    Omega1 r 5 0 (IStar r) * Omega2 r 5 0 (eStar r)
      - Omega1 r 5 0 (eStar r) * Omega2 r 5 0 (IStar r) = c * Delta r := by
  set g := (r - 1) / 2 with hg
  have hg3 : 3 ≤ g := by omega
  have hcr : (cr r : ZMod r) ≠ 0 := by
    unfold cr; push_cast
    exact mul_ne_zero (pow_ne_zero _ (two_ne_zero_of_seven h7))
      (pow_ne_zero _ (five_ne_zero_of_seven h7))
  have h20 : (20 : ZMod r) ≠ 0 := by
    rw [show (20 : ZMod r) = 2 * 2 * 5 by norm_num]
    exact mul_ne_zero (mul_ne_zero (two_ne_zero_of_seven h7) (two_ne_zero_of_seven h7))
      (five_ne_zero_of_seven h7)
  have hg0 : (g : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' (by omega) (by omega)
  refine ⟨20 * (g : ZMod r) * (5 ^ (g - 1) * 5 ^ (g - 2)) * (cr r : ZMod r)⁻¹, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero h20 hg0) (mul_ne_zero
      (pow_ne_zero _ (five_ne_zero_of_seven h7)) (pow_ne_zero _ (five_ne_zero_of_seven h7))))
      (inv_ne_zero hcr)
  · rw [Omega1_IStar hg.symm hg3, Omega2_eStar hg.symm hg3, Omega1_eStar hg.symm hg3,
      Omega2_IStar hg.symm hg3]
    unfold Delta
    rw [← hg]
    ring

end Arith

end GenFermat.Bridge

end
