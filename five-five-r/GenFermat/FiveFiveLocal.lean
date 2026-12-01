/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-!
# The arithmetic modulo a prime behind the local statement for `x ^ 5 + y ^ 5 = z ^ ℓ`

what is checked is only that two explicit linear functionals vanish on explicit vectors. Every
proof in this file is complete.

Throughout, `ℓ` is a prime, `g = (ℓ - 1) / 2`, and vectors of `𝔽_ℓ^g` are functions
`ℕ → ZMod ℓ` of which only the coordinates `m = 1, …, g` are read.

## Definitions

* `harm K n`, `harm2 K n`: the harmonic sums `∑_{k=1}^{n} 1/k` and `∑_{k=1}^{n} 1/k²` in a
  field `K`.
* `fermatQuotient ℓ a`: the integer `(a ^ (ℓ - 1) - 1) / ℓ`.
* `pochHalf ℓ k`: `(1/2)_k = ∏_{i=1}^{k} (i - 1/2)` in `ZMod ℓ`.

## Results

* Fermat quotients: `fermatQuotient_spec`, `fermatQuotient_mul`.
* in `ZMod ℓ` that is `N + 1 < ℓ` (`natCast_ne_zero_of_le`).
-/

@[expose] public section

namespace GenFermat.FiveFiveLocal

open Finset
open scoped Nat

/-- A sum over `1, …, n` as a sum over `0, …, n - 1`. -/
private theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ m ∈ Icc 1 n, f m = ∑ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-!
### Harmonic sums and alternating binomial sums in a field
-/

section Field

variable (K : Type*) [Field K]

/-- The harmonic sum `H_n = ∑_{k=1}^{n} 1/k` in the field `K`. -/
def harm (n : ℕ) : K := ∑ k ∈ Icc 1 n, (k : K)⁻¹

/-- The harmonic sum of order two, `H_n^(2) = ∑_{k=1}^{n} 1/k²`, in the field `K`. -/
def harm2 (n : ℕ) : K := ∑ k ∈ Icc 1 n, ((k : K) ^ 2)⁻¹

/-- Auxiliary declaration. -/
def altBinom (N : ℕ) (j : ℤ) : K :=
  ∑ m ∈ Icc 1 (N + 1), (N.choose (m - 1) : K) * (-1) ^ m * (m : K) ^ j

theorem harm_succ (n : ℕ) : harm K (n + 1) = harm K n + ((n : K) + 1)⁻¹ := by
  unfold harm; rw [sum_Icc_succ_top (by omega)]; push_cast; rfl

theorem harm2_succ (n : ℕ) : harm2 K (n + 1) = harm2 K n + (((n : K) + 1) ^ 2)⁻¹ := by
  unfold harm2; rw [sum_Icc_succ_top (by omega)]; push_cast; rfl

/-- For `j ≥ 0`, `D^N_j` is, up to sign, the `N`-th forward difference of `x ^ j` at `1`. -/
private theorem altBinom_natCast_eq (N j : ℕ) :
    altBinom K N (j : ℤ) = (-1) ^ (N + 1) * (fwdDiff (1 : K))^[N] (fun r : K => r ^ j) 1 := by
  rw [fwdDiff_iter_eq_sum_shift, altBinom, sum_Icc_one_eq_sum_range, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have e : (-1 : K) ^ (k + 1) = (-1) ^ (N + 1) * (-1) ^ (N - k) := by
    rw [← pow_add]
    have : N + 1 + (N - k) = 2 * (N - k) + (k + 1) := by omega
    rw [this, pow_add _ (2 * (N - k)), pow_mul]; simp
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, zpow_natCast, Nat.add_sub_cancel]
  rw [e]; push_cast; ring

/-- Auxiliary declaration. -/
theorem altBinom_eq_zero {N : ℕ} {j : ℤ} (h0 : 0 ≤ j) (h1 : j < N) : altBinom K N j = 0 := by
  lift j to ℕ using h0
  rw [altBinom_natCast_eq, fwdDiff_iter_pow_eq_zero_of_lt (by exact_mod_cast h1)]; simp

/-- Auxiliary declaration. -/
theorem altBinom_self (N : ℕ) : altBinom K N (N : ℤ) = -(-1) ^ N * (N ! : K) := by
  rw [altBinom_natCast_eq, fwdDiff_iter_eq_factorial]; simp [pow_succ]

/-- `B_n(j) = ∑_{m=1}^{n} C(n, m) (-1)^m m^j`. -/
private def altB (n : ℕ) (j : ℤ) : K := ∑ m ∈ Icc 1 n, (n.choose m : K) * (-1) ^ m * (m : K) ^ j

private theorem altB_succ (n : ℕ) (j : ℤ) : altB K (n + 1) j = altBinom K n j + altB K n j := by
  have h : ∑ m ∈ Icc 1 (n + 1), (n.choose m : K) * (-1) ^ m * (m : K) ^ j = altB K n j := by
    rw [sum_Icc_succ_top (by omega), Nat.choose_succ_self]; simp [altB]
  rw [← h, altB, altBinom, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm1, -⟩ := mem_Icc.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.choose_succ_succ', Nat.add_sub_cancel]; push_cast; ring

private theorem altBinom_absorb (n : ℕ) (j : ℤ)
    (hK : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → (m : K) ≠ 0) :
    ((n : K) + 1) * altBinom K n j = altB K (n + 1) (j + 1) := by
  rw [altBinom, altB, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hc := congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq n k)
  push_cast at hc
  rw [zpow_add_one₀ (hK _ hm1 hm2), Nat.add_sub_cancel]
  push_cast
  linear_combination ((-1 : K) ^ (k + 1) * ((k : K) + 1) ^ j) * hc

private theorem altB_zero (n : ℕ) : altB K (n + 1) 0 = -1 := by
  induction n with
  | zero => simp [altB]
  | succ n ih =>
    rw [altB_succ, ih, altBinom_eq_zero K le_rfl (by exact_mod_cast Nat.succ_pos n)]; simp

/-- Auxiliary declaration. -/
theorem altBinom_neg_one (N : ℕ) (hK : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → (m : K) ≠ 0) :
    altBinom K N (-1) = -((N : K) + 1)⁻¹ := by
  have h := altBinom_absorb K N (-1) hK
  rw [show (-1 : ℤ) + 1 = 0 from rfl, altB_zero] at h
  have hN : (N : K) + 1 ≠ 0 := by exact_mod_cast hK (N + 1) (by omega) le_rfl
  have h' : altBinom K N (-1) = -1 / ((N : K) + 1) := by rw [eq_div_iff hN, mul_comm]; exact h
  rw [h', neg_div, one_div]

private theorem altB_neg_one (n : ℕ) (hK : ∀ m : ℕ, 1 ≤ m → m ≤ n → (m : K) ≠ 0) :
    altB K n (-1) = -harm K n := by
  induction n with
  | zero => simp [altB, harm]
  | succ n ih =>
    rw [altB_succ, ih (fun m h1 h2 => hK m h1 (by omega)), altBinom_neg_one K n hK, harm_succ]
    ring

/-- Auxiliary declaration. -/
theorem altBinom_neg_two (N : ℕ) (hK : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → (m : K) ≠ 0) :
    altBinom K N (-2) = -(harm K (N + 1) / ((N : K) + 1)) := by
  have h := altBinom_absorb K N (-2) hK
  rw [show (-2 : ℤ) + 1 = -1 from rfl, altB_neg_one K (N + 1) hK] at h
  have hN : (N : K) + 1 ≠ 0 := by exact_mod_cast hK (N + 1) (by omega) le_rfl
  rw [← neg_div, eq_div_iff hN, mul_comm]; exact h

private theorem altB_neg_two (n : ℕ) (hK : ∀ m : ℕ, 1 ≤ m → m ≤ n → (m : K) ≠ 0) :
    2 * altB K n (-2) = -(harm K n ^ 2 + harm2 K n) := by
  induction n with
  | zero => simp [altB, harm, harm2]
  | succ n ih =>
    have ih' := ih (fun m h1 h2 => hK m h1 (by omega))
    rw [altB_succ, altBinom_neg_two K n hK, harm2_succ, harm_succ]
    linear_combination ih' - inv_pow ((n : K) + 1) 2

/-- Auxiliary declaration. -/
theorem altBinom_neg_three (N : ℕ) (hK : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → (m : K) ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    altBinom K N (-3) = -((harm K (N + 1) ^ 2 + harm2 K (N + 1)) / (2 * ((N : K) + 1))) := by
  have h := altBinom_absorb K N (-3) hK
  rw [show (-3 : ℤ) + 1 = -2 from rfl] at h
  have h' := altB_neg_two K (N + 1) hK
  have hN : (N : K) + 1 ≠ 0 := by exact_mod_cast hK (N + 1) (by omega) le_rfl
  rw [← neg_div, eq_div_iff (mul_ne_zero h2 hN)]; linear_combination 2 * h + h'

end Field

/-! ### Fermat quotients -/

/-- The Fermat quotient `q_ℓ(a) = (a ^ (ℓ - 1) - 1) / ℓ`, as an integer. The division is exact
when `ℓ` is prime and does not divide `a` (`fermatQuotient_spec`); otherwise the value is the
rounded-down quotient and means nothing. -/
def fermatQuotient (ℓ : ℕ) (a : ℤ) : ℤ := (a ^ (ℓ - 1) - 1) / ℓ

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- For `ℓ` prime and `ℓ ∤ a`, `ℓ · q_ℓ(a) = a ^ (ℓ - 1) - 1` exactly. -/
theorem fermatQuotient_spec {a : ℤ} (ha : ¬(ℓ : ℤ) ∣ a) :
    (ℓ : ℤ) * fermatQuotient ℓ a = a ^ (ℓ - 1) - 1 := by
  have h : (ℓ : ℤ) ∣ a ^ (ℓ - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ha' : (a : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [ZMod.pow_card_sub_one_eq_one ha', sub_self]
  exact Int.mul_ediv_cancel' h

/-- **The Fermat quotient is additive modulo `ℓ`:** `q_ℓ(ab) ≡ q_ℓ(a) + q_ℓ(b) (mod ℓ)` for
`ℓ` prime not dividing `a` or `b`. -/
theorem fermatQuotient_mul {a b : ℤ} (ha : ¬(ℓ : ℤ) ∣ a) (hb : ¬(ℓ : ℤ) ∣ b) :
    (fermatQuotient ℓ (a * b) : ZMod ℓ) = fermatQuotient ℓ a + fermatQuotient ℓ b := by
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have hab : ¬(ℓ : ℤ) ∣ a * b := fun h => (hp.dvd_or_dvd h).elim ha hb
  have h1 := fermatQuotient_spec ha
  have h2 := fermatQuotient_spec hb
  have h3 := fermatQuotient_spec hab
  rw [mul_pow] at h3
  have key : (ℓ : ℤ) * (fermatQuotient ℓ (a * b) - (fermatQuotient ℓ a + fermatQuotient ℓ b +
      ℓ * (fermatQuotient ℓ a * fermatQuotient ℓ b))) = 0 := by
    linear_combination h3 - h1 - h2 - ((ℓ : ℤ) * fermatQuotient ℓ b) * h1 -
      (a ^ (ℓ - 1) - 1) * h2
  have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hℓ)
  rw [this]; push_cast; simp

/-!
### The classical congruences
-/

private theorem natCast_ne_zero_of_lt {m : ℕ} (h1 : 1 ≤ m) (h2 : m < ℓ) : (m : ZMod ℓ) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => by have := Nat.le_of_dvd (by omega) h; omega

/-- The invertibility hypothesis of `altBinom_neg_one`, `altBinom_neg_two` and
`altBinom_neg_three` holds in `ZMod ℓ` as soon as `N + 1 < ℓ`. -/
theorem natCast_ne_zero_of_le {N : ℕ} (hN : N + 1 < ℓ) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → (m : ZMod ℓ) ≠ 0 :=
  fun _ h1 h2 => natCast_ne_zero_of_lt h1 (by omega)

private theorem two_ne_zero_of_odd (g : ℕ) (hg : ℓ = 2 * g + 1) : (2 : ZMod ℓ) ≠ 0 := by
  have := (Fact.out : ℓ.Prime).two_le
  exact_mod_cast natCast_ne_zero_of_lt (ℓ := ℓ) (m := 2) (by omega) (by omega)

/-- `H_(ℓ-1) ≡ 0`. -/
private theorem harm_two_mul (g : ℕ) (hg : ℓ = 2 * g + 1) : harm (ZMod ℓ) (2 * g) = 0 := by
  have key : harm (ZMod ℓ) (2 * g) = -harm (ZMod ℓ) (2 * g) := by
    unfold harm
    rw [← sum_neg_distrib]
    refine sum_nbij' (fun k => ℓ - k) (fun k => ℓ - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk
      simp only [mem_Icc] at hk
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, inv_neg, neg_neg]
  have : (2 : ZMod ℓ) * harm (ZMod ℓ) (2 * g) = 0 := by linear_combination key
  exact (mul_eq_zero.1 this).resolve_left (two_ne_zero_of_odd g hg)

/-- `∑_{k=1}^{2n} (-1)^(k+1)/k = H_(2n) - H_n`, as long as `2n < ℓ`. -/
private theorem alt_harm (n : ℕ) (hn : 2 * n < ℓ) :
    ∑ k ∈ Icc 1 (2 * n), (-1 : ZMod ℓ) ^ (k + 1) * (k : ZMod ℓ)⁻¹ =
      harm (ZMod ℓ) (2 * n) - harm (ZMod ℓ) n := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    have h2 : (2 : ZMod ℓ) ≠ 0 := by
      exact_mod_cast natCast_ne_zero_of_lt (ℓ := ℓ) (m := 2) (by omega) (by omega)
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have s1 : (-1 : ZMod ℓ) ^ (2 * n + 1 + 1) = 1 := by rw [← e, pow_mul]; simp
    have s2 : (-1 : ZMod ℓ) ^ (2 * n + 1 + 1 + 1) = -1 := by rw [pow_succ, s1]; simp
    have c : ((2 * n + 1 + 1 : ℕ) : ZMod ℓ) = 2 * ((n : ZMod ℓ) + 1) := by push_cast; ring
    rw [e, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih (by omega), s1, s2,
      harm_succ, harm_succ, harm_succ, c, mul_inv]
    push_cast
    linear_combination -((n : ZMod ℓ) + 1)⁻¹ * mul_inv_cancel₀ h2 -
      mul_inv (2 : ZMod ℓ) ((n : ZMod ℓ) + 1)

/-- `C(ℓ - 1, j) ≡ (-1)^j`. -/
private theorem choose_pred_prime (j : ℕ) (hj : j < ℓ) :
    (((ℓ - 1).choose j : ℕ) : ZMod ℓ) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (Fact.out : ℓ.Prime).one_le
    have h : ((ℓ.choose (j + 1) : ℕ) : ZMod ℓ) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.Prime.dvd_choose_self Fact.out (by omega) hj
    have h' := Nat.choose_succ_succ' (ℓ - 1) j
    rw [hp] at h'
    rw [h'] at h; push_cast at h
    rw [ih (by omega)] at h
    rw [pow_succ]; linear_combination h

private theorem sum_Icc_choose (n : ℕ) : ∑ k ∈ Icc 1 n, (n + 1).choose k + 2 = 2 ^ (n + 1) := by
  have h := Nat.sum_range_choose (n + 1)
  rw [sum_range_succ, sum_range_succ', Nat.choose_self, Nat.choose_zero_right] at h
  rw [sum_Icc_one_eq_sum_range]; linarith

/-- `∑_{k=1}^{ℓ-1} (-1)^(k+1)/k ≡ 2 q_ℓ(2)`, from `2 ^ ℓ - 2 = ∑_{k=1}^{ℓ-1} C(ℓ, k)`. -/
private theorem alt_harm_full (hℓ2 : ℓ ≠ 2) :
    ∑ k ∈ Icc 1 (ℓ - 1), (-1 : ZMod ℓ) ^ (k + 1) * (k : ZMod ℓ)⁻¹ =
      2 * (fermatQuotient ℓ 2 : ZMod ℓ) := by
  have hp : ℓ.Prime := Fact.out
  have hp1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hp.one_le
  have hsum : (∑ k ∈ Icc 1 (ℓ - 1), (ℓ.choose k : ℤ)) = 2 * ((ℓ : ℤ) * fermatQuotient ℓ 2) := by
    have h2 : ¬(ℓ : ℤ) ∣ 2 := by
      intro h
      have h' : ℓ ∣ 2 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) h'
      have := hp.two_le; omega
    rw [fermatQuotient_spec h2]
    have h := sum_Icc_choose (ℓ - 1)
    rw [hp1] at h
    have h' : (∑ k ∈ Icc 1 (ℓ - 1), (ℓ.choose k : ℤ)) + 2 = 2 ^ ℓ := by exact_mod_cast h
    have e : (2 : ℤ) ^ ℓ = 2 ^ (ℓ - 1) * 2 := by rw [← pow_succ, hp1]
    linear_combination h' + e
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ k ∈ Icc 1 (ℓ - 1), ℓ.choose k = ℓ * c k :=
    ⟨fun k => ℓ.choose k / ℓ, fun k hk => by
      obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
      exact (Nat.mul_div_cancel' (Nat.Prime.dvd_choose_self hp (by omega) (by omega))).symm⟩
  have hc' : ∀ k ∈ Icc 1 (ℓ - 1), (c k : ZMod ℓ) = (-1) ^ (k + 1) * (k : ZMod ℓ)⁻¹ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := Nat.add_one_mul_choose_eq (ℓ - 1) j
    rw [hp1, hc _ hk, mul_assoc] at h
    have h' : (ℓ - 1).choose j = c (j + 1) * (j + 1) := Nat.eq_of_mul_eq_mul_left hp.pos h
    have h'' := congrArg (Nat.cast : ℕ → ZMod ℓ) h'
    rw [choose_pred_prime j (by omega)] at h''
    push_cast at h''
    have hne : ((j : ZMod ℓ) + 1) ≠ 0 := by
      exact_mod_cast natCast_ne_zero_of_lt (ℓ := ℓ) (m := j + 1) (by omega) (by omega)
    push_cast
    rw [eq_mul_inv_iff_mul_eq₀ hne, ← h'']; ring
  have hsumc : (∑ k ∈ Icc 1 (ℓ - 1), (c k : ℤ)) = 2 * fermatQuotient ℓ 2 := by
    have : (ℓ : ℤ) * ∑ k ∈ Icc 1 (ℓ - 1), (c k : ℤ) = (ℓ : ℤ) * (2 * fermatQuotient ℓ 2) := by
      calc (ℓ : ℤ) * ∑ k ∈ Icc 1 (ℓ - 1), (c k : ℤ)
          = ∑ k ∈ Icc 1 (ℓ - 1), (ℓ.choose k : ℤ) := by
            rw [mul_sum]; exact sum_congr rfl fun k hk => by rw [hc k hk, Nat.cast_mul]
        _ = (ℓ : ℤ) * (2 * fermatQuotient ℓ 2) := by rw [hsum]; ring
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) this
  have := congrArg (Int.cast : ℤ → ZMod ℓ) hsumc
  push_cast at this
  rw [← this]; exact (sum_congr rfl fun k hk => (hc' k hk).symm)

private theorem harm_half_aux (g : ℕ) (hg : ℓ = 2 * g + 1) :
    harm (ZMod ℓ) g = -2 * (fermatQuotient ℓ 2 : ZMod ℓ) := by
  have h1 := alt_harm (ℓ := ℓ) g (by omega)
  have h2 := alt_harm_full (ℓ := ℓ) (by omega)
  rw [show ℓ - 1 = 2 * g by omega] at h2
  rw [h2, harm_two_mul g hg] at h1
  linear_combination h1

/-- `H_(ℓ-1)^(2) ≡ 0` for `ℓ ≥ 5`. -/
private theorem harm2_full (hℓ5 : 5 ≤ ℓ) : harm2 (ZMod ℓ) (ℓ - 1) = 0 := by
  have hp : ℓ.Prime := Fact.out
  have h := FiniteField.sum_pow_lt_card_sub_one (ZMod ℓ) (ℓ - 3) (by rw [ZMod.card]; omega)
  have hbridge : ∑ x : ZMod ℓ, x ^ (ℓ - 3) = ∑ k ∈ range ℓ, (k : ZMod ℓ) ^ (ℓ - 3) := by
    symm
    refine sum_nbij' (fun k => (k : ZMod ℓ)) ZMod.val ?_ ?_ ?_ ?_ ?_
    · intro k _; exact mem_univ _
    · intro x _; exact mem_range.2 (ZMod.val_lt x)
    · intro k hk; exact ZMod.val_natCast_of_lt (mem_range.1 hk)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro k _; rfl
  have hp1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hp.one_le
  have hpeel := sum_range_succ' (fun k : ℕ => (k : ZMod ℓ) ^ (ℓ - 3)) (ℓ - 1)
  rw [hp1] at hpeel
  rw [hbridge, hpeel, Nat.cast_zero, zero_pow (by omega), add_zero] at h
  unfold harm2
  rw [sum_Icc_one_eq_sum_range, ← h]
  refine sum_congr rfl fun k hk => ?_
  have hx : ((k + 1 : ℕ) : ZMod ℓ) ≠ 0 :=
    natCast_ne_zero_of_lt (by omega) (by have := mem_range.1 hk; omega)
  symm; apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, show ℓ - 3 + 2 = ℓ - 1 by omega, ZMod.pow_card_sub_one_eq_one hx]

private theorem harm2_two_mul (g : ℕ) (hg : ℓ = 2 * g + 1) :
    harm2 (ZMod ℓ) (2 * g) = 2 * harm2 (ZMod ℓ) g := by
  unfold harm2
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, two_mul g, sum_range_add, two_mul]
  congr 1
  rw [← sum_range_reflect (fun j => (((j + 1 : ℕ) : ZMod ℓ) ^ 2)⁻¹) g]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  have e : ((g + k + 1 : ℕ) : ZMod ℓ) = -((g - 1 - k + 1 : ℕ) : ZMod ℓ) := by
    have : g + k + 1 = ℓ - (g - 1 - k + 1) := by omega
    rw [this, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  rw [e, neg_sq]

private theorem harm2_half_aux (g : ℕ) (hg : ℓ = 2 * g + 1) (hℓ5 : 5 ≤ ℓ) :
    harm2 (ZMod ℓ) g = 0 := by
  have h := harm2_full (ℓ := ℓ) hℓ5
  rw [show ℓ - 1 = 2 * g by omega, harm2_two_mul g hg] at h
  exact (mul_eq_zero.1 h).resolve_left (two_ne_zero_of_odd g hg)

/-- Auxiliary declaration. -/
theorem harm_half (hℓ2 : ℓ ≠ 2) :
    harm (ZMod ℓ) ((ℓ - 1) / 2) = -2 * (fermatQuotient ℓ 2 : ZMod ℓ) := by
  have hp := (Fact.out : ℓ.Prime)
  have hodd := hp.eq_one_or_self_of_dvd 2
  exact harm_half_aux _ (by have := hp.two_le; omega)

/-- Auxiliary declaration. -/
theorem harm2_half (hℓ5 : 5 ≤ ℓ) : harm2 (ZMod ℓ) ((ℓ - 1) / 2) = 0 := by
  have hp := (Fact.out : ℓ.Prime)
  have hodd := hp.eq_one_or_self_of_dvd 2
  exact harm2_half_aux _ (by omega) hℓ5

/-!
### The half-integer Pochhammer symbol
-/

/-- `(1/2)_k = (1/2)(3/2)⋯(k - 1/2) = ∏_{i=1}^{k} (i - 1/2)` in `ZMod ℓ`. -/
def pochHalf (ℓ k : ℕ) : ZMod ℓ := ∏ i ∈ Icc 1 k, ((i : ZMod ℓ) - 2⁻¹)

private theorem odd_of_ne_two (hℓ2 : ℓ ≠ 2) : ℓ = 2 * ((ℓ - 1) / 2) + 1 := by
  have hp := (Fact.out : ℓ.Prime)
  have hodd := hp.eq_one_or_self_of_dvd 2
  have := hp.two_le
  omega

private theorem inv_two_eq (g : ℕ) (hg : ℓ = 2 * g + 1) : (2 : ZMod ℓ)⁻¹ = (g : ZMod ℓ) + 1 := by
  have h0 : ((2 * g + 1 : ℕ) : ZMod ℓ) = 0 := by rw [← hg]; exact ZMod.natCast_self ℓ
  push_cast at h0
  exact inv_eq_of_mul_eq_one_right (by linear_combination h0)

private theorem pochHalf_eq (g : ℕ) (hg : ℓ = 2 * g + 1) (k : ℕ) :
    pochHalf ℓ k = (-1) ^ k * (g.descFactorial k : ZMod ℓ) := by
  induction k with
  | zero => simp [pochHalf]
  | succ k ih =>
    have hs : pochHalf ℓ (k + 1) = pochHalf ℓ k * (((k + 1 : ℕ) : ZMod ℓ) - 2⁻¹) := by
      unfold pochHalf; rw [prod_Icc_succ_top (by omega)]
    rw [hs, ih, inv_two_eq g hg, Nat.descFactorial_succ]
    rcases le_or_gt k g with h | h
    · push_cast [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp

private theorem pochHalf_g (g : ℕ) (hg : ℓ = 2 * g + 1) :
    pochHalf ℓ g = (-1) ^ g * (g ! : ZMod ℓ) := by
  rw [pochHalf_eq g hg, Nat.descFactorial_self]

private theorem pochHalf_g_succ (g : ℕ) (hg : ℓ = 2 * g + 1) : pochHalf ℓ (g + 1) = 0 := by
  rw [pochHalf_eq g hg, Nat.descFactorial_eq_zero_iff_lt.2 (Nat.lt_succ_self g)]; simp

private theorem pochHalf_g_pred (n : ℕ) (hg : ℓ = 2 * (n + 1) + 1) :
    pochHalf ℓ n = -((-1) ^ (n + 1) * ((n + 1)! : ZMod ℓ)) := by
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_right n 1)
  rw [Nat.add_sub_cancel_left, Nat.factorial_one, one_mul] at h
  rw [pochHalf_eq (n + 1) hg, h, pow_succ]; ring

private theorem pochHalf_g_pred2 (n : ℕ) (hg : ℓ = 2 * (n + 1 + 1) + 1) :
    2 * pochHalf ℓ n = (-1) ^ (n + 1 + 1) * ((n + 1 + 1)! : ZMod ℓ) := by
  have h := Nat.factorial_mul_descFactorial (show n ≤ n + 1 + 1 by omega)
  rw [show n + 1 + 1 - n = 2 by omega, Nat.factorial_two] at h
  rw [pochHalf_eq (n + 1 + 1) hg, ← h]; push_cast; ring

/-- Auxiliary declaration. -/
theorem pochHalf_half (hℓ2 : ℓ ≠ 2) :
    pochHalf ℓ ((ℓ - 1) / 2) = (-1) ^ ((ℓ - 1) / 2) * (((ℓ - 1) / 2)! : ZMod ℓ) :=
  pochHalf_g _ (odd_of_ne_two hℓ2)

/-- Auxiliary declaration. -/
theorem pochHalf_half_sub_one (hℓ2 : ℓ ≠ 2) :
    pochHalf ℓ ((ℓ - 1) / 2 - 1) = -((-1) ^ ((ℓ - 1) / 2) * (((ℓ - 1) / 2)! : ZMod ℓ)) := by
  have hodd := odd_of_ne_two hℓ2
  have := (Fact.out : ℓ.Prime).two_le
  obtain ⟨n, hn⟩ : ∃ n, (ℓ - 1) / 2 = n + 1 := ⟨(ℓ - 1) / 2 - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel]
  exact pochHalf_g_pred n (by omega)

/-- Auxiliary declaration. -/
theorem pochHalf_half_sub_two (hℓ5 : 5 ≤ ℓ) :
    pochHalf ℓ ((ℓ - 1) / 2 - 2) = (-1) ^ ((ℓ - 1) / 2) * (((ℓ - 1) / 2)! : ZMod ℓ) / 2 := by
  have hodd := odd_of_ne_two (ℓ := ℓ) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, (ℓ - 1) / 2 = n + 1 + 1 := ⟨(ℓ - 1) / 2 - 2, by omega⟩
  rw [hn, show n + 1 + 1 - 2 = n by omega, eq_div_iff (two_ne_zero_of_odd _ hodd), mul_comm]
  exact pochHalf_g_pred2 n (by omega)

/-- Auxiliary declaration. -/
theorem pochHalf_half_add_one (hℓ2 : ℓ ≠ 2) : pochHalf ℓ ((ℓ - 1) / 2 + 1) = 0 :=
  pochHalf_g_succ _ (odd_of_ne_two hℓ2)

/-!
### The objects of section 0
-/

/-- Here `A`, `q` and `δ` are residues modulo `ℓ`; -/
def sVec (ℓ : ℕ) (A q δ : ZMod ℓ) (m : ℕ) : ZMod ℓ :=
  (-A) ^ m * (m : ZMod ℓ) ^ ((ℓ - 1) / 2 - 1) *
    (-δ + ∑ k ∈ Icc 1 ((ℓ - 1) / 2), pochHalf ℓ k * ((q * m)⁻¹) ^ k)

/-- Auxiliary declaration. -/
def Omega1 (ℓ : ℕ) (A γ : ZMod ℓ) (v : ℕ → ZMod ℓ) : ZMod ℓ :=
  ∑ m ∈ Icc 1 ((ℓ - 1) / 2),
    (((ℓ - 1) / 2 - 1).choose (m - 1) : ZMod ℓ) * A ^ ((ℓ - 1) / 2 - m) *
      ((((ℓ - 1) / 2 : ℕ) : ZMod ℓ) * (m : ZMod ℓ)⁻¹ + γ) * v m

/-- The term `m = g` is zero because `C(g-2, g-1) = 0`; there the exponent `g - 1 - m` is a
 truncated subtraction and equals `0`. -/
def Omega2 (ℓ : ℕ) (A γ : ZMod ℓ) (v : ℕ → ZMod ℓ) : ZMod ℓ :=
  ∑ m ∈ Icc 1 ((ℓ - 1) / 2),
    (((ℓ - 1) / 2 - 2).choose (m - 1) : ZMod ℓ) * A ^ ((ℓ - 1) / 2 - 1 - m) *
      (((m : ZMod ℓ) ^ 2)⁻¹ + γ * ((((ℓ - 1) / 2 : ℕ) : ZMod ℓ) * (m : ZMod ℓ))⁻¹) * v m

/-- Auxiliary declaration. -/
def Mop (ℓ : ℕ) (v : ℕ → ZMod ℓ) : ℕ → ZMod ℓ := fun m => (m : ZMod ℓ) * v m

/-- For `d < 0` the polynomial is `0`, so `P_d` consists of the vectors that vanish on `1, …, g`. -/
def PSpace (ℓ : ℕ) (A : ZMod ℓ) (d : ℤ) : Set (ℕ → ZMod ℓ) :=
  {v | ∃ p : Polynomial (ZMod ℓ), (∀ n : ℕ, d < n → p.coeff n = 0) ∧
    ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = (-A) ^ m * p.eval (m : ZMod ℓ)}

/-- Auxiliary declaration. -/
def gammaA (ℓ : ℕ) (A : ℤ) : ZMod ℓ := -(fermatQuotient ℓ (4 * A) : ZMod ℓ) * 4⁻¹

/-- Auxiliary declaration. -/
def deltaA (ℓ : ℕ) [Fact ℓ.Prime] (A : ℤ) : ℤ := -legendreSym ℓ (A * fermatQuotient ℓ A)

/-! ### Linearity, and the functionals on the vectors `((-A)^m m^j)` -/

private theorem lincomb_aux {R ι : Type*} [CommRing R] (S : Finset ℕ) (wt v u : ℕ → R) (a : R)
    (s : Finset ι) (c : ι → R) (w : ι → ℕ → R)
    (h : ∀ m ∈ S, v m = a * u m + ∑ k ∈ s, c k * w k m) :
    ∑ m ∈ S, wt m * v m = a * ∑ m ∈ S, wt m * u m + ∑ k ∈ s, c k * ∑ m ∈ S, wt m * w k m := by
  have e : ∑ m ∈ S, wt m * v m =
      ∑ m ∈ S, (a * (wt m * u m) + ∑ k ∈ s, c k * (wt m * w k m)) :=
    sum_congr rfl fun m hm => by
      rw [h m hm, mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun k _ => by ring
  rw [e, sum_add_distrib, ← mul_sum, sum_comm]
  simp only [mul_sum]

private theorem Omega1_lincomb {ι : Type*} (A γ : ZMod ℓ) (v u : ℕ → ZMod ℓ) (a : ZMod ℓ)
    (s : Finset ι) (c : ι → ZMod ℓ) (w : ι → ℕ → ZMod ℓ)
    (h : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = a * u m + ∑ k ∈ s, c k * w k m) :
    Omega1 ℓ A γ v = a * Omega1 ℓ A γ u + ∑ k ∈ s, c k * Omega1 ℓ A γ (w k) :=
  lincomb_aux _ _ v u a s c w h

private theorem Omega2_lincomb {ι : Type*} (A γ : ZMod ℓ) (v u : ℕ → ZMod ℓ) (a : ZMod ℓ)
    (s : Finset ι) (c : ι → ZMod ℓ) (w : ι → ℕ → ZMod ℓ)
    (h : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = a * u m + ∑ k ∈ s, c k * w k m) :
    Omega2 ℓ A γ v = a * Omega2 ℓ A γ u + ∑ k ∈ s, c k * Omega2 ℓ A γ (w k) :=
  lincomb_aux _ _ v u a s c w h

/-- `Ω₁((-A)^m m^j) = A^g (g D^(g-1)_(j-1) + γ D^(g-1)_j)`, `g = N + 1`, any integer `j`. -/
private theorem Omega1_eVec (N : ℕ) (hg : ℓ = 2 * (N + 1) + 1) (A γ : ZMod ℓ) (j : ℤ) :
    Omega1 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ j) =
      A ^ (N + 1) * (((N + 1 : ℕ) : ZMod ℓ) * altBinom (ZMod ℓ) N (j - 1) +
        γ * altBinom (ZMod ℓ) N j) := by
  have hG : (ℓ - 1) / 2 = N + 1 := by omega
  unfold Omega1 altBinom
  rw [hG, Nat.add_sub_cancel]
  rw [sum_congr rfl (g := fun m => A ^ (N + 1) * (((N + 1 : ℕ) : ZMod ℓ) *
      ((N.choose (m - 1) : ZMod ℓ) * (-1) ^ m * (m : ZMod ℓ) ^ (j - 1)) +
      γ * ((N.choose (m - 1) : ZMod ℓ) * (-1) ^ m * (m : ZMod ℓ) ^ j))) ?_]
  · rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  · intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
    have hm0 : (m : ZMod ℓ) ≠ 0 := natCast_ne_zero_of_lt hm1 (by omega)
    have hA : A ^ (N + 1) = A ^ (N + 1 - m) * A ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm2]
    beta_reduce
    rw [zpow_sub_one₀ hm0, neg_pow A m, hA]
    ring

/-- `Ω₂((-A)^m m^j) = A^(g-1) (D^(g-2)_(j-2) + (γ/g) D^(g-2)_(j-1))`, `g = N + 2`, any integer
`j`. -/
private theorem Omega2_eVec (N : ℕ) (hg : ℓ = 2 * (N + 1 + 1) + 1) (A γ : ZMod ℓ) (j : ℤ) :
    Omega2 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ j) =
      A ^ (N + 1) * (altBinom (ZMod ℓ) N (j - 2) +
        γ * ((N + 1 + 1 : ℕ) : ZMod ℓ)⁻¹ * altBinom (ZMod ℓ) N (j - 1)) := by
  have hG : (ℓ - 1) / 2 = N + 1 + 1 := by omega
  have hlast : N.choose (N + 1 + 1 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold Omega2 altBinom
  rw [hG, show N + 1 + 1 - 2 = N by omega, show N + 1 + 1 - 1 = N + 1 by omega,
    sum_Icc_succ_top (by omega), hlast, Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero]
  rw [sum_congr rfl (g := fun m => A ^ (N + 1) *
      ((N.choose (m - 1) : ZMod ℓ) * (-1) ^ m * (m : ZMod ℓ) ^ (j - 2) +
      γ * ((N + 1 + 1 : ℕ) : ZMod ℓ)⁻¹ *
        ((N.choose (m - 1) : ZMod ℓ) * (-1) ^ m * (m : ZMod ℓ) ^ (j - 1)))) ?_]
  · rw [← mul_sum, sum_add_distrib, ← mul_sum]
  · intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
    have hm0 : (m : ZMod ℓ) ≠ 0 := natCast_ne_zero_of_lt hm1 (by omega)
    have hA : A ^ (N + 1) = A ^ (N + 1 - m) * A ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm2]
    have e2 : (m : ZMod ℓ) ^ (j - 2) = (m : ZMod ℓ) ^ j * ((m : ZMod ℓ)⁻¹) ^ 2 := by
      rw [show j - 2 = j - 1 - 1 by ring, zpow_sub_one₀ hm0, zpow_sub_one₀ hm0]; ring
    beta_reduce
    rw [e2, zpow_sub_one₀ hm0, neg_pow A m, hA]
    ring

/-- The vector `𝔰^δ` as a combination of the vectors `((-A)^m m^j)`, `j = g-1, g-2, …, -1`. -/
private theorem sVec_decomp (N : ℕ) (hG : (ℓ - 1) / 2 = N + 1) (hN : N + 1 < ℓ)
    (A q δ : ZMod ℓ) :
    ∀ m ∈ Icc 1 ((ℓ - 1) / 2), sVec ℓ A q δ m =
      (-δ) * ((-A) ^ m * (m : ZMod ℓ) ^ (N : ℤ)) +
        ∑ k ∈ Icc 1 (N + 1), (pochHalf ℓ k * q⁻¹ ^ k) *
          ((-A) ^ m * (m : ZMod ℓ) ^ ((N : ℤ) - (k : ℤ))) := by
  intro m hm
  rw [hG] at hm
  obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
  have hm0 : (m : ZMod ℓ) ≠ 0 := natCast_ne_zero_of_lt hm1 (by omega)
  unfold sVec
  rw [hG, Nat.add_sub_cancel, mul_add, mul_sum, zpow_natCast]
  congr 1
  · ring
  · refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ hm0, zpow_natCast, zpow_natCast, mul_inv, mul_pow, inv_pow (m : ZMod ℓ) k]
    ring

/-! ### The trivial part of Theorem B: the functionals on `M^e · P_d` -/

private theorem Omega1_poly (N : ℕ) (hg : ℓ = 2 * (N + 1) + 1) (A γ : ZMod ℓ) (e : ℕ) (d : ℤ)
    (he : 1 ≤ e) (hed : (e : ℤ) + d < N) (p : Polynomial (ZMod ℓ))
    (hp : ∀ n : ℕ, d < n → p.coeff n = 0) (v : ℕ → ZMod ℓ)
    (hv : ∀ m ∈ Icc 1 ((ℓ - 1) / 2),
      v m = (m : ZMod ℓ) ^ e * ((-A) ^ m * p.eval (m : ZMod ℓ))) :
    Omega1 ℓ A γ v = 0 := by
  have hdecomp : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = 0 * (0 : ZMod ℓ) +
      ∑ i ∈ range (p.natDegree + 1),
        p.coeff i * ((-A) ^ m * (m : ZMod ℓ) ^ ((e + i : ℕ) : ℤ)) := by
    intro m hm
    rw [hv m hm, Polynomial.eval_eq_sum_range, mul_sum, mul_sum, zero_mul, zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [zpow_natCast, pow_add]; ring
  rw [Omega1_lincomb A γ v (fun _ => 0) 0 (range (p.natDegree + 1)) (fun i => p.coeff i)
    (fun i m => (-A) ^ m * (m : ZMod ℓ) ^ ((e + i : ℕ) : ℤ)) hdecomp, zero_mul, zero_add]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : d < i
  · rw [hp i hi, zero_mul]
  · rw [Omega1_eVec N hg,
      altBinom_eq_zero (ZMod ℓ) (N := N) (j := ((e + i : ℕ) : ℤ) - 1) (by push_cast; omega)
        (by push_cast; omega),
      altBinom_eq_zero (ZMod ℓ) (N := N) (j := ((e + i : ℕ) : ℤ)) (by positivity)
        (by push_cast; omega)]
    ring

private theorem Omega2_poly (N : ℕ) (hg : ℓ = 2 * (N + 1 + 1) + 1) (A γ : ZMod ℓ) (e : ℕ)
    (d : ℤ) (he : 2 ≤ e) (hed : (e : ℤ) + d ≤ N) (p : Polynomial (ZMod ℓ))
    (hp : ∀ n : ℕ, d < n → p.coeff n = 0) (v : ℕ → ZMod ℓ)
    (hv : ∀ m ∈ Icc 1 ((ℓ - 1) / 2),
      v m = (m : ZMod ℓ) ^ e * ((-A) ^ m * p.eval (m : ZMod ℓ))) :
    Omega2 ℓ A γ v = 0 := by
  have hdecomp : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = 0 * (0 : ZMod ℓ) +
      ∑ i ∈ range (p.natDegree + 1),
        p.coeff i * ((-A) ^ m * (m : ZMod ℓ) ^ ((e + i : ℕ) : ℤ)) := by
    intro m hm
    rw [hv m hm, Polynomial.eval_eq_sum_range, mul_sum, mul_sum, zero_mul, zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [zpow_natCast, pow_add]; ring
  rw [Omega2_lincomb A γ v (fun _ => 0) 0 (range (p.natDegree + 1)) (fun i => p.coeff i)
    (fun i m => (-A) ^ m * (m : ZMod ℓ) ^ ((e + i : ℕ) : ℤ)) hdecomp, zero_mul, zero_add]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : d < i
  · rw [hp i hi, zero_mul]
  · rw [Omega2_eVec N hg,
      altBinom_eq_zero (ZMod ℓ) (N := N) (j := ((e + i : ℕ) : ℤ) - 2) (by push_cast; omega)
        (by push_cast; omega),
      altBinom_eq_zero (ZMod ℓ) (N := N) (j := ((e + i : ℕ) : ℤ) - 1) (by push_cast; omega)
        (by push_cast; omega)]
    ring

/-- Auxiliary declaration. -/
theorem Omega1_Mop_of_mem_PSpace (hℓ2 : ℓ ≠ 2) (A γ : ZMod ℓ) {v : ℕ → ZMod ℓ}
    (hv : v ∈ PSpace ℓ A ((((ℓ - 1) / 2 : ℕ) : ℤ) - 3)) : Omega1 ℓ A γ (Mop ℓ v) = 0 := by
  obtain ⟨p, hp, hvp⟩ := hv
  have hodd := odd_of_ne_two hℓ2
  have := (Fact.out : ℓ.Prime).two_le
  obtain ⟨N, hN⟩ : ∃ N, (ℓ - 1) / 2 = N + 1 := ⟨(ℓ - 1) / 2 - 1, by omega⟩
  refine Omega1_poly N (by omega) A γ 1 _ le_rfl ?_ p hp _ fun m hm => ?_
  · rw [hN]; push_cast; omega
  · simp only [Mop]; rw [hvp m hm, pow_one]

/-- Auxiliary declaration. -/
theorem Omega1_Mop_Mop_of_mem_PSpace (hℓ2 : ℓ ≠ 2) (A γ : ZMod ℓ) {v : ℕ → ZMod ℓ}
    (hv : v ∈ PSpace ℓ A ((((ℓ - 1) / 2 : ℕ) : ℤ) - 4)) :
    Omega1 ℓ A γ (Mop ℓ (Mop ℓ v)) = 0 := by
  obtain ⟨p, hp, hvp⟩ := hv
  have hodd := odd_of_ne_two hℓ2
  have := (Fact.out : ℓ.Prime).two_le
  obtain ⟨N, hN⟩ : ∃ N, (ℓ - 1) / 2 = N + 1 := ⟨(ℓ - 1) / 2 - 1, by omega⟩
  refine Omega1_poly N (by omega) A γ 2 _ (by norm_num) ?_ p hp _ fun m hm => ?_
  · rw [hN]; push_cast; omega
  · simp only [Mop]; rw [hvp m hm]; ring

/-- Auxiliary declaration. -/
theorem Omega2_Mop_Mop_of_mem_PSpace (hℓ5 : 5 ≤ ℓ) (A γ : ZMod ℓ) {v : ℕ → ZMod ℓ}
    (hv : v ∈ PSpace ℓ A ((((ℓ - 1) / 2 : ℕ) : ℤ) - 4)) :
    Omega2 ℓ A γ (Mop ℓ (Mop ℓ v)) = 0 := by
  obtain ⟨p, hp, hvp⟩ := hv
  have hodd := odd_of_ne_two (ℓ := ℓ) (by omega)
  obtain ⟨N, hN⟩ : ∃ N, (ℓ - 1) / 2 = N + 1 + 1 := ⟨(ℓ - 1) / 2 - 2, by omega⟩
  refine Omega2_poly N (by omega) A γ 2 _ le_rfl ?_ p hp _ fun m hm => ?_
  · rw [hN]; push_cast; omega
  · simp only [Mop]; rw [hvp m hm]; ring

/-! ### Theorem B on the vector `𝔰^δ`: the identities (I1) and (I2) -/

private theorem Omega1_sVec_aux (n : ℕ) (hg : ℓ = 2 * (n + 1 + 1) + 1) (A q γ : ZMod ℓ)
    (hq : q ≠ 0) (hγ : 4 * γ = -(q + 2 * (fermatQuotient ℓ 2 : ZMod ℓ))) :
    Omega1 ℓ A γ (sVec ℓ A q (q ^ (n + 1 + 1))) = 0 := by
  have hG : (ℓ - 1) / 2 = n + 1 + 1 := by omega
  obtain ⟨δ, hδ⟩ : ∃ δ : ZMod ℓ, δ = q ^ (n + 1 + 1) := ⟨_, rfl⟩
  rw [← hδ]
  have hδδ : δ * δ = 1 := by
    rw [hδ, ← pow_add, show n + 1 + 1 + (n + 1 + 1) = ℓ - 1 by omega,
      ZMod.pow_card_sub_one_eq_one hq]
  have hx2 : q⁻¹ ^ (n + 1 + 1) = δ := by
    rw [inv_pow, ← hδ]; exact inv_eq_of_mul_eq_one_right hδδ
  have hx1 : q⁻¹ ^ (n + 1) = δ * q := by
    rw [← hx2, pow_succ q⁻¹ (n + 1), mul_assoc, inv_mul_cancel₀ hq, mul_one]
  have hG0 : ((2 * (n + 1 + 1) + 1 : ℕ) : ZMod ℓ) = 0 := by
    rw [← hg]; exact ZMod.natCast_self ℓ
  obtain ⟨G, hGdef⟩ : ∃ G : ZMod ℓ, G = ((n + 1 + 1 : ℕ) : ZMod ℓ) := ⟨_, rfl⟩
  have h2G : 2 * G = -1 := by rw [hGdef]; push_cast at hG0 ⊢; linear_combination hG0
  have hGinv : G⁻¹ = -2 := inv_eq_of_mul_eq_one_right (by linear_combination -h2G)
  obtain ⟨F, hF⟩ : ∃ F : ZMod ℓ, F = (-1) ^ (n + 1) * ((n + 1)! : ZMod ℓ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ZMod ℓ, Q = (fermatQuotient ℓ 2 : ZMod ℓ) := ⟨_, rfl⟩
  rw [← hQ] at hγ
  have hP2 : pochHalf ℓ (n + 1 + 1) = -(G * F) := by
    rw [pochHalf_g (n + 1 + 1) hg, Nat.factorial_succ (n + 1), hF, hGdef]; push_cast; ring
  have hP1 : pochHalf ℓ (n + 1) = G * F := by
    rw [pochHalf_g_pred (n + 1) hg, Nat.factorial_succ (n + 1), hF, hGdef]; push_cast; ring
  have hH : harm (ZMod ℓ) (n + 1 + 1) = -2 * Q := by rw [hQ]; exact harm_half_aux _ hg
  have hK : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 + 1 → (m : ZMod ℓ) ≠ 0 :=
    fun m h1 h2 => natCast_ne_zero_of_lt h1 (by omega)
  have hc : ((n + 1 : ℕ) : ZMod ℓ) + 1 = G := by rw [hGdef]; push_cast; ring
  have T0 : Omega1 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ ((n + 1 : ℕ) : ℤ)) =
      -(A ^ (n + 1 + 1) * (γ * F)) := by
    rw [Omega1_eVec (n + 1) hg,
      altBinom_eq_zero (ZMod ℓ) (N := n + 1) (j := ((n + 1 : ℕ) : ℤ) - 1) (by push_cast; omega)
        (by push_cast; omega),
      altBinom_self, hF]
    ring
  have T1 : Omega1 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ (0 : ℤ)) =
      A ^ (n + 1 + 1) * (G * 2) := by
    rw [Omega1_eVec (n + 1) hg,
      altBinom_eq_zero (ZMod ℓ) (N := n + 1) (j := 0) le_rfl (by push_cast; omega),
      show (0 : ℤ) - 1 = -1 by norm_num, altBinom_neg_one (ZMod ℓ) (n + 1) hK, hc, hGinv,
      ← hGdef]
    ring
  have T2 : Omega1 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ (-1 : ℤ)) =
      A ^ (n + 1 + 1) * (G * (-4 * Q) + γ * 2) := by
    rw [Omega1_eVec (n + 1) hg, show (-1 : ℤ) - 1 = -2 by norm_num,
      altBinom_neg_two (ZMod ℓ) (n + 1) hK, altBinom_neg_one (ZMod ℓ) (n + 1) hK, hc, hH,
      div_eq_mul_inv, hGinv, ← hGdef]
    ring
  have key : Omega1 ℓ A γ (sVec ℓ A q δ) =
      -δ * Omega1 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ ((n + 1 : ℕ) : ℤ)) +
        ∑ k ∈ Icc 1 (n + 1 + 1), pochHalf ℓ k * q⁻¹ ^ k *
          Omega1 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ (((n + 1 : ℕ) : ℤ) - (k : ℤ))) :=
    Omega1_lincomb A γ _ _ _ _ _ _ (sVec_decomp (n + 1) hG (by omega) A q δ)
  have hz : ∀ k ∈ Icc 1 n, pochHalf ℓ k * q⁻¹ ^ k *
      Omega1 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ (((n + 1 : ℕ) : ℤ) - (k : ℤ))) = 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    rw [Omega1_eVec (n + 1) hg,
      altBinom_eq_zero (ZMod ℓ) (by push_cast; omega) (by push_cast; omega),
      altBinom_eq_zero (ZMod ℓ) (by push_cast; omega) (by push_cast; omega)]
    ring
  have e2 : ((n + 1 : ℕ) : ℤ) - ((n + 1 + 1 : ℕ) : ℤ) = -1 := by push_cast; ring
  rw [key, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_eq_zero hz, sub_self,
    e2, T0, T1, T2, hP1, hP2, hx1, hx2]
  linear_combination (A ^ (n + 1 + 1) * δ * F * (-γ * (4 * G - 1))) * h2G +
    (A ^ (n + 1 + 1) * δ * F * (2 * G ^ 2)) * hγ

private theorem Omega2_sVec_aux (n : ℕ) (hg : ℓ = 2 * (n + 1 + 1 + 1) + 1) (A q γ : ZMod ℓ)
    (hq : q ≠ 0) (hγ : 4 * γ = -(q + 2 * (fermatQuotient ℓ 2 : ZMod ℓ))) :
    Omega2 ℓ A γ (sVec ℓ A q (q ^ (n + 1 + 1 + 1))) = 0 := by
  have hG : (ℓ - 1) / 2 = n + 1 + 1 + 1 := by omega
  have h2 := two_ne_zero_of_odd _ hg
  have h4 : (4 : ZMod ℓ) ≠ 0 := by
    have : (4 : ZMod ℓ) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  obtain ⟨δ, hδ⟩ : ∃ δ : ZMod ℓ, δ = q ^ (n + 1 + 1 + 1) := ⟨_, rfl⟩
  rw [← hδ]
  have hδδ : δ * δ = 1 := by
    rw [hδ, ← pow_add, show n + 1 + 1 + 1 + (n + 1 + 1 + 1) = ℓ - 1 by omega,
      ZMod.pow_card_sub_one_eq_one hq]
  have hx3 : q⁻¹ ^ (n + 1 + 1 + 1) = δ := by
    rw [inv_pow, ← hδ]; exact inv_eq_of_mul_eq_one_right hδδ
  have hx2 : q⁻¹ ^ (n + 1 + 1) = δ * q := by
    rw [← hx3, pow_succ q⁻¹ (n + 1 + 1), mul_assoc, inv_mul_cancel₀ hq, mul_one]
  have hx1 : q⁻¹ ^ (n + 1) = δ * q ^ 2 := by
    have h : q⁻¹ ^ (n + 1) = q⁻¹ ^ (n + 1 + 1) * q := by
      rw [pow_succ q⁻¹ (n + 1), mul_assoc, inv_mul_cancel₀ hq, mul_one]
    rw [h, hx2]; ring
  have hG0 : ((2 * (n + 1 + 1 + 1) + 1 : ℕ) : ZMod ℓ) = 0 := by
    rw [← hg]; exact ZMod.natCast_self ℓ
  obtain ⟨G, hGdef⟩ : ∃ G : ZMod ℓ, G = ((n + 1 + 1 + 1 : ℕ) : ZMod ℓ) := ⟨_, rfl⟩
  have h2G : 2 * G = -1 := by rw [hGdef]; push_cast at hG0 ⊢; linear_combination hG0
  have hGinv : G⁻¹ = -2 := inv_eq_of_mul_eq_one_right (by linear_combination -h2G)
  have hG₁ne : ((n : ZMod ℓ) + 1 + 1) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_lt (ℓ := ℓ) (m := n + 1 + 1) (by omega) (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ZMod ℓ, r = (((n + 1 : ℕ) : ZMod ℓ) + 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ZMod ℓ, t = 2⁻¹ := ⟨_, rfl⟩
  have h2t : 2 * t = 1 := by rw [ht]; exact mul_inv_cancel₀ h2
  obtain ⟨F, hF⟩ : ∃ F : ZMod ℓ, F = (-1) ^ (n + 1) * ((n + 1 + 1)! : ZMod ℓ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ZMod ℓ, Q = (fermatQuotient ℓ 2 : ZMod ℓ) := ⟨_, rfl⟩
  rw [← hQ] at hγ
  have hFr : (-1) ^ (n + 1) * ((n + 1)! : ZMod ℓ) = F * r := by
    rw [hF, hr, Nat.factorial_succ (n + 1)]; push_cast
    linear_combination (-(-1) ^ (n + 1) * ((n + 1)! : ZMod ℓ)) * mul_inv_cancel₀ hG₁ne
  have hP3 : pochHalf ℓ (n + 1 + 1 + 1) = G * F := by
    rw [pochHalf_g (n + 1 + 1 + 1) hg, Nat.factorial_succ (n + 1 + 1), hF, hGdef]
    push_cast; ring
  have hP2 : pochHalf ℓ (n + 1 + 1) = -(G * F) := by
    rw [pochHalf_g_pred (n + 1 + 1) hg, Nat.factorial_succ (n + 1 + 1), hF, hGdef]
    push_cast; ring
  obtain ⟨P1, hP1def⟩ : ∃ P1 : ZMod ℓ, P1 = pochHalf ℓ (n + 1) := ⟨_, rfl⟩
  have hP1 : 2 * P1 = G * F := by
    rw [hP1def, pochHalf_g_pred2 (n + 1) hg, Nat.factorial_succ (n + 1 + 1), hF, hGdef]
    push_cast; ring
  have hHg : harm (ZMod ℓ) (n + 1 + 1 + 1) = -2 * Q := by rw [hQ]; exact harm_half_aux _ hg
  have hH2g : harm2 (ZMod ℓ) (n + 1 + 1 + 1) = 0 := harm2_half_aux _ hg (by omega)
  have hcG : ((n + 1 + 1 : ℕ) : ZMod ℓ) + 1 = G := by rw [hGdef]; push_cast; ring
  have hH' : harm (ZMod ℓ) (n + 1 + 1) = 2 - 2 * Q := by
    have h := harm_succ (ZMod ℓ) (n + 1 + 1)
    rw [hHg, hcG, hGinv] at h
    linear_combination -h
  have hH2' : harm2 (ZMod ℓ) (n + 1 + 1) = -4 := by
    have h := harm2_succ (ZMod ℓ) (n + 1 + 1)
    rw [hH2g, hcG, ← inv_pow, hGinv] at h
    linear_combination -h
  have hK : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 + 1 → (m : ZMod ℓ) ≠ 0 :=
    fun m h1 h2 => natCast_ne_zero_of_lt h1 (by omega)
  have e1 : ((n + 1 + 1 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have S0 : Omega2 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ ((n + 1 + 1 : ℕ) : ℤ)) =
      A ^ (n + 1 + 1) * (2 * γ * (F * r)) := by
    rw [Omega2_eVec (n + 1) hg,
      altBinom_eq_zero (ZMod ℓ) (N := n + 1) (j := ((n + 1 + 1 : ℕ) : ℤ) - 2)
        (by push_cast; omega) (by push_cast; omega),
      e1, altBinom_self, ← hGdef, hGinv, neg_mul, hFr]
    ring
  have S1 : Omega2 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ (1 : ℤ)) =
      A ^ (n + 1 + 1) * (-r) := by
    rw [Omega2_eVec (n + 1) hg, show (1 : ℤ) - 2 = -1 by norm_num,
      show (1 : ℤ) - 1 = 0 by norm_num, altBinom_neg_one (ZMod ℓ) (n + 1) hK,
      altBinom_eq_zero (ZMod ℓ) (N := n + 1) (j := 0) le_rfl (by push_cast; omega), ← hr]
    ring
  have S2 : Omega2 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ (0 : ℤ)) =
      A ^ (n + 1 + 1) * (-((2 - 2 * Q) * r) + 2 * γ * r) := by
    rw [Omega2_eVec (n + 1) hg, show (0 : ℤ) - 2 = -2 by norm_num,
      show (0 : ℤ) - 1 = -1 by norm_num, altBinom_neg_two (ZMod ℓ) (n + 1) hK,
      altBinom_neg_one (ZMod ℓ) (n + 1) hK, hH', div_eq_mul_inv, ← hr, ← hGdef, hGinv]
    ring
  have S3 : Omega2 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ (-1 : ℤ)) =
      A ^ (n + 1 + 1) *
        (-(((2 - 2 * Q) ^ 2 + -4) * (t * r)) + 2 * γ * ((2 - 2 * Q) * r)) := by
    rw [Omega2_eVec (n + 1) hg, show (-1 : ℤ) - 2 = -3 by norm_num,
      show (-1 : ℤ) - 1 = -2 by norm_num, altBinom_neg_three (ZMod ℓ) (n + 1) hK h2,
      altBinom_neg_two (ZMod ℓ) (n + 1) hK, hH', hH2', div_eq_mul_inv, div_eq_mul_inv, mul_inv,
      ← hr, ← ht, ← hGdef, hGinv]
    ring
  have key : Omega2 ℓ A γ (sVec ℓ A q δ) =
      -δ * Omega2 ℓ A γ (fun m => (-A) ^ m * (m : ZMod ℓ) ^ ((n + 1 + 1 : ℕ) : ℤ)) +
        ∑ k ∈ Icc 1 (n + 1 + 1 + 1), pochHalf ℓ k * q⁻¹ ^ k *
          Omega2 ℓ A γ
            (fun m => (-A) ^ m * (m : ZMod ℓ) ^ (((n + 1 + 1 : ℕ) : ℤ) - (k : ℤ))) :=
    Omega2_lincomb A γ _ _ _ _ _ _ (sVec_decomp (n + 1 + 1) hG (by omega) A q δ)
  have hz : ∀ k ∈ Icc 1 n, pochHalf ℓ k * q⁻¹ ^ k *
      Omega2 ℓ A γ
        (fun m => (-A) ^ m * (m : ZMod ℓ) ^ (((n + 1 + 1 : ℕ) : ℤ) - (k : ℤ))) = 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    rw [Omega2_eVec (n + 1) hg,
      altBinom_eq_zero (ZMod ℓ) (by push_cast; omega) (by push_cast; omega),
      altBinom_eq_zero (ZMod ℓ) (by push_cast; omega) (by push_cast; omega)]
    ring
  have e3 : ((n + 1 + 1 : ℕ) : ℤ) - ((n + 1 + 1 + 1 : ℕ) : ℤ) = -1 := by push_cast; ring
  have e2 : ((n + 1 + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = 1 := by push_cast; ring
  rw [key, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
    sum_Icc_succ_top (by omega), sum_eq_zero hz, sub_self, e3, e2, S0, S1, S2, S3, hP3, hP2,
    ← hP1def, hx1, hx2, hx3]
  refine (mul_eq_zero.1 ?_).resolve_left h4
  linear_combination (A ^ (n + 1 + 1) * δ * r) * ((-2 * q ^ 2) * hP1 +
    (F * (-q ^ 2 - 2 * q * (2 * γ - (2 - 2 * Q)) - ((2 - 2 * Q) ^ 2 - 4) +
      4 * γ * (2 - 2 * Q))) * h2G +
    (-2 * G * F * ((2 - 2 * Q) ^ 2 - 4)) * h2t + (F * (q + 2 * Q - 4)) * hγ)

/-- Auxiliary declaration. -/
theorem Omega1_sVec (hℓ5 : 5 ≤ ℓ) (A q : ZMod ℓ) (hq : q ≠ 0) :
    Omega1 ℓ A (-(q + 2 * (fermatQuotient ℓ 2 : ZMod ℓ)) / 4)
      (sVec ℓ A q (q ^ ((ℓ - 1) / 2))) = 0 := by
  have hodd := odd_of_ne_two (ℓ := ℓ) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, (ℓ - 1) / 2 = n + 1 + 1 := ⟨(ℓ - 1) / 2 - 2, by omega⟩
  have h2 := two_ne_zero_of_odd _ hodd
  have h4 : (4 : ZMod ℓ) ≠ 0 := by
    have : (4 : ZMod ℓ) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  rw [hn]
  exact Omega1_sVec_aux n (by omega) A q _ hq (by field_simp)

/-- False at `ℓ = 5`. -/
theorem Omega2_sVec (hℓ7 : 7 ≤ ℓ) (A q : ZMod ℓ) (hq : q ≠ 0) :
    Omega2 ℓ A (-(q + 2 * (fermatQuotient ℓ 2 : ZMod ℓ)) / 4)
      (sVec ℓ A q (q ^ ((ℓ - 1) / 2))) = 0 := by
  have hodd := odd_of_ne_two (ℓ := ℓ) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, (ℓ - 1) / 2 = n + 1 + 1 + 1 := ⟨(ℓ - 1) / 2 - 3, by omega⟩
  have h2 := two_ne_zero_of_odd _ hodd
  have h4 : (4 : ZMod ℓ) ≠ 0 := by
    have : (4 : ZMod ℓ) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  rw [hn]
  exact Omega2_sVec_aux n (by omega) A q _ hq (by field_simp)

/-!
### When `γ = 0` the sign `δ` does not matter
-/

private theorem sVec_delta (N : ℕ) (hG : (ℓ - 1) / 2 = N + 1) (A q δ δ' : ZMod ℓ) (m : ℕ) :
    sVec ℓ A q δ' m = 1 * sVec ℓ A q δ m +
      ∑ _k ∈ range 1, (δ - δ') * ((-A) ^ m * (m : ZMod ℓ) ^ (N : ℤ)) := by
  unfold sVec
  rw [hG, Nat.add_sub_cancel, sum_range_one, zpow_natCast]; ring

/-- Auxiliary declaration. -/
theorem Omega1_sVec_of_gamma_eq_zero (hℓ5 : 5 ≤ ℓ) (A q : ZMod ℓ) (hq : q ≠ 0)
    (hγ : q + 2 * (fermatQuotient ℓ 2 : ZMod ℓ) = 0) (δ : ZMod ℓ) :
    Omega1 ℓ A 0 (sVec ℓ A q δ) = 0 := by
  have hodd := odd_of_ne_two (ℓ := ℓ) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, (ℓ - 1) / 2 = n + 1 + 1 := ⟨(ℓ - 1) / 2 - 2, by omega⟩
  have h0 := Omega1_sVec hℓ5 A q hq
  rw [hγ, neg_zero, zero_div] at h0
  rw [Omega1_lincomb A 0 (sVec ℓ A q δ) (sVec ℓ A q (q ^ ((ℓ - 1) / 2))) 1 (range 1)
    (fun _ => q ^ ((ℓ - 1) / 2) - δ)
    (fun _ m => (-A) ^ m * (m : ZMod ℓ) ^ ((n + 1 : ℕ) : ℤ))
    (fun m _ => sVec_delta (n + 1) hn A q _ δ m), h0, sum_range_one,
    Omega1_eVec (n + 1) (by omega),
    altBinom_eq_zero (ZMod ℓ) (N := n + 1) (j := ((n + 1 : ℕ) : ℤ) - 1) (by push_cast; omega)
      (by push_cast; omega)]
  ring

/-- Auxiliary declaration. -/
theorem Omega2_sVec_of_gamma_eq_zero (hℓ7 : 7 ≤ ℓ) (A q : ZMod ℓ) (hq : q ≠ 0)
    (hγ : q + 2 * (fermatQuotient ℓ 2 : ZMod ℓ) = 0) (δ : ZMod ℓ) :
    Omega2 ℓ A 0 (sVec ℓ A q δ) = 0 := by
  have hodd := odd_of_ne_two (ℓ := ℓ) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, (ℓ - 1) / 2 = n + 1 + 1 + 1 := ⟨(ℓ - 1) / 2 - 3, by omega⟩
  have h0 := Omega2_sVec hℓ7 A q hq
  rw [hγ, neg_zero, zero_div] at h0
  rw [Omega2_lincomb A 0 (sVec ℓ A q δ) (sVec ℓ A q (q ^ ((ℓ - 1) / 2))) 1 (range 1)
    (fun _ => q ^ ((ℓ - 1) / 2) - δ)
    (fun _ m => (-A) ^ m * (m : ZMod ℓ) ^ ((n + 1 + 1 : ℕ) : ℤ))
    (fun m _ => sVec_delta (n + 1 + 1) hn A q _ δ m), h0, sum_range_one,
    Omega2_eVec (n + 1) (by omega),
    altBinom_eq_zero (ZMod ℓ) (N := n + 1) (j := ((n + 1 + 1 : ℕ) : ℤ) - 2)
      (by push_cast; omega) (by push_cast; omega)]
  ring

/-!
### Theorem B in the terms of
-/

/-- Put `γ = -q_ℓ(4A)/4` and `δ = -(A q / ℓ)`. Then `Ω₁(𝔰^δ) = 0`, `Ω₂(𝔰^δ) = 0`, `Ω₁` kills `M ·
 P_(g-3)`, and `Ω₁` and `Ω₂` kill `M² · P_(g-4)`. -/
theorem theoremB (hℓ7 : 7 ≤ ℓ) (A : ℤ) (hA : legendreSym ℓ A = -1)
    (hq : (fermatQuotient ℓ A : ZMod ℓ) ≠ 0) :
    Omega1 ℓ A (gammaA ℓ A) (sVec ℓ A (fermatQuotient ℓ A) (deltaA ℓ A)) = 0 ∧
    Omega2 ℓ A (gammaA ℓ A) (sVec ℓ A (fermatQuotient ℓ A) (deltaA ℓ A)) = 0 ∧
    (∀ v ∈ PSpace ℓ A ((((ℓ - 1) / 2 : ℕ) : ℤ) - 3), Omega1 ℓ A (gammaA ℓ A) (Mop ℓ v) = 0) ∧
    ∀ v ∈ PSpace ℓ A ((((ℓ - 1) / 2 : ℕ) : ℤ) - 4),
      Omega1 ℓ A (gammaA ℓ A) (Mop ℓ (Mop ℓ v)) = 0 ∧
        Omega2 ℓ A (gammaA ℓ A) (Mop ℓ (Mop ℓ v)) = 0 := by
  have hp : ℓ.Prime := Fact.out
  have hodd := odd_of_ne_two (ℓ := ℓ) (by omega)
  have hA0 : ¬(ℓ : ℤ) ∣ A := by
    intro h
    have h0 : (A : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A ℓ).2 h
    rw [(legendreSym.eq_zero_iff ℓ A).2 h0] at hA
    exact absurd hA (by norm_num)
  have h2' : ¬(ℓ : ℤ) ∣ 2 := by
    intro h
    have h' : ℓ ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpi : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h22 : ¬(ℓ : ℤ) ∣ 2 * 2 := fun h => (hpi.dvd_or_dvd h).elim h2' h2'
  have hγ : gammaA ℓ A =
      -((fermatQuotient ℓ A : ZMod ℓ) + 2 * (fermatQuotient ℓ 2 : ZMod ℓ)) / 4 := by
    unfold gammaA
    rw [show (4 : ℤ) * A = 2 * 2 * A by ring, fermatQuotient_mul h22 hA0,
      fermatQuotient_mul h2' h2']
    ring
  have hδ : ((deltaA ℓ A : ℤ) : ZMod ℓ) = (fermatQuotient ℓ A : ZMod ℓ) ^ ((ℓ - 1) / 2) := by
    unfold deltaA
    rw [legendreSym.mul, hA, neg_mul, one_mul, neg_neg, legendreSym.eq_pow,
      show ℓ / 2 = (ℓ - 1) / 2 by omega]
  rw [hγ, hδ]
  exact ⟨Omega1_sVec (by omega) _ _ hq, Omega2_sVec hℓ7 _ _ hq,
    fun v hv => Omega1_Mop_of_mem_PSpace (by omega) _ _ hv,
    fun v hv => ⟨Omega1_Mop_Mop_of_mem_PSpace (by omega) _ _ hv,
      Omega2_Mop_Mop_of_mem_PSpace (by omega) _ _ hv⟩⟩

end GenFermat.FiveFiveLocal
