/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogInvPow
import Mathlib.NumberTheory.Basic
import Mathlib.Tactic

/-!
# `PointCong r A` proved, and with it LOG-e1

Proves `PointCong r A` (defined in `GenFermat/FiveFiveLogPoints.lean`) for every odd prime `r` and
integer `A`, and the statement `LOGe1_points` of the bridge specification with no extra
hypothesis (`LOGe1_points_proved`).

Let `s = √A`, `w = s - y`, `w̄ = -s - y`, `g = (r - 1)/2`. The binomial theorem
gives `w ^ r = P + Q s`, `w̄ ^ r = P - Q s` with `P, Q ∈ ℤ_r` explicit; `P = -y + r c₀`,
`Q = -1 + r c₁` (Euler's criterion gives `A ^ g ≡ -1`). Then `w ^ (r²) ≡ w̄ ^ r = w + r(c₀ - c₁ s)
(mod r²)` and `w w̄ = x ^ r`, so `w ^ (r² - 1) = 1 + r e` with `e ≡ (c₀ - c₁ s) w̄ / x`. The norm
`P² - A Q² = x ^ (r²) ≡ x ^ r (mod r²)` gives `A c₁ ≡ y c₀`, which kills the constant part of `e`
and leaves `c₁ / y` as its `s`-coefficient. Finally `c₁ ≡ t + ∑_{j<g} A^j y^(2g-2j)/(2j+1)` with
`2t ≡ -q_r(A)`, and `2 c₁ + y Ω₁(x^m/(m y)) = 0` in `𝔽_r` (`PC.core`), from the polynomial
identity `PC.F_eq`, `(x + A) ^ g = y ^ (r-1) = 1`, `q_r(4A) = 2 q_r(2) + q_r(A)` and `harm_half`
(`H_g = -2 q_r(2)`).
-/

@[expose] public section

open Finset GenFermat.FiveFiveLocal

namespace GenFermat.Bridge.PC

theorem sum_Icc_one_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ m ∈ Icc 1 n, f m = ∑ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

section Field

variable {K : Type*} [Field K]

/-- `T_(n+1) = a T_n + ((X + a) ^ (n + 1) - a ^ (n + 1)) / (n + 1)`. -/
theorem T_succ (a X : K) (n : ℕ) (hK : ∀ k ≤ n, ((k : K) + 1) ≠ 0) :
    ∑ m ∈ Icc 1 (n + 1), ((n + 1).choose m : K) * X ^ m * a ^ (n + 1 - m) * (m : K)⁻¹ =
      a * ∑ m ∈ Icc 1 n, (n.choose m : K) * X ^ m * a ^ (n - m) * (m : K)⁻¹ +
        ((X + a) ^ (n + 1) - a ^ (n + 1)) * ((n : K) + 1)⁻¹ := by
  rw [sum_Icc_one_range, sum_Icc_one_range]
  have hpas : ∀ k ∈ range (n + 1),
      ((n + 1).choose (k + 1) : K) * X ^ (k + 1) * a ^ (n + 1 - (k + 1)) * ((k + 1 : ℕ) : K)⁻¹ =
        (n.choose (k + 1) : K) * X ^ (k + 1) * a ^ (n - k) * ((k + 1 : ℕ) : K)⁻¹ +
        ((n + 1).choose (k + 1) : K) * X ^ (k + 1) * a ^ (n - k) * ((n : K) + 1)⁻¹ := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have h1 := congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq n k)
    push_cast at h1
    have hp := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_succ' n k)
    push_cast at hp
    have hk0 := hK k hk'
    have hn0 := hK n le_rfl
    have key : (n.choose k : K) * ((k : K) + 1)⁻¹ = ((n + 1).choose (k + 1) : K) * ((n : K) + 1)⁻¹ := by
      field_simp; linear_combination h1
    rw [Nat.add_sub_add_right]
    push_cast
    linear_combination (X ^ (k + 1) * a ^ (n - k)) * key +
      (X ^ (k + 1) * a ^ (n - k) * ((k : K) + 1)⁻¹) * hp
  rw [sum_congr rfl hpas, sum_add_distrib, sum_range_succ, Nat.choose_succ_self, Nat.cast_zero,
    zero_mul, zero_mul, zero_mul, add_zero, mul_sum, ← sum_mul]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
  · congr 1
    rw [add_pow, sum_range_succ' (fun m => X ^ m * a ^ (n + 1 - m) * ((n + 1).choose m : K)) (n + 1),
      Nat.choose_zero_right]
    simp only [pow_zero, one_mul, Nat.cast_one, mul_one, Nat.sub_zero, add_sub_cancel_right]
    refine sum_congr rfl fun k hk => ?_
    rw [show n + 1 - (k + 1) = n - k by omega]; ring

/-- `∑_{i=1}^{n} a^(n-i) (X+a)^i / i = a^n H_n + ∑_{m=1}^{n} C(n,m) X^m a^(n-m) / m`. -/
theorem F_eq (a X : K) (n : ℕ) (hK : ∀ k ≤ n, ((k : K) + 1) ≠ 0) :
    ∑ i ∈ Icc 1 n, a ^ (n - i) * (X + a) ^ i * (i : K)⁻¹ =
      a ^ n * harm K n + ∑ m ∈ Icc 1 n, (n.choose m : K) * X ^ m * a ^ (n - m) * (m : K)⁻¹ := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    have ih' := ih (fun k hk => hK k (by omega))
    rw [T_succ a X n (fun k hk => hK k (by omega)), sum_Icc_succ_top (by omega), harm_succ]
    have hs : ∑ i ∈ Icc 1 n, a ^ (n + 1 - i) * (X + a) ^ i * (i : K)⁻¹ =
        a * ∑ i ∈ Icc 1 n, a ^ (n - i) * (X + a) ^ i * (i : K)⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have := (mem_Icc.1 hi).2
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
    rw [hs, ih', Nat.sub_self, pow_zero, one_mul]
    push_cast
    ring

end Field


section Core

variable {r : ℕ} [hr : Fact r.Prime]

theorem natCast_ne_zero' {m : ℕ} (h1 : 1 ≤ m) (h2 : m < r) : (m : ZMod r) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd (by omega) h; omega

/-- The identity in `𝔽_r` behind `PointCong`: with `z = y² = x + A`, `A ^ g = -1` and
`2 t = -q_r(A)`, `2 (t + ∑_{j<g} A^j y^(2g-2j)/(2j+1)) + y Ω₁(x^m/(m y)) = 0`. -/
theorem core (hr2 : r ≠ 2) (A : ℤ) (hA : legendreSym r A = -1) (xb yb tb : ZMod r)
    (hy : yb ^ 2 = xb + (A : ZMod r)) (hy0 : yb ≠ 0)
    (ht : 2 * tb + (fermatQuotient r A : ZMod r) = 0) :
    2 * (tb + ∑ j ∈ range ((r - 1) / 2), ((2 * j + 1 : ℕ) : ZMod r)⁻¹ * (A : ZMod r) ^ j *
        (-yb) ^ (2 * ((r - 1) / 2) - 2 * j)) +
      yb * Omega1 r (A : ZMod r) (gammaA r A) (fun m => xb ^ m * ((m : ZMod r) * yb)⁻¹) = 0 := by
  have hp := hr.out
  set g := (r - 1) / 2 with hg
  have hrg : r = 2 * g + 1 := by have := hp.two_le; have := hp.eq_one_or_self_of_dvd 2; omega
  have hr3 : 3 ≤ r := by have := hp.two_le; omega
  have hg1 : 1 ≤ g := by omega
  have hcast : ∀ m, 1 ≤ m → m ≤ g → (m : ZMod r) ≠ 0 := fun m h1 h2 => natCast_ne_zero' h1 (by omega)
  have hr0 : (r : ZMod r) = 0 := ZMod.natCast_self r
  have hgi : (g : ZMod r) * (-2) = 1 := by
    have : ((2 * g + 1 : ℕ) : ZMod r) = 0 := by rw [← hrg]; exact hr0
    push_cast at this; linear_combination -this
  have hg0 : (g : ZMod r) ≠ 0 := fun h => by rw [h, zero_mul] at hgi; exact zero_ne_one hgi
  have h2 : (2 : ZMod r) ≠ 0 := by
    have := natCast_ne_zero' (r := r) (m := 2) (by norm_num) (by omega); exact_mod_cast this
  -- Euler, Fermat
  have hAg : (A : ZMod r) ^ g = -1 := by
    have h := legendreSym.eq_pow r A
    rw [hA, show r / 2 = g by omega] at h
    rw [← h]; simp
  have hzg : (xb + (A : ZMod r)) ^ g = 1 := by
    rw [← hy, ← pow_mul, show 2 * g = r - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one hy0
  have hHg : harm (ZMod r) g = -2 * (fermatQuotient r 2 : ZMod r) := harm_half hr2
  -- the Fermat quotient of `4 A`
  have hpZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hnd2 : ¬(r : ℤ) ∣ 2 := by
    intro h; have h' : r ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'; have := hp.two_le
    have : r = 2 := by omega
    exact hr2 this
  have hnd4 : ¬(r : ℤ) ∣ 4 := by
    intro h; rw [show (4 : ℤ) = 2 * 2 by norm_num] at h
    exact (hpZ.dvd_or_dvd h).elim hnd2 hnd2
  have hndA : ¬(r : ℤ) ∣ A := by
    intro h
    have : legendreSym r A = 0 := (legendreSym.eq_zero_iff r A).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd A r).2 h)
    rw [hA] at this; norm_num at this
  have hq4A : (fermatQuotient r (4 * A) : ZMod r) =
      2 * (fermatQuotient r 2 : ZMod r) + fermatQuotient r A := by
    rw [fermatQuotient_mul hnd4 hndA, show (4 : ℤ) = 2 * 2 by norm_num,
      fermatQuotient_mul hnd2 hnd2]; ring
  -- step 1: the sum over `j` as `-(1/2) F_g`
  have hS1 : ∑ j ∈ range g, ((2 * j + 1 : ℕ) : ZMod r)⁻¹ * (A : ZMod r) ^ j * (-yb) ^ (2 * g - 2 * j) =
      -(2 : ZMod r)⁻¹ * ∑ i ∈ Icc 1 g, (A : ZMod r) ^ (g - i) * (xb + A) ^ i * (i : ZMod r)⁻¹ := by
    rw [← sum_range_reflect, sum_Icc_one_range, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have hc : ((2 * (g - 1 - k) + 1 : ℕ) : ZMod r) = -(2 * ((k + 1 : ℕ) : ZMod r)) := by
      have : (2 * (g - 1 - k) + 1 : ℕ) + 2 * (k + 1) = r := by omega
      have h' := congrArg (Nat.cast : ℕ → ZMod r) this
      push_cast at h'; rw [hr0] at h'; push_cast; linear_combination h'
    rw [hc, show 2 * g - 2 * (g - 1 - k) = 2 * (k + 1) by omega, pow_mul, neg_sq, hy,
      show g - 1 - k = g - (k + 1) by omega, inv_neg, mul_inv]
    ring
  -- step 2
  have hF := F_eq (A : ZMod r) xb g (fun k hk => by
    have := natCast_ne_zero' (r := r) (m := k + 1) (by omega) (by omega); exact_mod_cast this)
  -- step 3: `y Ω₁ = T + γ/g ((x + A)^g - A^g)`
  have hT : ∑ m ∈ Icc 1 g, (g.choose m : ZMod r) * xb ^ m * (A : ZMod r) ^ (g - m) =
      (xb + A) ^ g - (A : ZMod r) ^ g := by
    rw [add_pow, sum_range_succ' (fun m => xb ^ m * (A : ZMod r) ^ (g - m) * (g.choose m : ZMod r)) g,
      sum_Icc_one_range]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
      add_sub_cancel_right]
    exact sum_congr rfl fun k _ => by ring
  have hO : yb * Omega1 r (A : ZMod r) (gammaA r A) (fun m => xb ^ m * ((m : ZMod r) * yb)⁻¹) =
      ∑ m ∈ Icc 1 g, (g.choose m : ZMod r) * xb ^ m * (A : ZMod r) ^ (g - m) * (m : ZMod r)⁻¹ +
        gammaA r A * (g : ZMod r)⁻¹ *
          ∑ m ∈ Icc 1 g, (g.choose m : ZMod r) * xb ^ m * (A : ZMod r) ^ (g - m) := by
    rw [Omega1, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
    have hm0 := hcast m hm1 hm2
    have hch := congrArg (Nat.cast : ℕ → ZMod r) (Nat.add_one_mul_choose_eq (g - 1) (m - 1))
    rw [show g - 1 + 1 = g by omega, show m - 1 + 1 = m by omega] at hch
    push_cast [show 1 ≤ g by omega, hm1] at hch
    field_simp
    linear_combination (xb ^ m * (A : ZMod r) ^ (g - m) * (g + gammaA r A * m)) * hch
  rw [hS1, hO, hT, hF, hAg, hzg, hHg, gammaA, hq4A]
  have h4 : (4 : ZMod r)⁻¹ * 4 = 1 := inv_mul_cancel₀ (by
    have : (4 : ZMod r) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2)
  have hgi' : (g : ZMod r)⁻¹ = -2 := by
    rw [inv_eq_of_mul_eq_one_right hgi]
  rw [hgi']
  field_simp
  linear_combination ht + (2 * (fermatQuotient r 2 : ZMod r) + fermatQuotient r A) * h4

end Core

end GenFermat.Bridge.PC

namespace GenFermat.Bridge.PC

open Polynomial

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- `(u + b) ^ (2g+1) = P + Q u` when `u ^ 2 = a`. -/
theorem binom_split {R : Type*} [CommRing R] (u b a : R) (hu : u ^ 2 = a) (g : ℕ) :
    (u + b) ^ (2 * g + 1) =
      ∑ j ∈ range (g + 1), ((2 * g + 1).choose (2 * j) : R) * a ^ j * b ^ (2 * g + 1 - 2 * j) +
      (∑ j ∈ range (g + 1), ((2 * g + 1).choose (2 * j + 1) : R) * a ^ j * b ^ (2 * g - 2 * j)) *
        u := by
  rw [add_pow, show 2 * g + 1 + 1 = 2 * (g + 1) by ring, sum_range_two_mul, sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [pow_mul, hu, pow_succ, pow_mul, hu, show 2 * g + 1 - (2 * j + 1) = 2 * g - 2 * j by omega]
  ring

theorem dvd_iff_toZMod {r : ℕ} [Fact r.Prime] (x : ℤ_[r]) :
    (r : ℤ_[r]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker]

theorem isUnit_of_toZMod {r : ℕ} [Fact r.Prime] {x : ℤ_[r]} (hx : PadicInt.toZMod x ≠ 0) :
    IsUnit x := by
  by_contra h
  apply hx
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact (IsLocalRing.mem_maximalIdeal x).2 h

/-- `C(r - 1, j) ≡ (-1) ^ j`. -/
theorem choose_pred_prime' {r : ℕ} [hr : Fact r.Prime] (j : ℕ) (hj : j < r) :
    (((r - 1).choose j : ℕ) : ZMod r) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : r - 1 + 1 = r := Nat.sub_add_cancel hr.out.one_le
    have h : ((r.choose (j + 1) : ℕ) : ZMod r) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.Prime.dvd_choose_self hr.out (by omega) hj
    have h' := Nat.choose_succ_succ' (r - 1) j
    rw [hp] at h'
    rw [h'] at h; push_cast at h
    rw [ih (by omega)] at h
    rw [pow_succ]; linear_combination h

/-- `C(r, 2j+1) / r ≡ 1 / (2j+1)`. -/
theorem choose_div_odd {r : ℕ} [hr : Fact r.Prime] (j : ℕ) (hj : 2 * j + 1 < r) :
    ((r.choose (2 * j + 1) / r : ℕ) : ZMod r) = ((2 * j + 1 : ℕ) : ZMod r)⁻¹ := by
  have hp := hr.out
  have hd : r ∣ r.choose (2 * j + 1) := hp.dvd_choose_self (by omega) hj
  set c := r.choose (2 * j + 1) / r with hc
  have hrc : r * c = r.choose (2 * j + 1) := Nat.mul_div_cancel' hd
  have h := Nat.add_one_mul_choose_eq (r - 1) (2 * j)
  rw [Nat.sub_add_cancel hp.one_le, ← hrc, mul_assoc] at h
  have h' : (r - 1).choose (2 * j) = c * (2 * j + 1) := Nat.eq_of_mul_eq_mul_left hp.pos h
  have h'' := congrArg (Nat.cast : ℕ → ZMod r) h'
  rw [choose_pred_prime' (2 * j) (by omega), pow_mul] at h''
  push_cast at h'' ⊢
  rw [neg_one_sq, one_pow] at h''
  exact (eq_inv_of_mul_eq_one_left h''.symm)

end GenFermat.Bridge.PC

namespace GenFermat.Bridge

open Polynomial PC GenFermat.FiveFive GenFermat.FiveFiveFlag GenFermat.OddHyperelliptic

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

theorem pointCong (A : ℤ) : PointCong r A := by
  intro hA x y hc hu
  have hp : r.Prime := Fact.out
  have hodd : Odd r := Fact.out
  have hr2 : r ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) even_two
  set g := (r - 1) / 2 with hg
  have hrg : r = 2 * g + 1 := by obtain ⟨k, hk⟩ := hodd; omega
  have hr3 : 3 ≤ r := by have := hp.two_le; omega
  have hrZ : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have h2 : (2 : ZMod r) ≠ 0 := by
    have := natCast_ne_zero' (r := r) (m := 2) (by norm_num) (by omega); exact_mod_cast this
  have hrz : PadicInt.toZMod (r : ℤ_[r]) = 0 := by rw [map_natCast, ZMod.natCast_self]
  -- residues
  set xb := PadicInt.toZMod x with hxb
  set yb := PadicInt.toZMod y with hyb
  have hy0 : yb ≠ 0 := (hu.map PadicInt.toZMod).ne_zero
  have hyz : yb ^ 2 = xb + (A : ZMod r) := by
    have h := congrArg PadicInt.toZMod hc
    rw [map_pow, map_add, map_pow, map_intCast, ZMod.pow_card] at h
    exact h
  have hx0 : xb ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hyz
    exact (legendreSym.eq_neg_one_iff r).mp hA ⟨yb, by rw [← hyz, sq]⟩
  have hAg : (A : ZMod r) ^ g = -1 := by
    have h := legendreSym.eq_pow r A
    rw [hA, show r / 2 = g by omega] at h
    rw [← h]; simp
  have hndA : ¬(r : ℤ) ∣ A := by
    intro h
    have : legendreSym r A = 0 :=
      (legendreSym.eq_zero_iff r A).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd A r).2 h)
    rw [hA] at this; norm_num at this
  -- the ring `U`
  set ι := AdjoinRoot.of (X ^ 2 - C (A : ℤ_[r])) with hι
  set s := AdjoinRoot.root (X ^ 2 - C (A : ℤ_[r])) with hs_def
  have hs : s ^ 2 = ι (A : ℤ_[r]) := by
    have := AdjoinRoot.eval₂_root (X ^ 2 - C (A : ℤ_[r]))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have hιinj : Function.Injective ι :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
  -- the binomial split
  set P : ℤ_[r] := ∑ j ∈ range (g + 1), (r.choose (2 * j) : ℤ_[r]) * (A : ℤ_[r]) ^ j *
    (-y) ^ (r - 2 * j) with hP
  set Q : ℤ_[r] := ∑ j ∈ range (g + 1), (r.choose (2 * j + 1) : ℤ_[r]) * (A : ℤ_[r]) ^ j *
    (-y) ^ (2 * g - 2 * j) with hQ
  have hsplit : ∀ u : UA r A, u ^ 2 = ι (A : ℤ_[r]) → (u - ι y) ^ r = ι P + ι Q * u := by
    intro u hu2
    have h := binom_split u (-ι y) (ι (A : ℤ_[r])) hu2 g
    rw [← hrg] at h
    rw [sub_eq_add_neg u (ι y), h]
    simp only [P, Q, map_sum, map_mul, map_pow, map_natCast, map_neg]
  have h1 := hsplit s hs
  have h2' := hsplit (-s) (by rw [neg_sq, hs])
  -- `P ≡ -y`
  have hPd : (r : ℤ_[r]) ∣ P + y := by
    rw [dvd_iff_toZMod]
    simp only [P, map_add, map_sum, map_mul, map_pow, map_natCast, map_neg]
    rw [sum_range_succ']
    have hz : ∀ j ∈ range g, ((r.choose (2 * (j + 1)) : ℕ) : ZMod r) *
        (PadicInt.toZMod (A : ℤ_[r])) ^ (j + 1) * (-yb) ^ (r - 2 * (j + 1)) = 0 := by
      intro j hj
      have hj' := mem_range.1 hj
      rw [(ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_self (by omega) (by omega))]
      ring
    rw [sum_congr rfl hz, sum_const_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
      one_mul, pow_zero, one_mul, Nat.sub_zero, Odd.neg_pow hodd, ZMod.pow_card, neg_add_cancel]
  obtain ⟨c0, hc0⟩ := hPd
  -- `A ^ g + 1 = r t`
  have htd : (r : ℤ_[r]) ∣ (A : ℤ_[r]) ^ g + 1 := by
    rw [dvd_iff_toZMod, map_add, map_pow, map_intCast, hAg, map_one, neg_add_cancel]
  obtain ⟨t, ht⟩ := htd
  have h2t : 2 * PadicInt.toZMod t + (fermatQuotient r A : ZMod r) = 0 := by
    have hq := congrArg (Int.cast : ℤ → ℤ_[r]) (fermatQuotient_spec hndA)
    push_cast at hq
    rw [show r - 1 = g * 2 by omega, pow_mul, show (A : ℤ_[r]) ^ g = r * t - 1 by
      linear_combination ht] at hq
    have hq' : (fermatQuotient r A : ℤ_[r]) = r * t ^ 2 - 2 * t := by
      apply mul_left_cancel₀ hrZ; linear_combination hq
    have := congrArg PadicInt.toZMod hq'
    rw [map_intCast, map_sub, map_mul, map_mul, hrz, map_pow, map_ofNat] at this
    linear_combination this
  -- `Q + 1 = r c1`
  set c1 : ℤ_[r] := t + ∑ j ∈ range g, ((r.choose (2 * j + 1) / r : ℕ) : ℤ_[r]) *
    (A : ℤ_[r]) ^ j * (-y) ^ (2 * g - 2 * j) with hc1
  have hQ1 : Q + 1 = r * c1 := by
    simp only [Q, c1]
    rw [sum_range_succ, show 2 * g + 1 = r by omega, Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.cast_one, one_mul, mul_one, mul_add, mul_sum, ← ht]
    have : ∀ j ∈ range g, (r.choose (2 * j + 1) : ℤ_[r]) * (A : ℤ_[r]) ^ j * (-y) ^ (2 * g - 2 * j)
        = r * (((r.choose (2 * j + 1) / r : ℕ) : ℤ_[r]) * (A : ℤ_[r]) ^ j * (-y) ^ (2 * g - 2 * j)) := by
      intro j hj
      have hj' := mem_range.1 hj
      have hd : r * (r.choose (2 * j + 1) / r) = r.choose (2 * j + 1) :=
        Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
      have hd' : (r.choose (2 * j + 1) : ℤ_[r]) = r * ((r.choose (2 * j + 1) / r : ℕ) : ℤ_[r]) := by
        exact_mod_cast hd.symm
      rw [hd']; ring
    rw [sum_congr rfl this]; ring
  have hc1z : PadicInt.toZMod c1 = PadicInt.toZMod t + ∑ j ∈ range g,
      ((2 * j + 1 : ℕ) : ZMod r)⁻¹ * (A : ZMod r) ^ j * (-yb) ^ (2 * g - 2 * j) := by
    simp only [c1, map_add, map_sum, map_mul, map_pow, map_natCast, map_neg, map_intCast]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [choose_div_odd j (by omega)]
  have hcore := core hr2 A hA xb yb (PadicInt.toZMod t) hyz hy0 h2t
  rw [← hc1z] at hcore
  -- the norm
  have hPe : P = r * c0 - y := by linear_combination hc0
  have hQe : Q = r * c1 - 1 := by linear_combination hQ1
  have hnorm : P ^ 2 - (A : ℤ_[r]) * Q ^ 2 = (x ^ r) ^ r := by
    apply hιinj
    have e1 : (s - ι y) * (-s - ι y) = ι (x ^ r) := by
      have := congrArg ι hc
      simp only [map_pow, map_add] at this
      rw [map_pow]
      linear_combination this - hs
    calc ι (P ^ 2 - (A : ℤ_[r]) * Q ^ 2) = (ι P + ι Q * s) * (ι P + ι Q * -s) := by
          simp only [map_sub, map_mul, map_pow]; linear_combination (ι Q) ^ 2 * hs
      _ = ((s - ι y) * (-s - ι y)) ^ r := by rw [mul_pow, h1, h2']
      _ = ι ((x ^ r) ^ r) := by rw [e1]; simp only [map_pow]
  have hxr : (r : ℤ_[r]) ^ 2 ∣ (x ^ r) ^ r - x ^ r := by
    have hd1 : (r : ℤ_[r]) ∣ x ^ (r - 1) - 1 := by
      rw [dvd_iff_toZMod, map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one hx0, sub_self]
    have := dvd_sub_pow_of_dvd_sub hd1 1
    rw [pow_one, one_pow] at this
    have e : (x ^ r) ^ r - x ^ r = x ^ r * ((x ^ (r - 1)) ^ r - 1) := by
      rw [mul_sub, mul_one, ← pow_mul, ← pow_mul, ← pow_add]
      congr 2
      have : 1 ≤ r := hp.one_le
      calc r * r = (r - 1 + 1) * r := by rw [Nat.sub_add_cancel this]
        _ = r + (r - 1) * r := by ring
    rw [e]; exact Dvd.dvd.mul_left this _
  obtain ⟨D, hD⟩ := hxr
  have hF1 : (A : ZMod r) * PadicInt.toZMod c1 = yb * PadicInt.toZMod c0 := by
    rw [hPe, hQe] at hnorm
    have key : (r : ℤ_[r]) * (2 * ((A : ℤ_[r]) * c1 - y * c0) - r * (D - c0 ^ 2 + A * c1 ^ 2)) = 0 := by
      linear_combination hnorm + hD - hc
    have key' := (mul_eq_zero.1 key).resolve_left hrZ
    have := congrArg PadicInt.toZMod key'
    simp only [map_sub, map_mul, map_add, map_pow, map_intCast, map_ofNat, hrz, map_zero] at this
    have h3 : (2 : ZMod r) * ((A : ZMod r) * PadicInt.toZMod c1 - yb * PadicInt.toZMod c0) = 0 := by
      linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h2)
  -- the element and its `r`-th powers
  set w : UA r A := s - ι y with hw
  set wb : UA r A := -s - ι y with hwb
  have hιP : ι P = r * ι c0 - ι y := by rw [hPe]; simp only [map_sub, map_mul, map_natCast]
  have hιQ : ι Q = r * ι c1 - 1 := by rw [hQe]; simp only [map_sub, map_mul, map_natCast, map_one]
  have hwr : w ^ r = wb + r * (ι c0 + ι c1 * s) := by
    rw [hw, h1, hιP, hιQ]; ring
  have hwbr : wb ^ r = w + r * (ι c0 - ι c1 * s) := by
    have : wb = -s - ι y := rfl
    rw [this, h2', hιP, hιQ]; ring
  obtain ⟨d, hd⟩ : (r : UA r A) ^ 2 ∣ (w ^ r) ^ r - wb ^ r := by
    have := dvd_sub_pow_of_dvd_sub (p := r) (a := w ^ r) (b := wb)
      ⟨ι c0 + ι c1 * s, by rw [hwr]; ring⟩ 1
    simpa only [pow_one] using this
  -- the inverse of `w`
  obtain ⟨Ni, hNi⟩ := (isUnit_of_toZMod hx0).pow r |>.exists_right_inv
  have hww : w * wb * ι Ni = 1 := by
    have e1 : w * wb = ι (x ^ r) := by
      have := congrArg ι hc
      simp only [map_pow, map_add] at this
      rw [map_pow]
      linear_combination this - hs
    rw [e1, ← map_mul, hNi, map_one]
  refine ⟨(ι c0 - ι c1 * s + r * d) * wb * ι Ni, ?_, ?_⟩
  · have hpow : w ^ (r ^ 2) = w ^ (r ^ 2 - 1) * w := by
      rw [← pow_succ]; congr 1
      have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hp.pos
      omega
    calc w ^ (r ^ 2 - 1) = w ^ (r ^ 2 - 1) * (w * wb * ι Ni) := by rw [hww, mul_one]
      _ = (w ^ r) ^ r * wb * ι Ni := by rw [← pow_mul, ← sq, hpow]; ring
      _ = (wb ^ r + r ^ 2 * d) * wb * ι Ni := by rw [← hd]; ring
      _ = 1 + (r : UA r A) * ((ι c0 - ι c1 * s + r * d) * wb * ι Ni) := by
        rw [hwbr]; linear_combination hww
  · -- the reduction modulo `r`
    set sb := AdjoinRoot.root (X ^ 2 - C (A : ZMod r)) with hsb
    set κ : ZMod r := -(2 : ZMod r)⁻¹ * Omega1 r (A : ZMod r) (gammaA r A) (pointVec x y) with hκ
    have hsb2 : sb ^ 2 = AdjoinRoot.of _ (A : ZMod r) := by
      have := AdjoinRoot.eval₂_root (X ^ 2 - C (A : ZMod r))
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
      exact sub_eq_zero.1 this
    have hρι : ∀ c : ℤ_[r], rhoA r A (ι c) = AdjoinRoot.of _ (PadicInt.toZMod c) := fun c => by
      simp only [rhoA, hι, AdjoinRoot.map_of]
    have hρs : rhoA r A s = sb := by simp only [rhoA, hs_def, hsb, AdjoinRoot.map_root]
    set n0 := PadicInt.toZMod c0
    set n1 := PadicInt.toZMod c1
    set nN := PadicInt.toZMod Ni
    have hnN : nN * xb = 1 := by
      have := congrArg PadicInt.toZMod hNi
      rw [map_mul, map_pow, map_one, ZMod.pow_card] at this
      linear_combination this
    have k1 : nN * (n1 * (A : ZMod r) - n0 * yb) = 0 := by
      rw [show n1 * (A : ZMod r) - n0 * yb = 0 by linear_combination hF1, mul_zero]
    have k2 : nN * (n1 * yb - n0) = κ := by
      apply mul_left_cancel₀ hy0
      have hO : pointVec x y = fun m : ℕ => xb ^ m * ((m : ZMod r) * yb)⁻¹ := rfl
      rw [hκ, hO]
      have h2i : (2 : ZMod r) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      linear_combination (nN * n1) * hyz + nN * hF1 + n1 * hnN + (2 : ZMod r)⁻¹ * hcore -
        n1 * h2i
    have K1 := congrArg (AdjoinRoot.of (X ^ 2 - C (A : ZMod r))) k1
    have K2 := congrArg (AdjoinRoot.of (X ^ 2 - C (A : ZMod r))) k2
    simp only [map_mul, map_sub, map_zero] at K1 K2
    rw [map_mul, map_mul, map_add, map_sub, map_mul, map_mul, rhoA_natCast_r, zero_mul, add_zero,
      hρι, hρι, hρι, hρs, hwb, map_sub, map_neg, hρs, hρι, Algebra.smul_def,
      AdjoinRoot.algebraMap_eq]
    linear_combination (AdjoinRoot.of (X ^ 2 - C (A : ZMod r)) n1 *
      AdjoinRoot.of (X ^ 2 - C (A : ZMod r)) nN) * hsb2 + K1 + sb * K2

/-- **LOG-e1 with no hypothesis beyond its own.** The statement of `LOGe1_points` in
the bridge specification (that of `LOGe1_points_of_point` without `PointCong r A`, which
`pointCong` discharges). -/
theorem LOGe1_points_proved (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth (Kl r) r (A : Kl r)] (k : ℕ) (px py : Fin k → ℤ_[r]) (n : Fin k → ℤ)
    (hc : ∀ i, py i ^ 2 = px i ^ r + (A : ℤ_[r])) (hu : ∀ i, IsUnit (py i))
    (h : ∑ i, (n i : ZMod r) * Omega1 r (A : ZMod r) (gammaA r A)
        (fun m => PadicInt.toZMod (px i) ^ m * ((m : ZMod r) * PadicInt.toZMod (py i))⁻¹) = 0) :
    ∑ i, n i • J.descent (ofPoint (ℓ := r) (A := (A : Kl r))
      (algebraMap ℚ_[r] (Kl r) (px i)) (algebraMap ℚ_[r] (Kl r) (py i))) = 0 :=
  LOGe1_points_of_point h7 A hA k px py n hc hu h (pointCong A)

end GenFermat.Bridge
