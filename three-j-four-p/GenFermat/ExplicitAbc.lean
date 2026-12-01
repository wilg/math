/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Radical
import Mathlib.Tactic

/-!
# Explicit radical bounds and the signatures they leave

An *explicit* form of the abc conjecture gives, for coprime positive `a + b = c`, a bound
`c < K · rad(abc) ^ (m/n)` with named constants. Laishram and Shorey (arXiv:1112.2461, Theorem 1)
derive `c < rad(abc) ^ (7/4)` from Baker's explicit abc conjecture, and use it (Theorem 4) to
confine counterexamples to `GenFermat.Conjecture` to a short list of signatures.

This file proves that reduction from the bound alone, in integers, with no real exponents:

* `GenFermat.IsPrimitiveSolution.pow_lt_of_radicalBound`: the size inequality a bound forces.
* `GenFermat.IsPrimitiveSolution.lt_of_radicalBound_one`: with `K = 1`, the signature satisfies
  `n p q r < m (q r + r p + p q)`, that is `n / m < 1/p + 1/q + 1/r`.
* `GenFermat.sorted_of_four_mul_lt`: all sorted triples of integers `≥ 3` with
  `4/7 < 1/p + 1/q + 1/r`.
* `GenFermat.isSurvivor_of_four_mul_lt`, `GenFermat.four_mul_lt_of_isSurvivor`: among exponents that are
  `4` or odd primes, exactly which sorted triples pass.
* `GenFermat.IsPrimitiveSolution.exists_survivor_of_radicalBound`: **under `c ^ 4 < rad(abc) ^ 7`, a
  primitive solution with reduced exponents has, up to order, one of the signatures
  `(3, 3, c)`, `(3, 4, c)`, `(3, 5, c)` with `c ≤ 23`, `(3, 7, 7)`, `(4, 4, c)` with `c ≤ 13`,
  `(4, 5, 5)`, `(4, 5, 7)`, `(5, 5, 5)`.**

The signature `(4, 5, 7)` is on the list: `1/4 + 1/5 + 1/7 = 83/140 > 4/7`. The published proof
of Laishram–Shorey Theorem 4 omits it.

The bound itself is a hypothesis here. Nothing in this file proves any case of abc.

* `GenFermat.IsPrimitiveSolution.pow_lt_two_pow_of_radicalBound`: the general size bound a radical
  bound with constant `2 ^ k` gives for one signature.
* `GenFermat.IsPrimitiveSolution.pow_lt_two_pow_of_four_five_seven`: under a bound of the shape
  `c ^ 5 < 2 ^ 25 · rad(abc) ^ 8`, that is `c < 32 · rad(abc) ^ (8/5)`, a primitive solution of
  signature `(4, 5, 7)` in any order has right-hand side below `2 ^ 98`.
* `GenFermat.NoPrimitiveBelow E a b c`, `GenFermat.NoSmallPrimitive a b c`: the result of an exhaustive
  computer search to `2 ^ E` (to `2 ^ 100`) for one signature, as an explicit hypothesis. Not
  kernel-checked.
* `GenFermat.not_isPrimitiveSolution_of_noSmallPrimitive`: closing a signature by such a search.
* `GenFermat.IsPrimitiveSolution.exists_survivor_ne_four_five_seven`: the corrected reduction, with
  `(4, 5, 7)` removed from the list.
-/

@[expose] public section

open UniqueFactorizationMonoid

namespace GenFermat

/-- `RadicalBound K m n`: every coprime positive `a + b = c` satisfies
`c ^ n < K * rad(a b c) ^ m`, that is, for `n ≥ 1`, `c < K ^ (1/n) · rad(a b c) ^ (m/n)`.

For the parameters used in this project, `(1, 7, 4)` and `(2 ^ 25, 8, 5)`, this is a hypothesis
of abc type and is open. It is not open for all parameters: it is trivially true when `n = 0`
and `K ≥ 2`, and false for instance at `(1, 8, 5)`, by the triple `2 + 3 ^ 10 · 109 = 23 ^ 5`.
So the constant `2 ^ 25` matters. -/
def RadicalBound (K m n : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    c ^ n < K * radical (a * b * c) ^ m

/-- **The size inequality forced by a radical bound.** Writing `N = C ^ r`,
`N ^ (n p q r) < K ^ (p q r) · N ^ (m (q r + r p + p q))`. -/
theorem IsPrimitiveSolution.pow_lt_of_radicalBound {K m n p q r A B C : ℕ}
    (H : RadicalBound K m n) (h : IsPrimitiveSolution p q r A B C)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    (C ^ r) ^ (n * (p * q * r)) <
      K ^ (p * q * r) * (C ^ r) ^ (m * (q * r + r * p + p * q)) := by
  have hcop : (A ^ p).Coprime (B ^ q) := Nat.Coprime.pow _ _ h.coprime_AB
  have h1 := H (A ^ p) (B ^ q) (C ^ r) (pow_pos h.A_pos _) (pow_pos h.B_pos _) hcop h.eq
  have hrad := radical_pow_mul_pow_mul_pow_le h.A_pos h.B_pos h.C_pos hp hq hr
  have h2 : (C ^ r) ^ n < K * (A * B * C) ^ m :=
    h1.trans_le (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hrad m))
  have hpqr : p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero hp hq) hr
  have h4 := mul_mul_pow_le_pow_of_eq h.eq
  calc (C ^ r) ^ (n * (p * q * r)) = ((C ^ r) ^ n) ^ (p * q * r) := by rw [pow_mul]
    _ < (K * (A * B * C) ^ m) ^ (p * q * r) := Nat.pow_lt_pow_left h2 hpqr
    _ = K ^ (p * q * r) * ((A * B * C) ^ (p * q * r)) ^ m := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m]
    _ ≤ K ^ (p * q * r) * ((C ^ r) ^ (q * r + r * p + p * q)) ^ m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 m)
    _ = K ^ (p * q * r) * (C ^ r) ^ (m * (q * r + r * p + p * q)) := by
        rw [← pow_mul, mul_comm m]

/-- With constant `K = 1`, a radical bound forces `n / m < 1/p + 1/q + 1/r`, in the integer form
`n (p q r) < m (q r + r p + p q)`. For `(m, n) = (7, 4)` this is inequality (31) of
Laishram–Shorey. -/
theorem IsPrimitiveSolution.lt_of_radicalBound_one {m n p q r A B C : ℕ}
    (H : RadicalBound 1 m n) (h : IsPrimitiveSolution p q r A B C)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    n * (p * q * r) < m * (q * r + r * p + p * q) := by
  have h1 := h.pow_lt_of_radicalBound H hp hq hr
  rw [one_pow, one_mul] at h1
  have hC : 1 < C ^ r := by
    have h2 := h.eq
    have h3 := Nat.one_le_pow p A h.A_pos
    have h4 := Nat.one_le_pow q B h.B_pos
    omega
  exact (Nat.pow_lt_pow_iff_right hC).mp h1

/-! ### Which signatures pass `4/7 < 1/p + 1/q + 1/r` -/

/-- All triples `3 ≤ p ≤ q ≤ r` of natural numbers with `4/7 < 1/p + 1/q + 1/r`. -/
theorem sorted_of_four_mul_lt {p q r : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : 4 * (p * q * r) < 7 * (q * r + r * p + p * q)) :
    (p = 3 ∧ (q ≤ 4 ∨ (q = 5 ∧ r ≤ 26) ∨ (q = 6 ∧ r ≤ 13) ∨ (q = 7 ∧ r ≤ 10) ∨
      (q = 8 ∧ r = 8))) ∨
    (p = 4 ∧ ((q = 4 ∧ r ≤ 13) ∨ (q = 5 ∧ r ≤ 8) ∨ (q = 6 ∧ r = 6))) ∨
    (p = 5 ∧ q = 5 ∧ r = 5) := by
  have hqr0 : 0 ≤ q * r := Nat.zero_le _
  have hp5 : p ≤ 5 := by
    by_contra hcon
    have h6 : 6 ≤ p := by omega
    have h1 : q * r * 6 ≤ q * r * p := Nat.mul_le_mul_left _ h6
    have h2 : r * p ≤ r * q := Nat.mul_le_mul_left _ hpq
    have h3 : p * q ≤ r * q := Nat.mul_le_mul_right _ (hpq.trans hqr)
    nlinarith
  interval_cases p
  · have hq8 : q ≤ 8 := by
      by_contra hcon
      have h9 : 9 ≤ q := by omega
      have h1 : 9 * r ≤ q * r := Nat.mul_le_mul_right _ h9
      nlinarith
    interval_cases q <;> omega
  · have hq6 : q ≤ 6 := by
      by_contra hcon
      have h7 : 7 ≤ q := by omega
      have h1 : 7 * r ≤ q * r := Nat.mul_le_mul_right _ h7
      nlinarith
    interval_cases q <;> omega
  · have hq5 : q ≤ 5 := by
      by_contra hcon
      have h6 : 6 ≤ q := by omega
      have h1 : 6 * r ≤ q * r := Nat.mul_le_mul_right _ h6
      nlinarith
    interval_cases q
    omega

/-- A reduced exponent is not a number that is neither `4` nor prime. -/
theorem IsReducedExponent.ne_of_not_prime {n k : ℕ} (h : IsReducedExponent n) (hk4 : k ≠ 4)
    (hk : ¬k.Prime) : n ≠ k := by
  rintro rfl
  rcases h with h | ⟨h, -⟩
  · exact hk4 h
  · exact hk h

/-- The description of the signatures that pass `4/7 < 1/a + 1/b + 1/c`, **for triples already
known to be sorted and to consist of `4` and odd primes**. On other triples it is not meaningful:
its first two cases do not constrain `c`, so for example `IsSurvivor 3 3 6` holds. Note also
that the list is infinite: `(3, 3, c)` and `(3, 4, c)` survive for every `c`. -/
def IsSurvivor (a b c : ℕ) : Prop :=
  (a = 3 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 5 ∧ c ≤ 23) ∨ (a = 3 ∧ b = 7 ∧ c = 7) ∨
    (a = 4 ∧ b = 4 ∧ c ≤ 13) ∨ (a = 4 ∧ b = 5 ∧ c = 5) ∨ (a = 4 ∧ b = 5 ∧ c = 7) ∨
    (a = 5 ∧ b = 5 ∧ c = 5)

/-- Among exponents that are `4` or odd primes, the sorted triples with
`4/7 < 1/a + 1/b + 1/c` are exactly the survivors. This direction: they are survivors. -/
theorem isSurvivor_of_four_mul_lt {a b c : ℕ} (ha : IsReducedExponent a)
    (hb : IsReducedExponent b) (hc : IsReducedExponent c) (hab : a ≤ b) (hbc : b ≤ c)
    (h : 4 * (a * b * c) < 7 * (b * c + c * a + a * b)) : IsSurvivor a b c := by
  have ha3 := ha.two_lt
  have hb6 := hb.ne_of_not_prime (k := 6) (by norm_num) (by norm_num)
  have hb8 := hb.ne_of_not_prime (k := 8) (by norm_num) (by norm_num)
  have hc6 := hc.ne_of_not_prime (k := 6) (by norm_num) (by norm_num)
  have hc8 := hc.ne_of_not_prime (k := 8) (by norm_num) (by norm_num)
  have hc9 := hc.ne_of_not_prime (k := 9) (by norm_num) (by norm_num)
  have hc10 := hc.ne_of_not_prime (k := 10) (by norm_num) (by norm_num)
  have hc24 := hc.ne_of_not_prime (k := 24) (by norm_num) (by norm_num)
  have hc25 := hc.ne_of_not_prime (k := 25) (by norm_num) (by norm_num)
  have hc26 := hc.ne_of_not_prime (k := 26) (by norm_num) (by norm_num)
  have hcl := sorted_of_four_mul_lt (by omega) hab hbc h
  clear h ha hb hc
  unfold IsSurvivor
  rcases hcl with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hq with hq | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, rfl⟩
    · have hb34 : b = 3 ∨ b = 4 := by omega
      rcases hb34 with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
    · exact absurd rfl hb6
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
    · exact absurd rfl hb8
  · rcases hq with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hr⟩))))
    · have hc57 : c = 5 ∨ c = 7 := by omega
      rcases hc57 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
    · exact absurd rfl hb6
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))

/-- Every survivor does pass the inequality, so the list is exact and not merely an upper
bound. -/
theorem four_mul_lt_of_isSurvivor {a b c : ℕ} (h : IsSurvivor a b c) :
    4 * (a * b * c) < 7 * (b * c + c * a + a * b) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

/-! ### Rearrangements -/

/-- `(a, b, c)` is `(p, q, r)` in some order. -/
def IsRearrangement (p q r a b c : ℕ) : Prop :=
  (p = a ∧ q = b ∧ r = c) ∨ (p = a ∧ q = c ∧ r = b) ∨ (p = b ∧ q = a ∧ r = c) ∨
    (p = b ∧ q = c ∧ r = a) ∨ (p = c ∧ q = a ∧ r = b) ∨ (p = c ∧ q = b ∧ r = a)

/-- Every triple can be sorted. -/
theorem exists_sorted_rearrangement (p q r : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ IsRearrangement p q r a b c := by
  rcases le_total p q with hpq | hpq <;> rcases le_total q r with hqr | hqr <;>
    rcases le_total p r with hpr | hpr
  · exact ⟨p, q, r, hpq, hqr, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨p, q, r, hpq, hqr, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨p, r, q, hpr, hqr, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨r, p, q, hpr, hpq, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
  · exact ⟨q, p, r, hpq, hpr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  · exact ⟨q, r, p, hqr, hpr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  · exact ⟨r, q, p, hqr, hpq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
  · exact ⟨r, q, p, hqr, hpq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩

/-- The quantities `p q r` and `q r + r p + p q` do not depend on the order. -/
theorem IsRearrangement.mul_eq_and_add_eq {p q r a b c : ℕ} (h : IsRearrangement p q r a b c) :
    p * q * r = a * b * c ∧ q * r + r * p + p * q = b * c + c * a + a * b := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> constructor <;> ring

/-- Reducedness does not depend on the order. -/
theorem IsRearrangement.isReducedExponent {p q r a b c : ℕ} (h : IsRearrangement p q r a b c)
    (hp : IsReducedExponent p) (hq : IsReducedExponent q) (hr : IsReducedExponent r) :
    IsReducedExponent a ∧ IsReducedExponent b ∧ IsReducedExponent c := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by assumption, by assumption, by assumption⟩

/-! ### The reduction -/

/-- **The signatures left by `c ^ 4 < rad(abc) ^ 7`.** Under that bound, a primitive solution
whose exponents are each `4` or an odd prime has, up to order, a signature on the survivor list.
The list contains `(4, 5, 7)`. -/
theorem IsPrimitiveSolution.exists_survivor_of_radicalBound {p q r A B C : ℕ}
    (H : RadicalBound 1 7 4) (hp : IsReducedExponent p) (hq : IsReducedExponent q)
    (hr : IsReducedExponent r) (h : IsPrimitiveSolution p q r A B C) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ IsRearrangement p q r a b c ∧ IsSurvivor a b c := by
  have hp0 : p ≠ 0 := by have := hp.two_lt; omega
  have hq0 : q ≠ 0 := by have := hq.two_lt; omega
  have hr0 : r ≠ 0 := by have := hr.two_lt; omega
  have hineq := h.lt_of_radicalBound_one H hp0 hq0 hr0
  obtain ⟨a, b, c, hab, hbc, hperm⟩ := exists_sorted_rearrangement p q r
  obtain ⟨hmul, hadd⟩ := hperm.mul_eq_and_add_eq
  obtain ⟨ha, hb, hc⟩ := hperm.isReducedExponent hp hq hr
  rw [hmul, hadd] at hineq
  exact ⟨a, b, c, hab, hbc, hperm, isSurvivor_of_four_mul_lt ha hb hc hab hbc hineq⟩

/-- Under `c ^ 4 < rad(abc) ^ 7`, `GenFermat.Conjecture` follows from the nonexistence of primitive
solutions for the reduced survivor signatures alone. -/
theorem conjecture_of_radicalBound_of_survivors (H : RadicalBound 1 7 4)
    (hsurv : ∀ p q r a b c : ℕ, IsReducedExponent p → IsReducedExponent q →
      IsReducedExponent r → a ≤ b → b ≤ c → IsRearrangement p q r a b c → IsSurvivor a b c →
      ∀ A B C : ℕ, ¬IsPrimitiveSolution p q r A B C) : Conjecture := by
  rw [conjecture_iff_forall_reduced]
  intro p q r hp hq hr A B C hsol
  obtain ⟨a, b, c, hab, hbc, hperm, hs⟩ := hsol.exists_survivor_of_radicalBound H hp hq hr
  exact hsurv p q r a b c hp hq hr hab hbc hperm hs A B C hsol

/-! ### From a radical bound to a size bound

When `m (q r + r p + p q) < n p q r`, a radical bound limits the size of every primitive
solution of that signature, and the signature is settled by a finite search. -/

/-- If `n p q r = m (q r + r p + p q) + d`, a radical bound gives `(C ^ r) ^ d < K ^ (p q r)`. -/
theorem IsPrimitiveSolution.pow_lt_pow_of_radicalBound {K m n p q r A B C d : ℕ}
    (H : RadicalBound K m n) (h : IsPrimitiveSolution p q r A B C)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hd : n * (p * q * r) = m * (q * r + r * p + p * q) + d) :
    (C ^ r) ^ d < K ^ (p * q * r) := by
  have h1 := h.pow_lt_of_radicalBound H hp hq hr
  rw [hd, pow_add, mul_comm] at h1
  exact Nat.lt_of_mul_lt_mul_right h1

/-- If `N ^ d < 2 ^ e` and `e ≤ b d` then `N < 2 ^ b`. -/
theorem lt_two_pow_of_pow_lt_two_pow {N d e b : ℕ} (h : N ^ d < 2 ^ e) (hb : e ≤ b * d) :
    N < 2 ^ b := by
  by_contra hcon
  have hN : 2 ^ b ≤ N := not_lt.mp hcon
  have h1 : 2 ^ e ≤ N ^ d :=
    calc 2 ^ e ≤ 2 ^ (b * d) := Nat.pow_le_pow_right (by norm_num) hb
      _ = (2 ^ b) ^ d := by rw [pow_mul]
      _ ≤ N ^ d := Nat.pow_le_pow_left hN d
  exact absurd h (not_lt.mpr h1)

/-- **A size bound from a radical bound with constant `2 ^ k`.** If
`n p q r = m (q r + r p + p q) + d` and `k p q r ≤ b d`, every primitive solution of signature
`(p, q; r)` has `C ^ r < 2 ^ b`. -/
theorem IsPrimitiveSolution.pow_lt_two_pow_of_radicalBound {k m n p q r A B C d b : ℕ}
    (H : RadicalBound (2 ^ k) m n) (h : IsPrimitiveSolution p q r A B C)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hd : n * (p * q * r) = m * (q * r + r * p + p * q) + d) (hb : k * (p * q * r) ≤ b * d) :
    C ^ r < 2 ^ b := by
  have h1 : (C ^ r) ^ d < (2 ^ k) ^ (p * q * r) := h.pow_lt_pow_of_radicalBound H hp hq hr hd
  have h2 : (2 ^ k) ^ (p * q * r) = 2 ^ (k * (p * q * r)) := (pow_mul 2 k (p * q * r)).symm
  rw [h2] at h1
  exact lt_two_pow_of_pow_lt_two_pow h1 hb

/-- Under a bound `c ^ 5 < 2 ^ 25 · rad(abc) ^ 8`, that is `c < 32 · rad(abc) ^ (8/5)`, a
primitive solution of signature `(4, 5, 7)` in any order has right-hand side below `2 ^ 98`. So
that signature is settled, under such a bound, by a finite search. -/
theorem IsPrimitiveSolution.pow_lt_two_pow_of_four_five_seven {p q r A B C : ℕ}
    (H : RadicalBound (2 ^ 25) 8 5) (hperm : IsRearrangement p q r 4 5 7)
    (h : IsPrimitiveSolution p q r A B C) : C ^ r < 2 ^ 98 := by
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  exact h.pow_lt_two_pow_of_radicalBound H (by norm_num) (by norm_num) (by norm_num)
    (d := 36) (by norm_num) (by norm_num)

/-- `NoPrimitiveBelow E a b c`: no primitive solution whose signature is `(a, b, c)` in some
order has right-hand side below `2 ^ E`.

It is a computation. It is **not** checked by Lean's kernel, and enters only as an explicit
hypothesis. -/
def NoPrimitiveBelow (E a b c : ℕ) : Prop :=
  ∀ p q r A B C : ℕ, IsRearrangement p q r a b c → IsPrimitiveSolution p q r A B C →
    2 ^ E ≤ C ^ r

/-- `NoPrimitiveBelow` at the bound `2 ^ 100`. -/
def NoSmallPrimitive (a b c : ℕ) : Prop :=
  NoPrimitiveBelow 100 a b c

/-- **Closing a signature by search.** Under `c < 32 · rad(abc) ^ (8/5)`, if the signature
`(a, b, c)` satisfies `5 a b c = 8 (b c + c a + a b) + d` with `25 a b c ≤ E d` (so that
solutions are below `2 ^ E`), and a search finds none below `2 ^ E`, there is none. -/
theorem not_isPrimitiveSolution_of_noPrimitiveBelow {E a b c d p q r A B C : ℕ}
    (H : RadicalBound (2 ^ 25) 8 5) (hsearch : NoPrimitiveBelow E a b c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : 5 * (a * b * c) = 8 * (b * c + c * a + a * b) + d)
    (hbound : 25 * (a * b * c) ≤ E * d) (hperm : IsRearrangement p q r a b c) :
    ¬IsPrimitiveSolution p q r A B C := fun h => by
  obtain ⟨hmul, hadd⟩ := hperm.mul_eq_and_add_eq
  have hpqr : p * q * r ≠ 0 := hmul ▸ mul_ne_zero (mul_ne_zero ha hb) hc
  have hp : p ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hpqr)
  have hq : q ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hpqr)
  have hr : r ≠ 0 := right_ne_zero_of_mul hpqr
  have h1 : C ^ r < 2 ^ E :=
    h.pow_lt_two_pow_of_radicalBound H hp hq hr (d := d) (by rw [hmul, hadd]; exact hd)
      (by rw [hmul]; exact hbound)
  exact absurd h1 (not_lt.mpr (hsearch p q r A B C hperm h))

/-- The same at the bound `2 ^ 100`. -/
theorem not_isPrimitiveSolution_of_noSmallPrimitive {a b c d p q r A B C : ℕ}
    (H : RadicalBound (2 ^ 25) 8 5) (hsearch : NoSmallPrimitive a b c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : 5 * (a * b * c) = 8 * (b * c + c * a + a * b) + d)
    (hbound : 25 * (a * b * c) ≤ 100 * d) (hperm : IsRearrangement p q r a b c) :
    ¬IsPrimitiveSolution p q r A B C :=
  not_isPrimitiveSolution_of_noPrimitiveBelow H hsearch ha hb hc hd hbound hperm

/-- Under `c < 32 · rad(abc) ^ (8/5)` and the search result, there is no primitive solution of
signature `(4, 5, 7)` in any order. -/
theorem not_isPrimitiveSolution_four_five_seven {p q r A B C : ℕ}
    (H : RadicalBound (2 ^ 25) 8 5) (hsearch : NoSmallPrimitive 4 5 7)
    (hperm : IsRearrangement p q r 4 5 7) : ¬IsPrimitiveSolution p q r A B C :=
  not_isPrimitiveSolution_of_noSmallPrimitive H hsearch (by norm_num) (by norm_num)
    (by norm_num) (d := 36) (by norm_num) (by norm_num) hperm

/-- **The corrected reduction.** Under the two radical bounds and the search result, a primitive
solution whose exponents are each `4` or an odd prime has, up to order, a survivor signature
other than `(4, 5, 7)`: one of `(3, 3, c)`, `(3, 4, c)`, `(3, 5, c)` with `c ≤ 23`, `(3, 7, 7)`,
`(4, 4, c)` with `c ≤ 13`, `(4, 5, 5)`, `(5, 5, 5)`. -/
theorem IsPrimitiveSolution.exists_survivor_ne_four_five_seven {p q r A B C : ℕ}
    (H₁ : RadicalBound 1 7 4) (H₂ : RadicalBound (2 ^ 25) 8 5)
    (hsearch : NoSmallPrimitive 4 5 7) (hp : IsReducedExponent p)
    (hq : IsReducedExponent q) (hr : IsReducedExponent r)
    (h : IsPrimitiveSolution p q r A B C) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ IsRearrangement p q r a b c ∧ IsSurvivor a b c ∧
      ¬(a = 4 ∧ b = 5 ∧ c = 7) := by
  obtain ⟨a, b, c, hab, hbc, hperm, hs⟩ := h.exists_survivor_of_radicalBound H₁ hp hq hr
  refine ⟨a, b, c, hab, hbc, hperm, hs, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact not_isPrimitiveSolution_four_five_seven H₂ hsearch hperm h

end GenFermat

end
