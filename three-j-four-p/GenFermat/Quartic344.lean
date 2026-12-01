/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Reductions
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic

/-!
# Signatures `(3, 4; 4)` and `(4, 3; 4)`

There is no primitive solution of `A ^ 3 + B ^ 4 = C ^ 4`, nor of `A ^ 4 + B ^ 3 = C ^ 4`. In
outline, with `A ^ 3 = C ^ 4 - B ^ 4`:

* `A` even. Then `C = n + m`, `B = n - m` and `(A / 2) ^ 3 = m * n * (m ^ 2 + n ^ 2)` with pairwise
  coprime factors, so `m = a ^ 3`, `n = b ^ 3`, `m ^ 2 + n ^ 2 = c ^ 3`, and
  `(a ^ 2) ^ 3 + (b ^ 2) ^ 3 = c ^ 3` contradicts Fermat's Last Theorem for exponent `3`
  (Mathlib's `fermatLastTheoremThree`).
* `A` odd. Then `C ^ 2 - B ^ 2 = d ^ 3` and `C ^ 2 + B ^ 2 = e ^ 3`; with `e = σ + τ`, `d = σ - τ`
  this reads `C ^ 2 = σ * (σ ^ 2 + 3 * τ ^ 2)`, `B ^ 2 = τ * (3 * σ ^ 2 + τ ^ 2)`. A 2-descent
  leads to `X ^ 4 + 27 * Y ^ 4 = W ^ 2`, which has no solution with `Y ≠ 0`
  (`GenFermat.Quartic344.pow_four_add_ne_sq`, by Fermat's method of descent).

## Main results

* `GenFermat.Quartic344.pow_four_add_ne_sq`: `X ^ 4 + 27 * Y ^ 4 = W ^ 2` has no solution in coprime
  natural numbers with `Y > 0`, `3 ∤ X` and `X + Y` odd.
* `GenFermat.not_isPrimitiveSolution_three_four_four`, `GenFermat.not_isPrimitiveSolution_four_three_four`.
-/

@[expose] public section

namespace GenFermat

namespace Quartic344

/-! ### Residues of squares and fourth powers -/

theorem sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [Nat.pow_mod, h]

theorem sq_mod_four_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  have h : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases h with h | h <;> simp [Nat.pow_mod, h]

theorem sq_mod_four_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  have h : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h with h | h <;> simp [Nat.pow_mod, h]

theorem sq_mod_three_of_not_dvd {n : ℕ} (h : ¬3 ∣ n) : n ^ 2 % 3 = 1 := by
  have h : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h <;> simp [Nat.pow_mod, h]

theorem pow_four_mod_four (n : ℕ) : n ^ 4 % 4 = 0 ∨ n ^ 4 % 4 = 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [Nat.pow_mod, h]

theorem pow_four_mod_three (n : ℕ) : n ^ 4 % 3 = 0 ∨ n ^ 4 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.pow_mod, h]

theorem pow_four_mod_sixteen_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 4 % 16 = 1 := by
  have h : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨
      n % 16 = 13 ∨ n % 16 = 15 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [Nat.pow_mod, h]

theorem pow_four_mod_four_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 4 % 4 = 0 := by
  have h : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases h with h | h <;> simp [Nat.pow_mod, h]

theorem sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [Nat.pow_mod, h]

theorem pow_four_mod_two (n : ℕ) : n ^ 4 % 2 = n % 2 := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [Nat.pow_mod, h]

/-! ### Coprime factors of a perfect power -/

/-- Both factors of a coprime product that is a `k`-th power are `k`-th powers. -/
theorem exists_eq_pow_of_coprime {a b c k : ℕ} (hab : a.Coprime b) (h : a * b = c ^ k) :
    (∃ d, a = d ^ k) ∧ ∃ e, b = e ^ k := by
  have hu : IsUnit (gcd a b) := by
    rw [Nat.isUnit_iff]
    exact hab
  exact ⟨exists_eq_pow_of_mul_eq_pow hu h,
    exists_eq_pow_of_mul_eq_pow ((gcd_comm' a b).isUnit_iff.mp hu) (by rwa [mul_comm] at h)⟩

/-- A prime power dividing a coprime product divides one of the factors. -/
theorem prime_pow_dvd_or_dvd {p k m n : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hmn : m.Coprime n)
    (h : p ^ k ∣ m * n) : p ^ k ∣ m ∨ p ^ k ∣ n := by
  rcases hp.dvd_mul.mp ((dvd_pow_self p hk).trans h) with hm | hn
  · left
    have hpn : ¬p ∣ n := fun hn => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hmn hm hn)
    exact (((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).pow_left k).dvd_of_dvd_mul_right h
  · right
    have hpm : ¬p ∣ m := fun hm => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hmn hm hn)
    exact (((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).pow_left k).dvd_of_dvd_mul_left h

/-- Coprime `f`, `g` with `f * g = 27 * q ^ 4` are `27 * h ^ 4` and `k ^ 4` in some order. -/
theorem exists_of_mul_eq_twentyseven {f g q : ℕ} (hfg : f.Coprime g) (h : f * g = 27 * q ^ 4) :
    ∃ h k : ℕ, k.Coprime h ∧ ¬3 ∣ k ∧
      ((f = 27 * h ^ 4 ∧ g = k ^ 4) ∨ (f = k ^ 4 ∧ g = 27 * h ^ 4)) := by
  have key : ∀ {f g : ℕ}, f.Coprime g → f * g = 27 * q ^ 4 → 3 ^ 3 ∣ f →
      ∃ h k : ℕ, k.Coprime h ∧ ¬3 ∣ k ∧ f = 27 * h ^ 4 ∧ g = k ^ 4 := by
    rintro f g hfg h ⟨f', rfl⟩
    have h' : f' * g = q ^ 4 := by
      have : 27 * (f' * g) = 27 * q ^ 4 := by rw [← h]; ring
      omega
    have hf'g : f'.Coprime g := Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hfg
    obtain ⟨⟨h₁, rfl⟩, ⟨k, rfl⟩⟩ := exists_eq_pow_of_coprime hf'g h'
    refine ⟨h₁, k, ?_, ?_, by norm_num, rfl⟩
    · exact Nat.Coprime.coprime_dvd_left (dvd_pow_self k four_ne_zero)
        (Nat.Coprime.coprime_dvd_right (dvd_pow_self h₁ four_ne_zero) hf'g.symm)
    · intro h3k
      have h3g : 3 ∣ k ^ 4 := dvd_pow h3k four_ne_zero
      have h3f : 3 ∣ 3 ^ 3 * h₁ ^ 4 := Dvd.intro (9 * h₁ ^ 4) (by ring)
      exact absurd (Nat.eq_one_of_dvd_coprimes hfg h3f h3g) (by norm_num)
  rcases prime_pow_dvd_or_dvd Nat.prime_three three_ne_zero hfg
    ⟨q ^ 4, by rw [h]; norm_num⟩ with h3 | h3
  · obtain ⟨h₁, k, hk, h3k, hf, hg⟩ := key hfg h h3
    exact ⟨h₁, k, hk, h3k, Or.inl ⟨hf, hg⟩⟩
  · obtain ⟨h₁, k, hk, h3k, hg, hf⟩ := key hfg.symm (by rwa [mul_comm]) h3
    exact ⟨h₁, k, hk, h3k, Or.inr ⟨hf, hg⟩⟩

/-- Coprime `m`, `n` with `m * n = 108 * y ^ 4`: the factors `4` and `27` of `108` each go
entirely to `m` or to `n`. -/
theorem exists_of_mul_eq_hundredeight {m n y : ℕ} (hmn : m.Coprime n)
    (h : m * n = 108 * y ^ 4) :
    ∃ p q : ℕ, (m = q ^ 4 ∧ n = 108 * p ^ 4) ∨ (m = 4 * q ^ 4 ∧ n = 27 * p ^ 4) ∨
      (m = 27 * q ^ 4 ∧ n = 4 * p ^ 4) ∨ (m = 108 * q ^ 4 ∧ n = p ^ 4) := by
  have h4 : 2 ^ 2 ∣ m * n := ⟨27 * y ^ 4, by rw [h]; ring⟩
  have h27 : 3 ^ 3 ∣ m * n := ⟨4 * y ^ 4, by rw [h]; ring⟩
  have key : ∀ a b m' n' : ℕ, a * b = 108 → m = a * m' → n = b * n' →
      ∃ p q, m' = q ^ 4 ∧ n' = p ^ 4 := by
    intro a b m' n' hab hm hn
    have h' : m' * n' = y ^ 4 := by
      have : 108 * (m' * n') = 108 * y ^ 4 := by rw [← h, hm, hn, ← hab]; ring
      omega
    have hcop : m'.Coprime n' := by
      rw [hm, hn] at hmn
      exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl)
        (Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) hmn)
    obtain ⟨⟨q, hq⟩, ⟨p, hp⟩⟩ := exists_eq_pow_of_coprime hcop h'
    exact ⟨p, q, hq, hp⟩
  have h108 : Nat.Coprime (2 ^ 2) (3 ^ 3) := by norm_num
  rcases prime_pow_dvd_or_dvd Nat.prime_two two_ne_zero hmn h4 with h2m | h2n <;>
    rcases prime_pow_dvd_or_dvd Nat.prime_three three_ne_zero hmn h27 with h3m | h3n
  · obtain ⟨m', hm'⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd h108 h2m h3m
    obtain ⟨p, q, hq, hp⟩ := key 108 1 m' n rfl (by omega) (one_mul n).symm
    exact ⟨p, q, Or.inr (Or.inr (Or.inr ⟨by rw [hm', hq]; norm_num, hp⟩))⟩
  · obtain ⟨m', hm'⟩ := h2m
    obtain ⟨n', hn'⟩ := h3n
    obtain ⟨p, q, hq, hp⟩ := key 4 27 m' n' rfl (by omega) (by omega)
    exact ⟨p, q, Or.inr (Or.inl ⟨by rw [hm', hq]; norm_num, by rw [hn', hp]; norm_num⟩)⟩
  · obtain ⟨n', hn'⟩ := h2n
    obtain ⟨m', hm'⟩ := h3m
    obtain ⟨p, q, hq, hp⟩ := key 27 4 m' n' rfl (by omega) (by omega)
    exact ⟨p, q, Or.inr (Or.inr (Or.inl ⟨by rw [hm', hq]; norm_num, by rw [hn', hp]; norm_num⟩))⟩
  · obtain ⟨n', hn'⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd h108 h2n h3n
    obtain ⟨p, q, hq, hp⟩ := key 1 108 m n' rfl (one_mul m).symm (by omega)
    exact ⟨p, q, Or.inl ⟨hq, by rw [hn', hp]; norm_num⟩⟩

/-! ### The descent for `X ^ 4 + 27 * Y ^ 4 = W ^ 2` -/

/-- **Fermat descent.** `X ^ 4 + 27 * Y ^ 4 = W ^ 2` has no solution in coprime natural numbers
with `Y > 0`, `3 ∤ X` and `X + Y` odd. The solutions `(X, 0, X ^ 2)` show that `Y > 0` is
needed. The other three hypotheses are what the descent preserves; they are all that the
application needs, and no claim is made here about solutions violating them.

The induction is on `W`. Writing `W - X ^ 2 = 2 * m` and `W + X ^ 2 = 2 * n`, the coprime
numbers `m`, `n` have product `108 * (Y / 2) ^ 4`, so the factors `4` and `27` each go to one of
them. Two of the four cases die modulo `4` and modulo `3`; one needs a second factorisation and
dies modulo `16`; the last gives `p ^ 4 = 108 * q ^ 4 + X ^ 2`, and a second factorisation
gives `k ^ 4 + 27 * h ^ 4 = p ^ 2` with `p < W`. -/
theorem pow_four_add_ne_sq (W : ℕ) : ∀ X Y : ℕ, 0 < Y → X.Coprime Y → ¬3 ∣ X → Odd (X + Y) →
    X ^ 4 + 27 * Y ^ 4 ≠ W ^ 2 := by
  induction W using Nat.strong_induction_on with
  | _ W ih =>
  intro X Y hY hXY h3 hpar heq
  rw [Nat.odd_iff] at hpar
  -- `X` is odd and `Y` is even: otherwise `W ^ 2` is `3` modulo `4`.
  have hX2 : X % 2 = 1 := by
    by_contra hX
    have h1 := sq_mod_four W
    have h2 := pow_four_mod_four_of_even (n := X) (by omega)
    have h3 := pow_four_mod_sixteen_of_odd (n := Y) (by omega)
    omega
  obtain ⟨y, rfl⟩ : ∃ y, Y = 2 * y := ⟨Y / 2, by omega⟩
  have hy : 0 < y := by omega
  have heq' : X ^ 4 + 27 * (16 * y ^ 4) = W ^ 2 := by rw [← heq]; ring
  have hXsq : X ^ 2 % 2 = 1 := by rw [sq_mod_two]; exact hX2
  have hW2 : W % 2 = 1 := by
    have h1 := sq_mod_two W
    have h2 := pow_four_mod_two X
    omega
  have hlt : X ^ 2 < W := by
    by_contra hle
    have h1 : W ^ 2 ≤ (X ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (X ^ 2) ^ 2 = X ^ 4 := by ring
    have h4 : 0 < y ^ 4 := by positivity
    omega
  -- `W - X ^ 2 = 2 * m` and `W + X ^ 2 = 2 * (m + X ^ 2)`, with product `27 * Y ^ 4`.
  obtain ⟨m, hm⟩ : ∃ m, W = X ^ 2 + 2 * m := ⟨(W - X ^ 2) / 2, by omega⟩
  have hm0 : 0 < m := by omega
  have hmn : m * (m + X ^ 2) = 108 * y ^ 4 := by
    have h1 : W ^ 2 = X ^ 4 + 4 * (m * (m + X ^ 2)) := by rw [hm]; ring
    omega
  have hmX : m.Coprime X := by
    refine Nat.coprime_of_dvd' fun ℓ hℓ hℓm hℓX => ?_
    have hℓW : ℓ ∣ W := by
      rw [hm]
      exact dvd_add (dvd_pow hℓX two_ne_zero) (hℓm.mul_left 2)
    have h27 : ℓ ∣ 27 * (2 * y) ^ 4 :=
      (Nat.dvd_add_right (dvd_pow hℓX four_ne_zero)).mp (heq ▸ dvd_pow hℓW two_ne_zero)
    rcases hℓ.dvd_mul.mp h27 with h | h
    · have h' : ℓ ∣ 3 := hℓ.dvd_of_dvd_pow (show ℓ ∣ 3 ^ 3 from h)
      have : ℓ = 3 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp h'
      subst this
      exact absurd hℓX h3
    · exact (Nat.eq_one_of_dvd_coprimes hXY hℓX (hℓ.dvd_of_dvd_pow h)).dvd
  have hcop : m.Coprime (m + X ^ 2) := Nat.coprime_self_add_right.mpr (hmX.pow_right 2)
  have hnX : (m + X ^ 2).Coprime X :=
    Nat.Coprime.coprime_dvd_right (dvd_pow_self X two_ne_zero)
      (Nat.coprime_add_self_left.mpr (hmX.pow_right 2))
  have hsplit := exists_of_mul_eq_hundredeight hcop hmn
  clear heq heq' hmn
  obtain ⟨p, q, ⟨hq, hp⟩ | ⟨hq, hp⟩ | ⟨hq, hp⟩ | ⟨hq, hp⟩⟩ := hsplit
  · -- `m = q ^ 4` is `3` modulo `4`.
    have h1 := pow_four_mod_four q
    have h2 := sq_mod_four_of_odd hX2
    omega
  · -- `m = 4 * q ^ 4` is `2` modulo `3`.
    have h1 := pow_four_mod_three q
    have h2 := sq_mod_three_of_not_dvd h3
    omega
  · -- `4 * p ^ 4 = 27 * q ^ 4 + X ^ 2`: a second factorisation, then a contradiction modulo `16`.
    have hlt2 : X < 2 * p ^ 2 := by
      by_contra hle
      have h1 : (2 * p ^ 2) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (2 * p ^ 2) ^ 2 = 4 * p ^ 4 := by ring
      omega
    obtain ⟨f, hf⟩ : ∃ f, 2 * p ^ 2 = X + f := ⟨2 * p ^ 2 - X, by omega⟩
    have hfg : f * (f + 2 * X) = 27 * q ^ 4 := by
      have h1 : (2 * p ^ 2) ^ 2 = 4 * p ^ 4 := by ring
      rw [hf] at h1
      have h2 : (X + f) ^ 2 = X ^ 2 + f * (f + 2 * X) := by ring
      omega
    have hf2 : f % 2 = 1 := by omega
    have hpX : p.Coprime X :=
      Nat.Coprime.coprime_dvd_left (by rw [hp]; exact (dvd_pow_self p four_ne_zero).mul_left 4) hnX
    have hfX : f.Coprime X := by
      refine Nat.coprime_of_dvd' fun ℓ hℓ hℓf hℓX => ?_
      have h1 : ℓ ∣ 2 * p ^ 2 := by rw [hf]; exact dvd_add hℓX hℓf
      rcases hℓ.dvd_mul.mp h1 with h | h
      · have : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h
        subst this
        omega
      · exact (Nat.eq_one_of_dvd_coprimes hpX (hℓ.dvd_of_dvd_pow h) hℓX).dvd
    have hf2' : f.Coprime 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
    have hfg' : f.Coprime (f + 2 * X) :=
      Nat.coprime_self_add_right.mpr (Nat.Coprime.mul_right hf2' hfX)
    obtain ⟨h, k, -, -, hcase⟩ := exists_of_mul_eq_twentyseven hfg' hfg
    have h1 := pow_four_mod_two k
    have h2 := pow_four_mod_two h
    have h4 := sq_mod_four p
    rcases hcase with ⟨hf', hg'⟩ | ⟨hf', hg'⟩
    · have h5 := pow_four_mod_sixteen_of_odd (n := k) (by omega)
      have h6 := pow_four_mod_sixteen_of_odd (n := h) (by omega)
      omega
    · have h5 := pow_four_mod_sixteen_of_odd (n := k) (by omega)
      have h6 := pow_four_mod_sixteen_of_odd (n := h) (by omega)
      omega
  · -- `p ^ 4 = 108 * q ^ 4 + X ^ 2`: a second factorisation gives a smaller solution.
    have hq0 : 0 < q ^ 4 := by omega
    have hp2 : p % 2 = 1 := by
      have := pow_four_mod_two p
      omega
    have hpsq : p ^ 2 % 2 = 1 := by rw [sq_mod_two]; exact hp2
    have hlt2 : X < p ^ 2 := by
      by_contra hle
      have h1 : (p ^ 2) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (p ^ 2) ^ 2 = p ^ 4 := by ring
      omega
    obtain ⟨f, hf⟩ : ∃ f, p ^ 2 = X + 2 * f := ⟨(p ^ 2 - X) / 2, by omega⟩
    have hfg : f * (f + X) = 27 * q ^ 4 := by
      have h1 : (p ^ 2) ^ 2 = p ^ 4 := by ring
      rw [hf] at h1
      have h2 : (X + 2 * f) ^ 2 = X ^ 2 + 4 * (f * (f + X)) := by ring
      omega
    have hpX : p.Coprime X :=
      Nat.Coprime.coprime_dvd_left (by rw [hp]; exact dvd_pow_self p four_ne_zero) hnX
    have hfX : f.Coprime X := by
      refine Nat.coprime_of_dvd' fun ℓ hℓ hℓf hℓX => ?_
      have h1 : ℓ ∣ p ^ 2 := by rw [hf]; exact dvd_add hℓX (hℓf.mul_left 2)
      exact (Nat.eq_one_of_dvd_coprimes hpX (hℓ.dvd_of_dvd_pow h1) hℓX).dvd
    have hfg' : f.Coprime (f + X) := Nat.coprime_self_add_right.mpr hfX
    obtain ⟨h, k, hkh, h3k, hcase⟩ := exists_of_mul_eq_twentyseven hfg' hfg
    have hsum : k ^ 4 + 27 * h ^ 4 = p ^ 2 := by
      rcases hcase with ⟨hf', hg'⟩ | ⟨hf', hg'⟩ <;> omega
    have hh0 : 0 < h := by
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · exfalso
        have h0 : f * (f + X) = 0 := by
          rcases hcase with ⟨hf', hg'⟩ | ⟨hf', hg'⟩
          · rw [hf']; simp
          · rw [hg']; simp
        omega
      · exact hpos
    have hpW : p < W := by
      have := Nat.le_self_pow four_ne_zero p
      omega
    have hodd : Odd (k + h) := by
      rw [Nat.odd_iff]
      have h1 := pow_four_mod_two k
      have h2 := pow_four_mod_two h
      omega
    exact ih p hpW k h hh0 hkh h3k hodd hsum

/-! ### The case of odd `A` -/

/-- If `a` and `b` are coprime and `3 ∤ a`, then `a` is coprime to `3 * b ^ 2 + a ^ 2`. -/
theorem coprime_three_mul_sq_add_sq {a b : ℕ} (hab : a.Coprime b) (h3 : ¬3 ∣ a) :
    a.Coprime (3 * b ^ 2 + a ^ 2) := by
  refine Nat.coprime_of_dvd' fun ℓ hℓ hℓa hℓs => ?_
  have h1 : ℓ ∣ 3 * b ^ 2 := (Nat.dvd_add_left (dvd_pow hℓa two_ne_zero)).mp hℓs
  rcases hℓ.dvd_mul.mp h1 with h | h
  · have : ℓ = 3 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp h
    subst this
    exact absurd hℓa h3
  · exact (Nat.eq_one_of_dvd_coprimes hab hℓa (hℓ.dvd_of_dvd_pow h)).dvd

/-- The two-descent step: with `3 ∣ σ`, the numbers `σ * (σ ^ 2 + 3 * τ ^ 2)` and
`τ * (3 * σ ^ 2 + τ ^ 2)` are not both squares. -/
theorem not_sq_of_three_dvd {σ τ P Q : ℕ} (hσ : 0 < σ) (hcop : σ.Coprime τ)
    (hpar : Odd (σ + τ)) (h3 : 3 ∣ σ) (hP : σ * (σ ^ 2 + 3 * τ ^ 2) = P ^ 2)
    (hQ : τ * (3 * σ ^ 2 + τ ^ 2) = Q ^ 2) : False := by
  obtain ⟨ρ, hρ⟩ := h3
  have h3τ : ¬3 ∣ τ := fun h =>
    absurd (Nat.eq_one_of_dvd_coprimes hcop ⟨ρ, hρ⟩ h) (by norm_num)
  -- `τ` and `3 * σ ^ 2 + τ ^ 2` are coprime with square product.
  obtain ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ :=
    exists_eq_pow_of_coprime (coprime_three_mul_sq_add_sq hcop.symm h3τ) hQ
  -- `P = 3 * P'` and `ρ * (3 * ρ ^ 2 + τ ^ 2) = P' ^ 2`, again a coprime product.
  have h3P : 3 ∣ P := Nat.prime_three.dvd_of_dvd_pow
    (show 3 ∣ P ^ 2 by rw [← hP, hρ]; exact (dvd_mul_right 3 ρ).mul_right _)
  obtain ⟨P', rfl⟩ := h3P
  have hP' : ρ * (3 * ρ ^ 2 + τ ^ 2) = P' ^ 2 := by
    have h1 : 3 * ρ * ((3 * ρ) ^ 2 + 3 * τ ^ 2) = 9 * (ρ * (3 * ρ ^ 2 + τ ^ 2)) := by ring
    have h2 : (3 * P') ^ 2 = 9 * P' ^ 2 := by ring
    rw [hρ, h1, h2] at hP
    omega
  have hρτ : ρ.Coprime τ := Nat.Coprime.coprime_dvd_left ⟨3, by rw [hρ, mul_comm]⟩ hcop
  have hc2 : ρ.Coprime (3 * ρ ^ 2 + τ ^ 2) := by
    refine Nat.coprime_of_dvd' fun ℓ hℓ hℓρ hℓs => ?_
    have h1 : ℓ ∣ τ ^ 2 :=
      (Nat.dvd_add_right ((dvd_pow hℓρ two_ne_zero).mul_left 3)).mp hℓs
    exact (Nat.eq_one_of_dvd_coprimes hρτ hℓρ (hℓ.dvd_of_dvd_pow h1)).dvd
  obtain ⟨⟨r, hr⟩, -⟩ := exists_eq_pow_of_coprime hc2 hP'
  -- So `t ^ 4 + 27 * r ^ 4 = u ^ 2`.
  have heq : t ^ 4 + 27 * r ^ 4 = u ^ 2 := by
    rw [← hu, hρ, hr, ht]
    ring
  refine pow_four_add_ne_sq u t r ?_ ?_ ?_ ?_ heq
  · rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at hr
      omega
    · exact h
  · have h1 : (t ^ 2).Coprime (r ^ 2) := by
      rw [← ht, ← hr]
      exact hρτ.symm
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self t two_ne_zero)
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self r two_ne_zero) h1)
  · intro h
    exact h3τ (by rw [ht]; exact dvd_pow h two_ne_zero)
  · rw [Nat.odd_iff] at hpar ⊢
    have h1 := sq_mod_two t
    have h2 := sq_mod_two r
    rw [hρ, hr, ht] at hpar
    omega

/-- No coprime positive `B`, `C` have `C ^ 4 - B ^ 4` an odd cube. Positivity of `B` is needed:
`1 ^ 3 + 0 ^ 4 = 1 ^ 4`. -/
theorem ne_of_odd {A B C : ℕ} (hB : 0 < B) (hBC : B.Coprime C) (hA : Odd A) :
    A ^ 3 + B ^ 4 ≠ C ^ 4 := by
  intro h
  have hA0 : 0 < A := hA.pos
  have hBC' : B < C := by
    have h1 : B ^ 4 < C ^ 4 := by
      have : 0 < A ^ 3 := by positivity
      omega
    exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h1
  -- `C ^ 2 - B ^ 2 = D` and `C ^ 2 + B ^ 2 = D + 2 * B ^ 2` are coprime with product `A ^ 3`.
  obtain ⟨D, hD⟩ : ∃ D, C ^ 2 = B ^ 2 + D :=
    ⟨C ^ 2 - B ^ 2, by have := Nat.pow_le_pow_left hBC'.le 2; omega⟩
  have hfac : D * (D + 2 * B ^ 2) = A ^ 3 := by
    have h1 : C ^ 4 = (C ^ 2) ^ 2 := by ring
    have h2 : (B ^ 2 + D) ^ 2 = B ^ 4 + D * (D + 2 * B ^ 2) := by ring
    rw [hD, h2] at h1
    omega
  obtain ⟨hDo, hEo⟩ := Nat.odd_mul.mp (hfac ▸ hA.pow)
  have hD2 : D % 2 = 1 := Nat.odd_iff.mp hDo
  have hc : D.Coprime (D + 2 * B ^ 2) := by
    rw [Nat.coprime_self_add_right]
    refine Nat.coprime_of_dvd' fun ℓ hℓ hℓD hℓB => ?_
    rcases hℓ.dvd_mul.mp hℓB with h | h
    · have : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h
      subst this
      omega
    · have hB' : ℓ ∣ B := hℓ.dvd_of_dvd_pow h
      have hC' : ℓ ∣ C := hℓ.dvd_of_dvd_pow
        (show ℓ ∣ C ^ 2 by rw [hD]; exact dvd_add (dvd_pow hB' two_ne_zero) hℓD)
      exact (Nat.eq_one_of_dvd_coprimes hBC hB' hC').dvd
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩⟩ := exists_eq_pow_of_coprime hc hfac
  have hd2 : d % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_pow_iff three_ne_zero).mp (hd ▸ hDo))
  have he2 : e % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_pow_iff three_ne_zero).mp (he ▸ hEo))
  have hde : d < e := by
    have h1 : d ^ 3 < e ^ 3 := by
      rw [← hd, ← he]
      have : 0 < B ^ 2 := by positivity
      omega
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h1
  have hdecop : d.Coprime e := by
    have h1 : (d ^ 3).Coprime (e ^ 3) := by
      rw [← hd, ← he]
      exact hc
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self d three_ne_zero)
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self e three_ne_zero) h1)
  -- `e = σ + τ`, `d = σ - τ`.
  obtain ⟨τ, hτ⟩ : ∃ τ, e = d + 2 * τ := ⟨(e - d) / 2, by omega⟩
  have hτ0 : 0 < τ := by omega
  have hC : (d + τ) * ((d + τ) ^ 2 + 3 * τ ^ 2) = C ^ 2 := by
    have h1 : (d + 2 * τ) ^ 3 + d ^ 3 = 2 * ((d + τ) * ((d + τ) ^ 2 + 3 * τ ^ 2)) := by ring
    rw [← hτ, ← he, ← hd] at h1
    omega
  have hB' : τ * (3 * (d + τ) ^ 2 + τ ^ 2) = B ^ 2 := by
    have h1 : (d + 2 * τ) ^ 3 = d ^ 3 + 2 * (τ * (3 * (d + τ) ^ 2 + τ ^ 2)) := by ring
    rw [← hτ, ← he, ← hd] at h1
    omega
  have hcop : (d + τ).Coprime τ := by
    rw [Nat.coprime_add_self_left]
    refine Nat.coprime_of_dvd' fun ℓ hℓ hℓd hℓτ => ?_
    exact (Nat.eq_one_of_dvd_coprimes hdecop hℓd
      (by rw [hτ]; exact dvd_add hℓd (hℓτ.mul_left 2))).dvd
  have hpar : (d + τ + τ) % 2 = 1 := by omega
  have hσ0 : 0 < d + τ := by omega
  clear hfac hc hd he hdecop hde hτ hD hDo hEo hD2 hd2 he2 h hBC'
  generalize d + τ = σ at hC hB' hcop hpar hσ0
  by_cases h3σ : 3 ∣ σ
  · exact not_sq_of_three_dvd hσ0 hcop (Nat.odd_iff.mpr hpar) h3σ hC hB'
  by_cases h3τ : 3 ∣ τ
  · refine not_sq_of_three_dvd (P := B) (Q := C) hτ0 hcop.symm
      (Nat.odd_iff.mpr (by omega)) h3τ ?_ ?_
    · rw [← hB']
      ring
    · rw [← hC]
      ring
  -- Neither is divisible by `3`: both second factors are squares, and one is `3` modulo `4`.
  obtain ⟨-, ⟨s, hs⟩⟩ := exists_eq_pow_of_coprime
    (by rw [add_comm]; exact coprime_three_mul_sq_add_sq hcop h3σ) hC
  obtain ⟨-, ⟨u, hu⟩⟩ := exists_eq_pow_of_coprime (coprime_three_mul_sq_add_sq hcop.symm h3τ) hB'
  have hs4 := sq_mod_four s
  have hu4 := sq_mod_four u
  rcases Nat.mod_two_eq_zero_or_one σ with hσ2 | hσ2
  · have h1 := sq_mod_four_of_even hσ2
    have h2 := sq_mod_four_of_odd (n := τ) (by omega)
    omega
  · have h1 := sq_mod_four_of_odd hσ2
    have h2 := sq_mod_four_of_even (n := τ) (by omega)
    omega

/-! ### The case of even `A` -/

/-- No pairwise coprime positive `A`, `B`, `C` with `A` even have `A ^ 3 + B ^ 4 = C ^ 4`. -/
theorem ne_of_even {A B C : ℕ} (hA0 : 0 < A) (hAB : A.Coprime B) (hAC : A.Coprime C)
    (hBC : B.Coprime C) (hA : Even A) : A ^ 3 + B ^ 4 ≠ C ^ 4 := by
  intro h
  have hA2 : 2 ∣ A := even_iff_two_dvd.mp hA
  have hB2 : B % 2 = 1 := by
    by_contra hB
    exact absurd (Nat.eq_one_of_dvd_coprimes hAB hA2 (show 2 ∣ B by omega)) (by norm_num)
  have hC2 : C % 2 = 1 := by
    by_contra hC
    exact absurd (Nat.eq_one_of_dvd_coprimes hAC hA2 (show 2 ∣ C by omega)) (by norm_num)
  have hBC' : B < C := by
    have h1 : B ^ 4 < C ^ 4 := by
      have : 0 < A ^ 3 := by positivity
      omega
    exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h1
  -- `C = n + m`, `B = n - m` with `n = B + m`.
  obtain ⟨m, hm⟩ : ∃ m, C = B + 2 * m := ⟨(C - B) / 2, by omega⟩
  have hm0 : 0 < m := by omega
  obtain ⟨A', rfl⟩ := hA2
  have hfac : (m * (B + m)) * (m ^ 2 + (B + m) ^ 2) = A' ^ 3 := by
    have h1 : (B + 2 * m) ^ 4 = B ^ 4 + 8 * ((m * (B + m)) * (m ^ 2 + (B + m) ^ 2)) := by ring
    have h2 : (2 * A') ^ 3 = 8 * A' ^ 3 := by ring
    rw [hm, h1, h2] at h
    omega
  have hmB : m.Coprime B := by
    refine Nat.coprime_of_dvd' fun ℓ hℓ hℓm hℓB => ?_
    exact (Nat.eq_one_of_dvd_coprimes hBC hℓB
      (by rw [hm]; exact dvd_add hℓB (hℓm.mul_left 2))).dvd
  have hmn : m.Coprime (B + m) := Nat.coprime_add_self_right.mpr hmB
  have hc : (m * (B + m)).Coprime (m ^ 2 + (B + m) ^ 2) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.coprime_of_dvd' fun ℓ hℓ hℓm hℓs => ?_
      have h1 : ℓ ∣ (B + m) ^ 2 := (Nat.dvd_add_right (dvd_pow hℓm two_ne_zero)).mp hℓs
      exact (Nat.eq_one_of_dvd_coprimes hmn hℓm (hℓ.dvd_of_dvd_pow h1)).dvd
    · refine Nat.coprime_of_dvd' fun ℓ hℓ hℓn hℓs => ?_
      have h1 : ℓ ∣ m ^ 2 := (Nat.dvd_add_left (dvd_pow hℓn two_ne_zero)).mp hℓs
      exact (Nat.eq_one_of_dvd_coprimes hmn (hℓ.dvd_of_dvd_pow h1) hℓn).dvd
  -- All of `m`, `B + m`, `m ^ 2 + (B + m) ^ 2` are cubes.
  obtain ⟨⟨v, hv⟩, ⟨c, hc'⟩⟩ := exists_eq_pow_of_coprime hc hfac
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_eq_pow_of_coprime hmn hv
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
    omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
    omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : 0 < m ^ 2 := by positivity
    simp at hc'
    omega
  refine fermatLastTheoremThree (a ^ 2) (b ^ 2) c (pow_ne_zero 2 ha0) (pow_ne_zero 2 hb0) hc0 ?_
  rw [← hc', hb, ha]
  ring

end Quartic344

/-! ### The theorems -/

/-- **There is no primitive solution of signature `(3, 4; 4)`**: `A ^ 3 + B ^ 4 = C ^ 4` has no
solution in positive pairwise coprime integers. -/
theorem not_isPrimitiveSolution_three_four_four (A B C : ℕ) :
    ¬IsPrimitiveSolution 3 4 4 A B C := by
  intro h
  rcases Nat.even_or_odd A with hA | hA
  · exact Quartic344.ne_of_even h.A_pos h.coprime_AB h.coprime_AC h.coprime_BC hA h.eq
  · exact Quartic344.ne_of_odd h.B_pos h.coprime_BC hA h.eq

/-- **There is no primitive solution of signature `(4, 3; 4)`**: `A ^ 4 + B ^ 3 = C ^ 4` has no
solution in positive pairwise coprime integers. -/
theorem not_isPrimitiveSolution_four_three_four (A B C : ℕ) :
    ¬IsPrimitiveSolution 4 3 4 A B C :=
  fun h => not_isPrimitiveSolution_three_four_four B A C h.symm

/-! ### Sanity checks -/

/-- Coprimality is needed: `2000 ^ 3 + 100 ^ 4 = 300 ^ 4`. -/
example : 2000 ^ 3 + 100 ^ 4 = 300 ^ 4 ∧ 0 < 2000 ∧ 0 < 100 ∧ 0 < 300 ∧
    ¬Nat.Coprime 100 300 := by
  decide

/-- Positivity of `B` is needed as well: `1 ^ 3 + 0 ^ 4 = 1 ^ 4` with `1`, `0`, `1` pairwise
coprime. -/
example : 1 ^ 3 + 0 ^ 4 = 1 ^ 4 ∧ Nat.Coprime 1 0 ∧ Nat.Coprime 1 1 ∧ Nat.Coprime 0 1 := by
  decide

/-- The theorem is about exponents `(3, 4; 4)` exactly. With a square on the right the same
bases are allowed: `2 ^ 3 + 1 ^ 4 = 3 ^ 2` is a primitive solution of signature `(3, 4; 2)`. -/
example : IsPrimitiveSolution 3 4 2 2 1 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The descent lemma must allow, and does allow, the solutions with `Y = 0`. -/
example (X : ℕ) : X ^ 4 + 27 * 0 ^ 4 = (X ^ 2) ^ 2 := by ring

/-- The companion quartic `X ^ 4 + 3 * Y ^ 4 = Z ^ 2`, which the same two-descent produces and
which is *not* used, does have solutions with `Y > 0`: the coefficient `27` matters. -/
example : 1 ^ 4 + 3 * 2 ^ 4 = 7 ^ 2 ∧ Nat.Coprime 1 2 ∧ ¬3 ∣ 1 ∧ Odd (1 + 2) := by
  decide

/-- The equation `x ^ 3 + y ^ 3 = 2 * z ^ 3`, which the textbook route to the odd case goes
through, has the solutions `x = y = z`. The route taken here does not use that equation. -/
example (x : ℕ) : x ^ 3 + x ^ 3 = 2 * x ^ 3 := by ring

end GenFermat

end
