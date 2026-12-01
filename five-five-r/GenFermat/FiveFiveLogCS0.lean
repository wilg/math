/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstruct
import Mathlib.Tactic

/-!
# Absence of `r`-torsion in `J(ℚ_r)`

skeleton the logarithm specification, section 3;

Every proof in this file is complete. Nothing here proves any case of `GenFermat.Conjecture` or constructs `LogData`.

* `dvd_neg_one_pow_mul_choose_pred`: for a prime `r` and `k < r`,
  `(-1) ^ k * C(r - 1, k) ≡ 1 (mod r)` in `ℤ`.
* `one_sub_pow_eq_sum`: binomial expansion `(1 - T) ^ n = ∑_{k=0}^n (-1)^k C(n, k) T^k` in any
  ring.
* `LOGs0_torsion_proved`: the statement `LOGs0_torsion` of the logarithm specification,
  word for word, with no extra hypothesis. An `r`-torsion class of `J(ℚ_r)` maps under `bcQ` to an
  `r`-torsion class `x` of `J(K_λ)`; on `r`-torsion `(1 - T) ^ (r - 1)` agrees with
  `∑_{k < r} T ^ k = 0` (`sum_TL`), so `(1 - T) ^ (r - 1) x = 0`, whence `x = 0` by C04 and
  `D = 0` by LOG-p1.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

/-- For a prime `r` and `k < r`, `(-1) ^ k * C(r - 1, k) ≡ 1 (mod r)` in `ℤ`. -/
theorem dvd_neg_one_pow_mul_choose_pred {r : ℕ} (hr : r.Prime) {k : ℕ} (hk : k < r) :
    (r : ℤ) ∣ (-1 : ℤ) ^ k * ((r - 1).choose k : ℤ) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (r : ℤ) ∣ (-1 : ℤ) ^ k * ((r - 1).choose k : ℤ) - 1 := ih (by omega)
    have hchoose : r.choose (k + 1) = (r - 1).choose k + (r - 1).choose (k + 1) := by
      have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr.pos
      simpa [hr1] using Nat.choose_succ_succ (r - 1) k
    have hdvd : (r : ℤ) ∣ ((r - 1).choose k : ℤ) + ((r - 1).choose (k + 1) : ℤ) := by
      have hnat : r ∣ r.choose (k + 1) := hr.dvd_choose_self (by omega) hk
      exact_mod_cast hchoose ▸ hnat
    have heq : (-1 : ℤ) ^ (k + 1) * ((r - 1).choose (k + 1) : ℤ) - 1 =
        ((-1 : ℤ) ^ k * ((r - 1).choose k : ℤ) - 1) -
          (-1 : ℤ) ^ k * (((r - 1).choose k : ℤ) + ((r - 1).choose (k + 1) : ℤ)) := by
      rw [pow_succ]
      ring
    rw [heq]
    exact dvd_sub h1 (dvd_mul_of_dvd_right hdvd _)

/-- Binomial expansion of `(1 - T) ^ n` in any ring `R`. -/
theorem one_sub_pow_eq_sum {R : Type*} [Ring R] (T : R) (n : ℕ) :
    (1 - T) ^ n = ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • T ^ k := by
  rw [sub_eq_add_neg, add_comm, (Commute.one_right (-T)).add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← neg_one_mul T, (Commute.neg_one_left T).mul_pow, mul_assoc,
    ← (Nat.cast_commute (n.choose k) (T ^ k)).eq, ← mul_assoc, zsmul_eq_mul]
  congr 1
  push_cast
  rfl

section Construct

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **LOG-s0 (kind: assembly, algebra, given LOG-p1 and C04).** `J(ℚ_r)` has no `r`-torsion.
Word for word the statement `LOGs0_torsion` of the logarithm specification. -/
theorem LOGs0_torsion_proved (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0)
    (hp1 : Function.Injective (bcQ r A))
    (hT : ∀ (ζ : Kl r) (hζ : ζ ^ r = 1), ζ ≠ 1 → ∀ D : J (Kl r) r (A : Kl r),
      J.lam ζ hζ D = 0 → D = 0)
    (D : J ℚ_[r] r (A : ℚ_[r])) (hD : (r : ℤ) • D = 0) : D = 0 := by
  set x : J (Kl r) r (A : Kl r) := bcQ r A D
  have hx_tor : (r : ℤ) • x = 0 := by
    rw [← map_zsmul, hD, map_zero]
  set T : AddMonoid.End (J (Kl r) r (A : Kl r)) := TL r A
  have hTk_tor : ∀ (k : ℕ) {c : ℤ}, (r : ℤ) ∣ c → c • ((T ^ k) x) = 0 := by
    rintro k c ⟨d, rfl⟩
    rw [mul_comm, mul_smul, ← map_zsmul, hx_tor, map_zero, smul_zero]
  have hsum0 : (∑ k ∈ range r, T ^ k) x = 0 := by
    rw [sum_TL r hA0]
    rfl
  let ev : AddMonoid.End (J (Kl r) r (A : Kl r)) →+ J (Kl r) r (A : Kl r) :=
    AddMonoidHom.mk' (fun f => f x) fun _ _ => rfl
  have hpow0 : ((1 - T) ^ (r - 1)) x = 0 := by
    have hr1 : r - 1 + 1 = r := by omega
    have hdiff : ev ((1 - T) ^ (r - 1) - ∑ k ∈ range r, T ^ k) = 0 := by
      rw [one_sub_pow_eq_sum T (r - 1), hr1, ← sum_sub_distrib, map_sum]
      refine sum_eq_zero fun k hk => ?_
      change ((-1 : ℤ) ^ k * ((r - 1).choose k : ℤ)) • ((T ^ k) x) - (T ^ k) x = 0
      have he : ((-1 : ℤ) ^ k * ((r - 1).choose k : ℤ)) • ((T ^ k) x) - (T ^ k) x =
          ((-1 : ℤ) ^ k * ((r - 1).choose k : ℤ) - 1) • ((T ^ k) x) := by
        rw [sub_smul, one_smul]
      rw [he]
      exact hTk_tor k (dvd_neg_one_pow_mul_choose_pred Fact.out (mem_range.1 hk))
    rw [map_sub] at hdiff
    exact (sub_eq_zero.1 hdiff).trans hsum0
  have hLinj : ∀ y : J (Kl r) r (A : Kl r), (1 - T) y = 0 → y = 0 := by
    intro y hy
    change J.lam (zetaL r) (zetaL_prim r).pow_eq_one y = 0 at hy
    exact hT (zetaL r) (zetaL_prim r).pow_eq_one ((zetaL_prim r).ne_one (by omega)) y hy
  have hpow_inj : ∀ (m : ℕ) (y : J (Kl r) r (A : Kl r)), ((1 - T) ^ m) y = 0 → y = 0 := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rwa [pow_zero, AddMonoid.End.one_apply] at hy
    | succ m ih =>
      intro y hy
      rw [pow_succ] at hy
      change ((1 - T) ^ m) ((1 - T) y) = 0 at hy
      exact hLinj y (ih ((1 - T) y) hy)
  have hx0 : bcQ r A D = 0 := hpow_inj (r - 1) x hpow0
  exact hp1 (hx0.trans (map_zero (bcQ r A)).symm)

end Construct

end GenFermat.Bridge

end
