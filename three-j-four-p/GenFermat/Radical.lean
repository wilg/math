/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Reductions
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic

/-!
# Radicals and sizes in a solution

Two elementary facts used by every abc-type argument about `A ^ p + B ^ q = C ^ r`.

* `GenFermat.radical_pow_mul_pow_mul_pow_le`: the radical of `A ^ p * B ^ q * C ^ r` is at most
  `A * B * C`.
* `GenFermat.mul_mul_pow_le_pow_of_eq`: `(A * B * C) ^ (p q r) ≤ (C ^ r) ^ (q r + r p + p q)`. In real
  terms, `A B C ≤ (C ^ r) ^ (1/p + 1/q + 1/r)`.
-/

@[expose] public section

open UniqueFactorizationMonoid

namespace GenFermat

/-- The radical of `A ^ x * B ^ y * C ^ z` is at most `A * B * C`. -/
theorem radical_pow_mul_pow_mul_pow_le {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    radical (A ^ x * B ^ y * C ^ z) ≤ A * B * C := by
  have hA' : A ≠ 0 := hA.ne'
  have hB' : B ≠ 0 := hB.ne'
  have hC' : C ≠ 0 := hC.ne'
  have hfac : (A ^ x * B ^ y * C ^ z).primeFactors = (A * B * C).primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero _ hA') (pow_ne_zero _ hB'))
        (pow_ne_zero _ hC'),
      Nat.primeFactors_mul (pow_ne_zero _ hA') (pow_ne_zero _ hB'),
      Nat.primeFactors_pow _ hx, Nat.primeFactors_pow _ hy, Nat.primeFactors_pow _ hz,
      Nat.primeFactors_mul (mul_ne_zero hA' hB') hC', Nat.primeFactors_mul hA' hB']
  rw [Nat.radical_eq_prod_primeFactors, hfac]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hA' hB') hC'))
    (Nat.prod_primeFactors_dvd _)

/-- In a solution of `A ^ p + B ^ q = C ^ r`, `(A * B * C) ^ (p * q * r)` is at most
`(C ^ r) ^ (q * r + r * p + p * q)`: each of `A ^ p`, `B ^ q`, `C ^ r` is at most `C ^ r`. -/
theorem mul_mul_pow_le_pow_of_eq {A B C p q r : ℕ} (h : A ^ p + B ^ q = C ^ r) :
    (A * B * C) ^ (p * q * r) ≤ (C ^ r) ^ (q * r + r * p + p * q) := by
  have hA : A ^ p ≤ C ^ r := h ▸ Nat.le_add_right _ _
  have hB : B ^ q ≤ C ^ r := h ▸ Nat.le_add_left _ _
  calc (A * B * C) ^ (p * q * r)
      = (A ^ p) ^ (q * r) * (B ^ q) ^ (r * p) * (C ^ r) ^ (p * q) := by ring
    _ ≤ (C ^ r) ^ (q * r) * (C ^ r) ^ (r * p) * (C ^ r) ^ (p * q) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hA _) (Nat.pow_le_pow_left hB _))
          le_rfl
    _ = (C ^ r) ^ (q * r + r * p + p * q) := by ring

end GenFermat

end
