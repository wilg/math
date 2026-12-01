/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeArith
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.IrreducibleOfUnramified
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Polynomial.Cyclotomic.SqrtFive
import Mathlib.Tactic

/-!
# `X ^ 2 - A_r` is irreducible over `ℚ(ζ_r)`

Nothing here proves any case of `GenFermat.Conjecture`.

The mechanism: `5` is unramified in `ℚ(ζ_m)` when `5 ∤ m` (the different of a cyclotomic
extension contains its level), so the fifth cyclotomic polynomial stays irreducible over
`ℚ(ζ_m)`; but over any field containing a square root of `5` it factors into two quadratics.
Hence `5` is not a square in `ℚ(ζ_m)`. Since `A_r = (2 ^ (r - 1) * 5 ^ ((r - 1) / 2)) ^ 2 * 5`
for odd `r`, `A_r` is not a square either, and `X ^ 2 - A_r` is irreducible.

## Results

* `GenFermat.Bridge.not_exists_sq_eq_five_cyclotomic`: for `5 ∤ m`, no element of `ℚ(ζ_m)` squares
  to `5`.
* `GenFermat.Bridge.irreducible_X_sq_sub_Ar_cyclotomic`: for `r` odd with `5 ∤ r`, the polynomial
  `X ^ 2 - A_r` is irreducible over `CyclotomicField r ℚ`. The skeleton's C05 is this at a prime
  `r ≥ 7`.
* `GenFermat.Bridge.C05_irreducible_global'`: C05 in the skeleton's hypotheses, with `Kg r`
  unfolded to `CyclotomicField r ℚ`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Polynomial
open scoped NumberField

/-- **`√5 ∉ ℚ(ζ_m)` for `5 ∤ m`.** No element of the `m`-th cyclotomic field squares to `5`.
Proof: every prime of `ℚ(ζ_m)` above `5` is unramified (it does not contain the level `m`), so
`Φ_5` is irreducible over `ℚ(ζ_m)` (Tau Ceti,
`IsCyclotomicExtension.irreducible_cyclotomic_of_unramified`), while it is reducible over any
field containing a square root of `5` (Tau Ceti,
`Polynomial.not_irreducible_cyclotomic_five_of_sq_eq_five`). -/
theorem not_exists_sq_eq_five_cyclotomic (m : ℕ) [NeZero m] (h5 : ¬ 5 ∣ m) :
    ¬ ∃ x : CyclotomicField m ℚ, x ^ 2 = 5 := by
  intro hx
  set K := CyclotomicField m ℚ
  have : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have : IsCyclotomicExtension {m} ℚ K := CyclotomicField.isCyclotomicExtension m ℚ
  have hur : ∀ (𝔮 : Ideal (𝓞 K)) [𝔮.IsPrime] [𝔮.LiesOver (Ideal.span {((5 : ℕ) : ℤ)})],
      Algebra.IsUnramifiedAt ℤ 𝔮 := by
    intro 𝔮 _ _
    refine Ideal.isUnramifiedAt_int_of_isCyclotomicExtension (K := ℚ) (m := m) 𝔮 ?_
    intro hm
    have hmZ : ((m : ℤ) : 𝓞 K) ∈ 𝔮 := by simpa using hm
    have hmem : (m : ℤ) ∈ 𝔮.under ℤ := Ideal.mem_comap.mpr (by simpa using hmZ)
    rw [← Ideal.over_def 𝔮 (Ideal.span {((5 : ℕ) : ℤ)}), Ideal.mem_span_singleton] at hmem
    exact h5 (by exact_mod_cast hmem)
  have hirr := IsCyclotomicExtension.irreducible_cyclotomic_of_unramified K 5 Nat.prime_five hur
  exact Polynomial.not_irreducible_cyclotomic_five_of_sq_eq_five hx hirr

/-- `A_r = (2 ^ (r - 1) * 5 ^ ((r - 1) / 2)) ^ 2 * 5` for odd `r`. -/
theorem Ar_eq_sq_mul_five {r : ℕ} (hr : Odd r) :
    Ar r = (2 ^ (r - 1) * 5 ^ ((r - 1) / 2)) ^ 2 * 5 := by
  obtain ⟨k, rfl⟩ := hr
  have h1 : 2 * k + 1 - 1 = 2 * k := by omega
  have h2 : 2 * k / 2 = k := by omega
  rw [Ar, h1, h2, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring

/-- **C05, general form.** For `r` odd with `5 ∤ r`, `X ^ 2 - A_r` is irreducible over the
`r`-th cyclotomic field `CyclotomicField r ℚ`. -/
theorem irreducible_X_sq_sub_Ar_cyclotomic (r : ℕ) [NeZero r] (hodd : Odd r) (h5 : ¬ 5 ∣ r) :
    Irreducible (X ^ 2 - C ((Ar r : ℤ) : CyclotomicField r ℚ) : (CyclotomicField r ℚ)[X]) := by
  set K := CyclotomicField r ℚ
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two ?_
  intro b hb
  set c : K := ((2 : K) ^ (r - 1) * 5 ^ ((r - 1) / 2))
  have hc : c ≠ 0 := by
    simp only [c]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by norm_num))
  have hA : ((Ar r : ℤ) : K) = c ^ 2 * 5 := by
    rw [Ar_eq_sq_mul_five hodd]; push_cast; rfl
  refine not_exists_sq_eq_five_cyclotomic r h5 ⟨b / c, ?_⟩
  rw [div_pow, hb, hA]
  field_simp

/-- **C05 in the skeleton's hypotheses.** For a prime `r ≥ 7`, `X ^ 2 - A_r` is irreducible over
`CyclotomicField r ℚ` (the skeleton's `Kg r`). -/
theorem C05_irreducible_global' (r : ℕ) [NeZero r] [Fact r.Prime] (h7 : 7 ≤ r) :
    Irreducible (X ^ 2 - C ((Ar r : ℤ) : CyclotomicField r ℚ) : (CyclotomicField r ℚ)[X]) := by
  have hp : r.Prime := Fact.out
  refine irreducible_X_sq_sub_Ar_cyclotomic r (hp.odd_of_ne_two (by omega)) ?_
  intro h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h
  omega

end GenFermat.Bridge
