/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.FLT.Basic

/-!
# The conjecture: statement

The conjecture:

> If `A ^ x + B ^ y = C ^ z`, where `A`, `B`, `C`, `x`, `y` and `z` are positive integers and
> `x`, `y` and `z` are all greater than `2`, then `A`, `B` and `C` must have a common prime factor.

This file is the trusted statement layer. Everything else in the project is checked against the
propositions defined here, so they are kept short enough to audit by eye.

## Main definitions

* `GenFermat.IsSolution A B C x y z`: positive integers with all exponents greater than `2` satisfying
  `A ^ x + B ^ y = C ^ z`.
* `GenFermat.HaveCommonPrimeFactor A B C`: some prime divides all three.
* `GenFermat.Conjecture`: every solution has a common prime factor.
* `GenFermat.IsCounterexample`: a solution with no common prime factor.

## Main results

* `GenFermat.conjecture_iff_unfolded`: the conjecture with every definition unfolded.
* `GenFermat.conjecture_iff_formalConjectures`: `GenFermat.Conjecture` is the corresponding statement of the `formal-conjectures` project, restated
  here verbatim so the two cannot drift apart silently.
* `GenFermat.conjecture_iff_not_isCounterexample`: the conjecture says there is no counterexample.
-/

@[expose] public section

namespace GenFermat

/-- A solution of `A ^ x + B ^ y = C ^ z`: positive integers `A`, `B`, `C` and exponents `x`, `y`, `z`,
all greater than `2`, with `A ^ x + B ^ y = C ^ z`. -/
structure IsSolution (A B C x y z : ℕ) : Prop where
  A_pos : 0 < A
  B_pos : 0 < B
  C_pos : 0 < C
  two_lt_x : 2 < x
  two_lt_y : 2 < y
  two_lt_z : 2 < z
  eq : A ^ x + B ^ y = C ^ z

/-- `A`, `B` and `C` have a common prime factor. -/
def HaveCommonPrimeFactor (A B C : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

/-- **The conjecture**: if `A ^ x + B ^ y = C ^ z` in positive integers with `x`, `y`, `z`
all greater than `2`, then `A`, `B` and `C` have a common prime factor. -/
def Conjecture : Prop :=
  ∀ A B C x y z : ℕ, IsSolution A B C x y z → HaveCommonPrimeFactor A B C

/-- A counterexample to `GenFermat.Conjecture`: a solution whose bases have no common prime factor.
Exhibiting one (with a proof of `IsCounterexample`) disproves the conjecture. -/
def IsCounterexample (A B C x y z : ℕ) : Prop :=
  IsSolution A B C x y z ∧ ¬HaveCommonPrimeFactor A B C

/-- The conjecture with every definition unfolded, in Mathlib's vocabulary alone. This is the fully unfolded statement. -/
theorem conjecture_iff_unfolded :
    Conjecture ↔ ∀ A B C x y z : ℕ, 0 < A → 0 < B → 0 < C → 2 < x → 2 < y → 2 < z →
      A ^ x + B ^ y = C ^ z → ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C :=
  ⟨fun h A B C x y z hA hB hC hx hy hz heq => h A B C x y z ⟨hA, hB, hC, hx, hy, hz, heq⟩,
    fun h A B C x y z hs => h A B C x y z hs.A_pos hs.B_pos hs.C_pos hs.two_lt_x hs.two_lt_y
      hs.two_lt_z hs.eq⟩

theorem conjecture_iff_not_isCounterexample :
    Conjecture ↔ ∀ A B C x y z : ℕ, ¬IsCounterexample A B C x y z := by
  unfold Conjecture IsCounterexample
  constructor
  · intro h A B C x y z ⟨hs, hn⟩
    exact hn (h A B C x y z hs)
  · intro h A B C x y z hs
    by_contra hn
    exact h A B C x y z ⟨hs, hn⟩

/-- Having a common prime factor is having `gcd(A, B, C) ≠ 1`. -/
theorem haveCommonPrimeFactor_iff_gcd_ne_one {A B C : ℕ} :
    HaveCommonPrimeFactor A B C ↔ Nat.gcd A (Nat.gcd B C) ≠ 1 := by
  constructor
  · rintro ⟨p, hp, hA, hB, hC⟩ h
    have hdvd : p ∣ Nat.gcd A (Nat.gcd B C) := Nat.dvd_gcd hA (Nat.dvd_gcd hB hC)
    rw [h] at hdvd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hdvd)
  · intro h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    exact ⟨p, hp, hpd.trans (Nat.gcd_dvd_left _ _),
      hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)),
      hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))⟩

/-- The `Finset` greatest common divisor used by `formal-conjectures`, in terms of `Nat.gcd`. -/
theorem finset_gcd_eq (A B C : ℕ) :
    Finset.gcd {A, B, C} id = Nat.gcd A (Nat.gcd B C) := by
  simp [Finset.gcd_insert, Finset.gcd_singleton, gcd_eq_nat_gcd]

/-- `GenFermat.Conjecture` is the corresponding statement of the `formal-conjectures`
project, whose right-hand side is reproduced here verbatim. -/
theorem conjecture_iff_formalConjectures :
    Conjecture ↔ ∀ {A B C x y z : ℕ},
      A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
      A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id := by
  constructor
  · intro h A B C x y z hA hB hC hx hy hz heq
    have hs : IsSolution A B C x y z :=
      ⟨Nat.pos_of_ne_zero hA, Nat.pos_of_ne_zero hB, Nat.pos_of_ne_zero hC, hx, hy, hz, heq⟩
    have hne := haveCommonPrimeFactor_iff_gcd_ne_one.mp (h A B C x y z hs)
    have hpos : 0 < Nat.gcd A (Nat.gcd B C) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA)
    rw [finset_gcd_eq]
    omega
  · intro h A B C x y z hs
    have hlt := h hs.A_pos.ne' hs.B_pos.ne' hs.C_pos.ne' hs.two_lt_x hs.two_lt_y hs.two_lt_z hs.eq
    rw [finset_gcd_eq] at hlt
    exact haveCommonPrimeFactor_iff_gcd_ne_one.mpr hlt.ne'

end GenFermat

end
