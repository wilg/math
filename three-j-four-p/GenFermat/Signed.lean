/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Reductions
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Integer solutions and the sign bridge

The literature states its theorems for nonzero coprime **integers**, where a term with an odd
exponent can be moved across the equation by changing the sign of its base. `GenFermat.Conjecture`
is about **positive** integers. This file is the bridge, so that a published theorem about
`x ^ s + y ^ s = z ^ t` over `ℤ` can be used for both natural-number signatures it covers.

## Main definitions

* `GenFermat.IsPrimitiveIntSolution p q r x y z`: nonzero, pairwise coprime integers with
  `x ^ p + y ^ q = z ^ r`.

## Main results

* `GenFermat.IsPrimitiveSolution.toInt`: a primitive solution in naturals is one in integers.
* `GenFermat.IsPrimitiveSolution.sideRepeated_toInt`: for odd `s`, a natural solution of signature
  `(s, t; s)` gives an integer solution of signature `(s, s; t)`, namely
  `C ^ s + (-A) ^ s = B ^ t`.
* `GenFermat.not_isPrimitiveSolution_of_int`: so a theorem excluding integer solutions of signature
  `(s, s; t)` excludes natural solutions of signature `(s, s; t)` and, for odd `s`, of
  `(s, t; s)` and `(t, s; s)`.

Exponent `4` cannot absorb a sign. A theorem about `x ^ 4 + y ^ 4 = z ^ t` says nothing about
`A ^ 4 + B ^ t = C ^ 4`.
-/

@[expose] public section

namespace GenFermat

/-- A nontrivial primitive integer solution of signature `(p, q; r)`: nonzero, pairwise coprime
integers with `x ^ p + y ^ q = z ^ r`. -/
structure IsPrimitiveIntSolution (p q r : ℕ) (x y z : ℤ) : Prop where
  x_ne_zero : x ≠ 0
  y_ne_zero : y ≠ 0
  z_ne_zero : z ≠ 0
  eq : x ^ p + y ^ q = z ^ r
  coprime_xy : IsCoprime x y
  coprime_xz : IsCoprime x z
  coprime_yz : IsCoprime y z

/-- A primitive solution in natural numbers is a primitive solution in integers. -/
theorem IsPrimitiveSolution.toInt {p q r A B C : ℕ} (h : IsPrimitiveSolution p q r A B C) :
    IsPrimitiveIntSolution p q r (A : ℤ) (B : ℤ) (C : ℤ) :=
  ⟨by exact_mod_cast h.A_pos.ne', by exact_mod_cast h.B_pos.ne', by exact_mod_cast h.C_pos.ne',
    by exact_mod_cast h.eq, Nat.isCoprime_iff_coprime.mpr h.coprime_AB,
    Nat.isCoprime_iff_coprime.mpr h.coprime_AC, Nat.isCoprime_iff_coprime.mpr h.coprime_BC⟩

/-- **The sign bridge.** For odd `s`, a natural solution `A ^ s + B ^ t = C ^ s` gives the integer
solution `C ^ s + (-A) ^ s = B ^ t` of signature `(s, s; t)`. -/
theorem IsPrimitiveSolution.sideRepeated_toInt {s t A B C : ℕ} (hs : Odd s)
    (h : IsPrimitiveSolution s t s A B C) :
    IsPrimitiveIntSolution s s t (C : ℤ) (-(A : ℤ)) (B : ℤ) := by
  have heq : (A : ℤ) ^ s + (B : ℤ) ^ t = (C : ℤ) ^ s := by exact_mod_cast h.eq
  refine ⟨by exact_mod_cast h.C_pos.ne', ?_, by exact_mod_cast h.B_pos.ne', ?_, ?_, ?_, ?_⟩
  · exact neg_ne_zero.mpr (by exact_mod_cast h.A_pos.ne')
  · rw [hs.neg_pow]
    linarith
  · exact (Nat.isCoprime_iff_coprime.mpr h.coprime_AC.symm).neg_right
  · exact Nat.isCoprime_iff_coprime.mpr h.coprime_BC.symm
  · exact (Nat.isCoprime_iff_coprime.mpr h.coprime_AB).neg_left

/-- A theorem excluding primitive integer solutions of signature `(s, s; t)` excludes the natural
signature `(s, s; t)` and, when `s` is odd, the natural signatures `(s, t; s)` and `(t, s; s)`. -/
theorem not_isPrimitiveSolution_of_int {s t : ℕ}
    (h : ∀ x y z : ℤ, ¬IsPrimitiveIntSolution s s t x y z) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution s s t A B C) ∧
      (Odd s → (∀ A B C : ℕ, ¬IsPrimitiveSolution s t s A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution t s s A B C) :=
  ⟨fun _ _ _ hsol => h _ _ _ hsol.toInt, fun hs =>
    ⟨fun _ _ _ hsol => h _ _ _ (hsol.sideRepeated_toInt hs),
      fun _ _ _ hsol => h _ _ _ (hsol.symm.sideRepeated_toInt hs)⟩⟩

end GenFermat

end
