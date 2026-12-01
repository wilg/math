/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeSetting
public import GenFermat.FiveFiveBridgeAnchor
public import GenFermat.FiveFiveKnownD12
public import GenFermat.FiveFiveStickelbergerA12
import Mathlib.Tactic

/-!
# Unconditional closure of G11

Every proof in this file is complete and introduces no new definitions; nothing here proves any
case of `GenFermat.Conjecture` on its own.

Combines the missing-object constructions `KN_D1` and `KN_D2_neg_one` with the Stickelberger annihilation theorem
`not_clNonzeroStd_neg_one_of_stickelberger` and
`G11_of_std` to prove `G11_class_group_minus_one_proved`,
matching `G11_class_group_minus_one` in the bridge specification word for word with no
`Known` hypothesis.
-/

@[expose] public section

namespace GenFermat.Bridge

open Polynomial GenFermat.OddHyperelliptic NumberField
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

section G11

variable {r : ℕ} [Fact r.Prime] [NeZero r]

/-- Unconditional proof of `¬ClNonzeroStd r (Ar r) (-1)` from `KN_D1`, `KN_D2_neg_one`, and
`not_clNonzeroStd_neg_one_of_stickelberger` (no `Known` hypothesis). -/
theorem not_clNonzeroStd_neg_one_proved (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] :
    ¬ClNonzeroStd r (Ar r) (-1) := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  have : NeZero ((5 * r : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne (5 * r)⟩
  obtain ⟨ξ, hξ, ι, ρ, hρ, hρζ, hρs⟩ := KN_D1 (r := r) h7
  obtain ⟨χ, hprim, hodd, hfac, hχ, hω⟩ := KN_D2_neg_one (r := r) h7 ρ hρζ hρs
  exact not_clNonzeroStd_neg_one_of_stickelberger h7 (CyclotomicField (5 * r) ℚ)
    ξ hξ ι ρ hρ hρζ hρs χ hprim hodd hfac hχ hω

/-- Unconditional proof of `G11_class_group_minus_one` (the bridge specification), word for
word, with no `Known` hypothesis. -/
theorem G11_class_group_minus_one_proved [Fact (Odd r)]
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClMinusOne :=
  G11_of_std (not_clNonzeroStd_neg_one_proved h7) h7 hC2 S a 𝔇 b

end G11

end GenFermat.Bridge

end
