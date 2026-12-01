/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeTorsionGlobal
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Gap G02 of the bridge from local torsion-freeness (`(1 - ζ)` on `J(K_λ)`)

skeleton the bridge specification; Local twin of `GenFermat/FiveFiveBridgeTorsionGlobal.lean`,
reusing `Compl.one_sub_injective`.

Every proof in this file is complete, with no new definitions. Nothing here proves
any case of `GenFermat.Conjecture`.

* `Setting.Anchor.tfl_of_lam_injective`: for any non-zero integer `A` and any anchored `Setting r A`,
  if `J.lam a.ζL _ D = 0 → D = 0` on `J(ℚ_r(ζ_r))`, then `S.TFL` holds.
* `G02_of_C04_gen`: `G02_torsionFree_local` for general `A` with `legendreSym r A = -1`, given
  `(1 - ζ)`-torsion-freeness of `J(ℚ_r(ζ_r))` for `A`.
* `nonResidueFive_of_legendre_Ar`: converse to `G18_legendre_Ar` (`legendreSym r (Ar r) = -1 →
  NonResidueFive r` for `r ≥ 7`).
* `G02_of_C04`: the statement of `G02_torsionFree_local` specialized to `A_r`, proved from the
  statement of `C04_torsionFree_local` as written in the bridge specification.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset
open GenFermat.FiveFive GenFermat.OddHyperelliptic

private theorem two_ne_zero_zmod5 : ((2 : ℤ) : ZMod 5) ≠ 0 := by decide

section Local

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **Local torsion-freeness (`TFL`) for any anchored `Setting`**, given `(1 - ζL)`-torsion-freeness
of `J(K_λ)`. -/
theorem Setting.Anchor.tfl_of_lam_injective {A : ℤ} (hA0 : A ≠ 0) (S : Setting r A)
    (a : S.Anchor)
    (hJ : ∀ D : J (Kl r) r (A : Kl r), J.lam a.ζL a.ζL_prim.pow_eq_one D = 0 → D = 0) :
    S.TFL := by
  have : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  set T : AddMonoid.End (J (Kl r) r (A : Kl r)) := zetaEnd a.ζL a.ζL_prim.pow_eq_one
  intro y hy
  apply a.eL.injective
  rw [map_zero]
  refine Compl.one_sub_injective r T (sum_zetaEnd a.ζL_prim) hJ (a.eL y) ?_
  have hmap : Compl.map r (1 - T) (a.eL y) = a.eL y - Compl.map r T (a.eL y) := by
    have h1 := congrArg (fun f : Compl r _ →+ Compl r _ => f (a.eL y))
      (map_sub (complMapHom r) (1 : AddMonoid.End _) T)
    change Compl.map r (1 - T) (a.eL y) =
      Compl.map r (AddMonoidHom.id _) (a.eL y) - Compl.map r T (a.eL y) at h1
    rw [Compl.map_id'] at h1
    exact h1
  have heL : a.eL y - Compl.map r T (a.eL y) = a.eL (S.lam • y) := by
    rw [a.lam_eq, sub_smul, one_smul, map_sub, a.eL_ζ]
    rfl
  rw [hmap, heL, hy, map_zero]

/-- **G02 for general `A`**, given `(1 - ζ)`-torsion-freeness of `J(ℚ_r(ζ_r))` for `A`. -/
theorem G02_of_C04_gen (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hC04 : ∀ (ζ : Kl r) (hζ : ζ ^ r = 1), ζ ≠ 1 →
      ∀ D : J (Kl r) r (A : Kl r), J.lam ζ hζ D = 0 → D = 0)
    (S : Setting r A) (a : S.Anchor) : S.TFL := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    simp at hA
  exact a.tfl_of_lam_injective hA0 S
    (hC04 a.ζL a.ζL_prim.pow_eq_one (a.ζL_prim.ne_one (by omega)))

omit [NeZero r] [Fact (Odd r)] in
/-- Converse to `G18_legendre_Ar`: for a prime `r ≥ 7`, `(A_r / r) = -1` implies `r ≡ 2, 3 (mod 5)`. -/
theorem nonResidueFive_of_legendre_Ar (h7 : 7 ≤ r) (hA : legendreSym r (Ar r) = -1) :
    NonResidueFive r := by
  by_contra hnr
  unfold NonResidueFive at hnr
  have hrp : r.Prime := Fact.out
  have hdiv5 : ¬ 5 ∣ r := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hrp).mp hd
    omega
  have hmod : r % 5 = 1 ∨ r % 5 = 4 := by omega
  have hpow : ∀ (a : ℤ) (n : ℕ), legendreSym r (a ^ n) = legendreSym r a ^ n := by
    intro a n
    induction n with
    | zero => simp [legendreSym.at_one]
    | succ n ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]
  have h4 : legendreSym r 4 = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact legendreSym.sq_one' r (a := 2) (by exact_mod_cast two_ne_zero_of_seven h7)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : legendreSym r 5 = 1 := by
    have hr2 : r ≠ 2 := by omega
    have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := r)
      (by norm_num) hr2
    push_cast at hrec
    rw [hrec, legendreSym.mod]
    rcases hmod with h | h
    · rw [show (r : ℤ) % ((5 : ℕ) : ℤ) = 1 by omega]
      exact legendreSym.at_one 5
    · rw [show (r : ℤ) % ((5 : ℕ) : ℤ) = 4 by omega, show (4 : ℤ) = 2 ^ 2 by norm_num]
      exact legendreSym.sq_one' 5 (a := 2) two_ne_zero_zmod5
  have hAr1 : legendreSym r (Ar r) = 1 := by
    unfold Ar
    rw [legendreSym.mul, hpow, hpow, h4, h5, one_pow, one_pow, one_mul]
  rw [hAr1] at hA
  norm_num at hA

/-- **G02 at `A_r` from C04.** For `r ≥ 7`, if `C04_torsionFree_local` holds at `r`, then
`G02_torsionFree_local` holds for `A = Ar r`. -/
theorem G02_of_C04 (h7 : 7 ≤ r)
    (hC04 : NonResidueFive r → ∀ (ζ : Kl r) (hζ : ζ ^ r = 1), ζ ≠ 1 →
      ∀ D : J (Kl r) r ((Ar r : ℤ) : Kl r), J.lam ζ hζ D = 0 → D = 0)
    (hA : legendreSym r (Ar r) = -1)
    (S : Setting r (Ar r)) (a : S.Anchor) : S.TFL :=
  a.tfl_of_lam_injective (Ar_ne_zero r) S
    (hC04 (nonResidueFive_of_legendre_Ar h7 hA)
      a.ζL a.ζL_prim.pow_eq_one (a.ζL_prim.ne_one (by omega)))

end Local

end GenFermat.Bridge

end
