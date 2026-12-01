/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeTorsionC03
import TauCeti.NumberTheory.Cyclotomic.IntegralClosure
import Mathlib.Tactic

/-!
# Gap C04: no `(1 - ζ)`-torsion in the local group `J` over `ℚ_r(ζ_r)`

Skeleton: the bridge specification, `C04_torsionFree_local`.

Complete proofs, with no new definitions; no case of `GenFermat.Conjecture` follows by
itself.

## Mechanism

1. **`irreducible_X_sq_sub_padicCyclo` (`√A ∉ ℚ_r(ζ_r)` when `(A / r) = -1`).** If `x ∈ Kl r`
   satisfies `x ^ 2 = A`, then `x` is integral over `ℤ_r`, so Tau Ceti's
   `IsPrimitiveRoot.integralClosure_eq_adjoin_sub_one` places `x` in `ℤ_r[ζ_r - 1]`: `x = P(ζ_r - 1)`
   for some `P ∈ ℤ_r[X]`. Then `P ^ 2 - A` vanishes at `ζ_r - 1`, so it is divisible in `ℤ_r[X]` by
   `minpoly ℤ_r (ζ_r - 1) = Φ_r(X + 1)` (`IsPrimitiveRoot.minpoly_sub_one_eq_cyclotomic_comp_of_prime`).
   Evaluating at `X = 0` gives `(r : ℤ_r) = Φ_r(1) ∣ P(0) ^ 2 - A`, and reducing via `PadicInt.toZMod`
   yields `(P(0) mod r) ^ 2 = A mod r`, contradicting `legendreSym r A = -1`.
2. **`C04_torsionFree_local`.** Specialises `GenFermat.Bridge.lam_injective_of_irreducible`
   (`GenFermat/FiveFiveBridgeTorsionC03.lean`) to `K = Kl r` and `(A : Kl r)`.
-/

@[expose] public section

open Polynomial GenFermat.OddHyperelliptic
open scoped Cyclotomic

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace GenFermat.Bridge

/-- `(r : ℤ_r)` is a prime element of `ℤ_r`. -/
private theorem prime_natCast_padicInt (r : ℕ) [hr : Fact r.Prime] : Prime (r : ℤ_[r]) := by
  rw [← Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hr.out.ne_zero),
    ← PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.IsMaximal.isPrime inferInstance

/-- **`X ^ 2 - A` is irreducible over `ℚ_r(ζ_r)` whenever `legendreSym r A = -1`.** -/
theorem irreducible_X_sq_sub_padicCyclo (r : ℕ) [NeZero r] [Fact r.Prime] (A : ℤ)
    (hA : legendreSym r A = -1) :
    Irreducible (X ^ 2 - C (A : Kl r) : (Kl r)[X]) := by
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two ?_
  intro x hx
  have hpR : Prime (r : ℤ_[r]) := prime_natCast_padicInt r
  have hζ1 : @IsPrimitiveRoot (Kl r) _ (zetaL r) (r ^ 1) := by
    rw [pow_one]; exact zetaL_prim r
  have hcyc1 : IsCyclotomicExtension {r ^ 1} ℚ_[r] (Kl r) := by
    rw [pow_one]; exact inferInstance
  have hx_int : IsIntegral ℤ_[r] x := by
    refine ⟨X ^ 2 - C (A : ℤ_[r]), monic_X_pow_sub_C (A : ℤ_[r]) (by decide : (2 : ℕ) ≠ 0), ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hx, map_intCast, sub_self]
  have hx_mem : x ∈ Algebra.adjoin ℤ_[r] {zetaL r - 1} := by
    rw [← hζ1.integralClosure_eq_adjoin_sub_one ℤ_[r] ℚ_[r] hpR]
    exact (mem_integralClosure_iff ℤ_[r] (Kl r)).mpr hx_int
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
  obtain ⟨P, hP⟩ := hx_mem
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hP
  have haeval0 : aeval (zetaL r - 1) (P ^ 2 - C (A : ℤ_[r])) = 0 := by
    rw [map_sub, map_pow, hP, aeval_C, map_intCast, hx, sub_self]
  have : FaithfulSMul ℤ_[r] (Kl r) := FaithfulSMul.of_field_isFractionRing ℤ_[r] (Kl r) ℚ_[r] (Kl r)
  have hsub_int : IsIntegral ℤ_[r] (zetaL r - 1) :=
    hζ1.isIntegral_sub_one ℤ_[r] (pow_pos (Fact.out : r.Prime).pos 1)
  have hdvd : minpoly ℤ_[r] (zetaL r - 1) ∣ P ^ 2 - C (A : ℤ_[r]) :=
    minpoly.isIntegrallyClosed_dvd hsub_int haeval0
  rw [hζ1.minpoly_sub_one_eq_cyclotomic_comp_of_prime ℤ_[r] hpR, pow_one] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have heval := congrArg (eval (0 : ℤ_[r])) hQ
  rw [eval_sub, eval_pow, eval_C, eval_mul, eval_comp, eval_add, eval_X, eval_one, zero_add,
    eval_one_cyclotomic_prime] at heval
  have hmod := congrArg PadicInt.toZMod heval
  rw [map_sub, map_pow, map_mul, map_intCast, map_natCast, CharP.cast_eq_zero,
    zero_mul, sub_eq_zero] at hmod
  have hnsq : ¬ IsSquare (A : ZMod r) := (legendreSym.eq_neg_one_iff r).mp hA
  exact hnsq ⟨PadicInt.toZMod (P.eval 0), by rw [← sq, hmod]⟩

open GenFermat.OddHyperelliptic in
/-- **C04 (kind T).** No `(1 - ζ)`-torsion in the group of `y ^ 2 = x ^ r + A` over `ℚ_r(ζ_r)`,
when `A` is not a square modulo `r`. Lemma 7.1 (first paragraph): H3(a) and
`√A ∉ ℚ_r(ζ_r)` (`ℚ_r(√A)` is unramified over `ℚ_r`, `ℚ_r(ζ_r)` is totally ramified). -/
theorem C04_torsionFree_local (r : ℕ) [NeZero r] [Fact r.Prime] [Fact (Odd r)] (h7 : 7 ≤ r)
    (A : ℤ) (hA : legendreSym r A = -1)
    (ζ : Kl r) (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1)
    (D : J (Kl r) r (A : Kl r)) (hD : J.lam ζ hζ D = 0) : D = 0 := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  exact lam_injective_of_irreducible hζ hζ1 (irreducible_X_sq_sub_padicCyclo r A hA) D hD

end GenFermat.Bridge
