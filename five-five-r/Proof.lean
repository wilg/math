/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Covered372
public import Statements
public import GenFermat
import Mathlib.Tactic

/-!
# The main theorems, the equivalence of definitions, guard theorems, and the axiom audit

This file proves the propositions of `Statements.lean` from the `GenFermat` proof library. It contains
no `sorry` and no hypothesis other than the four published theorems of `FiveFiveR.Known`, which
appear as arguments of the propositions themselves.

1. **Equivalence of the Mathlib-only definitions (section 1):**
   * `ringModSqEquiv r : FiveFiveR.RingModSq r ≃+* GenFermat.FiveFive.Z5 (ZMod (r ^ 2))`: the
     polynomial quotient `(ℤ / r²ℤ)[X] / (X⁴ + X³ + X² + X + 1)` of `Statements.lean` is
     isomorphic as a ring to the coordinate model `Z5 (ZMod (r ^ 2))` used in the library.
   * `passesFiveTests_iff_covered`: `FiveFiveR.PassesFiveTests r ↔ GenFermat.FiveFive.Covered r`.
   * `Iff.rfl` checks that the four published hypotheses in `FiveFiveR.Known`, and `DiscOne`, are
     definitionally the library's propositions.

2. **Stage 1 (section 2):** `stage1_theorem : FiveFiveR.Stage1Theorem`, from the two
   modular-method theorems and the residue-disc property `DiscOne r`.

3. **The main theorems (section 3):**
   * `discOne_of_passesFiveTests`: `DiscOne r` for every `r` passing the five tests, from the two
     Leopoldt statements (`GenFermat.Bridge.discOne_of_covered`).
   * `main_theorem : FiveFiveR.MainTheorem` (the positive placements from
     `GenFermat.Bridge.no_solution_of_covered`, the signed forms from Stage 1 and
     `discOne_of_passesFiveTests`).
   * `main_theorem_372 : FiveFiveR.MainTheorem372`, a corollary.
   * `passesFiveTests_of_mem_covered372`: every entry of `covered372` passes the five tests,
     checked in Lean's kernel (`GenFermat.FiveFive.covered_of_mem_covered372`).
   * `main_theorem_372_complete`: the conclusion of `MainTheorem372` from the four published
     theorems alone, with no computation outside Lean.

4. **Guard theorems and kernel-checked exponents (section 4):**
   * Structural checks on `covered372` (`length = 372`, strictly increasing, duplicate-free, every
     entry a prime `7 ≤ r < 10,000` with `r ≡ ±2 (mod 5)`).
   * Kernel evaluation of the five tests at `7, 13, 23, 37, 43, 47, 53, 83`, and
     `eight_small_exponents`: the conclusion of `MainTheorem` at these eight primes from the four
     published theorems alone, with no computation outside Lean.
   * Negative controls on primes excluded by each test (`11` and `59` fail `(C2)`, `17` fails
     `(C4)` at `n = 14`, `1093` is Wieferich and fails `(C3)`, `941` fails `(C1)`).
   * Non-vacuity and sharpness guards on the Diophantine equation and the curve (`(1, ±1)` on the
     curve, the six trivial solutions with `x * y * z = 0`, non-coprime positive solutions for
     every exponent `r` prime to `5`, and non-emptiness of the hypotheses of Dahmen–Siksek and
     Billerey–Chen–Dieulefait–Freitas).
-/

@[expose] public section

namespace FiveFiveR

open Finset Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag GenFermat.Bridge

/-! ## 1. Equivalence of `Statements.lean` with the `GenFermat` library -/

section Equivalence

/-- Forward ring homomorphism `(ℤ / r²ℤ)[X] / (Φ₅) →+* Z5 (ZMod (r ^ 2))` sending `X ↦ ζ`. -/
noncomputable def toZ5Hom (r : ℕ) : RingModSq r →+* Z5 (ZMod (r ^ 2)) :=
  AdjoinRoot.lift Z5.C Z5.zeta (by
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    exact Z5.zeta_cyclotomic)

/-- Inverse ring homomorphism `Z5 (ZMod (r ^ 2)) →+* (ℤ / r²ℤ)[X] / (Φ₅)`. -/
noncomputable def ofZ5Hom (r : ℕ) : Z5 (ZMod (r ^ 2)) →+* RingModSq r where
  toFun a :=
    let ζ := zeta5ModSq r
    AdjoinRoot.of _ a.c0 + AdjoinRoot.of _ a.c1 * ζ +
      AdjoinRoot.of _ a.c2 * ζ ^ 2 + AdjoinRoot.of _ a.c3 * ζ ^ 3
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    simp only [Z5.add_c0, Z5.add_c1, Z5.add_c2, Z5.add_c3, map_add]
    ring
  map_mul' a b := by
    have hζ : (zeta5ModSq r) ^ 4 + (zeta5ModSq r) ^ 3 + (zeta5ModSq r) ^ 2 +
        zeta5ModSq r + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root
        (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod (r ^ 2))[X])
      simpa [zeta5ModSq] using h
    simp only [Z5.mul_c0, Z5.mul_c1, Z5.mul_c2, Z5.mul_c3,
      map_add, map_sub, map_mul]
    set c0 := AdjoinRoot.of _ a.c0
    set c1 := AdjoinRoot.of _ a.c1
    set c2 := AdjoinRoot.of _ a.c2
    set c3 := AdjoinRoot.of _ a.c3
    set d0 := AdjoinRoot.of _ b.c0
    set d1 := AdjoinRoot.of _ b.c1
    set d2 := AdjoinRoot.of _ b.c2
    set d3 := AdjoinRoot.of _ b.c3
    set ζ := zeta5ModSq r
    linear_combination
      (-(c1 * d3 + c2 * d2 + c3 * d1) - (c2 * d3 + c3 * d2) * (ζ - 1) -
        c3 * d3 * (ζ ^ 2 - ζ)) * hζ

/-- Explicit ring isomorphism between Mathlib's `AdjoinRoot` model in `Statements.lean` and the
4-tuple ring `Z5 (ZMod (r ^ 2))` of `GenFermat/FiveFiveCyclotomic.lean`. -/
noncomputable def ringModSqEquiv (r : ℕ) : RingModSq r ≃+* Z5 (ZMod (r ^ 2)) :=
  { toZ5Hom r with
    invFun := ofZ5Hom r
    left_inv := by
      have hcomp : (ofZ5Hom r).comp (toZ5Hom r) = RingHom.id _ := by
        apply AdjoinRoot.ringHom_ext
        · ext x
          change ofZ5Hom r (toZ5Hom r (AdjoinRoot.of _ x)) = AdjoinRoot.of _ x
          simp [toZ5Hom, ofZ5Hom, Z5.C]
        · change ofZ5Hom r (toZ5Hom r (AdjoinRoot.root _)) = AdjoinRoot.root _
          simp [toZ5Hom, ofZ5Hom, Z5.zeta, zeta5ModSq]
      intro z
      exact RingHom.congr_fun hcomp z
    right_inv := fun a => by
      ext <;>
        simp [toZ5Hom, ofZ5Hom, zeta5ModSq, Z5.C, Z5.zeta, pow_succ] }

theorem inB1Mul_iff (r : ℕ) (x y : ZMod (r ^ 2)) :
    FiveFiveR.InB1Mul r x y ↔ GenFermat.FiveFive.InB1Mul r (GenFermat.FiveFive.expM r) x y := by
  have hexp : FiveFiveR.expM r = GenFermat.FiveFive.expM r := rfl
  unfold FiveFiveR.InB1Mul GenFermat.FiveFive.InB1Mul
  simp only [hexp, GenFermat.FiveFive.fpow_eq]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  have h1 : ringModSqEquiv r (AdjoinRoot.of _ x + zeta5ModSq r * AdjoinRoot.of _ y) =
      ⟨x, y, 0, 0⟩ := by
    change toZ5Hom r (AdjoinRoot.of _ x + AdjoinRoot.root _ * AdjoinRoot.of _ y) = _
    simp only [map_add, map_mul, toZ5Hom, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
    ext <;> simp [Z5.C, Z5.zeta]
  have h2 : ringModSqEquiv r (AdjoinRoot.of _ (x + y)) = ⟨x + y, 0, 0, 0⟩ := by
    change toZ5Hom r (AdjoinRoot.of _ (x + y)) = _
    simp only [toZ5Hom, AdjoinRoot.lift_of]
    ext <;> simp [Z5.C]
  have h3 : ringModSqEquiv r (1 + zeta5ModSq r) = ⟨1, 1, 0, 0⟩ := by
    change toZ5Hom r (1 + AdjoinRoot.root _) = _
    simp only [map_add, map_one, toZ5Hom, AdjoinRoot.lift_root]
    ext <;> simp [Z5.zeta]
  constructor
  · intro h
    have hm := congrArg (ringModSqEquiv r) h
    simpa only [map_mul, map_pow, h1, h2, h3] using hm
  · intro h
    apply (ringModSqEquiv r).injective
    simpa only [map_mul, map_pow, h1, h2, h3] using h

theorem cyclotomicTest_iff_testMul (r : ℕ) :
    FiveFiveR.CyclotomicTest r ↔ GenFermat.FiveFive.TestMul r := by
  unfold FiveFiveR.CyclotomicTest GenFermat.FiveFive.TestMul GenFermat.FiveFive.TestMulExp
  simp only [inB1Mul_iff]

/-- `FiveFiveR.PassesFiveTests r` (written in `Statements.lean` using Mathlib's `AdjoinRoot` and
`Polynomial.bernoulli`) is equivalent to `GenFermat.FiveFive.Covered r`. -/
theorem passesFiveTests_iff_covered (r : ℕ) :
    FiveFiveR.PassesFiveTests r ↔ GenFermat.FiveFive.Covered r := by
  unfold FiveFiveR.PassesFiveTests GenFermat.FiveFive.Covered
  have h2 : FiveFiveR.NonResidueFive r ↔ GenFermat.FiveFive.NonResidueFive r := Iff.rfl
  have h3 : FiveFiveR.Wieferich r ↔ GenFermat.FiveFive.Wieferich r := Iff.rfl
  have h4 : FiveFiveR.BernoulliTest r ↔ GenFermat.FiveFive.BernoulliTest r := Iff.rfl
  have h5 : FiveFiveR.Delta r = GenFermat.FiveFive.Delta r := rfl
  constructor
  · rintro ⟨hr, h7, hC1, hC2, hC3, hC4, hC5⟩
    have hr5 : ¬5 ∣ r := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hr).mp hd
      omega
    exact ⟨hr, h7, (GenFermat.FiveFive.test_iff_testMul hr hr5).mpr
      ((cyclotomicTest_iff_testMul r).mp hC1), hC2, hC3, hC4, by rwa [← h5]⟩
  · rintro ⟨hr, h7, hT, hC2, hC3, hC4, hC5⟩
    have hr5 : ¬5 ∣ r := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hr).mp hd
      omega
    exact ⟨hr, h7, (cyclotomicTest_iff_testMul r).mpr
      ((GenFermat.FiveFive.test_iff_testMul hr hr5).mp hT), hC2, hC3, hC4, by rwa [h5]⟩

/-- Definitional-equality checks for the four published `Known` statements and `DiscOne`. -/
theorem known_dahmenSiksek_iff :
    FiveFiveR.Known.DahmenSiksekFiveDvd ↔ GenFermat.Known.DahmenSiksekFiveDvd := Iff.rfl

theorem known_bcdf_iff :
    FiveFiveR.Known.BCDFSecondCase ↔ GenFermat.Known.BCDFSecondCase := Iff.rfl

theorem known_kummer_iff :
    FiveFiveR.Known.KummerRadicalClassGalois ↔ _root_.Known.KummerRadicalClassGalois := Iff.rfl

theorem known_leopoldt_iff :
    FiveFiveR.Known.LeopoldtReflectionZeroGalois ↔
      GenFermat.Bridge.Known.LeopoldtReflectionZeroGalois := Iff.rfl

theorem discOne_iff (r : ℕ) :
    FiveFiveR.DiscOne r ↔ GenFermat.FiveFive.DiscOne r := Iff.rfl

end Equivalence

/-! ## 2. Stage 1 -/

/-- **Stage 1:** given the two modular-method inputs (`DahmenSiksekFiveDvd` and `BCDFSecondCase`),
any prime `r` passing the five tests with `DiscOne r` satisfies `NoPrimitiveFiveFiveR r`,
`NoNontrivialCoprimeSolution r`, and `OnlyTrivialCoprimeSolutions r`. -/
theorem stage1_theorem : FiveFiveR.Stage1Theorem := by
  intro hDS hBCDF r hPass hDisc
  have hCov : GenFermat.FiveFive.Covered r := (passesFiveTests_iff_covered r).mp hPass
  obtain ⟨hr, h7, -, -, -, -, -⟩ := hPass
  have hr2 : r ≠ 2 := by omega
  have hr5 : r ≠ 5 := by omega
  have hr5' : ¬5 ∣ r := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hr).mp hd
    omega
  have hTM : GenFermat.FiveFive.TestMul r :=
    (GenFermat.FiveFive.test_iff_testMul hr hr5').mp hCov.2.2.1
  have hSq : GenFermat.FiveFive.SqDvd r := GenFermat.FiveFive.sqDvd_of_testMul hr hr2 hr5 hTM
  have hK1 : GenFermat.Known.DahmenSiksekFiveDvdAt r := hDS r (by omega)
  have hK2 : GenFermat.Known.BCDFSecondCaseAt r := hBCDF r hr
  obtain ⟨hp1, hp2, hp3⟩ :=
    GenFermat.not_isPrimitiveSolution_five_five_of_testMul hr hr2 hr5 hTM hK1 hK2 hDisc
  refine ⟨?_, ?_, ?_⟩
  · intro A B C hA hB hC hAB hAC hBC
    exact ⟨fun heq => hp1 A B C ⟨hA, hB, hC, heq, hAB, hAC, hBC⟩,
      fun heq => hp2 A B C ⟨hA, hB, hC, heq, hAB, hAC, hBC⟩,
      fun heq => hp3 A B C ⟨hA, hB, hC, heq, hAB, hAC, hBC⟩⟩
  · intro x y z heq hg
    exact GenFermat.FiveFive.five_five_mul_eq_zero_of_discOne hr hr2 hK1 hK2 hSq hDisc heq hg
  · intro x y z heq hg
    exact GenFermat.FiveFive.five_five_trivial_of_discOne hr hr2 hK1 hK2 hSq hDisc heq hg

/-! ## 3. The main theorems -/

/-- **The residue disc:** for every prime `r` passing the five tests `(C1)`–`(C5)`,
`FiveFiveR.DiscOne r` holds, given Leopoldt's two published Galois class-group theorems. This is
`GenFermat.Bridge.discOne_of_covered` read through `passesFiveTests_iff_covered`. -/
theorem discOne_of_passesFiveTests
    (hKRC : FiveFiveR.Known.KummerRadicalClassGalois)
    (hLeo : FiveFiveR.Known.LeopoldtReflectionZeroGalois)
    {r : ℕ} (hPass : FiveFiveR.PassesFiveTests r) :
    FiveFiveR.DiscOne r :=
  GenFermat.Bridge.discOne_of_covered hKRC hLeo ((passesFiveTests_iff_covered r).mp hPass)

/-- **The main theorem (criterion form), `FiveFiveR.MainTheorem`:** assuming the four published
theorems, every prime `r ≥ 7` passing the five tests `(C1)`–`(C5)` has no positive pairwise-coprime
solution in any of the three placements, and the coprime integer solutions of
`x ^ 5 + y ^ 5 = z ^ r` are the six trivial ones.

The positive placements are `GenFermat.Bridge.no_solution_of_covered`. The two signed forms are Stage 1
(`stage1_theorem`) applied to the same residue-disc statement (`discOne_of_passesFiveTests`). -/
theorem main_theorem : FiveFiveR.MainTheorem := by
  intro hDS hBCDF hKRC hLeo r hPass
  have hc : GenFermat.FiveFive.Covered r := (passesFiveTests_iff_covered r).mp hPass
  have hr : r.Prime := hPass.1
  have h7 : 7 ≤ r := hPass.2.1
  have hK1 : GenFermat.Known.DahmenSiksekFiveDvdAt r := hDS r (by omega)
  have hK2 : GenFermat.Known.BCDFSecondCaseAt r := hBCDF r hr
  obtain ⟨hp1, hp2, hp3⟩ := GenFermat.Bridge.no_solution_of_covered hKRC hLeo hK1 hK2 hc
  obtain ⟨-, hNN, hTriv⟩ :=
    stage1_theorem hDS hBCDF r hPass (discOne_of_passesFiveTests hKRC hLeo hPass)
  refine ⟨?_, hNN, hTriv⟩
  intro A B C hA hB hC hAB hAC hBC
  exact ⟨fun heq => hp1 A B C ⟨hA, hB, hC, heq, hAB, hAC, hBC⟩,
    fun heq => hp2 A B C ⟨hA, hB, hC, heq, hAB, hAC, hBC⟩,
    fun heq => hp3 A B C ⟨hA, hB, hC, heq, hAB, hAC, hBC⟩⟩

/-- **The main theorem on the explicit list, `FiveFiveR.MainTheorem372`:** assuming the four
published theorems and that every entry of `covered372` passes the five tests, the conclusion of
`MainTheorem` holds for all 372 primes in `covered372`. -/
theorem main_theorem_372 : FiveFiveR.MainTheorem372 :=
  fun hDS hBCDF hKRC hLeo hcov r hr =>
    main_theorem hDS hBCDF hKRC hLeo r (hcov r hr)

/-- **All 372 entries of `covered372` pass the five tests**, checked in Lean's kernel:
`GenFermat.FiveFive.covered_of_mem_covered372` read through `passesFiveTests_iff_covered`. -/
theorem passesFiveTests_of_mem_covered372 :
    ∀ r ∈ FiveFiveR.covered372, FiveFiveR.PassesFiveTests r := by
  have hlist : FiveFiveR.covered372 = GenFermat.FiveFive.covered372 := rfl
  intro r hr
  exact (passesFiveTests_iff_covered r).mpr
    (GenFermat.FiveFive.covered_of_mem_covered372 r (hlist ▸ hr))

/-- **The main theorem on the explicit list, with no computation outside Lean:** assuming the
four published theorems, the conclusion of `MainTheorem` holds for all 372 primes in
`covered372`. This is `main_theorem_372` with its computation hypothesis discharged by
`passesFiveTests_of_mem_covered372`. -/
theorem main_theorem_372_complete :
    FiveFiveR.Known.DahmenSiksekFiveDvd →
    FiveFiveR.Known.BCDFSecondCase →
    FiveFiveR.Known.KummerRadicalClassGalois →
    FiveFiveR.Known.LeopoldtReflectionZeroGalois →
    ∀ r ∈ FiveFiveR.covered372,
      NoPrimitiveFiveFiveR r ∧ NoNontrivialCoprimeSolution r ∧ OnlyTrivialCoprimeSolutions r :=
  fun hDS hBCDF hKRC hLeo =>
    main_theorem_372 hDS hBCDF hKRC hLeo passesFiveTests_of_mem_covered372

/-! ## 4. Guard theorems and kernel-checked exponents -/

section Guards

private def chainLtBool : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a < b) && chainLtBool (b :: rest)

private theorem isChain_of_chainLtBool : ∀ {l : List ℕ}, chainLtBool l = true → l.IsChain (· < ·)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, h => by
    simp only [chainLtBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.IsChain.cons_cons h.1 (isChain_of_chainLtBool h.2)

/-- Guard: `covered372` contains exactly `372` entries. -/
theorem guard_covered372_length : covered372.length = 372 := by
  decide +kernel

/-- Guard: `covered372` is strictly increasing (`7 < 13 < 23 < … < 9973`). -/
theorem guard_covered372_chain_lt : covered372.IsChain (· < ·) :=
  isChain_of_chainLtBool (by decide +kernel)

/-- Guard: `covered372` has no duplicate entries. -/
theorem guard_covered372_nodup : covered372.Nodup :=
  (guard_covered372_chain_lt.pairwise).nodup

private def entryCheck (r : ℕ) : Bool :=
  decide (7 ≤ r) && decide (r < 10000) && decide (r % 5 = 2 ∨ r % 5 = 3) &&
    (List.range 100).all (fun m => decide (m < 2 ∨ r ≤ m ∨ r % m ≠ 0))

private theorem all_covered372_entryCheck : covered372.all entryCheck = true := by
  decide +kernel

/-- Guard: every one of the `372` entries in `covered372` is a prime `r` satisfying
`7 ≤ r < 10,000` and `NonResidueFive r` (`r ≡ 2` or `3 (mod 5)`), checked inside Lean's kernel. -/
theorem guard_covered372_primes_and_mod5 :
    ∀ r ∈ covered372, r.Prime ∧ 7 ≤ r ∧ r < 10000 ∧ FiveFiveR.NonResidueFive r := by
  intro r hr
  have hec : entryCheck r = true := List.all_eq_true.mp all_covered372_entryCheck r hr
  unfold entryCheck at hec
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hec
  obtain ⟨⟨⟨h7, h10000⟩, hmod5⟩, hdiv⟩ := hec
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm2 hms => ?_⟩, h7, h10000, hmod5⟩
  have hmsq : m * m ≤ r := Nat.le_sqrt.mp hms
  have hm100 : m < 100 := by nlinarith
  intro hdvd
  rcases hdiv m hm100 with hm | hle | hrem
  · omega
  · nlinarith
  · exact hrem (Nat.mod_eq_zero_of_dvd hdvd)

private theorem covered_of_classes {r : ℕ} (hr : r.Prime) (h7 : 7 ≤ r) (hr5 : ¬5 ∣ r)
    (hcl : ∀ t₀ < r, ¬r ∣ t₀ ^ 5 + 1 → GenFermat.FiveFive.ClassOK r t₀)
    (hinf : GenFermat.FiveFive.InftyOK r)
    (hC2 : GenFermat.FiveFive.NonResidueFive r)
    (hC3 : ¬GenFermat.FiveFive.Wieferich r)
    (hbad : GenFermat.FiveFive.badList r = [])
    (hC5 : GenFermat.FiveFive.Delta r ≠ 0) :
    FiveFiveR.PassesFiveTests r :=
  (passesFiveTests_iff_covered r).mpr
    ⟨hr, h7, GenFermat.FiveFive.test_of_classes hr hr5 hcl hinf, hC2, hC3,
      (GenFermat.FiveFive.bernoulliTest_iff_badList r).mpr hbad, hC5⟩

/-- Kernel-checked proofs of `PassesFiveTests r` for all eight covered primes `r ≤ 83`:
`7, 13, 23, 37, 43, 47, 53, 83` (including `83`, the smallest covered prime `≥ 59`). -/
theorem passesFiveTests_7 : FiveFiveR.PassesFiveTests 7 :=
  covered_of_classes (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem passesFiveTests_13 : FiveFiveR.PassesFiveTests 13 :=
  covered_of_classes (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem passesFiveTests_23 : FiveFiveR.PassesFiveTests 23 :=
  covered_of_classes (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem passesFiveTests_37 : FiveFiveR.PassesFiveTests 37 :=
  covered_of_classes (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem passesFiveTests_43 : FiveFiveR.PassesFiveTests 43 :=
  covered_of_classes (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem passesFiveTests_47 : FiveFiveR.PassesFiveTests 47 :=
  covered_of_classes (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem passesFiveTests_53 : FiveFiveR.PassesFiveTests 53 :=
  covered_of_classes (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem passesFiveTests_83 : FiveFiveR.PassesFiveTests 83 :=
  covered_of_classes (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Guard: all eight primes `7, 13, 23, 37, 43, 47, 53, 83` pass `(C1)`–`(C5)` in Lean's kernel
and appear as the first eight entries of `covered372`. -/
theorem guard_passesFiveTests_first_eight :
    covered372.take 8 = [7, 13, 23, 37, 43, 47, 53, 83] ∧
      ∀ r ∈ [7, 13, 23, 37, 43, 47, 53, 83],
        FiveFiveR.PassesFiveTests r ∧ r ∈ covered372 := by
  have htake : covered372.take 8 = [7, 13, 23, 37, 43, 47, 53, 83] := by decide +kernel
  refine ⟨htake, fun r hr => ?_⟩
  have hmem : r ∈ covered372 := List.mem_of_mem_take (htake ▸ hr)
  refine ⟨?_, hmem⟩
  fin_cases hr
  · exact passesFiveTests_7
  · exact passesFiveTests_13
  · exact passesFiveTests_23
  · exact passesFiveTests_37
  · exact passesFiveTests_43
  · exact passesFiveTests_47
  · exact passesFiveTests_53
  · exact passesFiveTests_83

/-- **The eight smallest covered exponents, with no computation outside Lean:** for
`r = 7, 13, 23, 37, 43, 47, 53, 83`, the conclusion of `MainTheorem` follows from the four
published theorems alone; the five tests are evaluated by Lean's kernel
(`guard_passesFiveTests_first_eight`). -/
theorem eight_small_exponents
    (hDS : FiveFiveR.Known.DahmenSiksekFiveDvd)
    (hBCDF : FiveFiveR.Known.BCDFSecondCase)
    (hKRC : FiveFiveR.Known.KummerRadicalClassGalois)
    (hLeo : FiveFiveR.Known.LeopoldtReflectionZeroGalois)
    {r : ℕ} (hr : r ∈ [7, 13, 23, 37, 43, 47, 53, 83]) :
    NoPrimitiveFiveFiveR r ∧ NoNontrivialCoprimeSolution r ∧ OnlyTrivialCoprimeSolutions r :=
  main_theorem hDS hBCDF hKRC hLeo r (guard_passesFiveTests_first_eight.2 r hr).1

private theorem not_mem_of_all_ne {r : ℕ} (h : covered372.all (· != r) = true) : r ∉ covered372 := by
  intro hm
  have hne := List.all_eq_true.mp h r hm
  simp at hne

/-- Guard (near miss for `(C2)`): `11 ≡ 1 (mod 5)` and `59 ≡ 4 (mod 5)` fail `NonResidueFive` and
are excluded from `covered372`. -/
theorem guard_near_miss_C2 :
    ¬FiveFiveR.NonResidueFive 11 ∧ 11 ∉ covered372 ∧
    ¬FiveFiveR.NonResidueFive 59 ∧ 59 ∉ covered372 :=
  ⟨by unfold FiveFiveR.NonResidueFive; decide,
   not_mem_of_all_ne (by decide +kernel),
   by unfold FiveFiveR.NonResidueFive; decide,
   not_mem_of_all_ne (by decide +kernel)⟩

/-- Guard (near miss for `(C4)`): `17 ≡ 2 (mod 5)` satisfies `(C2)`, fails `BernoulliTest` at
`n = 14` (`17 ∣ num(B_{14, χ₅})`), and is excluded from `covered372`. -/
theorem guard_near_miss_17_fails_C4 :
    FiveFiveR.NonResidueFive 17 ∧ ¬FiveFiveR.BernoulliTest 17 ∧ 17 ∉ covered372 := by
  refine ⟨by unfold FiveFiveR.NonResidueFive; decide, ?_, not_mem_of_all_ne (by decide +kernel)⟩
  intro hB
  have hdiv : (17 : ℤ) ∣ (GenFermat.FiveFive.Bchi5 14).num := by
    rw [GenFermat.FiveFive.Bchi5_eq]
    decide +kernel
  exact hB 14 (by norm_num) (by norm_num) ⟨7, rfl⟩ hdiv

/-- Guard (near miss for `(C3)`): `1093` is a base-`2` Wieferich prime (`1093² ∣ 2^1092 - 1`),
hence fails `¬Wieferich` and is excluded from `covered372`. -/
theorem guard_near_miss_1093_wieferich :
    FiveFiveR.Wieferich 1093 ∧ 1093 ∉ covered372 := by
  refine ⟨?_, not_mem_of_all_ne (by decide +kernel)⟩
  unfold FiveFiveR.Wieferich
  decide +kernel

/-- Guard (near miss for `(C1)`): `941` fails `CyclotomicTest` because `(443 : 1)` satisfies
`InB1Mul 941 443 1` with `j = 620`. -/
theorem guard_near_miss_941_fails_C1 : ¬FiveFiveR.CyclotomicTest 941 := by
  rw [cyclotomicTest_iff_testMul]
  intro hTM
  have hr941 : (941 : ℕ).Prime := by norm_num
  have hr5 : ¬5 ∣ (941 : ℕ) := by norm_num
  have hT : GenFermat.FiveFive.Test 941 := (GenFermat.FiveFive.test_iff_testMul hr941 hr5).mpr hTM
  have hin : GenFermat.FiveFive.InB1 941 (GenFermat.FiveFive.expM 941) ((443 : ℕ) : ZMod (941 ^ 2)) 1 := by
    unfold GenFermat.FiveFive.InB1
    exact ⟨620, by norm_num, by decide +kernel⟩
  exact absurd (hT.1 443 (by norm_num) (by norm_num) hin) (by norm_num)

/-- Guard (non-vacuity on the curve): `(1, 1)` and `(1, -1)` lie on `5 Y ^ 2 = 4 X ^ r + 1` for
every `r : ℕ`, so `DiscOne r` requires `X ≠ 1`. -/
theorem guard_curve_points (r : ℕ) :
    (5 : ℚ) * 1 ^ 2 = 4 * 1 ^ r + 1 ∧ (5 : ℚ) * (-1) ^ 2 = 4 * 1 ^ r + 1 := by
  norm_num

/-- Guard (sharpness of `x * y * z ≠ 0`): for every odd `r`, all six listed trivial triples satisfy
`x ^ 5 + y ^ 5 = z ^ r` with `gcd(x, y, z) = 1`. -/
theorem guard_trivial_solutions_exist {r : ℕ} (hr : Odd r) :
    ∀ t ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1),
      (0, 1, 1), (0, -1, -1)],
      t.1 ^ 5 + t.2.1 ^ 5 = t.2.2 ^ r ∧ FiveFiveR.GcdOne t.1 t.2.1 t.2.2 := by
  intro t ht
  obtain ⟨heq, hcop⟩ := GenFermat.five_five_listed hr t ht
  exact ⟨heq, GenFermat.Known.GcdOne.of_isCoprime t.2.2 hcop⟩

/-- Guard (sharpness of coprimality): for every positive `r` not divisible by `5`, there exist
positive integers `A, B, C` (not coprime) satisfying `A ^ 5 + B ^ 5 = C ^ r`. -/
theorem guard_coprime_needed {r : ℕ} (hr : 1 ≤ r) (hr5 : ¬5 ∣ r) :
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A ^ 5 + B ^ 5 = C ^ r := by
  by_cases hr1 : r = 1
  · subst hr1
    exact ⟨1, 1, 2, by norm_num⟩
  · have hcop : Nat.Coprime 5 r :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hr5
    obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega : 1 < r)
    set a := k * (r - 1)
    have hmod : (5 * a + 1) % r = 0 := by
      have h1 : (5 * k) % r = 1 := hk
      have h2 : (5 * a + 1) % r = ((5 * k) % r * (r - 1) + 1) % r := by
        simp [a, ← mul_assoc, Nat.add_mod, Nat.mul_mod]
      rw [h2, h1, one_mul, Nat.sub_add_cancel hr, Nat.mod_self]
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
    refine ⟨2 ^ a, 2 ^ a, 2 ^ m, by positivity, by positivity, by positivity, ?_⟩
    calc (2 ^ a) ^ 5 + (2 ^ a) ^ 5
        = 2 * 2 ^ (5 * a) := by rw [← pow_mul, mul_comm a 5, two_mul]
      _ = 2 ^ (5 * a + 1) := by rw [pow_succ']
      _ = 2 ^ (r * m) := by rw [hm]
      _ = (2 ^ m) ^ r := by rw [mul_comm r m, pow_mul]

/-- Guard (non-vacuity of the two modular-method `Known` hypotheses): `(1, -1, 0)` meets all
hypotheses of `DahmenSiksekFiveDvd` (`l ≥ 2`) and `BCDFSecondCase` (`p` prime). -/
theorem guard_known_modular_hyps :
    (∀ l : ℕ, 2 ≤ l →
      (1 : ℤ) ^ 5 + (-1) ^ 5 = 0 ^ l ∧ FiveFiveR.GcdOne 1 (-1) 0 ∧ (5 : ℤ) ∣ 0) ∧
    (∀ p : ℕ, p.Prime →
      (1 : ℤ) ^ 5 + (-1) ^ 5 = 0 ^ p ∧ FiveFiveR.GcdOne 1 (-1) 0 ∧ (p : ℤ) ∣ 0) := by
  refine ⟨fun l hl => ⟨?_, by unfold FiveFiveR.GcdOne; decide, dvd_zero 5⟩,
    fun p hp => ⟨?_, by unfold FiveFiveR.GcdOne; decide, dvd_zero (p : ℤ)⟩⟩
  · rw [zero_pow (by omega)]; norm_num
  · rw [zero_pow hp.ne_zero]; norm_num

end Guards

end FiveFiveR

end

/-! ## 5. Axiom audit

Every line printed below must list only a subset of `[propext, Classical.choice, Quot.sound]`. -/

#print axioms FiveFiveR.main_theorem
#print axioms FiveFiveR.main_theorem_372
#print axioms FiveFiveR.main_theorem_372_complete
#print axioms FiveFiveR.passesFiveTests_of_mem_covered372
#print axioms FiveFiveR.eight_small_exponents
#print axioms FiveFiveR.discOne_of_passesFiveTests
#print axioms FiveFiveR.stage1_theorem
#print axioms FiveFiveR.passesFiveTests_iff_covered
#print axioms FiveFiveR.ringModSqEquiv
#print axioms FiveFiveR.guard_covered372_length
#print axioms FiveFiveR.guard_covered372_chain_lt
#print axioms FiveFiveR.guard_covered372_nodup
#print axioms FiveFiveR.guard_covered372_primes_and_mod5
#print axioms FiveFiveR.guard_passesFiveTests_first_eight
#print axioms FiveFiveR.guard_near_miss_C2
#print axioms FiveFiveR.guard_near_miss_17_fails_C4
#print axioms FiveFiveR.guard_near_miss_1093_wieferich
#print axioms FiveFiveR.guard_near_miss_941_fails_C1
#print axioms FiveFiveR.guard_curve_points
#print axioms FiveFiveR.guard_trivial_solutions_exist
#print axioms FiveFiveR.guard_coprime_needed
#print axioms FiveFiveR.guard_known_modular_hyps
