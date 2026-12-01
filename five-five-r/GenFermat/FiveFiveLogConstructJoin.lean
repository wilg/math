/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstruct
public import GenFermat.FiveFiveLogBaseChange
public import GenFermat.FiveFiveLogCQ2
public import GenFermat.FiveFiveLogCS0
public import GenFermat.FiveFiveLogCQ1
public import GenFermat.FiveFiveLogCS1
public import GenFermat.FiveFiveLogCI
public import GenFermat.FiveFiveLogCM2
public import GenFermat.FiveFiveLogCTie
public import GenFermat.FiveFiveLogCJ
public import GenFermat.FiveFiveBridgeTorsionC04
public import GenFermat.FiveFiveLogCH
public import GenFermat.FiveFiveLogCM
import Mathlib.Tactic

/-!
# Joining the logarithm construction into statement D01L

Every proof in this module is complete; statements are not independently reviewed.

What is proved here from the audited modules imported above:

1. `LOGx_extend_proved` (unconditional): every additive map `L₀ : J(ℚ_r) →+ (ℕ → ℤ_r)` extends to
   a `LogAdd` map on the standard local module `JLs r A`, combining `LOGp1_inj`, `LOGp2_surj`,
   `LOGq1_dense_proved`, `LOGq2_strict_proved` and `exists_ext_of_dense`.
2. `FixedGen_of_mattuck`: under `(A / r) = -1` and `MattuckQp`, the Galois-fixed part of `JLs r A`
   is generated modulo `r` by `g = (r - 1) / 2` elements (`FixedGen r A`), combining `LOGp1_inj`,
   `LOGp2_surj`, `C04_torsionFree_local`, `LOGs0_torsion_proved`, `LOGq1_dense_proved` and
   `LOGs1_count_proved`.
3. `LOGt_tubeLog_of_log_open` and `LOGt_tubeLog_of_four_open`: the tube logarithm `L₀` on `J(ℚ_r)`
   with the disc tie and point congruences, either from the two pre-split statements (`LOGh_abel`
   and `LOGm_moving`) or from the four reduced leaves (`TubeWeierstrassMod r A`,
   `LagrangeBurmannMod r`, `MoveInfIrred r A`, `MoveCuspIrred r A`).
4. `D01L_logData_of_log_open` and `D01L_logData_of_five_open`: `Nonempty (LogData r A)` (matching
   `D01L_logData` in the bridge specification word for word) from either the three pre-split
   hypotheses (`LOGh_abel`, `LOGm_moving`, `MattuckQp`) or the five reduced leaves
   (`TubeWeierstrassMod r A`, `LagrangeBurmannMod r`, `MoveInfIrred r A`, `MoveCuspIrred r A`,
   `MattuckQp`).
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

section Join

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **LOG-x, proved unconditionally.** Every additive map `L₀ : J(ℚ_r) →+ (ℕ → ℤ_r)` extends to a
function on `JLs r A` that is additive on the Galois-fixed part and agrees with `L₀` on classes
from `J(ℚ_r)`. Matches `LOGx_extend` in the logarithm specification word for word, with
zero unproved hypotheses. -/
theorem LOGx_extend_proved (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0)
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r])) :
    ∃ L : JLs r A → ℕ → ℤ_[r], LogAdd r A L ∧
      ∀ D : J ℚ_[r] r (A : ℚ_[r]), L (Compl.of r _ (bcQ r A D)) = L₀ D :=
  exists_ext_of_dense r A
    (fun x hx n => LOGq1_dense_proved h7 A hA0 (LOGp2_surj r h7 A hA0) x hx n)
    (fun D n z h =>
      LOGq2_strict_proved h7 A hA0 (LOGp1_inj r h7 A hA0) (LOGp2_surj r h7 A hA0) D n z h)
    L₀

/-- **The modulo-`r` generator count from `MattuckQp` alone.** When `7 ≤ r` and
`legendreSym r A = -1`, `MattuckQp` implies `FixedGen r A` through `LOGp1_inj`, `LOGp2_surj`,
`C04_torsionFree_local`, `LOGs0_torsion_proved`, `LOGq1_dense_proved` and `LOGs1_count_proved`. -/
theorem FixedGen_of_mattuck (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hM : MattuckQp) : FixedGen r A := by
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  have hp1 := LOGp1_inj r h7 A hA0
  have hp2 := LOGp2_surj r h7 A hA0
  have htor := LOGs0_torsion_proved h7 A hA0 hp1
    (fun ζ hζ hζ1 D hD => C04_torsionFree_local r h7 A hA ζ hζ hζ1 D hD)
  exact LOGs1_count_proved h7 A hA0 hM htor
    (fun x hx => by simpa using LOGq1_dense_proved h7 A hA0 hp2 x hx 1)

/-- **LOG-t from the two pre-split tube hypotheses (`LOGh_abel` and `LOGm_moving`).** Combines the
proved `LOGi_value_proved`, `LOGj_mul_proved`, `LOGm2_principal_proved`, `LOGtie_disc_proved` and
`tubeLog_of_pieces`. -/
theorem LOGt_tubeLog_of_log_open (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (hh : ∀ m ∈ Icc 1 ((r - 1) / 2), ∀ F : PowerSeries ℤ_[r], IsTubePrimitive r A m F →
      Restricted r F → ∀ φ : OInt r A, IsTubeIdeal r A (Ideal.span {φ}) →
      ∀ b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (Ideal.span {φ})) b →
        Algebra.trace ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) b = 0)
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D) :
    ∃ L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]),
      (∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
        IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
        ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
          L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
              - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
            = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c)) ∧
      ∀ x₀ y₀ : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → IsUnit y₀ →
        ∀ m ∈ Icc 1 ((r - 1) / 2),
          (r : ℤ_[r]) ∣ L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m
            * ((m : ℤ_[r]) * y₀) - x₀ ^ m :=
  tubeLog_of_pieces r h7 A hA
    (fun F hF I hI => by
      have := hI.1
      have := hI.2.1
      exact LOGi_value_proved h7 A F hF _ (Ideal.Quotient.mkₐ ℤ_[r] I) hI.2.2)
    hh
    (fun F I₁ I₂ h₁ h₂ => LOGj_mul_proved h7 A hA F I₁ I₂ h₁ h₂)
    hm1
    (fun I hI h0 => LOGm2_principal_proved h7 A hA I hI h0)
    (fun m hm F hF hFr x₀ y₀ x y h₀ h hu hx hy b₀ b hb₀ hb =>
      LOGtie_disc_proved h7 A hA m hm F hF hFr x₀ y₀ x y h₀ h hu hx hy b₀ b hb₀ hb)

/-- **LOG-t from the four reduced leaves (`TubeWeierstrassMod`, `LagrangeBurmannMod`,
`MoveInfIrred`, `MoveCuspIrred`).** Applies `LOGh_abel_of_weierstrass_lb` and
`LOGm_moving_of_moveIrred` to `LOGt_tubeLog_of_log_open`. -/
theorem LOGt_tubeLog_of_four_open (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (hW : TubeWeierstrassMod r A) (hLB : LagrangeBurmannMod r)
    (hInf : MoveInfIrred r A) (hCusp : MoveCuspIrred r A) :
    ∃ L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]),
      (∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
        IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
        ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
          L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
              - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
            = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c)) ∧
      ∀ x₀ y₀ : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → IsUnit y₀ →
        ∀ m ∈ Icc 1 ((r - 1) / 2),
          (r : ℤ_[r]) ∣ L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m
            * ((m : ℤ_[r]) * y₀) - x₀ ^ m :=
  LOGt_tubeLog_of_log_open h7 A hA
    (fun m hm F hF hFr φ hφ b hb =>
      LOGh_abel_of_weierstrass_lb h7 A hA m hm F hF hFr φ hφ b hb hW hLB)
    (fun D => LOGm_moving_of_moveIrred h7 A hA hq hInf hCusp D)

/-- **Join theorem 1: `D01L_logData` from the three pre-split open statements (`LOGh_abel`,
`LOGm_moving`, `MattuckQp`).** Has the exact conclusion and leading hypotheses of `D01L_logData`
in the bridge specification. -/
theorem D01L_logData_of_log_open (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0)
    (hh : ¬(r : ℤ) ∣ A → ∀ m ∈ Icc 1 ((r - 1) / 2), ∀ F : PowerSeries ℤ_[r],
      IsTubePrimitive r A m F → Restricted r F → ∀ φ : OInt r A,
      IsTubeIdeal r A (Ideal.span {φ}) →
      ∀ b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (Ideal.span {φ})) b →
        Algebra.trace ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) b = 0)
    (hm1 : ¬(r : ℤ) ∣ A → ∀ [IsSmooth ℚ_[r] r (A : ℚ_[r])],
      ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
        IsTubeIdeal r A I ∧ tubeCls r A I = D)
    (hM : MattuckQp) : Nonempty (LogData r A) := by
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  have hAr : ¬(r : ℤ) ∣ A := not_dvd_of_legendre r hA
  have : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) hA0
  have : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  obtain ⟨L₀, htie, hpts⟩ := LOGt_tubeLog_of_log_open h7 A hAr (hh hAr) (hm1 hAr)
  obtain ⟨L, hadd, hL⟩ := LOGx_extend_proved h7 A hA0 L₀
  have hgen : FixedGen r A := FixedGen_of_mattuck h7 A hA hM
  exact ⟨⟨L, isLog_of_pieces r h7 A hA L₀ htie hpts L hadd hL hgen⟩⟩

/-- **Join theorem 2: `D01L_logData` directly from the five reduced open leaves
(`TubeWeierstrassMod`, `LagrangeBurmannMod`, `MoveInfIrred`, `MoveCuspIrred`, `MattuckQp`).**
Has the exact conclusion and leading hypotheses of `D01L_logData` in
the bridge specification. -/
theorem D01L_logData_of_five_open (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0)
    (hW : ¬(r : ℤ) ∣ A → TubeWeierstrassMod r A)
    (hLB : LagrangeBurmannMod r)
    (hInf : ¬(r : ℤ) ∣ A → ∀ [IsSmooth ℚ_[r] r (A : ℚ_[r])], MoveInfIrred r A)
    (hCusp : ¬(r : ℤ) ∣ A → ∀ [IsSmooth ℚ_[r] r (A : ℚ_[r])], MoveCuspIrred r A)
    (hM : MattuckQp) : Nonempty (LogData r A) :=
  D01L_logData_of_log_open h7 A hA hq
    (fun hAr m hm F hF hFr φ hφ b hb =>
      LOGh_abel_of_weierstrass_lb h7 A hAr m hm F hF hFr φ hφ b hb (hW hAr) hLB)
    (fun hAr _ D => LOGm_moving_of_moveIrred h7 A hAr hq (hInf hAr) (hCusp hAr) D)
    hM

end Join

end GenFermat.Bridge

end
