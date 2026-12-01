/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeSetting
public import GenFermat.FiveFiveBridgeAnchor
public import GenFermat.FiveFiveDisc
public import GenFermat.FiveFiveTests
public import GenFermat.FiveFiveSkeleton
public import GenFermat.FiveFiveFlag
public import GenFermat.OddHyperellipticDescent
public import GenFermat.FiveFiveBridgeArith
public import GenFermat.FiveFiveBridgeIrred
public import GenFermat.OddHyperellipticNorm
public import GenFermat.FiveFiveBridgeDescent
public import GenFermat.FiveFiveBridgeLogTangent
public import GenFermat.FiveFiveBridgeEigen
public import GenFermat.FiveFiveBridgeModules
public import GenFermat.FiveFiveBridgeQStable
public import GenFermat.FiveFiveBridgeDescentData
public import GenFermat.FiveFiveBridgeTorsionGlobal
public import GenFermat.FiveFiveBridgeLogData
public import GenFermat.FiveFiveBridgeTorsionLocal
public import GenFermat.FiveFiveLogSmall
public import GenFermat.FiveFiveLogUnique
public import GenFermat.FiveFiveLogAssembly
public import GenFermat.FiveFiveBridgeGlobalInj
public import GenFermat.FiveFiveLogPoints
public import GenFermat.FiveFiveLogInvPow
public import GenFermat.FiveFiveBridgeLocalInj
public import GenFermat.FiveFiveBridgeDescentQ
public import GenFermat.FiveFiveLogPointCong
public import GenFermat.FiveFiveLogXi
public import GenFermat.FiveFiveBridgeTorsionC03
public import GenFermat.FiveFiveBridgeNonpoint
public import GenFermat.FiveFiveBridgeTorsionC04
public import GenFermat.FiveFiveBridgeClassPart
public import GenFermat.FiveFiveBridgeG11
public import GenFermat.FiveFiveLogConstructJoin
public import GenFermat.FiveFiveBridgeG09
public import GenFermat.FiveFiveBridgeG12
public import GenFermat.FiveFiveLogMattuck
public import GenFermat.FiveFiveBridgeGeomDiv
public import GenFermat.FiveFiveLogCM3
public import GenFermat.FiveFiveLogCH2
public import GenFermat.FiveFiveLogLevelTwo2
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Tactic

/-!
# The fifth-powers theorem for the covered exponents

Names, statements and proofs are those of the skeleton, unchanged; only the docstrings were
updated to the closed state.

**Headline.** `GenFermat.Bridge.no_solution_of_covered`: for a covered prime `r`
(`GenFermat.FiveFive.Covered r`), assuming four published theorems by name
(`Known.KummerRadicalClassGalois`, `Known.LeopoldtReflectionZeroGalois`,
`Known.DahmenSiksekFiveDvdAt r`, `Known.BCDFSecondCaseAt r`), there is no primitive solution of
signature `(5, 5, r)`, `(5, r, 5)` or `(r, 5, 5)`. Its east end `discOne_of_covered` proves
`GenFermat.FiveFive.DiscOne r` through `discOne_of_bridge` (`GenFermat/FiveFiveBridgeSetting.lean`) from the
gap theorems below, each of which cites a theorem proved in `GenFermat/`.

Layout.

* Section 5: the gaps. `D01`, `D01L`, `D03`: an anchored instance with a tied logarithm exists and
  has a level-two model (kind D). `G01` to `G16` and `LOG-*`: a property of **every** anchored
  instance (kinds T and O). `C02n`, `C02`, `C05`: statements about objects Lean already has; they
  are consumed by the constructions, not by the assembly. `M20` is proved here from Mathlib. The
  gaps proved elsewhere under the skeleton's names (`G04` to `G06`, `G08`, `G17` to `G19`, `G21`,
  `G22`, `D01a`, `D02`, `C01`, `C03`, `C04`, `LOG-a0`, `LOG-b` to `LOG-f`, `LOG-e1K`, `LOG-e1P`,
  `LOG-e3`) are cited from their files.
* Section 6: the east end `discOne_of_covered` and the headline `no_solution_of_covered`.

Kinds: **T** textbook or published fact absent from Mathlib; **O** ours (paper proof in
the written proof); **D** a missing object; **M** proved here from Mathlib.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

/-!
## 5. The gaps

Every statement below is either about objects Lean already has (`C02n`, `C02`, `C05`), or says
that an anchored instance exists (`D01`, `D01L`; kind D), or is a property of **every** anchored
instance (`G01` to `G16`, `D03`, `LOG-*`). None speaks about a chosen instance.
-/

section Arith

variable {r : ℕ} [Fact r.Prime]

/-!
**G18** (`G18_legendre_Ar`) and **G19** (`G19_fermatQuotient_Ar`) are proved in
`GenFermat/FiveFiveBridgeArith.lean`.
-/

/-- **M20 (kind M, proved).** `A_r ≡ 5 (mod r)`: Fermat's little theorem. -/
theorem M20_Ar_cast (h7 : 7 ≤ r) : ((Ar r : ℤ) : ZMod r) = 5 := by
  have h4 : ((4 : ℕ) : ZMod r) ≠ 0 := natCast_ne_zero' (by norm_num) (by omega)
  have h4' : (4 : ZMod r) ≠ 0 := by exact_mod_cast h4
  unfold Ar
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one h4', ZMod.pow_card, one_mul]

/-!
**G21** (`G21_gammaA_Ar`) and **G22** (`G22_delta`) are proved in
`GenFermat/FiveFiveBridgeArith.lean`.
-/

end Arith

section Gaps

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-!
### The logarithm

The missing object is `LogData` (`GenFermat/FiveFiveBridgeLogData.lean`): `D01L` says one exists.
D01, G14, G15, G16 and D03 are derived below from `D01L`, `LOG-k` and `LOG-b` to `LOG-f`, with
their statements unchanged. `LogData` is ours, not a published theorem: it is not a `Known`.
-/

/-- **LOG-h-W.**
Weierstrass trace representation of non-unit principal tube ideals modulo `r ^ n`. Proved:
`GenFermat.Bridge.LOGh_weierstrass_proved`. Not used by the east end. -/
theorem LOGh_weierstrass (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) :
    TubeWeierstrassMod r A :=
  LOGh_weierstrass_proved h7 A hA

/-- **LOG-h-LB.**
Division-free Lagrange–Bürmann trace congruence modulo `r ^ n`. Proved:
`GenFermat.Bridge.LOGh_lb_proved`. Not used by the east end. -/
theorem LOGh_lb (h7 : 7 ≤ r) : LagrangeBurmannMod r :=
  LOGh_lb_proved h7

open GenFermat.OddHyperelliptic in
/-- **LOG-m-inf.**
Moving higher-degree irreducible Mumford ideals at infinity onto the tube. Proved:
`GenFermat.Bridge.LOGm_inf_proved` (`GenFermat/FiveFiveLogCM3.lean`). Not used by the east end. -/
theorem LOGm_inf (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) [IsSmooth ℚ_[r] r (A : ℚ_[r])] :
    MoveInfIrred r A :=
  LOGm_inf_proved h7 A hA

open GenFermat.OddHyperelliptic in
/-- **LOG-m-cusp.**
Moving higher-degree irreducible cusp Mumford ideals onto the tube under `CuspRegular r A`. Proved:
`GenFermat.Bridge.LOGm_cusp_proved` (`GenFermat/FiveFiveLogCM3.lean`). Not used by the east end. -/
theorem LOGm_cusp (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) [IsSmooth ℚ_[r] r (A : ℚ_[r])] :
    MoveCuspIrred r A :=
  LOGm_cusp_proved h7 A hA

/-- **D01L (kind D; the missing object; -/
theorem D01L_logData (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) : Nonempty (LogData r A) :=
  D01L_logData_proved h7 A hA hq

/-- **LOG-k (kind O, large; section 9).** Level two for every logarithm of the standard object. -/
theorem LOGk_levelTwo (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A) : LevelTwoStd r A D :=
  LOGk_levelTwo_proved h7 A hA hq D

/-!
`LOGa0_fixed` is proved: `GenFermat/FiveFiveLogSmall.lean`.
-/

/-- **LOG-a (kind O; the lemma lacks: the tie determines the logarithm).** Any tied `logZ` of any
 anchored instance is `D.L` on fixed elements, coordinates `1, …, g`. Proved:
 `GenFermat.Bridge.LOGa_unique_of_LOGa0` applied to the proved `LOGa0_fixed`. -/
theorem LOGa_unique (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) (S : Setting r A)
    (a : S.Anchor) (hlog : a.LogTie) (x : S.JL) (hx : ∀ σ, S.sL σ x = x) :
    ∀ m ∈ Icc 1 ((r - 1) / 2), S.logZ x m = D.L (a.eL x) m :=
  LOGa_unique_of_LOGa0 h7 A hA0 D S a hlog (LOGa0_fixed S a) x hx

/-!
`LOGb_D01` is proved: `GenFermat/FiveFiveLogSmall.lean`. `LOGc_G15`, `LOGd_G16` and
`LOGf_D03` are proved: `GenFermat/FiveFiveLogAssembly.lean`. `LOGe1K_invPowUnr` is proved:
`GenFermat/FiveFiveLogInvPow.lean`. `LOGe1P_pointCong` is proved:
`GenFermat/FiveFiveLogPointCong.lean`. `LOGe3_span` is proved: `GenFermat/FiveFiveLogSmall.lean`.
-/

open GenFermat.OddHyperelliptic in
/-- **LOG-e1 (kind O; derived  from LOG-e1K, proved  as `GenFermat.Bridge.invPowUnr`, and LOG-e1P,
 proved  as `GenFermat.Bridge.pointCong`: `GenFermat.Bridge.LOGe1_points_of_invPow_point`,
 `GenFermat/FiveFiveLogPoints.lean`; Lemma 7.6, formulas (7.1), (7.2) and the comparison).** For
 `ℤ_r`-points `P_i` with unit `y` and integers `n_i`: if `∑ n_i Ω₁((x_i ^ m / (m y_i))_m) = 0`
 then `∑ n_i [P_i - ∞]` has trivial descent value over `K_λ`, that is `∏ (y_i - √A) ^ n_i` is an
 `r`-th power in `K_λ(√A)`. No logarithm of the Jacobian occurs. -/
theorem LOGe1_points (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth (Kl r) r (A : Kl r)] (k : ℕ) (px py : Fin k → ℤ_[r]) (n : Fin k → ℤ)
    (hc : ∀ i, py i ^ 2 = px i ^ r + (A : ℤ_[r])) (hu : ∀ i, IsUnit (py i))
    (h : ∑ i, (n i : ZMod r) * Omega1 r (A : ZMod r) (gammaA r A)
        (fun m => PadicInt.toZMod (px i) ^ m * ((m : ZMod r) * PadicInt.toZMod (py i))⁻¹) = 0) :
    ∑ i, n i • J.descent (ofPoint (ℓ := r) (A := (A : Kl r))
      (algebraMap ℚ_[r] (Kl r) (px i)) (algebraMap ℚ_[r] (Kl r) (py i))) = 0 :=
  LOGe1_points_of_invPow_point h7 A hA k px py n hc hu h (invPowUnr r A) (pointCong A)

/-- **LOG-e (kind O, assembly; Depends on: LOG-a, LOG-e1, LOG-e3 and the tie `Φloc_tie`. -/
theorem LOGe_G14 (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) (D : LogData r A)
    (S : Setting r A) (a : S.Anchor) (hlog : a.LogTie) (𝔇 : DescentData S) (b : 𝔇.Anchor a) :
    𝔇.XiOmega :=
  LOGe_G14_proved h7 A hA D S a hlog 𝔇 b

/-- **D01 (kind D; derived ).** An anchored `Setting` with a tied logarithm exists for
the curve `y ^ 2 = x ^ r + A`, under the hypotheses of section 7. Proved from D01L and
LOG-b. -/
theorem D01_setting (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) :
    ∃ (S : Setting r A) (a : S.Anchor), a.LogTie := by
  obtain ⟨D⟩ := D01L_logData h7 A hA hq
  exact LOGb_D01 h7 A (ne_zero_of_legendre hA) D

/-!
**D01a** (`D01a_modules`) is proved in `GenFermat/FiveFiveBridgeModules.lean`: an
anchored instance exists (`theSetting`, `theAnchor`; its logarithm is zero, so it does not
satisfy `LogTie` and says nothing about D01). **D02** is proved: `GenFermat.Bridge.D02_descent` in
`GenFermat/FiveFiveBridgeDescentData.lean`.
-/

/-- **D03 (kind O; the hypothesis of `LogLatticeModel.fil_two_killed`).** For an anchored
`Setting` with a tied logarithm: an instance of `GenFermat.FiveFiveFlag.LogLatticeModel` exists whose
second step contains `log E mod r` for every `E ∈ J(ℚ_r) ∩ lam ^ 2 J(K_λ)`. Equivalently: for
every such `E` the vector `log E mod r` agrees on the coordinates `1, …, g` with a finite sum of
vectors of `TubeDatum`s of level 2. Lemmas 9.2 to 9.10 and the first half of the proof
of Theorem 9.11. General `A`. Derived  from D01L, LOG-k and LOG-f. -/
theorem D03_levelTwoModel (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (S : Setting r A) (a : S.Anchor) (hlog : a.LogTie) :
    S.LevelTwoModel := by
  obtain ⟨D⟩ := D01L_logData h7 A hA hq
  exact LOGf_D03 h7 A (ne_zero_of_legendre hA) D (LOGk_levelTwo h7 A hA hq D) S a hlog

/-!
### The global step

**C03 (kind T)** is proved: `GenFermat.Bridge.C03_torsionFree_global`,
`GenFermat/FiveFiveBridgeTorsionC03.lean`. No `(1 - ζ)`-torsion in
the group of `y ^ 2 = x ^ r + A_r` over `ℚ(ζ_r)`. Lemma 8.2(a).
-/

/-- **G01 (kind T).** `lam` kills nothing in the completion of `J(K)`. Lemma 8.2(a),
(b); then the bridge specification (a `lam`-torsion-free group has a `lam`-torsion-free completion).
Proved from C03 by `GenFermat.Bridge.G01_of_C03`. -/
theorem G01_torsionFree_global (h7 : 7 ≤ r) (S : Setting r (Ar r)) (a : S.Anchor) : S.TFK :=
  G01_of_C03 h7 (fun ζ hζ hζ1 D hD => C03_torsionFree_global r h7 ζ hζ hζ1 D hD) S a

/-!
**C04 (kind T)** is proved: `GenFermat.Bridge.C04_torsionFree_local`,
`GenFermat/FiveFiveBridgeTorsionC04.lean`. No `(1 - ζ)`-torsion in
the group of `y ^ 2 = x ^ r + A` over `ℚ_r(ζ_r)`, when `A` is not a square modulo `r`.
Lemma 7.1 (first paragraph).
-/

/-- **G02 (kind T).** `lam` kills nothing in the completion of `J(K_λ)`, when `A` is not a
square modulo `r`. Lemma 7.1 (first paragraph), Lemma 8.2(a), (c); then the bridge specification. General `A`. Proved from C04 by `GenFermat.Bridge.G02_of_C04_gen`. -/
theorem G02_torsionFree_local (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (S : Setting r A) (a : S.Anchor) : S.TFL :=
  G02_of_C04_gen h7 A hA (fun ζ hζ hζ1 D hD => C04_torsionFree_local r h7 A hA ζ hζ hζ1 D hD) S a

open GenFermat.OddHyperelliptic in
/-- **G03w (kind T).** H3(b) for `k = K` on the west's group: a class of `J(K)` with trivial
descent value is `(1 - ζ)` times a class (Schaefer, Prop. 3.4). Stated ; proved with
no published theorem assumed: `GenFermat.Bridge.G03w_descent_injective_J_proved`. -/
theorem G03w_descent_injective_J (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (ζ : Kg r)
    (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1) [IsSmooth (Kg r) r (A : Kg r)]
    (D : J (Kg r) r (A : Kg r)) (hD : J.descent D = 0) : ∃ D₁, D = J.lam ζ hζ D₁ :=
  G03w_descent_injective_J_proved h7 A hA0 ζ hζ hζ1 D hD

/-- **G03 (kind T; derived ).** The descent map is injective on `J(K) / lam J(K)`.
H3(b) for `k = K`, with Lemma 8.2(b). General `A`. Proved:
`GenFermat.Bridge.G03_descent_injective_global_of_west` (`GenFermat/FiveFiveBridgeGlobalInj.lean`) applied
to G03w. -/
theorem G03_descent_injective_global (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (S : Setting r A)
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.PhiInj :=
  G03_descent_injective_global_of_west h7 A hA0 (fun ζ hζ hζ1 _ D hD =>
    G03w_descent_injective_J h7 A hA0 ζ hζ hζ1 D hD) S a 𝔇 b

/-!
**G04** (`G04_descent_localises`), **G05** (`G05_descent_kills_lam_local`) and **G06**
(`G06_descent_equivariant`) are proved in `GenFermat/FiveFiveBridgeDescent.lean`.
-/

open Polynomial GenFermat.OddHyperelliptic NumberField in
/-- **G07n (kind O).** The kernel of G07 found : for a maximal ideal of the coordinate
ring over `ℚ(ζ_r)`, prime to `x`, that is not the ideal of a rational point with `y₀ ≠ 0`, the
class `deltaClass` lies in `𝒬` (the valuation condition at every prime and the norm condition).
Lemma 8.3(a). Proved: `GenFermat.Bridge.G07n_inQ_nonpoint_proved`. -/
theorem G07n_inQ_nonpoint (h7 : 7 ≤ r) [IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r)]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
    (𝔪 : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r))) (hm : 𝔪.IsMaximal)
    (hnp : ¬∃ x₀ y₀ : Kg r, y₀ ^ 2 = x₀ ^ r + ((Ar r : ℤ) : Kg r) ∧ y₀ ≠ 0 ∧
      𝔪 = pointIdeal (ℓ := r) (A := ((Ar r : ℤ) : Kg r)) x₀ y₀)
    (h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x (Kg r) r ((Ar r : ℤ) : Kg r)} = ⊤) :
    inQStd r (Ar r) (deltaClass 𝔪 h𝔪) :=
  G07n_inQ_nonpoint_proved h7 𝔪 hm hnp h𝔪

/-- **G07 (kind O; derived ).** The image of the descent map lies in `𝒬`. Lemma 8.3(a). Proved: `GenFermat.Bridge.G07_of_maximal_nonpoint` (`GenFermat/FiveFiveBridgeDescentQ.lean`)
applied to G07n. -/
theorem G07_descent_image_in_Q (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.PhiInQ :=
  G07_of_maximal_nonpoint h7 S a 𝔇 b (fun 𝔪 hm hnp h𝔪 => G07n_inQ_nonpoint h7 𝔪 hm hnp h𝔪)

/-!
**G08** is proved: `GenFermat.Bridge.G08_eigen_decomposition` in `GenFermat/FiveFiveBridgeQStable.lean`.
-/

/-- **G09 (kind T; Lemma 8.5. -/
theorem G09_kummer_duality (hKRC : Known.KummerRadicalClassGalois)
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.Kummer :=
  G09_kummer_duality_of_galoisKnown hKRC h7 hC2 S a 𝔇 b

open Polynomial GenFermat.OddHyperelliptic NumberField in
/-- **G10c (kind T: the class-group half of Lemma 8.4).** In `F = ℚ(ζ_r, √A_r)`, for odd
`ν` with zero `χ₅ ω ^ ν`-part of the class group: a unit `u` of `F` whose class lies in `𝒬` and is a
`ν`-eigenvector has the class of a unit of the ring of integers. Stated . Proved:
`GenFermat.Bridge.G10c_classPart_proved` (`GenFermat/FiveFiveBridgeClassPart.lean`). SC:
`h(ℚ(ζ₇, √5)) = 1`, `h(ℚ(ζ₁₁, √5)) = 2`. -/
theorem G10c_classPart (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (ν : ℤ)
    (u : (Fg r (Ar r))ˣ) (hν : Odd ν) (hcl : ¬ClNonzeroStd r (Ar r) ν)
    (hQ : inQStd r (Ar r) (unitClass r u))
    (heig : ∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := Ar r) ζ hζ x : Fg r (Ar r) →+* Fg r (Ar r)) :
        Fg r (Ar r) →* Fg r (Ar r)) u) = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u) :
    ∃ ε : (𝓞 (Fg r (Ar r)))ˣ, unitClass r u =
      unitClass r (Units.map (algebraMap (𝓞 (Fg r (Ar r))) (Fg r (Ar r))).toMonoidHom ε) :=
  G10c_classPart_proved h7 ζ hζ ν u hν hcl hQ heig

/-- **G10 (kind T; derived ).** For odd `ν`, if the `χ₅ ω ^ ν`-part of the class group
is zero then `𝒬^(ν) = 0`. Lemma 8.4. Proved:
`GenFermat.Bridge.G10_units_odd_of_classPart` (`GenFermat/FiveFiveBridgeLocalInj.lean`) applied to G10c. -/
theorem G10_units_odd (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.UnitsOdd :=
  G10_units_odd_of_classPart h7 hC2 (fun ζ hζ ν u hν hcl hQ heig =>
    G10c_classPart h7 ζ hζ ν u hν hcl hQ heig) S a 𝔇 b

/-- **G11 (kind T).** The `χ₅ ω⁻¹`-part of `Cl(F) ⊗ ℤ_r` is zero. Lemma 8.6(a): Stickelberger (H4),
 the congruence H5 at `n = 2`, and `B_(2,χ₅) = 4/5`. -/
theorem G11_class_group_minus_one (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClMinusOne :=
  G11_class_group_minus_one_proved h7 hC2 S a 𝔇 b

/-- **G12 (kind T).** Under (C4), every `χ₅ ω ^ ν`-part of `Cl(F) ⊗ ℤ_r` is zero. Lemma 8.6(b): H4, H5, Leopoldt's reflection theorem (H6), [S5], and the class number of
`ℚ(√5)` [S6]. Proved from the published theorem `Known.LeopoldtReflectionZeroGalois`, carried as
a named hypothesis: `GenFermat.Bridge.G12_class_group_all_of_galoisKnown`. -/
theorem G12_class_group_all (hLeo : Known.LeopoldtReflectionZeroGalois)
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (hC4 : BernoulliTest r)
    (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClAll :=
  G12_class_group_all_of_galoisKnown hLeo h7 hC2 hC4 S a 𝔇 b

/-! ### The local step -/

open GenFermat.OddHyperelliptic in
/-- **G13w (kind T, outside the printed domain).** H3(b) for `k = K_λ` on the west's group: a class
 of `J(K_λ)` with trivial descent value is `(1 - ζ)` times a class. Schaefer (arXiv 1507.08325),
 Theorem 2.3 and Prop. 3.4 (printed for number fields only). Stated ; The local twin of G03w. -/
theorem G13w_descent_injective_J_local (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth (Kl r) r (A : Kl r)] (ζ : Kl r) (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1)
    (D : J (Kl r) r (A : Kl r)) (hD : J.descent D = 0) : ∃ D₁, D = J.lam ζ hζ D₁ :=
  G13w_descent_injective_J_local_proved h7 A hA ζ hζ hζ1 D hD

/-- **G13 (kind T; derived ).** The local descent map is injective on
`J(K_λ) / lam J(K_λ)`. H3(b) for `k = K_λ`, with Lemma 8.2(c). General `A`. Proved:
`GenFermat.Bridge.G13_descent_injective_local_of_J` (`GenFermat/FiveFiveBridgeLocalInj.lean`) applied to
G13w. -/
theorem G13_descent_injective_local (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (S : Setting r A) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.PhilocInj :=
  G13_descent_injective_local_of_J h7 A hA (fun ζ hζ hζ1 D hD =>
    G13w_descent_injective_J_local h7 A hA ζ hζ hζ1 D hD) S a 𝔇 b

/-- **G14 (kind O).** On `J(ℚ_r)`: if `Ω₁(log E) ≡ 0` then the local descent value of `E` is
trivial. Lemma 7.6. General `A`. Derived  from D01L and LOG-e. -/
theorem G14_xi_eq_omega1 (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (S : Setting r A) (a : S.Anchor) (hlog : a.LogTie)
    (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.XiOmega := by
  obtain ⟨D⟩ := D01L_logData h7 A hA hq
  exact LOGe_G14 h7 A hA D S a hlog 𝔇 b

/-- **G15 (kind T + O).** The logarithm is a bijection from `J(ℚ_r)` onto `ℤ_r ^ g`. Lemma 7.3 ("(L0)") and the remark after Lemma 8.2. General `A`. Derived  from D01L and
LOG-c. -/
theorem G15_log_iso (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (S : Setting r A) (a : S.Anchor) (hlog : a.LogTie) :
    S.LogIso := by
  obtain ⟨D⟩ := D01L_logData h7 A hA hq
  exact LOGc_G15 h7 A (ne_zero_of_legendre hA) D S a hlog

/-- **G16 (kind O).** `log [P_⋆ - ∞] ≡ I_⋆ (mod r)`. Corollary 7.4. Derived  from D01L (at `A = A_r`, its hypotheses from G18, G19) and LOG-d. -/
theorem G16_log_star (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (hC3 : ¬Wieferich r)
    (S : Setting r (Ar r)) (a : S.Anchor) (hlog : a.LogTie) : S.LogStar := by
  obtain ⟨D⟩ := D01L_logData h7 (Ar r) (G18_legendre_Ar h7 hC2) (G19_fermatQuotient_Ar h7 hC3)
  exact LOGd_G16 h7 D S a hlog

/-!
**G17** (`G17_log_tangent`) is proved in `GenFermat/FiveFiveBridgeLogTangent.lean`.
-/

end Gaps

/-! ### Statements about objects Lean already has (consumed by D02, G01, G02, G07 to G12) -/

section Concrete

open Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain

/-!
**C01** (`C01_normLeadingCoeffPow`) is proved in `GenFermat/OddHyperellipticNorm.lean`.
-/

/-- **C02n (kind E).** The kernel of C02 found : the valuation condition for a maximal
ideal of the coordinate ring, prime to `x`, that is not the ideal of a rational point with
`y₀ ≠ 0`. Proved: `GenFermat.Bridge.C02n_valuationDivisible_nonpoint_proved`. SC: 201 ideals over `ℚ`,
`r = 3, 5, 7, 11`, no failure. -/
theorem C02n_valuationDivisible_nonpoint (K : Type) [Field K] (r : ℕ) (hr : r.Prime) [Fact (Odd r)]
    (A : K) (hA : A = 4 ^ (r - 1) * 5 ^ r) [IsSmooth K r A]
    [Fact (Irreducible (X ^ 2 - C A : K[X]))] [NumberField (DescentAlg K A)]
    (𝔔 : HeightOneSpectrum (𝓞 (DescentAlg K A))) (h5 : (5 : 𝓞 (DescentAlg K A)) ∉ 𝔔.asIdeal)
    (𝔪 : Ideal (CoordRing K r A)) (hm : 𝔪.IsMaximal)
    (hnp : ¬∃ x₀ y₀ : K, y₀ ^ 2 = x₀ ^ r + A ∧ y₀ ≠ 0 ∧ 𝔪 = pointIdeal (ℓ := r) (A := A) x₀ y₀)
    (h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x K r A} = ⊤) :
    𝔔.valuationOfNeZeroMod (K := DescentAlg K A) r (Additive.toMul (deltaClass 𝔪 h𝔪)) = 1 :=
  C02n_valuationDivisible_nonpoint_proved K r hr A hA 𝔔 h5 𝔪 hm hnp h𝔪

/-- **C02 (kind O; derived  from C02n: `GenFermat.Bridge.C02_valuationDivisibleAny_of_nonpoint`).** For
 the curve `y ^ 2 = x ^ r + A_r` over a number field `K` not containing `√5`, an ideal `I` prime
 to `(x)`, of any degree, and a prime `𝔔` of `F = K(√A_r)` not above 5: `r` divides the
 valuation at `𝔔` of the descent value of `I`. -/
theorem C02_valuationDivisibleAny (K : Type) [Field K] (r : ℕ) (hr : r.Prime) [Fact (Odd r)]
    (A : K) (hA : A = 4 ^ (r - 1) * 5 ^ r) [IsSmooth K r A]
    [Fact (Irreducible (X ^ 2 - C A : K[X]))] [NumberField (DescentAlg K A)]
    (I : Ideal (CoordRing K r A)) (hI : I ⊔ Ideal.span {CoordRing.x K r A} = ⊤)
    (𝔔 : HeightOneSpectrum (𝓞 (DescentAlg K A))) (h5 : (5 : 𝓞 (DescentAlg K A)) ∉ 𝔔.asIdeal) :
    𝔔.valuationOfNeZeroMod r (Additive.toMul (deltaClass I hI)) = 1 :=
  C02_valuationDivisibleAny_of_nonpoint K r hr A hA I hI 𝔔 h5
    (fun 𝔪 hm hnp h𝔪 => C02n_valuationDivisible_nonpoint K r hr A hA 𝔔 h5 𝔪 hm hnp h𝔪)

/-- **C05 (kind T, small; added ).** `X ^ 2 - A_r` is irreducible over `ℚ(ζ_r)`:
`√5 ∉ ℚ(ζ_r)`, because the quadratic subfield of `ℚ(ζ_r)` is `ℚ(√±r)` (section 8,
preamble). With it `F = K(√A_r)` is a field and, being finite over `ℚ`, a number field. Consumed
by G07 to G12; not used by the Lean assembly. Proved: `GenFermat.Bridge.C05_irreducible_global'`
(`GenFermat/FiveFiveBridgeIrred.lean`). -/
theorem C05_irreducible_global (r : ℕ) [NeZero r] [Fact r.Prime] (h7 : 7 ≤ r) :
    Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]) := by exact C05_irreducible_global' r h7

end Concrete

/-! ## 6. The east end and the headline -/

/-- **The east end.** For a covered prime `r` (`GenFermat.FiveFive.Covered r`: prime, `r ≥ 7`, tests
(C1) to (C5)), the statement `GenFermat.FiveFive.DiscOne r`: the curve `5 Y ^ 2 = 4 X ^ r + 1` has no
rational point other than `(1, 1)` in the `r`-adic residue disc of `(1, 1)`.

Proved through `discOne_of_bridge` (`GenFermat/FiveFiveBridgeSetting.lean`): `D01` gives an anchored
instance with a tied logarithm, `D02` its descent data, and the gap theorems of section 5 (each
proved, two of them from the published theorems `Known.KummerRadicalClassGalois` (G09) and
`Known.LeopoldtReflectionZeroGalois` (G12)), `G04` to `G06`, `G08`, `G17` (`GenFermat/`), `G18`, `G19`,
`G21`, `G22` (`GenFermat/FiveFiveBridgeArith.lean`) and `M20` are applied to that instance. It uses
(C2), (C3), (C4), (C5) and `r ≥ 7`; it does not use (C1). `C01` to `C05` are not used by this
proof. -/
theorem discOne_of_covered {r : ℕ} (hKRC : Known.KummerRadicalClassGalois)
    (hLeo : Known.LeopoldtReflectionZeroGalois) (hc : Covered r) : DiscOne r := by
  obtain ⟨hr, h7, -, hC2, hC3, hC4, hC5⟩ := hc
  have : Fact r.Prime := ⟨hr⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact (Odd r) := ⟨hr.odd_of_ne_two (by omega)⟩
  have hA := G18_legendre_Ar h7 hC2
  have hq := G19_fermatQuotient_Ar h7 hC3
  have hA0 := Ar_ne_zero r
  obtain ⟨S, a, hlog⟩ := D01_setting h7 (Ar r) hA hq
  obtain ⟨𝔇, ⟨b⟩⟩ := D02_descent h7 (Ar r) hA0 S a
  exact discOne_of_bridge h7 S 𝔇 hA hq (M20_Ar_cast h7) (G21_gammaA_Ar h7) (G22_delta h7) hC5
    (G01_torsionFree_global h7 S a) (G02_torsionFree_local h7 _ hA S a)
    (G03_descent_injective_global h7 _ hA0 S a 𝔇 b) (G04_descent_localises h7 _ hA0 S a 𝔇 b)
    (G05_descent_kills_lam_local h7 _ hA0 S a 𝔇 b) (G06_descent_equivariant h7 hC2 S a 𝔇 b)
    (G07_descent_image_in_Q h7 hC2 S a 𝔇 b) (G08_eigen_decomposition h7 hC2 S a 𝔇 b)
    (G09_kummer_duality hKRC h7 hC2 S a 𝔇 b) (G10_units_odd h7 hC2 S a 𝔇 b)
    (G11_class_group_minus_one h7 hC2 S a 𝔇 b) (G12_class_group_all hLeo h7 hC2 hC4 S a 𝔇 b)
    (G13_descent_injective_local h7 _ hA S a 𝔇 b) (G14_xi_eq_omega1 h7 _ hA hq S a hlog 𝔇 b)
    (G15_log_iso h7 _ hA hq S a hlog) (G16_log_star h7 hC2 hC3 S a hlog)
    (G17_log_tangent h7 hC2 hC3 S a hlog) (D03_levelTwoModel h7 _ hA hq S a hlog)

/-- **The fifth-powers theorem for a covered exponent.** Let `r` be a covered
prime (`GenFermat.FiveFive.Covered r`: `r` prime, `r ≥ 7`, and the five tests (C1) to (C5)). Assume
the four published theorems, each a named hypothesis:
`Known.KummerRadicalClassGalois` and `Known.LeopoldtReflectionZeroGalois` (Leopoldt 1958),
`Known.DahmenSiksekFiveDvdAt r` (Dahmen–Siksek, Prop. 3.3) and `Known.BCDFSecondCaseAt r`
(Billerey–Chen–Dieulefait–Freitas, Thm 3). Then there are no positive, pairwise coprime natural
numbers `A, B, C` with `A ^ 5 + B ^ 5 = C ^ r`, nor with `A ^ 5 + B ^ r = C ^ 5`, nor with
`A ^ r + B ^ 5 = C ^ 5`.

Stage 1 (`no_solution_of_covered_of_discOne`, `GenFermat/FiveFiveBridgeSetting.lean`) applied to the
east end `discOne_of_covered`. -/
theorem no_solution_of_covered {r : ℕ} (hKRC : Known.KummerRadicalClassGalois)
    (hLeo : Known.LeopoldtReflectionZeroGalois) (hK1 : Known.DahmenSiksekFiveDvdAt r)
    (hK2 : Known.BCDFSecondCaseAt r) (hc : Covered r) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 r A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 r 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution r 5 5 A B C :=
  no_solution_of_covered_of_discOne hc hK1 hK2 (discOne_of_covered hKRC hLeo hc)

end GenFermat.Bridge

end
