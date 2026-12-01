/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstruct
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Tactic

/-!
# Moving divisor classes onto the tube: statement LOG-m

Skeleton the logarithm specification, statement `LOGm_moving` (LOG-m: when `r` does not divide
`A` or the Fermat quotient `q_r(A)`, every class in `J(ℚ_r)` is represented by a tube ideal of
`OInt r A`).

Every proof in this file is complete. Statements have not been independently
reviewed.

## Architecture of the reduction

1. **Regularity at the cusp (M1, Lemma 6.1(c), proved).** At the cusp `(x, y) = (-A, 0)`
   modulo `r`, the constant term of `(t - A)^r + A` (`t = x + A`) is `(-A)^r + A = -r A q_r(A)`.
   When `r ∤ A`, `CuspRegular r A` (local two-generator regularity of `OInt r A` at the cusp
   maximal ideal `cuspMaxIdeal r A = ker (cuspHom r A)`) holds if and only if
   `(fermatQuotient r A : ZMod r) ≠ 0` (`cuspRegular_iff`), in which case `cuspMaxIdeal r A` is
   already generated globally by `x + A` and `y` (`cuspMaxIdeal_eq_span_two`).
2. **Pullback and tube-support criterion (proved).** Every ideal `J₀` of `CoordRing ℚ_[r]` pulls
   back along `iotaO r A` to an ideal `I = J₀.comap (iotaO r A)` with `Ideal.map (iotaO r A) I = J₀`
   (`map_comap_iotaO`) and torsion-free quotient over `ℤ_[r]`. Moreover, `I` is a tube ideal if and
   only if `J₀` satisfies `HasTubeSupport r A J₀`: `J₀ ≠ ⊥` and `J₀` contains `h(x)` for a monic
   polynomial `h ∈ ℤ_[r][X]` with `h(-A)` a unit (`isTubeIdeal_comap_of_hasTubeSupport`,
   `hasTubeSupport_map_iotaO`).
3. **Tube ideal inverse `(χ(x)) : I` and subgroup closure (M3, proved).** For any tube ideal `I`,
   let `χ = tubeCharpoly r A I hI` be the characteristic polynomial of multiplication by `x` on the
   finite free `ℤ_[r]`-module `OInt r A ⧸ I`. Then `χ` is monic, `χ(x) ∈ I`, `χ(-A)` is a unit of
   `ℤ_[r]`, and the colon ideal `tubeInv r A I = (Ideal.span {χ(x)}).colon I` is a tube ideal with
   `tubeCls r A I + tubeCls r A (tubeInv r A I) = 0` (`isTubeIdeal_tubeInv`,
   `tubeCls_add_tubeInv`). Together with `hasTubeSupport_mul`, the tube-representable classes form
   an `AddSubgroup` of `J(ℚ_r)` (`tubeRepSubgroup`).
4. **Mumford reduction, prime splitting, and all degree-1 `ℚ_r`-points (proved).** Every class in
   `J(ℚ_r)` reduces to a Mumford ideal `(u(x), y - v(x))` of degree at most `(r - 1) / 2` and splits
   into irreducible Mumford factors `(Q(x), y - w(x))` of degree `1 ≤ deg Q ≤ (r - 1) / 2`. All
   degree-1 factors (`ℚ_r`-rational points, both integral points and points with `1 < ‖x₀‖`
   reducing to infinity, with cusp points ruled out by `CuspRegular`) and all higher-degree factors
   already supported on the tube are proved to lie in `tubeRepSubgroup`.
5. **Remaining leaves (`MoveInfIrred`, `MoveCuspIrred`) and `LOGm_moving_of_moveIrred` (proved).**
   The main reduction `LOGm_moving_of_moveIrred` derives `LOGm_moving` from two strictly smaller
   polynomial statements for irreducible degree `2 ≤ d ≤ (r - 1) / 2` Mumford ideals supported at
   infinity (`MoveInfIrred`) and at the cusp (`MoveCuspIrred`).
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag
open scoped nonZeroDivisors

/-! ## 1. Regularity of the integral model at the cusp (M1, proved) -/

section CuspRegularity

variable (r : ℕ) [Fact r.Prime] [Fact (Odd r)]

/-- Private non-abbrev wrapper for `AdjoinRoot.of` into `OInt r A` so rewrites do not touch the
defining polynomial inside the `abbrev` type `OInt r A`. -/
private noncomputable def ofO (A : ℤ) : ℤ_[r][X] →+* OInt r A :=
  AdjoinRoot.of (X ^ 2 - C (X ^ r + C (A : ℤ_[r])) : (ℤ_[r][X])[X])

private theorem ofO_eq (A : ℤ) (p : ℤ_[r][X]) :
    AdjoinRoot.of (X ^ 2 - C (X ^ r + C (A : ℤ_[r])) : (ℤ_[r][X])[X]) p = ofO r A p := rfl

private theorem ofO_C (A : ℤ) (c : ℤ_[r]) :
    ofO r A (C c) = algebraMap ℤ_[r] (OInt r A) c := by
  unfold ofO
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]

private theorem ofO_X_add_C (A : ℤ) :
    ofO r A (X + C (A : ℤ_[r])) = OInt.x r A + (A : OInt r A) := by
  rw [map_add (ofO r A), ofO_C r A, map_intCast (algebraMap ℤ_[r] (OInt r A)) A]
  rfl

/-- `ℤ_[r]`-linear quotient factor map between ideals of `OInt r A`, keeping the exact quotient
types `OInt r A ⧸ I₁` and `OInt r A ⧸ I₂`. -/
private noncomputable def quotFactorLinear (A : ℤ) {I₁ I₂ : Ideal (OInt r A)} (hle : I₁ ≤ I₂) :
    (OInt r A ⧸ I₁) →ₗ[ℤ_[r]] (OInt r A ⧸ I₂) where
  toFun := Ideal.Quotient.factor hle
  map_add' := map_add (Ideal.Quotient.factor hle)
  map_smul' c q := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.factor hle (Ideal.Quotient.mk I₁ (c • z)) =
      c • Ideal.Quotient.factor hle (Ideal.Quotient.mk I₁ z)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Algebra.smul_def, Algebra.smul_def,
      map_mul (Ideal.Quotient.mk I₂)]
    rfl

private theorem quotFactorLinear_surjective (A : ℤ) {I₁ I₂ : Ideal (OInt r A)} (hle : I₁ ≤ I₂) :
    Function.Surjective (quotFactorLinear r A hle) :=
  Ideal.Quotient.factor_surjective hle

/-- The maximal ideal `ker (cuspHom r A)` of `OInt r A` corresponding to the cusp
`(x, y) = (-A, 0)` of the special fibre modulo `r`. -/
noncomputable def cuspMaxIdeal (A : ℤ) : Ideal (OInt r A) :=
  RingHom.ker (cuspHom r A)

/-- Local two-generator regularity of `OInt r A` at the cusp maximal ideal: there exists an element
`s` outside `cuspMaxIdeal r A` such that `s * r` lies in the ideal `(x + A, y)` of `OInt r A`, so
in the localization at `cuspMaxIdeal r A` the maximal ideal `(r, x + A, y)` is generated by the two
elements `x + A` and `y`. -/
def CuspRegular (A : ℤ) : Prop :=
  ∃ s : OInt r A, cuspHom r A s ≠ 0 ∧
    s * (r : OInt r A) ∈ Ideal.span {OInt.x r A + (A : OInt r A), OInt.y r A}

variable {r}

/-- When `r` is odd and `r ∤ A`, `(-A)^r + A = -r * A * q_r(A)`. -/
theorem cusp_const_eq {A : ℤ} (hA : ¬(r : ℤ) ∣ A) :
    (-A) ^ r + A = -(r : ℤ) * A * fermatQuotient r A := by
  have hodd : Odd r := Fact.out
  have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_le
  have hpow : A ^ r = A * A ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
  have hfq := fermatQuotient_spec (ℓ := r) hA
  rw [hodd.neg_pow, hpow]
  linear_combination A * hfq

/-- When `r ∤ A`, `r^2 ∣ (-A)^r + A` if and only if `(fermatQuotient r A : ZMod r) = 0`. -/
theorem sq_dvd_cusp_const_iff {A : ℤ} (hA : ¬(r : ℤ) ∣ A) :
    ((r : ℤ) ^ 2 ∣ (-A) ^ r + A) ↔ (fermatQuotient r A : ZMod r) = 0 := by
  rw [cusp_const_eq hA, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hr0 : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  constructor
  · rintro ⟨c, hc⟩
    have hdvd : (r : ℤ) ∣ -(A * fermatQuotient r A) := by
      refine ⟨c, ?_⟩
      apply mul_left_cancel₀ hr0
      linear_combination hc
    rw [dvd_neg] at hdvd
    exact (hp.dvd_or_dvd hdvd).resolve_left hA
  · rintro ⟨c, hc⟩
    exact ⟨-A * c, by rw [hc]; ring⟩

/-- `cuspHom r A` sends `y` to `0`. -/
theorem cuspHom_y (A : ℤ) : cuspHom r A (OInt.y r A) = 0 := by
  simp [cuspHom, OInt.y]

/-- `cuspHom r A` sends `algebraMap ℤ_[r] (OInt r A) c` to `PadicInt.toZMod c`. -/
theorem cuspHom_algebraMap (A : ℤ) (c : ℤ_[r]) :
    cuspHom r A (algebraMap ℤ_[r] (OInt r A) c) = PadicInt.toZMod c := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
  simp [cuspHom, Polynomial.algebraMap_eq]

/-- `cuspHom r A` sends `r` to `0`. -/
theorem cuspHom_r (A : ℤ) : cuspHom r A (r : OInt r A) = 0 := by
  rw [map_natCast (cuspHom r A), ZMod.natCast_self]

/-- The cusp maximal ideal is `(r, x + A, y)`. -/
theorem cuspMaxIdeal_eq_span_three (A : ℤ) :
    cuspMaxIdeal r A =
      Ideal.span {(r : OInt r A), OInt.x r A + (A : OInt r A), OInt.y r A} := by
  apply le_antisymm
  · intro z hz
    rw [cuspMaxIdeal, RingHom.mem_ker] at hz
    obtain ⟨p, q, rfl⟩ := OInt.exists_rep r A z
    set I3 := Ideal.span {(r : OInt r A), OInt.x r A + (A : OInt r A), OInt.y r A}
    have hr_mem : (r : OInt r A) ∈ I3 := Ideal.subset_span (by simp)
    have hx_mem : OInt.x r A + (A : OInt r A) ∈ I3 := Ideal.subset_span (by simp)
    have hy_mem : OInt.y r A ∈ I3 := Ideal.subset_span (by simp)
    have hqy : AdjoinRoot.of _ q * OInt.y r A ∈ I3 := Ideal.mul_mem_left _ _ hy_mem
    obtain ⟨g, hg⟩ : (X - C (-(A : ℤ_[r])) : ℤ_[r][X]) ∣ p - C (p.eval (-(A : ℤ_[r]))) :=
      X_sub_C_dvd_sub_C_eval
    have hp_decomp : AdjoinRoot.of _ p =
        (OInt.x r A + (A : OInt r A)) * AdjoinRoot.of _ g +
          algebraMap ℤ_[r] (OInt r A) (p.eval (-(A : ℤ_[r]))) := by
      have e1 : (X - C (-(A : ℤ_[r])) : ℤ_[r][X]) = X + C (A : ℤ_[r]) := by simp [sub_neg_eq_add]
      rw [e1] at hg
      have e2 : p = (X + C (A : ℤ_[r])) * g + C (p.eval (-(A : ℤ_[r]))) := by
        linear_combination hg
      have hcongr := congrArg (ofO r A) e2
      rw [map_add (ofO r A), map_mul (ofO r A), ofO_X_add_C r A, ofO_C r A] at hcongr
      exact hcongr
    have hc0 : PadicInt.toZMod (p.eval (-(A : ℤ_[r]))) = 0 := by
      rw [map_add (cuspHom r A), map_mul (cuspHom r A), cuspHom_y, mul_zero, add_zero, hp_decomp,
        map_add (cuspHom r A), map_mul (cuspHom r A), cuspHom_x_add, zero_mul, zero_add,
        cuspHom_algebraMap] at hz
      exact hz
    have hc_dvd : (r : ℤ_[r]) ∣ p.eval (-(A : ℤ_[r])) := by
      rw [← PadicInt.norm_lt_one_iff_dvd]
      by_contra hge
      have hu : IsUnit (p.eval (-(A : ℤ_[r]))) :=
        PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hge))
      have hzu : IsUnit (PadicInt.toZMod (p.eval (-(A : ℤ_[r])))) := hu.map PadicInt.toZMod
      rw [hc0] at hzu
      exact not_isUnit_zero hzu
    obtain ⟨d, hd⟩ := hc_dvd
    have hc_mem : algebraMap ℤ_[r] (OInt r A) (p.eval (-(A : ℤ_[r]))) ∈ I3 := by
      rw [hd, map_mul (algebraMap ℤ_[r] (OInt r A)), map_natCast (algebraMap ℤ_[r] (OInt r A))]
      exact Ideal.mul_mem_right _ _ hr_mem
    rw [hp_decomp]
    exact Ideal.add_mem _
      (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx_mem) hc_mem) hqy
  · rw [Ideal.span_le]
    rintro z (rfl | rfl | rfl)
    · exact cuspHom_r A
    · exact cuspHom_x_add r A
    · exact cuspHom_y A

/-- When `r ∤ A` and `(fermatQuotient r A : ZMod r) ≠ 0`, `r` lies in `(x + A, y)` in `OInt r A`,
so `cuspMaxIdeal r A = (x + A, y)`. -/
theorem cuspMaxIdeal_eq_span_two {A : ℤ} (hA : ¬(r : ℤ) ∣ A)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) :
    cuspMaxIdeal r A = Ideal.span {OInt.x r A + (A : OInt r A), OInt.y r A} := by
  rw [cuspMaxIdeal_eq_span_three]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl | rfl)
    · obtain ⟨g, hg⟩ : (X - C (-(A : ℤ_[r])) : ℤ_[r][X]) ∣
          (X ^ r + C (A : ℤ_[r])) - C ((X ^ r + C (A : ℤ_[r])).eval (-(A : ℤ_[r]))) :=
        X_sub_C_dvd_sub_C_eval
      have hev : (X ^ r + C (A : ℤ_[r])).eval (-(A : ℤ_[r])) = (((-A) ^ r + A : ℤ) : ℤ_[r]) := by
        simp
      have hxA : (X - C (-(A : ℤ_[r])) : ℤ_[r][X]) = X + C (A : ℤ_[r]) := by
        simp [sub_neg_eq_add]
      rw [hev, hxA] at hg
      have hrel : OInt.y r A ^ 2 = (OInt.x r A + (A : OInt r A)) * AdjoinRoot.of _ g +
          (((-A) ^ r + A : ℤ) : OInt r A) := by
        rw [OInt.y_sq, ofO_eq r A]
        have e : (X ^ r + C (A : ℤ_[r]) : ℤ_[r][X]) =
            (X + C (A : ℤ_[r])) * g + C (((-A) ^ r + A : ℤ) : ℤ_[r]) := by
          linear_combination hg
        have hcongr : ofO r A (X ^ r + C (A : ℤ_[r])) =
            ofO r A ((X + C (A : ℤ_[r])) * g) + ofO r A (C (((-A) ^ r + A : ℤ) : ℤ_[r])) := by
          rw [← map_add (ofO r A), ← e]
        rw [map_mul (ofO r A), ofO_X_add_C r A, ofO_C r A,
          map_intCast (algebraMap ℤ_[r] (OInt r A))] at hcongr
        exact hcongr
      have hconst : (((-A) ^ r + A : ℤ) : OInt r A) =
          algebraMap ℤ_[r] (OInt r A) ((-(A * fermatQuotient r A) : ℤ) : ℤ_[r]) *
            (r : OInt r A) := by
        have hc_int : ((-A) ^ r + A : ℤ) = (-(A * fermatQuotient r A)) * (r : ℤ) := by
          rw [cusp_const_eq hA]; ring
        have hcongr := congrArg (Int.cast : ℤ → OInt r A) hc_int
        rw [Int.cast_mul, Int.cast_natCast, ← map_intCast (algebraMap ℤ_[r] (OInt r A))] at hcongr
        exact hcongr
      have hndvd : ¬(r : ℤ) ∣ -(A * fermatQuotient r A) := by
        rw [dvd_neg]
        intro hd
        have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
        rcases hp.dvd_or_dvd hd with h1 | h2
        · exact hA h1
        · exact hq ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2)
      have hu : IsUnit ((-(A * fermatQuotient r A) : ℤ) : ℤ_[r]) :=
        LogUnique.isUnit_intCast hndvd
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      have hr_eq : (r : OInt r A) =
          (algebraMap ℤ_[r] (OInt r A) v * OInt.y r A) * OInt.y r A -
            (algebraMap ℤ_[r] (OInt r A) v * AdjoinRoot.of _ g) *
              (OInt.x r A + (A : OInt r A)) := by
        have hv' : algebraMap ℤ_[r] (OInt r A) v *
            algebraMap ℤ_[r] (OInt r A) ((-(A * fermatQuotient r A) : ℤ) : ℤ_[r]) = 1 := by
          rw [← map_mul, hv, map_one]
        have hy2 : OInt.y r A ^ 2 = OInt.y r A * OInt.y r A := sq (OInt.y r A)
        rw [hconst, hy2] at hrel
        linear_combination -(algebraMap ℤ_[r] (OInt r A) v) * hrel - (r : OInt r A) * hv'
      rw [hr_eq]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  · exact Ideal.span_mono (by intro z hz; simp at hz ⊢; tauto)

/-- **Statement M1 (Lemma 6.1(c)), proved.** When `r ∤ A`, local two-generator
regularity at the cusp holds if and only if `(fermatQuotient r A : ZMod r) ≠ 0`. -/
theorem cuspRegular_iff {A : ℤ} (hA : ¬(r : ℤ) ∣ A) :
    CuspRegular r A ↔ (fermatQuotient r A : ZMod r) ≠ 0 := by
  constructor
  · rintro ⟨s, hs, hmem⟩ hq0
    obtain ⟨c_sq, hcsq⟩ := (sq_dvd_cusp_const_iff hA).mpr hq0
    have hc0 : ((-A : ZMod (r ^ 2)) ^ r + (A : ZMod (r ^ 2))) = 0 := by
      have h1 : (((-A) ^ r + A : ℤ) : ZMod (r ^ 2)) = 0 := by
        have hcsq' : ((-A) ^ r + A : ℤ) = ((r ^ 2 : ℕ) : ℤ) * c_sq := by
          push_cast; exact hcsq
        rw [hcsq', Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      simpa using h1
    let ψ : OInt r A →+* ZMod (r ^ 2) :=
      AdjoinRoot.lift
        ((evalRingHom (-(A : ZMod (r ^ 2)))).comp (mapRingHom (PadicInt.toZModPow 2))) 0
        (by
          rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply, coe_mapRingHom,
            Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
            coe_evalRingHom, eval_add, eval_pow, eval_X, eval_C, map_intCast, hc0, zero_pow
            two_ne_zero, sub_zero])
    have hψ_x : ψ (OInt.x r A + (A : OInt r A)) = 0 := by
      rw [map_add ψ, map_intCast ψ]
      simp [ψ, OInt.x]
    have hψ_y : ψ (OInt.y r A) = 0 := by
      simp [ψ, OInt.y]
    have hker : Ideal.span {OInt.x r A + (A : OInt r A), OInt.y r A} ≤ RingHom.ker ψ := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · exact hψ_x
      · exact hψ_y
    have hψ_sr : ψ (s * (r : OInt r A)) = 0 := hker hmem
    let π : ZMod (r ^ 2) →+* ZMod r := ZMod.castHom (dvd_pow_self r two_ne_zero) (ZMod r)
    have hπ_comp : π.comp ψ = cuspHom r A := by
      refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
      · simp only [RingHom.comp_apply, cuspHom]
        rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of, RingHom.comp_apply, RingHom.comp_apply,
          coe_mapRingHom, coe_mapRingHom, Polynomial.map_C, Polynomial.map_C, coe_evalRingHom,
          coe_evalRingHom, eval_C, eval_C]
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 2 c)
        have hc_eq : c = (c.appr 2 : ℤ_[r]) + (r : ℤ_[r]) ^ 2 * d := by linear_combination hd
        rw [hc_eq, map_add, map_natCast, map_mul, map_pow, map_natCast, map_add, map_natCast,
          map_mul, map_pow, map_natCast]
        simp
      · simp [ψ, cuspHom, π]
      · simp [ψ, cuspHom]
    have hπ_s : π (ψ s) = cuspHom r A s := RingHom.congr_fun hπ_comp s
    rw [map_mul ψ, map_natCast ψ] at hψ_sr
    have hdvd_sq : r ^ 2 ∣ (ψ s).val * r := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hψ_sr
    have hr_pos : 0 < r := (Fact.out : r.Prime).pos
    have hdvd_r : r ∣ (ψ s).val := by
      obtain ⟨k, hk⟩ := hdvd_sq
      refine ⟨k, Nat.eq_of_mul_eq_mul_right hr_pos ?_⟩
      linear_combination hk
    have hπ0 : π (ψ s) = 0 := by
      have h1 : ((ψ s).val : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_r
      have h2 : π (ψ s) = ((ψ s).val : ZMod r) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (ψ s)]
        rw [map_natCast]
      rw [h2, h1]
    exact hs (hπ_s ▸ hπ0)
  · intro hq
    refine ⟨1, ?_, ?_⟩
    · have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
      rw [map_one]
      exact one_ne_zero
    · rw [one_mul, ← cuspMaxIdeal_eq_span_two hA hq]
      exact cuspHom_r A

end CuspRegularity

/-! ## 2. Pullback from `CoordRing ℚ_[r]` to `OInt r A` and `HasTubeSupport` -/

section Pullback

variable (r : ℕ) [Fact r.Prime] [Fact (Odd r)]

open Classical in
/-- The class in `J(ℚ_r)` of an ideal `J₀` of `CoordRing ℚ_[r]` (`0` when `J₀ = ⊥`). -/
noncomputable def coordCls (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (J₀ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))) : J ℚ_[r] r (A : ℚ_[r]) :=
  if h : J₀ ≠ ⊥ then
    Additive.ofMul (ClassGroup.mk0 ⟨J₀, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩)
  else 0

/-- An ideal `J₀` of `CoordRing ℚ_[r]` has tube support when it is non-zero and contains `h(x)` for
some monic polynomial `h ∈ ℤ_[r][X]` with `h(-A)` a unit in `ℤ_[r]`. -/
def HasTubeSupport (A : ℤ) (J₀ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))) : Prop :=
  J₀ ≠ ⊥ ∧ ∃ h : ℤ_[r][X], h.Monic ∧ IsUnit (h.eval (-(A : ℤ_[r]))) ∧
    AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (h.map PadicInt.Coe.ringHom) ∈ J₀

theorem tubeCls_eq_coordCls_map [NeZero r] (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (I : Ideal (OInt r A)) :
    tubeCls r A I = coordCls r A (Ideal.map (iotaO r A) I) := rfl

theorem coordCls_top (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])] :
    coordCls r A ⊤ = 0 := by
  unfold coordCls
  split_ifs with h
  · have h1 : ClassGroup.mk0 ⟨(⊤ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))),
        mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ = 1 :=
      (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩
    rw [h1]
    rfl
  · rfl

theorem coordCls_span_singleton (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (z : CoordRing ℚ_[r] r (A : ℚ_[r])) :
    coordCls r A (Ideal.span {z}) = 0 := by
  unfold coordCls
  split_ifs with h
  · have h1 : ClassGroup.mk0 ⟨Ideal.span {z}, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ = 1 :=
      (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨z, rfl⟩⟩
    rw [h1]
    rfl
  · rfl

theorem coordCls_mul (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {J₁ J₂ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))} (h1 : J₁ ≠ ⊥) (h2 : J₂ ≠ ⊥) :
    coordCls r A (J₁ * J₂) = coordCls r A J₁ + coordCls r A J₂ := by
  have h12 : J₁ * J₂ ≠ ⊥ := mul_ne_zero h1 h2
  unfold coordCls
  split_ifs
  rw [← ofMul_mul, ← map_mul]
  rfl

/-- Every element of `ℚ_[r]` can be scaled into `ℤ_[r]` by a power of `r`. -/
theorem exists_pow_mul_mem_padicInt (q : ℚ_[r]) :
    ∃ (k : ℕ) (z : ℤ_[r]), (z : ℚ_[r]) = (r : ℚ_[r]) ^ k * q := by
  by_cases hle : ‖q‖ ≤ 1
  · exact ⟨0, ⟨q, hle⟩, by simp⟩
  · have hgt : 1 < ‖q‖ := not_le.mp hle
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hgt
      linarith
    have hinv : ‖q⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    let w : ℤ_[r] := ⟨q⁻¹, le_of_lt hinv⟩
    have hw0 : w ≠ 0 := by
      intro h0
      have : (w : ℚ_[r]) = 0 := congrArg Subtype.val h0
      exact inv_ne_zero hq0 this
    have hspec := PadicInt.unitCoeff_spec hw0
    set u := PadicInt.unitCoeff hw0
    set k := w.valuation
    refine ⟨k, ↑u⁻¹, ?_⟩
    have hcoe : (w : ℚ_[r]) = ((u : ℤ_[r]) : ℚ_[r]) * (r : ℚ_[r]) ^ k := by
      have := congrArg (Subtype.val : ℤ_[r] → ℚ_[r]) hspec
      simpa using this
    have hwu : ((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) * ((u : ℤ_[r]) : ℚ_[r]) = 1 := by
      have h1 := congrArg (Subtype.val : ℤ_[r] → ℚ_[r]) (Units.inv_mul u)
      exact h1
    have hqw : (w : ℚ_[r]) * q = 1 := inv_mul_cancel₀ hq0
    calc ((↑u⁻¹ : ℤ_[r]) : ℚ_[r])
        = ((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) * ((w : ℚ_[r]) * q) := by rw [hqw, mul_one]
      _ = (((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) * ((u : ℤ_[r]) : ℚ_[r])) * ((r : ℚ_[r]) ^ k * q) := by
          rw [hcoe]; ring
      _ = (r : ℚ_[r]) ^ k * q := by rw [hwu, one_mul]

/-- Every polynomial over `ℚ_[r]` can be scaled into `ℤ_[r][X]` by a power of `r`. -/
theorem exists_pow_mul_poly_padicInt (p : ℚ_[r][X]) :
    ∃ (k : ℕ) (p₀ : ℤ_[r][X]), p₀.map PadicInt.Coe.ringHom = C ((r : ℚ_[r]) ^ k) * p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨k₁, f₀, hf₀⟩ := hf
    obtain ⟨k₂, g₀, hg₀⟩ := hg
    refine ⟨k₁ + k₂, C ((r : ℤ_[r]) ^ k₂) * f₀ + C ((r : ℤ_[r]) ^ k₁) * g₀, ?_⟩
    have hc1 : PadicInt.Coe.ringHom ((r : ℤ_[r]) ^ k₁) = (r : ℚ_[r]) ^ k₁ := by simp
    have hc2 : PadicInt.Coe.ringHom ((r : ℤ_[r]) ^ k₂) = (r : ℚ_[r]) ^ k₂ := by simp
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, hc1, hc2, hf₀, hg₀, pow_add, C_mul]
    ring
  | monomial n c =>
    obtain ⟨k, z, hz⟩ := exists_pow_mul_mem_padicInt r c
    refine ⟨k, monomial n z, ?_⟩
    have hzc : PadicInt.Coe.ringHom z = (z : ℚ_[r]) := rfl
    rw [map_monomial, hzc, hz, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul,
      mul_assoc]

/-- Every element of `CoordRing ℚ_[r]` can be scaled into `iotaO (OInt r A)` by a power of `r`. -/
theorem exists_pow_mul_iotaO (A : ℤ) (w : CoordRing ℚ_[r] r (A : ℚ_[r])) :
    ∃ (k : ℕ) (z : OInt r A), iotaO r A z = (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k * w := by
  obtain ⟨p, q, rfl⟩ := exists_rep w
  obtain ⟨k₁, p₀, hp₀⟩ := exists_pow_mul_poly_padicInt r p
  obtain ⟨k₂, q₀, hq₀⟩ := exists_pow_mul_poly_padicInt r q
  set a₁ : ℤ_[r][X] := C ((r : ℤ_[r]) ^ k₂) * p₀
  set a₂ : ℤ_[r][X] := C ((r : ℤ_[r]) ^ k₁) * q₀
  refine ⟨k₁ + k₂, AdjoinRoot.of _ a₁ + AdjoinRoot.of _ a₂ * OInt.y r A, ?_⟩
  have e : iotaO r A (AdjoinRoot.of _ a₁ + AdjoinRoot.of _ a₂ * OInt.y r A)
      = AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (a₁.map PadicInt.Coe.ringHom)
        + AdjoinRoot.of _ (a₂.map PadicInt.Coe.ringHom) * AdjoinRoot.root _ := by
    rw [map_add (iotaO r A), map_mul (iotaO r A), iotaO_y]
    simp [iotaO]
  have hc1 : PadicInt.Coe.ringHom ((r : ℤ_[r]) ^ k₁) = (r : ℚ_[r]) ^ k₁ := by simp
  have hc2 : PadicInt.Coe.ringHom ((r : ℤ_[r]) ^ k₂) = (r : ℚ_[r]) ^ k₂ := by simp
  have ha₁ : a₁.map PadicInt.Coe.ringHom = C ((r : ℚ_[r]) ^ (k₁ + k₂)) * p := by
    simp only [a₁, Polynomial.map_mul, Polynomial.map_C, hc2, hp₀, pow_add, C_mul]
    ring
  have ha₂ : a₂.map PadicInt.Coe.ringHom = C ((r : ℚ_[r]) ^ (k₁ + k₂)) * q := by
    simp only [a₂, Polynomial.map_mul, Polynomial.map_C, hc1, hq₀, pow_add, C_mul]
    ring
  have hr : (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ (k₁ + k₂) =
      AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (C ((r : ℚ_[r]) ^ (k₁ + k₂))) := by
    rw [C_pow, map_pow, C_eq_natCast,
      map_natCast (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r]))) r]
  rw [e, ha₁, ha₂, hr, map_mul, map_mul]
  ring

/-- `CoordRing ℚ_[r]` is the localization of `OInt r A` away from `r`: every ideal `J₀` of
`CoordRing ℚ_[r]` equals the extension of its pullback `J₀.comap (iotaO r A)`. -/
theorem map_comap_iotaO (A : ℤ) (J₀ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))) :
    Ideal.map (iotaO r A) (J₀.comap (iotaO r A)) = J₀ := by
  apply le_antisymm Ideal.map_comap_le
  intro w hw
  obtain ⟨k, z, hz⟩ := exists_pow_mul_iotaO r A w
  have hz_mem : z ∈ J₀.comap (iotaO r A) := by
    rw [Ideal.mem_comap, hz]
    exact Ideal.mul_mem_left _ _ hw
  have hr0 : ((r : ℚ_[r]) ^ k) ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
  have hw_eq : w = algebraMap ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r])) (((r : ℚ_[r]) ^ k)⁻¹) *
      iotaO r A z := by
    have h1 : algebraMap ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r])) ((r : ℚ_[r]) ^ k) =
        (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k := by simp
    rw [hz, ← mul_assoc, ← h1, ← map_mul, inv_mul_cancel₀ hr0, map_one, one_mul]
  rw [hw_eq]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hz_mem)

/-- The `tubeCls` of `J₀.comap (iotaO r A)` is `coordCls r A J₀`. -/
theorem tubeCls_comap [NeZero r] (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (J₀ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))) :
    tubeCls r A (J₀.comap (iotaO r A)) = coordCls r A J₀ := by
  rw [tubeCls_eq_coordCls_map, map_comap_iotaO]

/-- Uniqueness of the `p(x) + q(x) y` representation in `OInt r A`. -/
theorem OInt.rep_eq_zero (A : ℤ) {p q : ℤ_[r][X]}
    (h : AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A = 0) :
    p = 0 ∧ q = 0 := by
  have hz : iotaO r A (AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A) = 0 := by
    rw [h, map_zero]
  have e : iotaO r A (AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A)
      = AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (p.map PadicInt.Coe.ringHom)
        + AdjoinRoot.of _ (q.map PadicInt.Coe.ringHom) * AdjoinRoot.root _ := by
    rw [map_add (iotaO r A), map_mul (iotaO r A), iotaO_y]
    simp [iotaO]
  rw [e] at hz
  obtain ⟨hp, hq⟩ := GenFermat.OddHyperelliptic.rep_eq_zero hz
  have hinj : Function.Injective (PadicInt.Coe.ringHom : ℤ_[r] →+* ℚ_[r]) :=
    Subtype.coe_injective
  exact ⟨(Polynomial.map_eq_zero_iff hinj).mp hp, (Polynomial.map_eq_zero_iff hinj).mp hq⟩

/-- For any monic `h : ℤ_[r][X]`, `OInt r A ⧸ Ideal.span {of h}` is isomorphic as a `ℤ_[r]`-module
to `AdjoinRoot h × AdjoinRoot h`, hence finite and free over `ℤ_[r]`. -/
theorem free_finite_quot_span_monic (A : ℤ) (h : ℤ_[r][X]) (hm : h.Monic) :
    Module.Free ℤ_[r] (OInt r A ⧸ Ideal.span {AdjoinRoot.of _ h}) ∧
      Module.Finite ℤ_[r] (OInt r A ⧸ Ideal.span {AdjoinRoot.of _ h}) := by
  let pb := AdjoinRoot.powerBasis'
    (monic_X_pow_sub_C (X ^ r + C (A : ℤ_[r])) (by norm_num : 2 ≠ 0))
  let e_lin : OInt r A ≃ₗ[ℤ_[r]] (Fin pb.dim → ℤ_[r][X]) :=
    pb.basis.equivFun.restrictScalars ℤ_[r]
  let mkL : ℤ_[r][X] →ₗ[ℤ_[r]] AdjoinRoot h := (AdjoinRoot.mkₐ h).toLinearMap
  let φ : OInt r A →ₗ[ℤ_[r]] (Fin pb.dim → AdjoinRoot h) :=
    LinearMap.pi fun i => mkL.comp ((LinearMap.proj i).comp e_lin.toLinearMap)
  have hφ_apply : ∀ z i, φ z i = AdjoinRoot.mk h (pb.basis.equivFun z i) := fun _ _ => rfl
  have hsurj : Function.Surjective φ := by
    intro f
    choose g hg using fun i => AdjoinRoot.mk_surjective (f i)
    refine ⟨e_lin.symm g, ?_⟩
    ext i
    rw [hφ_apply]
    have hev : pb.basis.equivFun (e_lin.symm g) = g := e_lin.apply_symm_apply g
    rw [hev, hg]
  set I_h := Ideal.span {AdjoinRoot.of _ h}
  have hker : ∀ z, z ∈ LinearMap.ker φ ↔ z ∈ I_h := by
    intro z
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hz
      have hdvd : ∀ i, h ∣ pb.basis.equivFun z i := fun i =>
        AdjoinRoot.mk_eq_zero.mp (by rw [← hφ_apply, hz]; rfl)
      choose q hq using hdvd
      refine ⟨pb.basis.equivFun.symm q, ?_⟩
      apply pb.basis.equivFun.injective
      ext i
      have hmul : AdjoinRoot.of _ h * pb.basis.equivFun.symm q = h • pb.basis.equivFun.symm q := by
        rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      rw [hmul, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, hq]
    · rintro ⟨w, rfl⟩
      ext i
      rw [hφ_apply]
      have hmul : AdjoinRoot.of _ h * w = h • w := by
        rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      rw [hmul, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, map_mul, AdjoinRoot.mk_self,
        zero_mul]
      rfl
  let ψ : (OInt r A ⧸ I_h) →ₗ[ℤ_[r]] (Fin pb.dim → AdjoinRoot h) :=
    { toFun := QuotientAddGroup.lift I_h.toAddSubgroup φ.toAddMonoidHom fun z hz =>
        LinearMap.mem_ker.mp ((hker z).mpr hz)
      map_add' := fun q₁ q₂ => by
        obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
        obtain ⟨z₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
        exact map_add φ z₁ z₂
      map_smul' := fun c q => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact map_smul φ c z }
  have hbij : Function.Bijective ψ := by
    constructor
    · intro q₁ q₂ hq
      obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨z₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      have hsub : z₁ - z₂ ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr hq
      exact Ideal.Quotient.eq.mpr ((hker _).mp hsub)
    · intro f
      obtain ⟨z, hz⟩ := hsurj f
      exact ⟨Ideal.Quotient.mk I_h z, hz⟩
  have : Module.Free ℤ_[r] (AdjoinRoot h) := hm.free_adjoinRoot
  have : Module.Finite ℤ_[r] (AdjoinRoot h) := hm.finite_adjoinRoot
  let E := LinearEquiv.ofBijective ψ hbij
  exact ⟨Module.Free.of_equiv E.symm, Module.Finite.equiv E.symm⟩

/-- For `h : ℤ_[r][X]` monic with `h(-A)` a unit in `ℤ_[r]`, the principal ideal `(h(x))` of
`OInt r A` is a tube ideal. -/
theorem isTubeIdeal_span_of_monic (A : ℤ) {h : ℤ_[r][X]} (hm : h.Monic)
    (hu : IsUnit (h.eval (-(A : ℤ_[r])))) :
    IsTubeIdeal r A (Ideal.span {AdjoinRoot.of _ h}) := by
  obtain ⟨hfree, hfin⟩ := free_finite_quot_span_monic r A h hm
  refine ⟨hfree, hfin, ?_⟩
  obtain ⟨q, hq⟩ : (X - C (-(A : ℤ_[r])) : ℤ_[r][X]) ∣ h - C (h.eval (-(A : ℤ_[r]))) :=
    X_sub_C_dvd_sub_C_eval
  have hxA : (X - C (-(A : ℤ_[r])) : ℤ_[r][X]) = X + C (A : ℤ_[r]) := by simp [sub_neg_eq_add]
  rw [hxA] at hq
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  set I := Ideal.span {AdjoinRoot.of _ h}
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I
    (-algebraMap ℤ_[r] (OInt r A) v * AdjoinRoot.of _ q), ?_⟩
  rw [← map_mul]
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  refine ⟨-algebraMap ℤ_[r] (OInt r A) v, ?_⟩
  have hh : AdjoinRoot.of _ h =
      (OInt.x r A + (A : OInt r A)) * AdjoinRoot.of _ q +
        algebraMap ℤ_[r] (OInt r A) (h.eval (-(A : ℤ_[r]))) := by
    have e : h = (X + C (A : ℤ_[r])) * q + C (h.eval (-(A : ℤ_[r]))) := by linear_combination hq
    have hcongr := congrArg (ofO r A) e
    rw [map_add (ofO r A), map_mul (ofO r A), ofO_X_add_C r A, ofO_C r A] at hcongr
    exact hcongr
  have hv' : algebraMap ℤ_[r] (OInt r A) (h.eval (-(A : ℤ_[r]))) *
      algebraMap ℤ_[r] (OInt r A) v = 1 := by
    rw [← map_mul, hv, map_one]
  rw [hh]
  linear_combination hv'

/-- For every ideal `J₀` of `CoordRing ℚ_[r]`, the quotient `OInt r A ⧸ J₀.comap (iotaO r A)` is
torsion-free over `ℤ_[r]`. -/
theorem isTorsionFree_quot_comap (A : ℤ) (J₀ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))) :
    Module.IsTorsionFree ℤ_[r] (OInt r A ⧸ J₀.comap (iotaO r A)) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun c q hcq => ?_
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  · right
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
    have hmem : c • z ∈ J₀.comap (iotaO r A) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hcq
    rw [Ideal.mem_comap, Algebra.smul_def, map_mul, iotaO_algebraMap] at hmem
    have hc_ne : (c : ℚ_[r]) ≠ 0 := fun h => hc0 (Subtype.ext h)
    have hinv_mem := Ideal.mul_mem_left J₀
      (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (C (c : ℚ_[r])⁻¹)) hmem
    rwa [← mul_assoc, ← map_mul, ← C_mul, inv_mul_cancel₀ hc_ne, C_1, map_one, one_mul] at hinv_mem

/-- **Pullback tube criterion.** If `HasTubeSupport r A J₀`, then `J₀.comap (iotaO r A)` is a tube
ideal of `OInt r A` (with class `coordCls r A J₀`). -/
theorem isTubeIdeal_comap_of_hasTubeSupport (A : ℤ)
    {J₀ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))} (hJ : HasTubeSupport r A J₀) :
    IsTubeIdeal r A (J₀.comap (iotaO r A)) := by
  obtain ⟨_, h, hm, hu, hmem⟩ := hJ
  set I := J₀.comap (iotaO r A)
  have hh_mem : AdjoinRoot.of _ h ∈ I := by
    rw [Ideal.mem_comap]
    simpa [iotaO] using hmem
  have hle : Ideal.span {AdjoinRoot.of _ h} ≤ I :=
    Submodule.span_singleton_le_iff_mem _ _ |>.mpr hh_mem
  obtain ⟨_, hfin₀, hu₀⟩ := isTubeIdeal_span_of_monic r A hm hu
  have : Module.Finite ℤ_[r] (OInt r A ⧸ I) :=
    Module.Finite.of_surjective (quotFactorLinear r A hle) (quotFactorLinear_surjective r A hle)
  have : Module.IsTorsionFree ℤ_[r] (OInt r A ⧸ I) := isTorsionFree_quot_comap r A J₀
  have : Module.Free ℤ_[r] (OInt r A ⧸ I) := Module.free_of_finite_type_torsion_free'
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hfac := hu₀.map (Ideal.Quotient.factor hle)
  rwa [Ideal.Quotient.factor_mk] at hfac

/-- Products of tube-supported ideals in `CoordRing ℚ_[r]` have tube support. -/
theorem hasTubeSupport_mul (A : ℤ) {J₁ J₂ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))}
    (h₁ : HasTubeSupport r A J₁) (h₂ : HasTubeSupport r A J₂) :
    HasTubeSupport r A (J₁ * J₂) := by
  obtain ⟨hne₁, p₁, hm₁, hu₁, hp₁⟩ := h₁
  obtain ⟨hne₂, p₂, hm₂, hu₂, hp₂⟩ := h₂
  refine ⟨mul_ne_zero hne₁ hne₂, p₁ * p₂, hm₁.mul hm₂, ?_, ?_⟩
  · rw [eval_mul]
    exact hu₁.mul hu₂
  · rw [Polynomial.map_mul, map_mul]
    exact Ideal.mul_mem_mul hp₁ hp₂

end Pullback

/-! ## 3. Tube ideal inverse `(χ(x)) : I` (M3, proved) and `tubeRepSubgroup` -/

section TubeInverse

variable (r : ℕ) [Fact r.Prime]

/-- The characteristic polynomial `χ(X) ∈ ℤ_[r][X]` of multiplication by `x` on `OInt r A ⧸ I` for
a tube ideal `I`. -/
noncomputable def tubeCharpoly (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    ℤ_[r][X] :=
  @LinearMap.charpoly ℤ_[r] (OInt r A ⧸ I) _ _ _ hI.1 hI.2.1
    (Algebra.lmul ℤ_[r] (OInt r A ⧸ I) (Ideal.Quotient.mk I (OInt.x r A)))

theorem tubeCharpoly_monic (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    (tubeCharpoly r A I hI).Monic := by
  have := hI.1
  have := hI.2.1
  exact LinearMap.charpoly_monic
    (Algebra.lmul ℤ_[r] (OInt r A ⧸ I) (Ideal.Quotient.mk I (OInt.x r A)))

/-- By Cayley–Hamilton, `χ(x) ∈ I`. -/
theorem of_tubeCharpoly_mem [Fact (Odd r)] (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    AdjoinRoot.of _ (tubeCharpoly r A I hI) ∈ I := by
  have := hI.1
  have := hI.2.1
  set Tx : (OInt r A ⧸ I) →ₗ[ℤ_[r]] (OInt r A ⧸ I) :=
    Algebra.lmul ℤ_[r] (OInt r A ⧸ I) (Ideal.Quotient.mk I (OInt.x r A))
  have hch := LinearMap.aeval_self_charpoly Tx
  have happ : ∀ p : ℤ_[r][X],
      ((aeval Tx) p) (1 : OInt r A ⧸ I) = Ideal.Quotient.mk I (ofO r A p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add (aeval Tx), LinearMap.add_apply, hf, hg, map_add (ofO r A),
        map_add (Ideal.Quotient.mk I)]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul (aeval Tx), map_pow (aeval Tx), aeval_C, aeval_X,
        map_mul (ofO r A), map_pow (ofO r A), map_mul (Ideal.Quotient.mk I)]
      have hpow : ∀ k : ℕ, (Tx ^ k) (1 : OInt r A ⧸ I) =
          Ideal.Quotient.mk I (OInt.x r A ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ' Tx k, mul_apply_eq_comp, ih]
          have hxp : OInt.x r A ^ (k + 1) = OInt.x r A * OInt.x r A ^ k := pow_succ' _ k
          rw [hxp, map_mul (Ideal.Quotient.mk I)]
          rfl
      rw [mul_apply_eq_comp, hpow n, Module.algebraMap_end_apply,
        Algebra.smul_def, ofO_C r A]
      have hmkc : Ideal.Quotient.mk I (algebraMap ℤ_[r] (OInt r A) c) =
          algebraMap ℤ_[r] (OInt r A ⧸ I) c := rfl
      have hmkx : ofO r A X = OInt.x r A := rfl
      rw [hmkc, hmkx, map_pow (Ideal.Quotient.mk I)]
  have h0 : Ideal.Quotient.mk I (ofO r A (tubeCharpoly r A I hI)) = 0 := by
    change Ideal.Quotient.mk I (ofO r A Tx.charpoly) = 0
    rw [← happ, hch, LinearMap.zero_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/-- Because `x + A` is invertible on `OInt r A ⧸ I`, `χ(-A)` is a unit in `ℤ_[r]`. -/
theorem isUnit_tubeCharpoly_eval (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    IsUnit ((tubeCharpoly r A I hI).eval (-(A : ℤ_[r]))) := by
  classical
  have := hI.1
  have := hI.2.1
  set Tx : (OInt r A ⧸ I) →ₗ[ℤ_[r]] (OInt r A ⧸ I) :=
    Algebra.lmul ℤ_[r] (OInt r A ⧸ I) (Ideal.Quotient.mk I (OInt.x r A))
  let b := Module.Free.chooseBasis ℤ_[r] (OInt r A ⧸ I)
  have hdef : tubeCharpoly r A I hI = (LinearMap.toMatrix b b Tx).charpoly :=
    LinearMap.charpoly_def Tx
  rw [hdef, Matrix.eval_charpoly]
  obtain ⟨uinv, huinv⟩ := hI.2.2.exists_right_inv
  set Tu : (OInt r A ⧸ I) →ₗ[ℤ_[r]] (OInt r A ⧸ I) :=
    Algebra.lmul ℤ_[r] (OInt r A ⧸ I) (Ideal.Quotient.mk I (OInt.x r A + (A : OInt r A)))
  set Tinv : (OInt r A ⧸ I) →ₗ[ℤ_[r]] (OInt r A ⧸ I) :=
    Algebra.lmul ℤ_[r] (OInt r A ⧸ I) uinv
  have hTu : Tu = Tx + (A : ℤ_[r]) • LinearMap.id := by
    ext q
    change Ideal.Quotient.mk I (OInt.x r A + (A : OInt r A)) * q =
      Ideal.Quotient.mk I (OInt.x r A) * q + (A : ℤ_[r]) • q
    rw [map_add (Ideal.Quotient.mk I), add_mul, Algebra.smul_def,
      map_intCast (Ideal.Quotient.mk I) A, map_intCast (algebraMap ℤ_[r] (OInt r A ⧸ I)) A]
  have hmat_eq : Matrix.scalar _ (-(A : ℤ_[r])) - LinearMap.toMatrix b b Tx =
      -LinearMap.toMatrix b b Tu := by
    have hmap : LinearMap.toMatrix b b Tu =
        LinearMap.toMatrix b b Tx + (A : ℤ_[r]) • (1 : Matrix _ _ ℤ_[r]) := by
      rw [hTu, map_add (LinearMap.toMatrix b b), map_smul (LinearMap.toMatrix b b),
        LinearMap.toMatrix_id]
    rw [hmap]
    ext i j
    by_cases hij : i = j
    · simp [hij, Matrix.scalar_apply]; ring
    · simp [hij, Matrix.scalar_apply]
  rw [hmat_eq, Matrix.det_neg]
  refine IsUnit.mul (IsUnit.pow _ isUnit_one.neg) ?_
  have hcomp : Tu.comp Tinv = LinearMap.id := by
    ext q
    change Ideal.Quotient.mk I (OInt.x r A + (A : OInt r A)) * (uinv * q) = q
    rw [← mul_assoc, huinv, one_mul]
  have hdet : (LinearMap.toMatrix b b Tu).det * (LinearMap.toMatrix b b Tinv).det = 1 := by
    rw [← Matrix.det_mul, ← LinearMap.toMatrix_comp, hcomp, LinearMap.toMatrix_id, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ hdet

/-- Every tube ideal maps under `iotaO r A` to an ideal with `HasTubeSupport`. -/
theorem hasTubeSupport_map_iotaO [Fact (Odd r)] (A : ℤ) {I : Ideal (OInt r A)}
    (hI : IsTubeIdeal r A I) :
    HasTubeSupport r A (Ideal.map (iotaO r A) I) := by
  refine ⟨map_iotaO_ne_bot r A hI, tubeCharpoly r A I hI, tubeCharpoly_monic r A I hI,
    isUnit_tubeCharpoly_eval r A I hI, ?_⟩
  have hmem := Ideal.mem_map_of_mem (iotaO r A) (of_tubeCharpoly_mem r A I hI)
  simpa [iotaO] using hmem

open Classical in
/-- The inverse tube ideal `(χ(x)) : I` of a tube ideal `I` (defaulting to `⊤` if `I` is not a tube
ideal). -/
noncomputable def tubeInv (A : ℤ) (I : Ideal (OInt r A)) : Ideal (OInt r A) :=
  if hI : IsTubeIdeal r A I then
    (Ideal.span {AdjoinRoot.of _ (tubeCharpoly r A I hI)}).colon I
  else ⊤

theorem tubeInv_of_isTubeIdeal {A : ℤ} {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I) :
    tubeInv r A I = (Ideal.span {AdjoinRoot.of _ (tubeCharpoly r A I hI)}).colon I := by
  unfold tubeInv
  split_ifs
  rfl

/-- **Statement M3, part 1 (proved).** For any tube ideal `I`, `tubeInv r A I = (χ(x)) : I` is a
tube ideal. -/
theorem isTubeIdeal_tubeInv [Fact (Odd r)] (A : ℤ) {I : Ideal (OInt r A)}
    (hI : IsTubeIdeal r A I) :
    IsTubeIdeal r A (tubeInv r A I) := by
  rw [tubeInv_of_isTubeIdeal r hI]
  set χ := tubeCharpoly r A I hI
  set Φ := AdjoinRoot.of _ χ
  set I' : Ideal (OInt r A) := (Ideal.span {Φ}).colon I
  have hΦ_tube : IsTubeIdeal r A (Ideal.span {Φ}) :=
    isTubeIdeal_span_of_monic r A (tubeCharpoly_monic r A I hI) (isUnit_tubeCharpoly_eval r A I hI)
  have hle : Ideal.span {Φ} ≤ I' := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_colon]
    intro a _
    exact Ideal.mem_span_singleton.mpr ⟨a, by ring⟩
  have : Module.Free ℤ_[r] (OInt r A ⧸ Ideal.span {Φ}) := hΦ_tube.1
  have : Module.Finite ℤ_[r] (OInt r A ⧸ Ideal.span {Φ}) := hΦ_tube.2.1
  have : Module.Finite ℤ_[r] (OInt r A ⧸ I') :=
    Module.Finite.of_surjective (quotFactorLinear r A hle) (quotFactorLinear_surjective r A hle)
  have htf : Module.IsTorsionFree ℤ_[r] (OInt r A ⧸ I') := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun c q hcq => ?_
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_colon]
      intro a ha
      have hcz : c • z ∈ I' := Ideal.Quotient.eq_zero_iff_mem.mp hcq
      have hcza : (c • z) * a ∈ Ideal.span {Φ} := Submodule.mem_colon.mp hcz a ha
      rw [smul_mul_assoc] at hcza
      have hq0 : c • Ideal.Quotient.mk (Ideal.span {Φ}) (z * a) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hcza
      have hza0 := (smul_eq_zero.mp hq0).resolve_left hc0
      exact Ideal.Quotient.eq_zero_iff_mem.mp hza0
  have : Module.IsTorsionFree ℤ_[r] (OInt r A ⧸ I') := htf
  have : Module.Free ℤ_[r] (OInt r A ⧸ I') := Module.free_of_finite_type_torsion_free'
  have hu' := hΦ_tube.2.2.map (Ideal.Quotient.factor hle)
  rw [Ideal.Quotient.factor_mk] at hu'
  exact ⟨inferInstance, inferInstance, hu'⟩

/-- **Statement M3, part 2 (proved).** For any tube ideal `I`,
`tubeCls r A I + tubeCls r A (tubeInv r A I) = 0` in `J(ℚ_r)`. -/
theorem tubeCls_add_tubeInv [NeZero r] [Fact (Odd r)] (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I) :
    tubeCls r A I + tubeCls r A (tubeInv r A I) = 0 := by
  have hI' : IsTubeIdeal r A (tubeInv r A I) := isTubeIdeal_tubeInv r A hI
  rw [← tubeCls_mul r A (map_iotaO_ne_bot r A hI) (map_iotaO_ne_bot r A hI'),
    tubeCls_eq_coordCls_map, Ideal.map_mul]
  set χ := tubeCharpoly r A I hI
  set Φ := AdjoinRoot.of _ χ
  have hΦ_tube : IsTubeIdeal r A (Ideal.span {Φ}) :=
    isTubeIdeal_span_of_monic r A (tubeCharpoly_monic r A I hI) (isUnit_tubeCharpoly_eval r A I hI)
  have hI'_def : tubeInv r A I = (Ideal.span {Φ}).colon I := tubeInv_of_isTubeIdeal r hI
  set J_I := Ideal.map (iotaO r A) I
  set J_Φ := Ideal.span {iotaO r A Φ}
  have hle_J : J_Φ ≤ J_I := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ (of_tubeCharpoly_mem r A I hI)
  obtain ⟨K_I, hK_I⟩ := Ideal.dvd_iff_le.mpr hle_J
  have hprod_eq : J_I * Ideal.map (iotaO r A) (tubeInv r A I) = J_Φ := by
    apply le_antisymm
    · rw [← Ideal.map_mul, Ideal.map_le_iff_le_comap]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ (fun _ _ h1 h2 => Ideal.add_mem _ h1 h2)
      intro a ha b hb
      rw [hI'_def, Submodule.mem_colon] at hb
      have hba : b * a ∈ Ideal.span {Φ} := hb a ha
      rw [mul_comm] at hba
      rw [Ideal.mem_comap]
      have := Ideal.mem_map_of_mem (iotaO r A) hba
      rwa [Ideal.map_span, Set.image_singleton] at this
    · have hsub_K : K_I ≤ Ideal.map (iotaO r A) (tubeInv r A I) := by
        intro w hw
        obtain ⟨k, z₀, hz₀⟩ := exists_pow_mul_iotaO r A w
        have hz₀_mem : z₀ ∈ tubeInv r A I := by
          rw [hI'_def, Submodule.mem_colon]
          intro a ha
          have hmem_J : iotaO r A (z₀ * a) ∈ J_Φ := by
            rw [map_mul (iotaO r A), hz₀, hK_I]
            have hw_a : iotaO r A a * w ∈ J_I * K_I :=
              Ideal.mul_mem_mul (Ideal.mem_map_of_mem (iotaO r A) ha) hw
            have hcomm : (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k * w * iotaO r A a =
                (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k * (iotaO r A a * w) := by ring
            rw [hcomm]
            exact Ideal.mul_mem_left _ _ hw_a
          rw [Ideal.mem_span_singleton] at hmem_J
          obtain ⟨u, hu⟩ := hmem_J
          obtain ⟨m, b, hb⟩ := exists_pow_mul_iotaO r A u
          have heq_O : (r : OInt r A) ^ m * (z₀ * a) = b * Φ := by
            apply iotaO_injective r A
            rw [map_mul (iotaO r A) ((r : OInt r A) ^ m) (z₀ * a), map_mul (iotaO r A) b Φ,
              map_pow (iotaO r A), map_natCast (iotaO r A), hb, hu]
            ring
          have : Module.Free ℤ_[r] (OInt r A ⧸ Ideal.span {Φ}) := hΦ_tube.1
          have hq0 : ((r : ℤ_[r]) ^ m) • Ideal.Quotient.mk (Ideal.span {Φ}) (z₀ * a) = 0 := by
            have hmk_sm : ((r : ℤ_[r]) ^ m) • Ideal.Quotient.mk (Ideal.span {Φ}) (z₀ * a) =
                Ideal.Quotient.mk (Ideal.span {Φ}) ((r : OInt r A) ^ m * (z₀ * a)) := by
              have hrc : algebraMap ℤ_[r] (OInt r A ⧸ Ideal.span {Φ}) ((r : ℤ_[r]) ^ m) =
                  Ideal.Quotient.mk (Ideal.span {Φ}) ((r : OInt r A) ^ m) := by
                rw [map_pow, map_natCast, map_pow (Ideal.Quotient.mk (Ideal.span {Φ})),
                  map_natCast (Ideal.Quotient.mk (Ideal.span {Φ}))]
              rw [Algebra.smul_def, hrc, ← map_mul (Ideal.Quotient.mk (Ideal.span {Φ}))]
            rw [hmk_sm, heq_O]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b, by ring⟩)
          have hr_ne : ((r : ℤ_[r]) ^ m) ≠ 0 :=
            pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
          have hza0 := (smul_eq_zero.mp hq0).resolve_left hr_ne
          exact Ideal.Quotient.eq_zero_iff_mem.mp hza0
        have hr0 : ((r : ℚ_[r]) ^ k) ≠ 0 :=
          pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
        have hw_eq : w = algebraMap ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r])) (((r : ℚ_[r]) ^ k)⁻¹) *
            iotaO r A z₀ := by
          have h1 : algebraMap ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r])) ((r : ℚ_[r]) ^ k) =
              (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k := by simp
          rw [hz₀, ← mul_assoc, ← h1, ← map_mul, inv_mul_cancel₀ hr0, map_one, one_mul]
        rw [hw_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hz₀_mem)
      rw [hK_I]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ (fun _ _ h1 h2 => Ideal.add_mem _ h1 h2)
      exact fun a ha b hb => Ideal.mul_mem_mul ha (hsub_K hb)
  rw [hprod_eq]
  exact coordCls_span_singleton r A (iotaO r A Φ)

/-- The subgroup of `J(ℚ_r)` consisting of classes represented by tube ideals of `OInt r A`. -/
noncomputable def tubeRepSubgroup [NeZero r] [Fact (Odd r)] (A : ℤ)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] : AddSubgroup (J ℚ_[r] r (A : ℚ_[r])) where
  carrier := { D | ∃ I : Ideal (OInt r A), IsTubeIdeal r A I ∧ tubeCls r A I = D }
  zero_mem' := by
    refine ⟨⊤, ?_, ?_⟩
    · have : Subsingleton (OInt r A ⧸ (⊤ : Ideal (OInt r A))) :=
        Ideal.Quotient.subsingleton_iff.mpr rfl
      exact ⟨inferInstance, inferInstance, isUnit_of_subsingleton _⟩
    · rw [tubeCls_eq_coordCls_map, Ideal.map_top, coordCls_top]
  add_mem' := by
    rintro D₁ D₂ ⟨I₁, hI₁, rfl⟩ ⟨I₂, hI₂, rfl⟩
    have hJ₁ := hasTubeSupport_map_iotaO r A hI₁
    have hJ₂ := hasTubeSupport_map_iotaO r A hI₂
    have hJ₁₂ := hasTubeSupport_mul r A hJ₁ hJ₂
    refine ⟨(Ideal.map (iotaO r A) I₁ * Ideal.map (iotaO r A) I₂).comap (iotaO r A),
      isTubeIdeal_comap_of_hasTubeSupport r A hJ₁₂, ?_⟩
    rw [tubeCls_comap, coordCls_mul r A hJ₁.1 hJ₂.1, ← tubeCls_eq_coordCls_map,
      ← tubeCls_eq_coordCls_map]
  neg_mem' := by
    rintro D ⟨I, hI, rfl⟩
    refine ⟨tubeInv r A I, isTubeIdeal_tubeInv r A hI, ?_⟩
    exact eq_neg_of_add_eq_zero_right (tubeCls_add_tubeInv r A hI)

/-- Any difference `coordCls r A J₁ - coordCls r A J₂` of tube-supported ideals lies in
`tubeRepSubgroup r A`. -/
theorem sub_coordCls_mem_tubeRepSubgroup [NeZero r] [Fact (Odd r)] (A : ℤ)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] {J₁ J₂ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))}
    (h₁ : HasTubeSupport r A J₁) (h₂ : HasTubeSupport r A J₂) :
    coordCls r A J₁ - coordCls r A J₂ ∈ tubeRepSubgroup r A := by
  refine AddSubgroup.sub_mem _ ?_ ?_
  · exact ⟨J₁.comap (iotaO r A), isTubeIdeal_comap_of_hasTubeSupport r A h₁, tubeCls_comap r A J₁⟩
  · exact ⟨J₂.comap (iotaO r A), isTubeIdeal_comap_of_hasTubeSupport r A h₂, tubeCls_comap r A J₂⟩

end TubeInverse

/-! ## 4. Mumford reduction and prime splitting in `CoordRing ℚ_[r]` (proved) -/

section Mumford

variable (r : ℕ) [Fact r.Prime] [Fact (Odd r)]

private noncomputable def ofK (A : ℤ) : ℚ_[r][X] →+* CoordRing ℚ_[r] r (A : ℚ_[r]) :=
  AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r]))

/-- The Mumford ideal `(u(x), y - v(x))` in `CoordRing ℚ_[r] r (A : ℚ_[r])`. -/
noncomputable def mumfordCoordIdeal (A : ℤ) (u v : ℚ_[r][X]) :
    Ideal (CoordRing ℚ_[r] r (A : ℚ_[r])) :=
  Ideal.span {AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u,
    CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v}

/-- Every Mumford ideal is non-zero because `y - v(x) ≠ 0` in `CoordRing ℚ_[r]`. -/
theorem mumfordCoordIdeal_ne_bot (A : ℤ) (u v : ℚ_[r][X]) :
    mumfordCoordIdeal r A u v ≠ ⊥ := by
  intro hbot
  have hmem : CoordRing.y ℚ_[r] r (A : ℚ_[r]) -
      AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v ∈ mumfordCoordIdeal r A u v :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [hbot, Ideal.mem_bot] at hmem
  have hrep : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (-v) +
      AdjoinRoot.of _ 1 * AdjoinRoot.root _ = 0 := by
    rw [map_neg, map_one, one_mul]
    linear_combination hmem
  exact one_ne_zero (GenFermat.OddHyperelliptic.rep_eq_zero hrep).2

/-- Modifying `v` by a multiple of `u` does not change `mumfordCoordIdeal r A u v`. -/
theorem mumfordCoordIdeal_eq_of_dvd_sub (A : ℤ) {u v₁ v₂ : ℚ_[r][X]} (hdvd : u ∣ v₁ - v₂) :
    mumfordCoordIdeal r A u v₁ = mumfordCoordIdeal r A u v₂ := by
  obtain ⟨q, hq⟩ := hdvd
  have hsub : ofK r A v₁ - ofK r A v₂ = ofK r A u * ofK r A q := by
    rw [← map_sub (ofK r A), ← map_mul (ofK r A), hq]
  apply le_antisymm
  · rw [mumfordCoordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hu_mem : ofK r A u ∈ mumfordCoordIdeal r A u v₂ :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hy_mem : CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v₂ ∈ mumfordCoordIdeal r A u v₂ :=
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have heq : CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v₁ =
          (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v₂) - ofK r A u * ofK r A q := by
        linear_combination -hsub
      change CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v₁ ∈ mumfordCoordIdeal r A u v₂
      rw [heq]
      exact Ideal.sub_mem _ hy_mem (Ideal.mul_mem_right _ _ hu_mem)
  · rw [mumfordCoordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hu_mem : ofK r A u ∈ mumfordCoordIdeal r A u v₁ :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hy_mem : CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v₁ ∈ mumfordCoordIdeal r A u v₁ :=
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have heq : CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v₂ =
          (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v₁) + ofK r A u * ofK r A q := by
        linear_combination hsub
      change CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v₂ ∈ mumfordCoordIdeal r A u v₁
      rw [heq]
      exact Ideal.add_mem _ hy_mem (Ideal.mul_mem_right _ _ hu_mem)

/-- Scaling `u` by a non-zero constant in `ℚ_[r]` does not change `mumfordCoordIdeal r A u v`. -/
theorem mumfordCoordIdeal_C_mul (A : ℤ) {c : ℚ_[r]} (hc : c ≠ 0) (u v : ℚ_[r][X]) :
    mumfordCoordIdeal r A (C c * u) v = mumfordCoordIdeal r A u v := by
  unfold mumfordCoordIdeal
  have hu : IsUnit (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (C c)) :=
    (isUnit_C.mpr (IsUnit.mk0 c hc)).map _
  rw [map_mul, span_pair_unit_mul hu]

/-- Every non-zero polynomial `p : ℚ_[r][X]` has a monic associate `C (p.leadingCoeff)⁻¹ * p`
generating the same ideal. -/
private theorem monic_inv_leadingCoeff_mul {p : ℚ_[r][X]} (hp : p ≠ 0) :
    (C p.leadingCoeff⁻¹ * p).Monic ∧
      Ideal.span {C p.leadingCoeff⁻¹ * p} = Ideal.span {p} := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  refine ⟨?_, Ideal.span_singleton_mul_left_unit (isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero hlc))) p⟩
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]

/-- In `CoordRing ℚ_[r]`, `(y - v(x)) * (y + v(x)) = (X^r + C A - v^2)(x)`. -/
private theorem y_sub_mul_y_add (A : ℤ) (v : ℚ_[r][X]) :
    (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) *
        (CoordRing.y ℚ_[r] r (A : ℚ_[r]) + ofK r A v) =
      ofK r A (X ^ r + C (A : ℚ_[r]) - v ^ 2) := by
  have hsq : CoordRing.y ℚ_[r] r (A : ℚ_[r]) ^ 2 = ofK r A (X ^ r + C (A : ℚ_[r])) := root_sq
  rw [map_sub (ofK r A), map_pow (ofK r A)]
  linear_combination hsq

/-- **Bézout lemma from squarefreeness of `X^r + A`.** Whenever `u₁ * u₂ ∣ X^r + C A - v^2` in
`ℚ_[r][X]`, the polynomials `u₁`, `u₂`, `2 * v` generate the unit ideal in `ℚ_[r][X]`. -/
private theorem bezout_of_mul_dvd (A : ℤ) [hsm : IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {u₁ u₂ v : ℚ_[r][X]} (hdvd : u₁ * u₂ ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    ∃ a b c : ℚ_[r][X], a * u₁ + b * u₂ + c * (2 * v) = 1 := by
  classical
  set d₁ := EuclideanDomain.gcd u₁ u₂
  set d := EuclideanDomain.gcd d₁ v
  have hd_u₁ : d ∣ u₁ := dvd_trans (EuclideanDomain.gcd_dvd_left d₁ v)
    (EuclideanDomain.gcd_dvd_left u₁ u₂)
  have hd_u₂ : d ∣ u₂ := dvd_trans (EuclideanDomain.gcd_dvd_left d₁ v)
    (EuclideanDomain.gcd_dvd_right u₁ u₂)
  have hd_v : d ∣ v := EuclideanDomain.gcd_dvd_right d₁ v
  have hd_sq_f : d * d ∣ X ^ r + C (A : ℚ_[r]) := by
    have h1 : d * d ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 :=
      dvd_trans (mul_dvd_mul hd_u₁ hd_u₂) hdvd
    have h2 : d * d ∣ v ^ 2 := by rw [sq]; exact mul_dvd_mul hd_v hd_v
    have hsum := dvd_add h1 h2
    rwa [sub_add_cancel] at hsum
  have hsf : Squarefree (X ^ r + C (A : ℚ_[r])) :=
    squarefree_rhs hsm.natCast_ne_zero hsm.const_ne_zero
  have hdu : IsUnit d := hsf d hd_sq_f
  obtain ⟨w, hw⟩ := hdu.exists_right_inv
  have h1 := EuclideanDomain.gcd_eq_gcd_ab u₁ u₂
  have h2 := EuclideanDomain.gcd_eq_gcd_ab d₁ v
  have h2_ne : (2 : ℚ_[r]) ≠ 0 := hsm.two_ne_zero
  refine ⟨w * EuclideanDomain.gcdA d₁ v * EuclideanDomain.gcdA u₁ u₂,
    w * EuclideanDomain.gcdA d₁ v * EuclideanDomain.gcdB u₁ u₂,
    C (2 : ℚ_[r])⁻¹ * (w * EuclideanDomain.gcdB d₁ v), ?_⟩
  have h2inv : C (2 : ℚ_[r])⁻¹ * (2 : ℚ_[r][X]) = 1 := by
    have h2C : (2 : ℚ_[r][X]) = C (2 : ℚ_[r]) := (map_ofNat C 2).symm
    rw [h2C, ← C_mul, inv_mul_cancel₀ h2_ne, C_1]
  have hd_def : EuclideanDomain.gcd d₁ v = d := rfl
  have hd₁_def : EuclideanDomain.gcd u₁ u₂ = d₁ := rfl
  rw [hd_def] at h2
  rw [hd₁_def] at h1
  linear_combination hw - w * h2 - (w * EuclideanDomain.gcdA d₁ v) * h1 +
    (w * EuclideanDomain.gcdB d₁ v * v) * h2inv

/-- Product identity 1: when `X^r + A - v^2 = u * h`, `(u, y - v) * (h, y - v) = (y - v)`. -/
theorem mumfordCoordIdeal_mul_compl (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {u h v : ℚ_[r][X]} (hf : X ^ r + C (A : ℚ_[r]) - v ^ 2 = u * h) :
    mumfordCoordIdeal r A u v * mumfordCoordIdeal r A h v =
      Ideal.span {CoordRing.y ℚ_[r] r (A : ℚ_[r]) -
        AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v} := by
  set yv := CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v
  set ypv := CoordRing.y ℚ_[r] r (A : ℚ_[r]) + ofK r A v
  have huh : ofK r A u * ofK r A h = yv * ypv := by
    rw [← map_mul (ofK r A), ← hf, y_sub_mul_y_add r A v]
  apply le_antisymm
  · intro x hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ h1 h2 => Ideal.add_mem _ h1 h2)
    intro z₁ hz₁ z₂ hz₂
    rw [mumfordCoordIdeal, Ideal.mem_span_pair] at hz₁ hz₂
    obtain ⟨a₁, b₁, rfl⟩ := hz₁
    obtain ⟨a₂, b₂, rfl⟩ := hz₂
    change (a₁ * ofK r A u + b₁ * yv) * (a₂ * ofK r A h + b₂ * yv) ∈ Ideal.span {yv}
    rw [Ideal.mem_span_singleton]
    refine ⟨a₁ * a₂ * ypv + a₁ * b₂ * ofK r A u + b₁ * a₂ * ofK r A h + b₁ * b₂ * yv, ?_⟩
    linear_combination (a₁ * a₂) * huh
  · rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨a, b, c, habc⟩ := bezout_of_mul_dvd r A (u₁ := u) (u₂ := h) (v := v) ⟨1, by rw [hf]; ring⟩
    have habc_K : ofK r A a * ofK r A u + ofK r A b * ofK r A h +
        ofK r A c * (2 * ofK r A v) = 1 := by
      have hcongr := congrArg (ofK r A) habc
      rwa [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_ofNat, map_one] at hcongr
    have hu_mem : ofK r A u * yv ∈ mumfordCoordIdeal r A u v * mumfordCoordIdeal r A h v :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have hh_mem : yv * ofK r A h ∈ mumfordCoordIdeal r A u v * mumfordCoordIdeal r A h v :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        (Ideal.subset_span (Set.mem_insert _ _))
    have huh_mem : ofK r A u * ofK r A h ∈
        mumfordCoordIdeal r A u v * mumfordCoordIdeal r A h v :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert _ _))
    have hyv2_mem : yv * yv ∈ mumfordCoordIdeal r A u v * mumfordCoordIdeal r A h v :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have h2v_eq : (2 * ofK r A v) * yv = ofK r A u * ofK r A h - yv * yv := by
      simp only [yv, ypv] at huh ⊢
      linear_combination -huh
    have heq : yv = ofK r A a * (ofK r A u * yv) + ofK r A b * (yv * ofK r A h) +
        ofK r A c * (ofK r A u * ofK r A h - yv * yv) := by
      linear_combination -yv * habc_K + ofK r A c * h2v_eq
    change yv ∈ mumfordCoordIdeal r A u v * mumfordCoordIdeal r A h v
    rw [heq]
    exact Ideal.add_mem _
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu_mem) (Ideal.mul_mem_left _ _ hh_mem))
      (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ huh_mem hyv2_mem))

/-- Product identity 2: when `X^r + A - v^2 = u * h`, `(h, y - v) * (h, y + v) = (h(x))`. -/
theorem mumfordCoordIdeal_mul_conj (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {u h v : ℚ_[r][X]} (hf : X ^ r + C (A : ℚ_[r]) - v ^ 2 = u * h) :
    mumfordCoordIdeal r A h v * mumfordCoordIdeal r A h (-v) =
      Ideal.span {AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) h} := by
  set yv := CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v
  set ypv := CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A (-v)
  have hypv_eq : ypv = CoordRing.y ℚ_[r] r (A : ℚ_[r]) + ofK r A v := by
    simp [ypv, map_neg, sub_neg_eq_add]
  have huh : yv * ypv = ofK r A u * ofK r A h := by
    rw [hypv_eq, y_sub_mul_y_add r A v, hf, map_mul]
  apply le_antisymm
  · intro x hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ h1 h2 => Ideal.add_mem _ h1 h2)
    intro z₁ hz₁ z₂ hz₂
    rw [mumfordCoordIdeal, Ideal.mem_span_pair] at hz₁ hz₂
    obtain ⟨a₁, b₁, rfl⟩ := hz₁
    obtain ⟨a₂, b₂, rfl⟩ := hz₂
    change (a₁ * ofK r A h + b₁ * yv) * (a₂ * ofK r A h + b₂ * ypv) ∈ Ideal.span {ofK r A h}
    rw [Ideal.mem_span_singleton]
    refine ⟨a₁ * a₂ * ofK r A h + a₁ * b₂ * ypv + b₁ * a₂ * yv + b₁ * b₂ * ofK r A u, ?_⟩
    linear_combination (b₁ * b₂) * huh
  · rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨a, b, c, habc⟩ := bezout_of_mul_dvd r A (u₁ := u) (u₂ := h) (v := v) ⟨1, by rw [hf]; ring⟩
    have habc_K : ofK r A a * ofK r A u + ofK r A b * ofK r A h +
        ofK r A c * (2 * ofK r A v) = 1 := by
      have hcongr := congrArg (ofK r A) habc
      rwa [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_ofNat, map_one] at hcongr
    have hh2_mem : ofK r A h * ofK r A h ∈
        mumfordCoordIdeal r A h v * mumfordCoordIdeal r A h (-v) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert _ _))
    have hhypv_mem : ofK r A h * ypv ∈
        mumfordCoordIdeal r A h v * mumfordCoordIdeal r A h (-v) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have hyvh_mem : yv * ofK r A h ∈
        mumfordCoordIdeal r A h v * mumfordCoordIdeal r A h (-v) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        (Ideal.subset_span (Set.mem_insert _ _))
    have hyvy_mem : yv * ypv ∈
        mumfordCoordIdeal r A h v * mumfordCoordIdeal r A h (-v) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have h2vh : (2 * ofK r A v) * ofK r A h = ofK r A h * ypv - yv * ofK r A h := by
      rw [hypv_eq]
      simp only [yv]
      ring
    have heq : ofK r A h = ofK r A a * (yv * ypv) + ofK r A b * (ofK r A h * ofK r A h) +
        ofK r A c * (ofK r A h * ypv - yv * ofK r A h) := by
      rw [hypv_eq] at huh h2vh ⊢
      linear_combination -(ofK r A h) * habc_K - ofK r A a * huh + ofK r A c * h2vh
    change ofK r A h ∈ mumfordCoordIdeal r A h v * mumfordCoordIdeal r A h (-v)
    rw [heq]
    exact Ideal.add_mem _
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hyvy_mem) (Ideal.mul_mem_left _ _ hh2_mem))
      (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hhypv_mem hyvh_mem))

/-- Corollary: when `X^r + A - v^2 = u * h`, `(u, y - v)` and `(h, y + v)` have equal classes in
`J(ℚ_r)`. -/
theorem coordCls_mumford_eq_compl (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {u h v : ℚ_[r][X]} (hf : X ^ r + C (A : ℚ_[r]) - v ^ 2 = u * h) :
    coordCls r A (mumfordCoordIdeal r A u v) = coordCls r A (mumfordCoordIdeal r A h (-v)) := by
  have h1 := congrArg (coordCls r A) (mumfordCoordIdeal_mul_compl r A hf)
  rw [coordCls_mul r A (mumfordCoordIdeal_ne_bot r A u v) (mumfordCoordIdeal_ne_bot r A h v),
    coordCls_span_singleton] at h1
  have h2 := congrArg (coordCls r A) (mumfordCoordIdeal_mul_conj r A hf)
  rw [coordCls_mul r A (mumfordCoordIdeal_ne_bot r A h v) (mumfordCoordIdeal_ne_bot r A h (-v)),
    coordCls_span_singleton] at h2
  exact (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_right h2).symm

/-- Product identity 3: when `u₁ * u₂ ∣ X^r + A - v^2`,
`(u₁, y - v) * (u₂, y - v) = (u₁ * u₂, y - v)`. -/
theorem mumfordCoordIdeal_mul_split (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {u₁ u₂ v : ℚ_[r][X]} (hdvd : u₁ * u₂ ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    mumfordCoordIdeal r A u₁ v * mumfordCoordIdeal r A u₂ v =
      mumfordCoordIdeal r A (u₁ * u₂) v := by
  set yv := CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v
  set ypv := CoordRing.y ℚ_[r] r (A : ℚ_[r]) + ofK r A v
  obtain ⟨q, hq⟩ := hdvd
  have huh : yv * ypv = ofK r A (u₁ * u₂) * ofK r A q := by
    rw [y_sub_mul_y_add r A v, hq, map_mul]
  apply le_antisymm
  · intro x hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ h1 h2 => Ideal.add_mem _ h1 h2)
    intro z₁ hz₁ z₂ hz₂
    rw [mumfordCoordIdeal, Ideal.mem_span_pair] at hz₁ hz₂
    obtain ⟨a₁, b₁, rfl⟩ := hz₁
    obtain ⟨a₂, b₂, rfl⟩ := hz₂
    have hu_mem : ofK r A (u₁ * u₂) ∈ mumfordCoordIdeal r A (u₁ * u₂) v :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hyv_mem : yv ∈ mumfordCoordIdeal r A (u₁ * u₂) v :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hprod : (a₁ * ofK r A u₁ + b₁ * yv) * (a₂ * ofK r A u₂ + b₂ * yv) =
        (a₁ * a₂) * ofK r A (u₁ * u₂) +
          (a₁ * b₂ * ofK r A u₁ + b₁ * a₂ * ofK r A u₂ + b₁ * b₂ * yv) * yv := by
      rw [map_mul]
      ring
    change (a₁ * ofK r A u₁ + b₁ * yv) * (a₂ * ofK r A u₂ + b₂ * yv) ∈
      mumfordCoordIdeal r A (u₁ * u₂) v
    rw [hprod]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu_mem) (Ideal.mul_mem_left _ _ hyv_mem)
  · rw [mumfordCoordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · change ofK r A (u₁ * u₂) ∈ mumfordCoordIdeal r A u₁ v * mumfordCoordIdeal r A u₂ v
      rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert _ _))
    · obtain ⟨a, b, c, habc⟩ := bezout_of_mul_dvd r A (u₁ := u₁) (u₂ := u₂) (v := v) ⟨q, hq⟩
      have habc_K : ofK r A a * ofK r A u₁ + ofK r A b * ofK r A u₂ +
          ofK r A c * (2 * ofK r A v) = 1 := by
        have hcongr := congrArg (ofK r A) habc
        rwa [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_ofNat, map_one] at hcongr
      have hu1_mem : ofK r A u₁ * yv ∈ mumfordCoordIdeal r A u₁ v * mumfordCoordIdeal r A u₂ v :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hu2_mem : yv * ofK r A u₂ ∈ mumfordCoordIdeal r A u₁ v * mumfordCoordIdeal r A u₂ v :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
          (Ideal.subset_span (Set.mem_insert _ _))
      have hu12_mem : ofK r A (u₁ * u₂) ∈
          mumfordCoordIdeal r A u₁ v * mumfordCoordIdeal r A u₂ v := by
        rw [map_mul]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _))
      have hyv2_mem : yv * yv ∈ mumfordCoordIdeal r A u₁ v * mumfordCoordIdeal r A u₂ v :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
          (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have h2v_eq : (2 * ofK r A v) * yv = ofK r A (u₁ * u₂) * ofK r A q - yv * yv := by
        simp only [yv, ypv] at huh ⊢
        linear_combination huh
      have heq : yv = ofK r A a * (ofK r A u₁ * yv) + ofK r A b * (yv * ofK r A u₂) +
          ofK r A c * (ofK r A (u₁ * u₂) * ofK r A q - yv * yv) := by
        linear_combination -yv * habc_K + ofK r A c * h2v_eq
      change yv ∈ mumfordCoordIdeal r A u₁ v * mumfordCoordIdeal r A u₂ v
      rw [heq]
      exact Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu1_mem) (Ideal.mul_mem_left _ _ hu2_mem))
        (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hu12_mem) hyv2_mem))

/-- Every non-zero ideal `J₀` of `CoordRing ℚ_[r]` has the same class in `J(ℚ_r)` as a Mumford
ideal `(u(x), y - v(x))` with `u` monic and `u ∣ X^r + A - v^2`. -/
theorem exists_mumford_of_ne_bot (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {J₀ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))} (hJ₀ : J₀ ≠ ⊥) :
    ∃ u v : ℚ_[r][X], u.Monic ∧ u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 ∧
      coordCls r A J₀ = coordCls r A (mumfordCoordIdeal r A u v) := by
  let L₁ : Ideal ℚ_[r][X] :=
    { carrier := { q : ℚ_[r][X] | ∃ p : ℚ_[r][X],
        ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ∈ J₀ }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro q₁ q₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
        refine ⟨p₁ + p₂, ?_⟩
        have h := Ideal.add_mem J₀ hp₁ hp₂
        rwa [map_add, map_add, add_mul, add_add_add_comm]
      smul_mem' := by
        rintro a q ⟨p, hp⟩
        refine ⟨a * p, ?_⟩
        have h := Ideal.mul_mem_left J₀ (ofK r A a) hp
        rwa [mul_add, ← map_mul, ← mul_assoc, ← map_mul] at h }
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ₀
  obtain ⟨pz, qz, rfl⟩ := exists_rep z₀
  have hL₁_ne : L₁ ≠ ⊥ := by
    intro hbot
    by_cases hqz : qz = 0
    · have hpz : pz ≠ 0 := by
        intro hp0
        apply hz₀_ne
        rw [hp0, hqz, map_zero, zero_mul, add_zero]
      have hpz_mem : pz ∈ L₁ := by
        refine ⟨0, ?_⟩
        rw [map_zero, zero_add]
        have h := Ideal.mul_mem_right (CoordRing.y ℚ_[r] r (A : ℚ_[r])) J₀ hz₀_mem
        rwa [hqz, map_zero, zero_mul, add_zero] at h
      rw [hbot, Ideal.mem_bot] at hpz_mem
      exact hpz hpz_mem
    · have hqz_mem : qz ∈ L₁ := ⟨pz, hz₀_mem⟩
      rw [hbot, Ideal.mem_bot] at hqz_mem
      exact hqz hqz_mem
  set g₁ := Submodule.IsPrincipal.generator L₁
  have hg₁_span : Ideal.span {g₁} = L₁ := Ideal.span_singleton_generator L₁
  have hg₁_ne : g₁ ≠ 0 := by
    intro h0; apply hL₁_ne; rw [← hg₁_span, h0, Ideal.span_singleton_eq_bot]
  set c := C g₁.leadingCoeff⁻¹ * g₁
  obtain ⟨hc_monic, hc_span⟩ := monic_inv_leadingCoeff_mul r hg₁_ne
  rw [hg₁_span] at hc_span
  have hc_ne : c ≠ 0 := hc_monic.ne_zero
  have hc_mem_L₁ : c ∈ L₁ := by rw [← hc_span]; exact Ideal.subset_span rfl
  obtain ⟨p₀, hp₀⟩ := hc_mem_L₁
  let L₀ : Ideal ℚ_[r][X] := J₀.comap (ofK r A)
  have hL₀_ne : L₀ ≠ ⊥ := by
    intro hbot
    have hnorm := rep_mul_conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) pz qz
    have hconj_ne : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) pz -
        AdjoinRoot.of _ qz * AdjoinRoot.root _ ≠ 0 := by
      intro h0
      rw [← conj_rep] at h0
      exact hz₀_ne ((map_eq_zero_iff conj conj.injective).mp h0)
    have hprod_ne : (pz ^ 2 - qz ^ 2 * (X ^ r + C (A : ℚ_[r]))) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hnorm
      exact mul_ne_zero hz₀_ne hconj_ne hnorm
    have hmem₀ : pz ^ 2 - qz ^ 2 * (X ^ r + C (A : ℚ_[r])) ∈ L₀ := by
      rw [Ideal.mem_comap]
      change AdjoinRoot.of _ (pz ^ 2 - qz ^ 2 * (X ^ r + C (A : ℚ_[r]))) ∈ J₀
      rw [← hnorm]
      exact Ideal.mul_mem_right _ J₀ hz₀_mem
    rw [hbot, Ideal.mem_bot] at hmem₀
    exact hprod_ne hmem₀
  set g₀ := Submodule.IsPrincipal.generator L₀
  have hg₀_span : Ideal.span {g₀} = L₀ := Ideal.span_singleton_generator L₀
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0; apply hL₀_ne; rw [← hg₀_span, h0, Ideal.span_singleton_eq_bot]
  set d₀ := C g₀.leadingCoeff⁻¹ * g₀
  obtain ⟨hd₀_monic, hd₀_span⟩ := monic_inv_leadingCoeff_mul r hg₀_ne
  rw [hg₀_span] at hd₀_span
  have hd₀_mem : ofK r A d₀ ∈ J₀ := by
    have hd₀_in : d₀ ∈ L₀ := by rw [← hd₀_span]; exact Ideal.subset_span rfl
    exact hd₀_in
  have hc_dvd_d₀ : c ∣ d₀ := by
    rw [← Ideal.mem_span_singleton, hc_span]
    refine ⟨0, ?_⟩
    rw [map_zero, zero_add]
    exact Ideal.mul_mem_right _ J₀ hd₀_mem
  obtain ⟨u, hd₀_eq⟩ := hc_dvd_d₀
  have hu_monic : u.Monic := hc_monic.of_mul_monic_left (hd₀_eq ▸ hd₀_monic)
  have hc_dvd_p₀ : c ∣ p₀ := by
    rw [← Ideal.mem_span_singleton, hc_span]
    refine ⟨c * (X ^ r + C (A : ℚ_[r])), ?_⟩
    have h := Ideal.mul_mem_right (CoordRing.y ℚ_[r] r (A : ℚ_[r])) J₀ hp₀
    have hy2 : CoordRing.y ℚ_[r] r (A : ℚ_[r]) ^ 2 = ofK r A (X ^ r + C (A : ℚ_[r])) := root_sq
    have heq : (ofK r A p₀ + ofK r A c * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
        CoordRing.y ℚ_[r] r (A : ℚ_[r]) =
        ofK r A (c * (X ^ r + C (A : ℚ_[r]))) +
          ofK r A p₀ * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
      rw [map_mul (ofK r A) c (X ^ r + C (A : ℚ_[r]))]
      linear_combination (ofK r A c) * hy2
    rwa [← heq]
  obtain ⟨v_neg, hp₀_eq⟩ := hc_dvd_p₀
  set v := -v_neg
  have hz₁_mem : ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) ∈ J₀ := by
    have heq : ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) =
        ofK r A p₀ + ofK r A c * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
      rw [hp₀_eq, map_mul (ofK r A) c v_neg]
      simp only [v, map_neg]
      ring
    rwa [heq]
  have hu_dvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 := by
    have hprod := Ideal.mul_mem_right (CoordRing.y ℚ_[r] r (A : ℚ_[r]) + ofK r A v) J₀ hz₁_mem
    rw [mul_assoc, y_sub_mul_y_add r A v, ← map_mul] at hprod
    have hmem₀ : c * (X ^ r + C (A : ℚ_[r]) - v ^ 2) ∈ Ideal.span {d₀} := by
      rw [hd₀_span, Ideal.mem_comap]
      exact hprod
    rw [Ideal.mem_span_singleton, hd₀_eq] at hmem₀
    obtain ⟨w, hw⟩ := hmem₀
    exact ⟨w, mul_left_cancel₀ hc_ne (by linear_combination hw)⟩
  have hJ_eq : J₀ = Ideal.span {ofK r A c} * mumfordCoordIdeal r A u v := by
    apply le_antisymm
    · intro w hw
      obtain ⟨pw, qw, rfl⟩ := exists_rep w
      have hqw : qw ∈ Ideal.span {c} := by
        rw [hc_span]
        exact ⟨pw, hw⟩
      rw [Ideal.mem_span_singleton] at hqw
      obtain ⟨b, rfl⟩ := hqw
      have hdiff_mem : ofK r A (pw + c * b * v) ∈ J₀ := by
        have h1 := Ideal.sub_mem J₀ hw (Ideal.mul_mem_right (ofK r A b) J₀ hz₁_mem)
        have heq : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) pw +
            AdjoinRoot.of _ (c * b) * AdjoinRoot.root _ -
            ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) * ofK r A b =
            ofK r A (pw + c * b * v) := by
          change ofK r A pw + ofK r A (c * b) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) -
            ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) * ofK r A b =
            ofK r A (pw + c * b * v)
          rw [map_add (ofK r A), map_mul (ofK r A) (c * b) v, map_mul (ofK r A) c b]
          ring
        rwa [heq] at h1
      have hpw_dvd : d₀ ∣ pw + c * b * v := by
        rw [← Ideal.mem_span_singleton, hd₀_span, Ideal.mem_comap]
        exact hdiff_mem
      rw [hd₀_eq] at hpw_dvd
      obtain ⟨a, ha⟩ := hpw_dvd
      have hpw_eq : pw = c * u * a - c * b * v := by linear_combination ha
      have hw_eq : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) pw +
          AdjoinRoot.of _ (c * b) * AdjoinRoot.root _ =
          ofK r A c * (ofK r A a * ofK r A u +
            ofK r A b * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v)) := by
        change ofK r A pw + ofK r A (c * b) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) = _
        rw [hpw_eq, map_sub (ofK r A), map_mul (ofK r A) (c * u) a, map_mul (ofK r A) c u,
          map_mul (ofK r A) (c * b) v, map_mul (ofK r A) c b]
        ring
      rw [hw_eq]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl)
        (Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
    · intro x hx
      refine Submodule.mul_induction_on hx ?_ (fun _ _ h1 h2 => Ideal.add_mem _ h1 h2)
      intro z₁ hz₁ z₂ hz₂
      rw [Ideal.mem_span_singleton] at hz₁
      obtain ⟨a₁, rfl⟩ := hz₁
      rw [mumfordCoordIdeal, Ideal.mem_span_pair] at hz₂
      obtain ⟨a₂, b₂, rfl⟩ := hz₂
      change (ofK r A c * a₁) *
        (a₂ * ofK r A u + b₂ * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v)) ∈ J₀
      have hcu : ofK r A c * ofK r A u = ofK r A d₀ := by rw [← map_mul, hd₀_eq]
      have hexp : (ofK r A c * a₁) *
          (a₂ * ofK r A u + b₂ * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v)) =
          (a₁ * a₂) * ofK r A d₀ +
            (a₁ * b₂) * (ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v)) := by
        rw [← hcu]; ring
      rw [hexp]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hd₀_mem) (Ideal.mul_mem_left _ _ hz₁_mem)
  have hcK_ne : Ideal.span {ofK r A c} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact fun h0 => hc_ne (of_injective (h0.trans (map_zero _).symm))
  refine ⟨u, v, hu_monic, hu_dvd, ?_⟩
  rw [hJ_eq, coordCls_mul r A hcK_ne (mumfordCoordIdeal_ne_bot r A u v), coordCls_span_singleton,
    zero_add]

/-- `X^r + C A - w^2` is never `0` in `ℚ_[r][X]` because `r` is odd and `deg(w^2)` is even. -/
private theorem rhs_sub_sq_ne_zero (A : ℤ) (w : ℚ_[r][X]) :
    X ^ r + C (A : ℚ_[r]) - w ^ 2 ≠ 0 := by
  intro h0
  have heq : X ^ r + C (A : ℚ_[r]) = w ^ 2 := sub_eq_zero.mp h0
  have hdeg := congrArg natDegree heq
  have hr_ne : r ≠ 0 := (Fact.out : r.Prime).ne_zero
  rw [natDegree_X_pow_add_C, natDegree_pow] at hdeg
  obtain ⟨k, hk⟩ := (Fact.out : Odd r)
  omega

/-- **Cantor degree reduction (proved).** Every class in `J(ℚ_r)` equals the class of a Mumford
ideal `(u(x), y - v(x))` with `u` monic of degree `u.natDegree ≤ (r - 1) / 2` and
`u ∣ X^r + A - v^2`. -/
theorem exists_reduced_mumford (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (D : J ℚ_[r] r (A : ℚ_[r])) :
    ∃ u v : ℚ_[r][X], u.Monic ∧ u.natDegree ≤ (r - 1) / 2 ∧
      u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 ∧
      D = coordCls r A (mumfordCoordIdeal r A u v) := by
  obtain ⟨⟨J₀, hJ₀_mem⟩, hD⟩ := ClassGroup.mk0_surjective (Additive.toMul D)
  have hJ₀_ne : J₀ ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp hJ₀_mem
  have hDJ : D = coordCls r A J₀ := by
    unfold coordCls
    split_ifs
    rw [hD, ofMul_toMul]
  obtain ⟨u₀, v₀, hu₀_m, hu₀_d, hcls₀⟩ := exists_mumford_of_ne_bot r A hJ₀_ne
  rw [hDJ, hcls₀]
  suffices ∀ (n : ℕ) (u v : ℚ_[r][X]), u.natDegree = n → u.Monic →
      u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 →
      ∃ u' v' : ℚ_[r][X], u'.Monic ∧ u'.natDegree ≤ (r - 1) / 2 ∧
        u' ∣ X ^ r + C (A : ℚ_[r]) - v' ^ 2 ∧
        coordCls r A (mumfordCoordIdeal r A u v) =
          coordCls r A (mumfordCoordIdeal r A u' v') from
    this u₀.natDegree u₀ v₀ rfl hu₀_m hu₀_d
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hn hum hud
    by_cases hle : n ≤ (r - 1) / 2
    · exact ⟨u, v, hum, hn ▸ hle, hud, rfl⟩
    · have hgt : (r - 1) / 2 < n := not_le.mp hle
      set v₁ := v %ₘ u
      have hv₁_sub : u ∣ v - v₁ := ⟨v /ₘ u, by
        have := modByMonic_add_div v u
        linear_combination -this⟩
      have hu_ne1 : u ≠ 1 := by
        rintro rfl
        rw [natDegree_one] at hn
        omega
      have hv₁_deg : v₁.natDegree < n := by
        rw [← hn]
        exact natDegree_modByMonic_lt v hum hu_ne1
      have hud₁ : u ∣ X ^ r + C (A : ℚ_[r]) - v₁ ^ 2 := by
        obtain ⟨q₁, hq₁⟩ := hv₁_sub
        have hdiff : (X ^ r + C (A : ℚ_[r]) - v₁ ^ 2) - (X ^ r + C (A : ℚ_[r]) - v ^ 2) =
            u * (q₁ * (v + v₁)) := by
          linear_combination (v + v₁) * hq₁
        obtain ⟨q₀, hq₀⟩ := hud
        exact ⟨q₀ + q₁ * (v + v₁), by linear_combination hdiff + hq₀⟩
      obtain ⟨h, hh⟩ := hud₁
      have hN_ne : X ^ r + C (A : ℚ_[r]) - v₁ ^ 2 ≠ 0 := rhs_sub_sq_ne_zero r A v₁
      have hh_ne : h ≠ 0 := by
        intro hh0
        rw [hh0, mul_zero] at hh
        exact hN_ne hh
      have hdeg_N : (X ^ r + C (A : ℚ_[r]) - v₁ ^ 2).natDegree < 2 * n := by
        have h1 : (X ^ r + C (A : ℚ_[r]) - v₁ ^ 2).natDegree ≤
            max (X ^ r + C (A : ℚ_[r])).natDegree (v₁ ^ 2).natDegree := natDegree_sub_le _ _
        have h2 : (X ^ r + C (A : ℚ_[r])).natDegree = r := natDegree_X_pow_add_C
        have h3 : (v₁ ^ 2).natDegree ≤ 2 * v₁.natDegree := natDegree_pow_le
        obtain ⟨g₀, hg₀⟩ := (Fact.out : Odd r)
        omega
      have hh_deg : h.natDegree < n := by
        have hmul_deg : (u * h).natDegree = u.natDegree + h.natDegree :=
          natDegree_mul hum.ne_zero hh_ne
        rw [← hh, hn] at hmul_deg
        omega
      set h₁ := C h.leadingCoeff⁻¹ * h
      obtain ⟨hh₁_m, _⟩ := monic_inv_leadingCoeff_mul r hh_ne
      have hh₁_deg : h₁.natDegree = h.natDegree :=
        natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hh_ne))
      have hh₁_dvd : h₁ ∣ X ^ r + C (A : ℚ_[r]) - (-v₁) ^ 2 := by
        rw [neg_sq, hh]
        exact ⟨C h.leadingCoeff * u, by
          have hc_inv : C h.leadingCoeff⁻¹ * C h.leadingCoeff = (1 : ℚ_[r][X]) := by
            rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hh_ne), C_1]
          simp only [h₁]
          linear_combination -(u * h) * hc_inv⟩
      have hcls_step : coordCls r A (mumfordCoordIdeal r A u v) =
          coordCls r A (mumfordCoordIdeal r A h₁ (-v₁)) := by
        rw [mumfordCoordIdeal_eq_of_dvd_sub r A hv₁_sub,
          coordCls_mumford_eq_compl r A hh,
          mumfordCoordIdeal_C_mul r A (inv_ne_zero (leadingCoeff_ne_zero.mpr hh_ne))]
      obtain ⟨u', v', hu'm, hu'deg, hu'dvd, hcls_ih⟩ :=
        ih h₁.natDegree (hh₁_deg ▸ hh_deg) h₁ (-v₁) rfl hh₁_m hh₁_dvd
      exact ⟨u', v', hu'm, hu'deg, hu'dvd, hcls_step.trans hcls_ih⟩

end Mumford

/-! ## 5. All degree-1 `ℚ_[r]`-points lie in `tubeRepSubgroup` (proved) -/

section RationalPoints

variable (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- For any `x₀ y₀ : ℚ_[r]`, `(X - C x₀, y - C y₀) = pointIdeal x₀ y₀`, with class `ofPoint x₀ y₀`. -/
theorem coordCls_mumford_linear (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])] (x₀ y₀ : ℚ_[r]) :
    coordCls r A (mumfordCoordIdeal r A (X - C x₀) (C y₀)) =
      ofPoint (ℓ := r) (A := (A : ℚ_[r])) x₀ y₀ := by
  have heq : mumfordCoordIdeal r A (X - C x₀) (C y₀) =
      pointIdeal (ℓ := r) (A := (A : ℚ_[r])) x₀ y₀ := rfl
  rw [heq]
  unfold coordCls ofPoint
  have hne := pointIdeal_ne_bot (ℓ := r) (A := (A : ℚ_[r])) x₀ y₀
  split_ifs
  rfl

/-- Binomial congruence modulo `r^2`: in `ℤ_[r]`, `(a + r * t)^r - a^r` is divisible by `r^2`. -/
private theorem sq_dvd_add_mul_pow_sub (a t : ℤ_[r]) :
    (r : ℤ_[r]) ^ 2 ∣ (a + (r : ℤ_[r]) * t) ^ r - a ^ r := by
  rw [add_comm a, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun k hk => ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [zero_add, pow_one, Nat.choose_one_right]
    exact ⟨t * a ^ (r - 1), by ring⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨(r : ℤ_[r]) ^ j * t ^ (j + 2) * a ^ (r - (j + 2)) * (r.choose (j + 2) : ℤ_[r]),
      by ring⟩

/-- **No `ℤ_[r]`-point reduces to the cusp under `CuspRegular`.** -/
theorem isUnit_y_of_padicInt_point {A : ℤ} (hA : ¬(r : ℤ) ∣ A) (hreg : CuspRegular r A)
    {x₀ y₀ : ℤ_[r]} (hy : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) :
    IsUnit y₀ := by
  have hq : (fermatQuotient r A : ZMod r) ≠ 0 := (cuspRegular_iff hA).mp hreg
  have hnot_sq : ¬(r : ℤ) ^ 2 ∣ (-A) ^ r + A :=
    fun hd => hq ((sq_dvd_cusp_const_iff hA).mp hd)
  by_contra hy_nu
  have hy_lt : ‖y₀‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one y₀)
    (fun h1 => hy_nu (PadicInt.isUnit_iff.mpr h1))
  obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd y₀).mp hy_lt
  have hy_zmod : PadicInt.toZMod y₀ = 0 := by
    have := congrArg PadicInt.toZMod hw
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul] at this
    exact this
  have hxA_zmod : PadicInt.toZMod (x₀ + (A : ℤ_[r])) = 0 := by
    have hmod := congrArg PadicInt.toZMod hy
    rw [map_pow, hy_zmod, zero_pow two_ne_zero, map_add, map_pow, map_intCast,
      ZMod.pow_card] at hmod
    rw [map_add, map_intCast, ← hmod]
  have hxA_lt : ‖x₀ + (A : ℤ_[r])‖ < 1 := by
    by_contra hge
    have hu : IsUnit (x₀ + (A : ℤ_[r])) :=
      PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hge))
    have hzu := hu.map PadicInt.toZMod
    rw [hxA_zmod] at hzu
    exact not_isUnit_zero hzu
  obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hxA_lt
  have hx_eq : x₀ = -(A : ℤ_[r]) + (r : ℤ_[r]) * t := by linear_combination ht
  obtain ⟨d, hd⟩ := sq_dvd_add_mul_pow_sub r (-(A : ℤ_[r])) t
  have hcusp_padic : (r : ℤ_[r]) ^ 2 ∣ (((-A) ^ r + A : ℤ) : ℤ_[r]) := by
    refine ⟨w ^ 2 - d, ?_⟩
    have hc_cast : (((-A) ^ r + A : ℤ) : ℤ_[r]) = (-(A : ℤ_[r])) ^ r + (A : ℤ_[r]) := by simp
    rw [hx_eq, hw] at hy
    rw [hc_cast]
    linear_combination -hy - hd
  have hnorm_sq : ‖(((-A) ^ r + A : ℤ) : ℤ_[r])‖ ≤ ‖(r : ℤ_[r]) ^ 2‖ := by
    obtain ⟨e, he⟩ := hcusp_padic
    rw [he, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one e)
  -- Check divisibility in ℤ via PadicInt.toZModPow 2:
  have hzmod2 : (((-A) ^ r + A : ℤ) : ZMod (r ^ 2)) = 0 := by
    obtain ⟨e, he⟩ := hcusp_padic
    have h2 := congrArg (PadicInt.toZModPow 2) he
    rw [map_intCast, map_mul, map_pow, map_natCast] at h2
    have hr20 : ((r : ZMod (r ^ 2)) ^ 2) = 0 := by
      have : ((r : ZMod (r ^ 2)) ^ 2) = ((r ^ 2 : ℕ) : ZMod (r ^ 2)) := by push_cast; rfl
      rw [this, ZMod.natCast_self]
    rw [hr20, zero_mul] at h2
    exact h2
  have hdvd_int : ((r ^ 2 : ℕ) : ℤ) ∣ (-A) ^ r + A :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzmod2
  push_cast at hdvd_int
  exact hnot_sq hdvd_int

/-- Equal powers of `r` up to units in `ℤ_[r]` have equal exponents. -/
private theorem valuation_pow_eq_of_unit_mul {u₁ u₂ : ℤ_[r]} (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂)
    {a b : ℕ} (h : u₁ * (r : ℤ_[r]) ^ a = u₂ * (r : ℤ_[r]) ^ b) : a = b := by
  by_contra hab
  rcases lt_trichotomy a b with hlt | heq | hgt
  · obtain ⟨d, hd, rfl⟩ : ∃ d > 0, b = a + d := ⟨b - a, by omega, by omega⟩
    have hpa : (r : ℤ_[r]) ^ a ≠ 0 :=
      pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
    have hcancel : u₁ = u₂ * (r : ℤ_[r]) ^ d := by
      apply mul_right_cancel₀ hpa
      rw [h, pow_add]
      ring
    have hr_dvd : (r : ℤ_[r]) ∣ u₁ := by
      obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
      exact ⟨u₂ * (r : ℤ_[r]) ^ j, by rw [hcancel, pow_succ']; ring⟩
    have hlt1 := (PadicInt.norm_lt_one_iff_dvd u₁).mpr hr_dvd
    have heq1 := PadicInt.isUnit_iff.mp hu₁
    linarith
  · exact hab heq
  · obtain ⟨d, hd, rfl⟩ : ∃ d > 0, a = b + d := ⟨a - b, by omega, by omega⟩
    have hpb : (r : ℤ_[r]) ^ b ≠ 0 :=
      pow_ne_zero b (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
    have hcancel : u₂ = u₁ * (r : ℤ_[r]) ^ d := by
      apply mul_right_cancel₀ hpb
      rw [← h, pow_add]
      ring
    have hr_dvd : (r : ℤ_[r]) ∣ u₂ := by
      obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
      exact ⟨u₁ * (r : ℤ_[r]) ^ j, by rw [hcancel, pow_succ']; ring⟩
    have hlt1 := (PadicInt.norm_lt_one_iff_dvd u₂).mpr hr_dvd
    have heq1 := PadicInt.isUnit_iff.mp hu₂
    linarith

/-- **Moving a `ℚ_[r]`-point near infinity (`1 < ‖x₀‖`) onto the tube (proved).**
Using `v₁(X) = 1 + c₀ * X^((r+1)/2)` with `c₀ = (y₀ - 1) / x₀^((r+1)/2) ∈ r ℤ_[r]`, the
complementary factor `ht` is monic of degree `r` in `ℤ_[r][X]` with `ht(-A) ≡ -1 (mod r)`. -/
theorem ofPoint_inf_mem_tubeRepSubgroup (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {x₀ y₀ : ℚ_[r]} (hy₀ : y₀ ^ 2 = x₀ ^ r + (A : ℚ_[r])) (hgt : 1 < ‖x₀‖) :
    ofPoint (ℓ := r) (A := (A : ℚ_[r])) x₀ y₀ ∈ tubeRepSubgroup r A := by
  have hr_pos : 0 < r := (Fact.out : r.Prime).pos
  have hr_ne : r ≠ 0 := (Fact.out : r.Prime).ne_zero
  have hx₀_ne : x₀ ≠ 0 := by rintro rfl; rw [norm_zero] at hgt; linarith
  have hz_lt : ‖x₀⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
  let z : ℤ_[r] := ⟨x₀⁻¹, le_of_lt hz_lt⟩
  have hz_norm : ‖z‖ < 1 := hz_lt
  have hz_ne : z ≠ 0 := fun h => inv_ne_zero hx₀_ne (congrArg Subtype.val h)
  have hxr_gt : 1 < ‖x₀ ^ r‖ := by rw [norm_pow]; exact one_lt_pow₀ hgt hr_ne
  have hA_le : ‖(A : ℚ_[r])‖ ≤ 1 := by
    change ‖((A : ℤ_[r]) : ℚ_[r])‖ ≤ 1
    exact PadicInt.norm_le_one (A : ℤ_[r])
  have hy2_gt : 1 < ‖y₀ ^ 2‖ := by
    by_contra hle
    have hy2_le : ‖y₀ ^ 2‖ ≤ 1 := not_lt.mp hle
    have htri : ‖x₀ ^ r‖ ≤ max ‖y₀ ^ 2‖ ‖-(A : ℚ_[r])‖ := by
      have heq : x₀ ^ r = y₀ ^ 2 + -(A : ℚ_[r]) := by linear_combination -hy₀
      rw [heq]
      exact IsUltrametricDist.norm_add_le_max _ _
    rw [norm_neg] at htri
    have hmax_le : max ‖y₀ ^ 2‖ ‖(A : ℚ_[r])‖ ≤ 1 := max_le hy2_le hA_le
    linarith
  have hy_gt : 1 < ‖y₀‖ := by
    by_contra hle
    have hy_le : ‖y₀‖ ≤ 1 := not_lt.mp hle
    have hsq_le : ‖y₀ ^ 2‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg y₀) hy_le
    linarith
  have hy₀_ne : y₀ ≠ 0 := by rintro rfl; rw [norm_zero] at hy_gt; linarith
  have hw_lt : ‖y₀⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hy_gt
  let w : ℤ_[r] := ⟨y₀⁻¹, le_of_lt hw_lt⟩
  have hw_norm : ‖w‖ < 1 := hw_lt
  have hw_ne : w ≠ 0 := fun h => inv_ne_zero hy₀_ne (congrArg Subtype.val h)
  have hzw_rel : z ^ r = w ^ 2 * (1 + (A : ℤ_[r]) * z ^ r) := by
    apply Subtype.ext
    push_cast
    change (x₀⁻¹) ^ r = (y₀⁻¹) ^ 2 * (1 + (A : ℚ_[r]) * (x₀⁻¹) ^ r)
    have hxr0 : x₀ ^ r ≠ 0 := pow_ne_zero r hx₀_ne
    have hy20 : y₀ ^ 2 ≠ 0 := pow_ne_zero 2 hy₀_ne
    apply mul_right_cancel₀ (mul_ne_zero hxr0 hy20)
    have hzx : (x₀⁻¹) ^ r * x₀ ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx₀_ne, one_pow]
    have hwy : (y₀⁻¹) ^ 2 * y₀ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hy₀_ne, one_pow]
    calc (x₀⁻¹) ^ r * (x₀ ^ r * y₀ ^ 2)
        = ((x₀⁻¹) ^ r * x₀ ^ r) * y₀ ^ 2 := by ring
      _ = x₀ ^ r + (A : ℚ_[r]) := by rw [hzx, one_mul, hy₀]
      _ = x₀ ^ r * (1 + (A : ℚ_[r]) * (x₀⁻¹) ^ r) * ((y₀⁻¹) ^ 2 * y₀ ^ 2) := by
          rw [hwy, mul_one, mul_add, mul_one, ← mul_assoc, mul_comm (x₀ ^ r) (A : ℚ_[r]),
            mul_assoc, mul_comm (x₀ ^ r) ((x₀⁻¹) ^ r), hzx, mul_one]
      _ = (y₀⁻¹) ^ 2 * (1 + (A : ℚ_[r]) * (x₀⁻¹) ^ r) * (x₀ ^ r * y₀ ^ 2) := by ring
  set uz := PadicInt.unitCoeff hz_ne
  set n := z.valuation
  have hz_spec : z = (uz : ℤ_[r]) * (r : ℤ_[r]) ^ n := PadicInt.unitCoeff_spec hz_ne
  set uw := PadicInt.unitCoeff hw_ne
  set m := w.valuation
  have hw_spec : w = (uw : ℤ_[r]) * (r : ℤ_[r]) ^ m := PadicInt.unitCoeff_spec hw_ne
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, pow_zero, mul_one] at hz_spec
    have := PadicInt.isUnit_iff.mp (hz_spec ▸ uz.isUnit)
    linarith
  obtain ⟨dz, hdz⟩ := (PadicInt.norm_lt_one_iff_dvd z).mp hz_norm
  have hu_one : IsUnit (1 + (A : ℤ_[r]) * z ^ r) := by
    refine LogUnique.isUnit_of_dvd_sub isUnit_one ?_
    obtain ⟨j, hj⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    have hzr : z ^ r = z ^ (j + 1) := congrArg (z ^ ·) hj
    exact ⟨(A : ℤ_[r]) * dz * z ^ j, by rw [hzr, pow_succ' z j, hdz]; ring⟩
  have hval_eq : r * n = 2 * m := by
    refine valuation_pow_eq_of_unit_mul r (uz.isUnit.pow r) ((uw.isUnit.pow 2).mul hu_one) ?_
    have lhs_eq : (uz : ℤ_[r]) ^ r * (r : ℤ_[r]) ^ (r * n) = z ^ r := by
      rw [hz_spec, mul_pow, ← pow_mul, mul_comm n r]
    have rhs_eq : ((uw : ℤ_[r]) ^ 2 * (1 + (A : ℤ_[r]) * z ^ r)) * (r : ℤ_[r]) ^ (2 * m) =
        w ^ 2 * (1 + (A : ℤ_[r]) * z ^ r) := by
      rw [hw_spec, mul_pow, ← pow_mul]
      ring
    exact lhs_eq.trans (hzw_rel.trans rhs_eq.symm)
  have heven_n : Even n := by
    have hev : Even (r * n) := hval_eq ▸ even_two_mul m
    exact (Nat.even_mul.mp hev).resolve_left (Nat.not_even_iff_odd.mpr Fact.out)
  obtain ⟨k, hk⟩ := heven_n
  have hn_2k : n = 2 * k := by omega
  have hk_pos : 1 ≤ k := by omega
  have hm_rk : m = r * k := by
    have h2m : 2 * m = 2 * (r * k) := by rw [← hval_eq, hn_2k]; ring
    omega
  set g1 := (r + 1) / 2
  obtain ⟨rodd_k, hrodd⟩ := (Fact.out : Odd r)
  have hg1_mul : 2 * g1 = r + 1 := by omega
  let c₀ : ℤ_[r] := (1 - w) * (uz : ℤ_[r]) ^ g1 * (↑uw⁻¹ : ℤ_[r]) * (r : ℤ_[r]) ^ k
  have hc₀_dvd : (r : ℤ_[r]) ∣ c₀ := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨(1 - w) * (uz : ℤ_[r]) ^ g1 * (↑uw⁻¹ : ℤ_[r]) * (r : ℤ_[r]) ^ j, by
      simp only [c₀, pow_succ']; ring⟩
  have hc₀_spec : (c₀ : ℚ_[r]) * x₀ ^ g1 = y₀ - 1 := by
    have hz_q : (z : ℚ_[r]) = x₀⁻¹ := rfl
    have hw_q : (w : ℚ_[r]) = y₀⁻¹ := rfl
    have hzx_g1 : (z : ℚ_[r]) ^ g1 * x₀ ^ g1 = 1 := by
      rw [hz_q, ← mul_pow, inv_mul_cancel₀ hx₀_ne, one_pow]
    have hz_g1 : (z : ℚ_[r]) ^ g1 = ((uz : ℤ_[r]) : ℚ_[r]) ^ g1 * (r : ℚ_[r]) ^ (g1 * (2 * k)) := by
      have := congrArg (fun t : ℤ_[r] => (t : ℚ_[r]) ^ g1) hz_spec
      simp only [hn_2k, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at this
      rw [this, mul_pow, ← pow_mul, mul_comm (2 * k) g1]
    have hw_q' : y₀⁻¹ = ((uw : ℤ_[r]) : ℚ_[r]) * (r : ℚ_[r]) ^ (r * k) := by
      have := congrArg (Subtype.val : ℤ_[r] → ℚ_[r]) hw_spec
      simpa [hw_q, hm_rk] using this
    have huw_inv : ((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * ((uw : ℤ_[r]) : ℚ_[r]) = 1 :=
      congrArg Subtype.val (Units.inv_mul uw)
    have hr_rk_ne : (r : ℚ_[r]) ^ (r * k) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hr_ne)
    have hy₀_eq : y₀ = ((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * ((r : ℚ_[r]) ^ (r * k))⁻¹ := by
      apply mul_left_cancel₀ (inv_ne_zero hy₀_ne)
      rw [inv_mul_cancel₀ hy₀_ne, hw_q']
      calc 1 = (((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * ((uw : ℤ_[r]) : ℚ_[r])) *
            ((r : ℚ_[r]) ^ (r * k) * ((r : ℚ_[r]) ^ (r * k))⁻¹) := by
            rw [huw_inv, mul_inv_cancel₀ hr_rk_ne, mul_one]
        _ = (((uw : ℤ_[r]) : ℚ_[r]) * (r : ℚ_[r]) ^ (r * k)) *
            (((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * ((r : ℚ_[r]) ^ (r * k))⁻¹) := by ring
    have hexp_eq : g1 * (2 * k) = r * k + k := by
      calc g1 * (2 * k) = (2 * g1) * k := by ring
        _ = (r + 1) * k := by rw [hg1_mul]
        _ = r * k + k := by ring
    have hc₀_coe : (c₀ : ℚ_[r]) =
        (1 - y₀⁻¹) * ((uz : ℤ_[r]) : ℚ_[r]) ^ g1 * ((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) *
          (r : ℚ_[r]) ^ k := by
      simp [c₀, hw_q]
    apply mul_right_cancel₀ (pow_ne_zero g1 (inv_ne_zero hx₀_ne))
    rw [← hz_q, mul_assoc, mul_comm (x₀ ^ g1), hzx_g1, mul_one, hc₀_coe, hz_g1, hexp_eq, pow_add]
    have hy_sub : (1 - y₀⁻¹) * y₀ = y₀ - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hy₀_ne]
    calc (1 - y₀⁻¹) * ((uz : ℤ_[r]) : ℚ_[r]) ^ g1 * ((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * (r : ℚ_[r]) ^ k
        = (1 - y₀⁻¹) * (((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * ((r : ℚ_[r]) ^ (r * k))⁻¹) *
            (((uz : ℤ_[r]) : ℚ_[r]) ^ g1 * ((r : ℚ_[r]) ^ (r * k) * (r : ℚ_[r]) ^ k)) := by
          have hinv_cancel : ((r : ℚ_[r]) ^ (r * k))⁻¹ * (r : ℚ_[r]) ^ (r * k) = 1 :=
            inv_mul_cancel₀ hr_rk_ne
          linear_combination -(1 - y₀⁻¹) * ((uz : ℤ_[r]) : ℚ_[r]) ^ g1 *
            ((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * (r : ℚ_[r]) ^ k * hinv_cancel
      _ = (y₀ - 1) * (((uz : ℤ_[r]) : ℚ_[r]) ^ g1 *
            ((r : ℚ_[r]) ^ (r * k) * (r : ℚ_[r]) ^ k)) := by
          rw [← hy₀_eq, hy_sub]
  have hc₀_ne : (c₀ : ℚ_[r]) ≠ 0 := by
    intro hc0
    rw [hc0, zero_mul] at hc₀_spec
    have hy1 : y₀ = 1 := sub_eq_zero.mp hc₀_spec.symm
    rw [hy1, norm_one] at hy_gt
    linarith
  let u_c : ℤ_[r] :=
    1 + ((A + 1 : ℤ) : ℤ_[r]) * z ^ r -
      2 * (↑uw⁻¹ : ℤ_[r]) * (uz : ℤ_[r]) ^ r * (r : ℤ_[r]) ^ (r * k)
  have huc_sub_dvd : (r : ℤ_[r]) ∣ u_c - 1 := by
    obtain ⟨jz, hjz⟩ : ∃ jz, r = jz + 1 := ⟨r - 1, by omega⟩
    have hrk_pos : 1 ≤ r * k := Nat.mul_pos hr_pos hk_pos
    obtain ⟨jk, hjk⟩ : ∃ jk, r * k = jk + 1 := ⟨r * k - 1, by omega⟩
    have hzr : z ^ r = z ^ (jz + 1) := congrArg (z ^ ·) hjz
    have hrrk : (r : ℤ_[r]) ^ (r * k) = (r : ℤ_[r]) ^ (jk + 1) := congrArg ((r : ℤ_[r]) ^ ·) hjk
    refine ⟨((A + 1 : ℤ) : ℤ_[r]) * dz * z ^ jz -
      2 * (↑uw⁻¹ : ℤ_[r]) * (uz : ℤ_[r]) ^ r * (r : ℤ_[r]) ^ jk, ?_⟩
    simp only [u_c]
    rw [hzr, pow_succ' z jz, hdz, hrrk, pow_succ' (r : ℤ_[r]) jk]
    ring
  have huc_unit : IsUnit u_c := LogUnique.isUnit_of_dvd_sub isUnit_one huc_sub_dvd
  obtain ⟨v_uc, hv_uc⟩ := huc_unit.exists_right_inv
  have hvuc_sub_dvd : (r : ℤ_[r]) ∣ v_uc - 1 := by
    obtain ⟨d_u, hdu⟩ := huc_sub_dvd
    exact ⟨-v_uc * d_u, by linear_combination hv_uc - v_uc * hdu⟩
  have huc_spec : (u_c : ℚ_[r]) = (c₀ : ℚ_[r]) ^ 2 * x₀ := by
    have hxr0 : x₀ ^ r ≠ 0 := pow_ne_zero r hx₀_ne
    apply mul_right_cancel₀ hxr0
    have hc2 : (c₀ : ℚ_[r]) ^ 2 * x₀ * x₀ ^ r = (y₀ - 1) ^ 2 := by
      have hx_eq : x₀ * x₀ ^ r = (x₀ ^ g1) ^ 2 := by
        rw [← pow_mul, mul_comm g1 2, hg1_mul, pow_succ']
      rw [mul_assoc, hx_eq, ← mul_pow, hc₀_spec]
    have hz_xr : (z : ℚ_[r]) ^ r * x₀ ^ r = 1 := by
      change (x₀⁻¹) ^ r * x₀ ^ r = 1
      rw [← mul_pow, inv_mul_cancel₀ hx₀_ne, one_pow]
    have hterm2 : ((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * ((uz : ℤ_[r]) : ℚ_[r]) ^ r *
        (r : ℚ_[r]) ^ (r * k) * x₀ ^ r = y₀ := by
      apply mul_left_cancel₀ (inv_ne_zero hy₀_ne)
      rw [inv_mul_cancel₀ hy₀_ne]
      have hw_q' : y₀⁻¹ = ((uw : ℤ_[r]) : ℚ_[r]) * (r : ℚ_[r]) ^ (r * k) := by
        have := congrArg (fun t : ℤ_[r] => (t : ℚ_[r])) hw_spec
        simpa [hm_rk] using this
      have hz_r : (z : ℚ_[r]) ^ r = ((uz : ℤ_[r]) : ℚ_[r]) ^ r *
          ((r : ℚ_[r]) ^ (r * k) * (r : ℚ_[r]) ^ (r * k)) := by
        have := congrArg (fun t : ℤ_[r] => (t : ℚ_[r]) ^ r) hz_spec
        simp only [hn_2k, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at this
        have hexp2 : 2 * k * r = r * k + r * k := by ring
        rw [this, mul_pow, ← pow_mul, hexp2, pow_add]
      have huw_inv : ((uw : ℤ_[r]) : ℚ_[r]) * ((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) = 1 :=
        congrArg (fun t : ℤ_[r] => (t : ℚ_[r])) (Units.mul_inv uw)
      rw [hw_q']
      calc ((uw : ℤ_[r]) : ℚ_[r]) * (r : ℚ_[r]) ^ (r * k) *
            (((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * ((uz : ℤ_[r]) : ℚ_[r]) ^ r *
              (r : ℚ_[r]) ^ (r * k) * x₀ ^ r)
          = (((uw : ℤ_[r]) : ℚ_[r]) * ((↑uw⁻¹ : ℤ_[r]) : ℚ_[r])) *
              ((((uz : ℤ_[r]) : ℚ_[r]) ^ r *
                ((r : ℚ_[r]) ^ (r * k) * (r : ℚ_[r]) ^ (r * k))) * x₀ ^ r) := by ring
        _ = 1 := by rw [huw_inv, one_mul, ← hz_r, hz_xr]
    have huc_coe : (u_c : ℚ_[r]) = 1 + ((A : ℚ_[r]) + 1) * (z : ℚ_[r]) ^ r -
        2 * (((↑uw⁻¹ : ℤ_[r]) : ℚ_[r]) * ((uz : ℤ_[r]) : ℚ_[r]) ^ r *
          (r : ℚ_[r]) ^ (r * k)) := by
      simp only [u_c, PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_one, PadicInt.coe_intCast, PadicInt.coe_natCast, Int.cast_add, Int.cast_one]
      have h2_coe : ((2 : ℤ_[r]) : ℚ_[r]) = 2 := rfl
      rw [h2_coe]
      ring
    rw [hc2, huc_coe]
    linear_combination ((A : ℚ_[r]) + 1) * hz_xr - 2 * hterm2 - hy₀
  set v₁ : ℚ_[r][X] := 1 + C (c₀ : ℚ_[r]) * X ^ g1
  have hv₁_eval : v₁.eval x₀ = y₀ := by
    simp [v₁, hc₀_spec]
  have hdvd_lin : X - C x₀ ∣ X ^ r + C (A : ℚ_[r]) - v₁ ^ 2 := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_pow,
      hv₁_eval, hy₀, sub_self]
  obtain ⟨h_raw, hh_raw⟩ := hdvd_lin
  have hc2_ne : -((c₀ : ℚ_[r]) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hc₀_ne)
  set ht : ℚ_[r][X] := C (-((c₀ : ℚ_[r]) ^ 2))⁻¹ * h_raw
  have hht_prod : C (-((c₀ : ℚ_[r]) ^ 2)) * ((X - C x₀) * ht) =
      X ^ r + C (A : ℚ_[r]) - v₁ ^ 2 := by
    simp only [ht]
    rw [← mul_assoc, mul_comm (C (-((c₀ : ℚ_[r]) ^ 2))) (X - C x₀), mul_assoc,
      ← mul_assoc (C (-((c₀ : ℚ_[r]) ^ 2))), ← C_mul, mul_inv_cancel₀ hc2_ne, C_1, one_mul,
      ← hh_raw]
  -- Prove ht is monic by evaluating leading coefficient and degree of LHS = RHS:
  have hPoly_exp : X ^ r + C (A : ℚ_[r]) - v₁ ^ 2 =
      C (-((c₀ : ℚ_[r]) ^ 2)) * X ^ (r + 1) +
        (X ^ r - C (2 * (c₀ : ℚ_[r])) * X ^ g1 + C ((A : ℚ_[r]) - 1)) := by
    simp only [v₁]
    have hx2g1 : (X : ℚ_[r][X]) ^ g1 * X ^ g1 = X ^ (r + 1) := by
      rw [← pow_add, ← two_mul, hg1_mul]
    have hsq_v : (1 + C (c₀ : ℚ_[r]) * X ^ g1) ^ 2 =
        1 + C (2 * (c₀ : ℚ_[r])) * X ^ g1 + C ((c₀ : ℚ_[r]) ^ 2) * X ^ (r + 1) := by
      rw [sq]
      simp only [C_mul, C_pow, C_ofNat]
      linear_combination (C (c₀ : ℚ_[r]) ^ 2) * hx2g1
    rw [hsq_v]
    simp only [C_neg, C_pow, C_mul, C_ofNat, C_sub, C_1]
    ring
  have hrem_deg : (X ^ r - C (2 * (c₀ : ℚ_[r])) * X ^ g1 + C ((A : ℚ_[r]) - 1)).natDegree <
      r + 1 := by
    have hd1 : (X ^ r : ℚ_[r][X]).natDegree ≤ r := by simp
    have hd2 : (C (2 * (c₀ : ℚ_[r])) * X ^ g1).natDegree ≤ r := by
      refine le_trans (natDegree_C_mul_X_pow_le _ _) ?_
      omega
    have hd3 : (C ((A : ℚ_[r]) - 1)).natDegree ≤ r := by
      rw [natDegree_C]
      exact Nat.zero_le r
    have hd12 : (X ^ r - C (2 * (c₀ : ℚ_[r])) * X ^ g1).natDegree ≤ r :=
      le_trans (natDegree_sub_le _ _) (max_le hd1 hd2)
    have hd123 : (X ^ r - C (2 * (c₀ : ℚ_[r])) * X ^ g1 + C ((A : ℚ_[r]) - 1)).natDegree ≤ r :=
      le_trans (natDegree_add_le _ _) (max_le hd12 hd3)
    omega
  have htop_deg : (C (-((c₀ : ℚ_[r]) ^ 2)) * X ^ (r + 1)).natDegree = r + 1 :=
    natDegree_C_mul_X_pow (r + 1) (-((c₀ : ℚ_[r]) ^ 2)) hc2_ne
  have hRHS_deg : (X ^ r + C (A : ℚ_[r]) - v₁ ^ 2).natDegree = r + 1 := by
    rw [hPoly_exp, natDegree_add_eq_left_of_natDegree_lt (htop_deg.symm ▸ hrem_deg), htop_deg]
  have hRHS_lc : (X ^ r + C (A : ℚ_[r]) - v₁ ^ 2).leadingCoeff = -((c₀ : ℚ_[r]) ^ 2) := by
    rw [leadingCoeff, hRHS_deg, hPoly_exp, coeff_add,
      coeff_eq_zero_of_natDegree_lt hrem_deg, add_zero, coeff_C_mul, coeff_X_pow_self, mul_one]
  have hht_ne : ht ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero] at hht_prod
    rw [← hht_prod, natDegree_zero] at hRHS_deg
    omega
  have hht_monic : ht.Monic := by
    have hlc := congrArg leadingCoeff hht_prod
    rw [hRHS_lc, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul,
      (monic_X_sub_C x₀).leadingCoeff, one_mul] at hlc
    exact mul_left_cancel₀ hc2_ne (hlc.trans (mul_one _).symm)
  set R_int : ℤ_[r][X] :=
    C (-z) * X ^ (r + 1) + C v_uc * X ^ r - C (2 * c₀ * v_uc) * X ^ g1 +
      C (((A - 1 : ℤ) : ℤ_[r]) * v_uc)
  have hR_eq : (1 - C (z : ℚ_[r]) * X) * ht = R_int.map PadicInt.Coe.ringHom := by
    have huc_ne : C (u_c : ℚ_[r]) ≠ 0 :=
      C_ne_zero.mpr (by rw [huc_spec]; exact mul_ne_zero (pow_ne_zero 2 hc₀_ne) hx₀_ne)
    apply mul_left_cancel₀ huc_ne
    have hfactor : C (u_c : ℚ_[r]) * (1 - C (z : ℚ_[r]) * X) =
        C (-((c₀ : ℚ_[r]) ^ 2)) * (X - C x₀) := by
      have hzx1 : C (z : ℚ_[r]) * C x₀ = 1 := by
        rw [← C_mul, show (z : ℚ_[r]) = x₀⁻¹ from rfl, inv_mul_cancel₀ hx₀_ne, C_1]
      rw [huc_spec, C_mul, C_neg]
      linear_combination -(C ((c₀ : ℚ_[r]) ^ 2) * X) * hzx1
    have hvuc1 : (u_c : ℚ_[r]) * (v_uc : ℚ_[r]) = 1 :=
      congrArg (fun t : ℤ_[r] => (t : ℚ_[r])) hv_uc
    have huc_z : (u_c : ℚ_[r]) * (-(z : ℚ_[r])) = -((c₀ : ℚ_[r]) ^ 2) := by
      rw [huc_spec]
      change (c₀ : ℚ_[r]) ^ 2 * x₀ * -(x₀⁻¹) = -((c₀ : ℚ_[r]) ^ 2)
      rw [mul_neg, mul_assoc, mul_inv_cancel₀ hx₀_ne, mul_one]
    have hRHS_map : C (u_c : ℚ_[r]) * R_int.map PadicInt.Coe.ringHom =
        C (-((c₀ : ℚ_[r]) ^ 2)) * X ^ (r + 1) +
          (X ^ r - C (2 * (c₀ : ℚ_[r])) * X ^ g1 + C ((A : ℚ_[r]) - 1)) := by
      simp only [R_int, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      have hc_z : PadicInt.Coe.ringHom (-z) = -(z : ℚ_[r]) := by simp
      have hc_v : PadicInt.Coe.ringHom v_uc = (v_uc : ℚ_[r]) := rfl
      have hc_2 : PadicInt.Coe.ringHom (2 * c₀ * v_uc) =
          2 * (c₀ : ℚ_[r]) * (v_uc : ℚ_[r]) := by
        rw [map_mul, map_mul, map_ofNat]
        rfl
      have hc_A : PadicInt.Coe.ringHom (((A - 1 : ℤ) : ℤ_[r]) * v_uc) =
          ((A : ℚ_[r]) - 1) * (v_uc : ℚ_[r]) := by simp
      rw [hc_z, hc_v, hc_2, hc_A]
      have h1 : C (u_c : ℚ_[r]) * C (-(z : ℚ_[r])) = C (-((c₀ : ℚ_[r]) ^ 2)) := by
        rw [← C_mul, huc_z]
      have h2 : C (u_c : ℚ_[r]) * C (v_uc : ℚ_[r]) = 1 := by
        rw [← C_mul, hvuc1, C_1]
      have h3 : C (u_c : ℚ_[r]) * C (2 * (c₀ : ℚ_[r]) * (v_uc : ℚ_[r])) =
          C (2 * (c₀ : ℚ_[r])) := by
        rw [← C_mul]
        congr 1
        linear_combination 2 * (c₀ : ℚ_[r]) * hvuc1
      have h4 : C (u_c : ℚ_[r]) * C (((A : ℚ_[r]) - 1) * (v_uc : ℚ_[r])) =
          C ((A : ℚ_[r]) - 1) := by
        rw [← C_mul]
        congr 1
        linear_combination ((A : ℚ_[r]) - 1) * hvuc1
      linear_combination X ^ (r + 1) * h1 + X ^ r * h2 - X ^ g1 * h3 + h4
    rw [← mul_assoc, hfactor, mul_assoc, hht_prod, hPoly_exp, hRHS_map]
  have hnorm_coeff : ∀ i : ℕ, ‖ht.coeff i‖ ≤ 1 := by
    intro i
    induction i with
    | zero =>
      have hc0 := congrArg (fun p => p.coeff 0) hR_eq
      have hlhs0 : ((1 - C (z : ℚ_[r]) * X) * ht).coeff 0 = ht.coeff 0 := by
        have hexp : (1 - C (z : ℚ_[r]) * X) * ht = ht - C (z : ℚ_[r]) * (X * ht) := by ring
        have hcz0 : (C (z : ℚ_[r]) * (X * ht)).coeff 0 = 0 := by
          rw [coeff_C_mul, coeff_X_mul_zero, mul_zero]
        rw [hexp, coeff_sub, hcz0, sub_zero]
      rw [hlhs0, coeff_map] at hc0
      rw [hc0]
      exact PadicInt.norm_le_one (R_int.coeff 0)
    | succ i ih =>
      have hci := congrArg (fun p => p.coeff (i + 1)) hR_eq
      have hlhsi : ((1 - C (z : ℚ_[r]) * X) * ht).coeff (i + 1) =
          ht.coeff (i + 1) - (z : ℚ_[r]) * ht.coeff i := by
        have hexp : (1 - C (z : ℚ_[r]) * X) * ht = ht - C (z : ℚ_[r]) * (X * ht) := by ring
        have hczi : (C (z : ℚ_[r]) * (X * ht)).coeff (i + 1) = (z : ℚ_[r]) * ht.coeff i := by
          rw [coeff_C_mul, coeff_X_mul]
        rw [hexp, coeff_sub, hczi]
      rw [hlhsi, coeff_map] at hci
      change ht.coeff (i + 1) - (z : ℚ_[r]) * ht.coeff i = (R_int.coeff (i + 1) : ℚ_[r]) at hci
      have heq_ci : ht.coeff (i + 1) =
          (R_int.coeff (i + 1) : ℚ_[r]) + (z : ℚ_[r]) * ht.coeff i := by
        linear_combination hci
      rw [heq_ci]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
      · exact PadicInt.norm_le_one (R_int.coeff (i + 1))
      · rw [norm_mul]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (le_of_lt hz_norm)) ih
  let ht₀ : ℤ_[r][X] :=
    ∑ i ∈ range (ht.natDegree + 1), monomial i ⟨ht.coeff i, hnorm_coeff i⟩
  have hht₀_map : ht₀.map PadicInt.Coe.ringHom = ht := by
    simp only [ht₀, Polynomial.map_sum]
    exact (Finset.sum_congr rfl fun i _ =>
      Polynomial.map_monomial PadicInt.Coe.ringHom).trans ht.as_sum_range.symm
  have hht₀_monic : ht₀.Monic := by
    have hmap_m : (ht₀.map PadicInt.Coe.ringHom).Monic := hht₀_map.symm ▸ hht_monic
    have hinj : Function.Injective (PadicInt.Coe.ringHom : ℤ_[r] →+* ℚ_[r]) :=
      Subtype.coe_injective
    have hdeg_eq : (ht₀.map PadicInt.Coe.ringHom).natDegree = ht₀.natDegree :=
      natDegree_map_eq_of_injective hinj ht₀
    rw [Monic, leadingCoeff, ← hdeg_eq]
    exact hinj (by rw [← coeff_map]; exact hmap_m.leadingCoeff)
  have hR₀_eq : (1 - C z * X) * ht₀ = R_int := by
    apply Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, hht₀_map]
    exact hR_eq
  have hht₀_unit : IsUnit (ht₀.eval (-(A : ℤ_[r]))) := by
    rw [padic_isUnit_iff_toZMod]
    have heval₀ : ((1 - C z * X) * ht₀).eval (-(A : ℤ_[r])) = R_int.eval (-(A : ℤ_[r])) :=
      congrArg (eval (-(A : ℤ_[r]))) hR₀_eq
    simp only [R_int, eval_mul, eval_sub, eval_add, eval_one, eval_pow, eval_C, eval_X] at heval₀
    have heval := congrArg (PadicInt.toZMod : ℤ_[r] →+* ZMod r) heval₀
    have hz_mod : PadicInt.toZMod z = 0 := by
      rw [hdz, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hc₀_mod : PadicInt.toZMod c₀ = 0 := by
      obtain ⟨dc, hdc⟩ := hc₀_dvd
      rw [hdc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hvuc_mod : PadicInt.toZMod v_uc = 1 := by
      obtain ⟨dv, hdv⟩ := hvuc_sub_dvd
      have hv_eq : v_uc = 1 + (r : ℤ_[r]) * dv := by linear_combination hdv
      rw [hv_eq, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    simp only [map_mul, map_sub, map_add, map_one, map_neg, map_pow, map_ofNat, map_intCast,
      Int.cast_sub, Int.cast_one, hz_mod, hc₀_mod, hvuc_mod] at heval
    rw [ZMod.pow_card] at heval
    have h_neg1 : PadicInt.toZMod (ht₀.eval (-(A : ℤ_[r]))) = -1 := by
      linear_combination heval
    rw [h_neg1]
    exact neg_ne_zero.mpr one_ne_zero
  have hcls_eq : ofPoint (ℓ := r) (A := (A : ℚ_[r])) x₀ y₀ =
      coordCls r A (mumfordCoordIdeal r A ht (-v₁)) := by
    have hv₁_dvd : X - C x₀ ∣ C y₀ - v₁ := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, hv₁_eval, sub_self]
    rw [← coordCls_mumford_linear r A x₀ y₀, mumfordCoordIdeal_eq_of_dvd_sub r A hv₁_dvd,
      coordCls_mumford_eq_compl r A hh_raw,
      ← mumfordCoordIdeal_C_mul r A (inv_ne_zero hc2_ne) h_raw (-v₁)]
  have hJ_tube : HasTubeSupport r A (mumfordCoordIdeal r A ht (-v₁)) := by
    refine ⟨mumfordCoordIdeal_ne_bot r A ht (-v₁), ht₀, hht₀_monic, hht₀_unit, ?_⟩
    rw [hht₀_map]
    exact Ideal.subset_span (Set.mem_insert _ _)
  rw [hcls_eq]
  exact ⟨(mumfordCoordIdeal r A ht (-v₁)).comap (iotaO r A),
    isTubeIdeal_comap_of_hasTubeSupport r A hJ_tube,
    tubeCls_comap r A (mumfordCoordIdeal r A ht (-v₁))⟩

/-- **Every `ℚ_[r]`-point class `ofPoint x₀ y₀` lies in `tubeRepSubgroup r A`** under `r ∤ A` and
`CuspRegular r A` (covering off-curve pairs, finite tube points, and points reducing to infinity,
with cusp points excluded by `isUnit_y_of_padicInt_point`). -/
theorem ofPoint_mem_tubeRepSubgroup {A : ℤ} (hA : ¬(r : ℤ) ∣ A) (hreg : CuspRegular r A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] (x₀ y₀ : ℚ_[r]) :
    ofPoint (ℓ := r) (A := (A : ℚ_[r])) x₀ y₀ ∈ tubeRepSubgroup r A := by
  by_cases hon : y₀ ^ 2 = x₀ ^ r + (A : ℚ_[r])
  · by_cases hle : ‖x₀‖ ≤ 1
    · let x_int : ℤ_[r] := ⟨x₀, hle⟩
      have hy2_le : ‖y₀ ^ 2‖ ≤ 1 := by
        rw [hon]
        refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
        · rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg x₀) hle
        · change ‖((A : ℤ_[r]) : ℚ_[r])‖ ≤ 1
          exact PadicInt.norm_le_one (A : ℤ_[r])
      have hy_le : ‖y₀‖ ≤ 1 := by
        by_contra hy_gt
        have hy_gt' : 1 < ‖y₀‖ := not_le.mp hy_gt
        have hsq_gt : 1 < ‖y₀ ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hy_gt' two_ne_zero
        linarith
      let y_int : ℤ_[r] := ⟨y₀, hy_le⟩
      have hy_int_eq : y_int ^ 2 = x_int ^ r + (A : ℤ_[r]) := by
        apply Subtype.ext
        exact hon
      have huy : IsUnit y_int := isUnit_y_of_padicInt_point r hA hreg hy_int_eq
      exact ⟨ptIdeal r A x_int y_int, isTubeIdeal_ptIdeal hy_int_eq huy,
        tubeCls_ptIdeal r A x_int y_int⟩
    · exact ofPoint_inf_mem_tubeRepSubgroup r A hon (not_le.mp hle)
  · rw [ofPoint_eq_zero x₀ y₀ hon]
    exact (tubeRepSubgroup r A).zero_mem

end RationalPoints

/-! ## 6. Higher-degree irreducible moving hypotheses and `LOGm_moving_of_moveIrred` -/

section Reduction

variable (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **Hypothesis `MoveInfIrred` (moving higher-degree primes at infinity).** For any monic
 irreducible polynomial `u ∈ ℚ_[r][X]` of degree `2 ≤ deg u ≤ (r - 1) / 2` dividing `X^r + A -
 v^2` that is not in the image of `ℤ_[r][X]` (all roots have negative `r`-adic valuation,
 reducing to the point at infinity), the class of `(u(x), y - v(x))` is a difference of classes
 of two tube-supported ideals. -/
def MoveInfIrred (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])] : Prop :=
  ∀ u v : ℚ_[r][X], u.Monic → Irreducible u →
    2 ≤ u.natDegree → u.natDegree ≤ (r - 1) / 2 →
    u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 →
    (¬∃ u₀ : ℤ_[r][X], u₀.Monic ∧ u₀.map PadicInt.Coe.ringHom = u) →
    ∃ J₁ J₂ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r])),
      HasTubeSupport r A J₁ ∧ HasTubeSupport r A J₂ ∧
      coordCls r A (mumfordCoordIdeal r A u v) = coordCls r A J₁ - coordCls r A J₂

/-- **Hypothesis `MoveCuspIrred` (moving higher-degree cusp primes under `CuspRegular`).** Assuming
 `CuspRegular r A`, for any monic polynomial `u₀ ∈ ℤ_[r][X]` of degree `2 ≤ deg u₀ ≤ (r - 1) /
 2` that is irreducible over `ℚ_[r]`, satisfies `¬IsUnit (u₀.eval (-A))` (reducing to the cusp),
 and divides `X^r + A - v^2` in `ℚ_[r][X]` (allowing `v` with `r`-power denominators), the class
 of `(u₀(x), y - v(x))` is a difference of classes of two tube-supported ideals. -/
def MoveCuspIrred (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])] : Prop :=
  CuspRegular r A →
    ∀ (u₀ : ℤ_[r][X]) (v : ℚ_[r][X]), u₀.Monic →
      Irreducible (u₀.map PadicInt.Coe.ringHom) →
      2 ≤ u₀.natDegree → u₀.natDegree ≤ (r - 1) / 2 →
      ¬IsUnit (u₀.eval (-(A : ℤ_[r]))) →
      u₀.map PadicInt.Coe.ringHom ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 →
      ∃ J₁ J₂ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r])),
        HasTubeSupport r A J₁ ∧ HasTubeSupport r A J₂ ∧
        coordCls r A (mumfordCoordIdeal r A (u₀.map PadicInt.Coe.ringHom) v) =
          coordCls r A J₁ - coordCls r A J₂

variable {r}

/-- Every irreducible Mumford ideal `(Q(x), y - w(x))` of degree `≤ (r - 1) / 2` has class in
`tubeRepSubgroup r A`, given `MoveInfIrred` and `MoveCuspIrred`. -/
theorem coordCls_mumford_irred_mem_tubeRepSubgroup {A : ℤ} (hA : ¬(r : ℤ) ∣ A)
    (hreg : CuspRegular r A) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (hInf : MoveInfIrred r A) (hCusp : MoveCuspIrred r A)
    {Q w : ℚ_[r][X]} (hQm : Q.Monic) (hQi : Irreducible Q)
    (hQdeg : Q.natDegree ≤ (r - 1) / 2) (hQdvd : Q ∣ X ^ r + C (A : ℚ_[r]) - w ^ 2) :
    coordCls r A (mumfordCoordIdeal r A Q w) ∈ tubeRepSubgroup r A := by
  have hQpos : 1 ≤ Q.natDegree := hQi.natDegree_pos
  rcases eq_or_lt_of_le hQpos with hdeg1 | hdeg2
  · -- Degree 1: Q = X - C x₀, reduces to a Q_r-rational point!
    have hQ_eq : Q = X - C (-Q.coeff 0) := by
      have hlin := eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1.symm)
      have hc1 : Q.coeff 1 = 1 := by
        rw [hdeg1]
        exact hQm.leadingCoeff
      rw [hc1, C_1, one_mul] at hlin
      conv_lhs => rw [hlin]
      rw [C_neg, sub_neg_eq_add]
    set x₀ := -Q.coeff 0
    set y₀ := w.eval x₀
    have hw_dvd : X - C x₀ ∣ w - C y₀ := X_sub_C_dvd_sub_C_eval
    rw [hQ_eq, mumfordCoordIdeal_eq_of_dvd_sub r A hw_dvd, coordCls_mumford_linear r A x₀ y₀]
    exact ofPoint_mem_tubeRepSubgroup r hA hreg x₀ y₀
  · -- Degree 2 ≤ Q.natDegree ≤ (r - 1) / 2:
    have h2le : 2 ≤ Q.natDegree := hdeg2
    by_cases hint : ∃ u₀ : ℤ_[r][X], u₀.Monic ∧ u₀.map PadicInt.Coe.ringHom = Q
    · obtain ⟨u₀, hu₀m, hu₀_eq⟩ := hint
      by_cases hu₀_unit : IsUnit (u₀.eval (-(A : ℤ_[r])))
      · -- Already supported on the tube!
        have htube : HasTubeSupport r A (mumfordCoordIdeal r A Q w) := by
          refine ⟨mumfordCoordIdeal_ne_bot r A Q w, u₀, hu₀m, hu₀_unit, ?_⟩
          rw [hu₀_eq]
          exact Ideal.subset_span (Set.mem_insert _ _)
        exact ⟨(mumfordCoordIdeal r A Q w).comap (iotaO r A),
          isTubeIdeal_comap_of_hasTubeSupport r A htube,
          tubeCls_comap r A (mumfordCoordIdeal r A Q w)⟩
      · -- Cusp prime of degree ≥ 2: apply MoveCuspIrred!
        have hu₀_deg : u₀.natDegree = Q.natDegree := by
          rw [← hu₀_eq]
          exact (natDegree_map_eq_of_injective Subtype.coe_injective u₀).symm
        obtain ⟨J₁, J₂, hJ₁, hJ₂, hcls⟩ := hCusp hreg u₀ w hu₀m (hu₀_eq ▸ hQi)
          (hu₀_deg ▸ h2le) (hu₀_deg ▸ hQdeg) hu₀_unit (hu₀_eq ▸ hQdvd)
        rw [← hu₀_eq, hcls]
        exact sub_coordCls_mem_tubeRepSubgroup r A hJ₁ hJ₂
    · -- Infinity prime of degree ≥ 2: apply MoveInfIrred!
      obtain ⟨J₁, J₂, hJ₁, hJ₂, hcls⟩ := hInf Q w hQm hQi h2le hQdeg hQdvd hint
      rw [hcls]
      exact sub_coordCls_mem_tubeRepSubgroup r A hJ₁ hJ₂

/-- **Main reduction (`LOGm_moving_of_moveIrred`, proved).**
The skeleton's `LOGm_moving` statement word for word, proved from `MoveInfIrred r A` and
`MoveCuspIrred r A` via cusp regularity (`cuspRegular_iff`), Mumford reduction
(`exists_reduced_mumford`), prime splitting (`mumfordCoordIdeal_mul_split`), rational point moving
(`ofPoint_mem_tubeRepSubgroup`), and tube ideal inversion (`tubeRepSubgroup`). -/
theorem LOGm_moving_of_moveIrred (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (hInf : MoveInfIrred r A) (hCusp : MoveCuspIrred r A)
    (D : J ℚ_[r] r (A : ℚ_[r])) :
    ∃ I : Ideal (OInt r A), IsTubeIdeal r A I ∧ tubeCls r A I = D := by
  have hreg : CuspRegular r A := (cuspRegular_iff hA).mpr hq
  obtain ⟨u, v, hum, hudeg, hudvd, rfl⟩ := exists_reduced_mumford r A D
  change coordCls r A (mumfordCoordIdeal r A u v) ∈ tubeRepSubgroup r A
  suffices ∀ (n : ℕ) (P : ℚ_[r][X]), P.natDegree = n → P.Monic →
      P.natDegree ≤ (r - 1) / 2 → P ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 →
      coordCls r A (mumfordCoordIdeal r A P v) ∈ tubeRepSubgroup r A from
    this u.natDegree u rfl hum hudeg hudvd
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn hPm hPdeg hPdvd
    by_cases h0 : P.natDegree = 0
    · have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hPm h0
      subst hP1
      have htop : mumfordCoordIdeal r A 1 v = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _))
          (by rw [map_one]; exact isUnit_one)
      rw [htop, coordCls_top]
      exact (tubeRepSubgroup r A).zero_mem
    · have hnu : ¬IsUnit P := by
        rw [hPm.isUnit_iff]
        rintro rfl
        exact h0 natDegree_one
      obtain ⟨Q, hQm, hQi, ⟨P₂, rfl⟩⟩ := exists_monic_irreducible_factor P hnu
      have hP₂m : P₂.Monic := hQm.of_mul_monic_left hPm
      have hdeg_mul : (Q * P₂).natDegree = Q.natDegree + P₂.natDegree := hQm.natDegree_mul hP₂m
      have hQpos : 0 < Q.natDegree := hQi.natDegree_pos
      rw [← mumfordCoordIdeal_mul_split r A hPdvd,
        coordCls_mul r A (mumfordCoordIdeal_ne_bot r A Q v) (mumfordCoordIdeal_ne_bot r A P₂ v)]
      refine AddSubgroup.add_mem _ ?_ ?_
      · exact coordCls_mumford_irred_mem_tubeRepSubgroup hA hreg hInf hCusp hQm hQi
          (by omega) (dvd_trans (dvd_mul_right Q P₂) hPdvd)
      · exact ih P₂.natDegree (by omega) P₂ rfl hP₂m (by omega)
          (dvd_trans (dvd_mul_left P₂ Q) hPdvd)

end Reduction

end GenFermat.Bridge

