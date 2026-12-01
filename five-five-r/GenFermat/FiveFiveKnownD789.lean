/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBernoulliH5
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.RingTheory.Ideal.Norm.Galois
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Deductions KN-D7, KN-D8, and KN-D9 for G12 and G09

Every proof in this file is complete and introduces no new definitions. Nothing
here proves any case of `GenFermat.Conjecture`.

* `KN_D7`: for `(r - 1) ∣ ν`, `¬ ClNonzeroStd r (Ar r) ν`, the exact hypothesis `hzero` of
  `GenFermat.Bridge.G12_of_parts` (Lemma 8.6(b), `ν ≡ 0`: Galois norm to `ℚ(√A_r) = ℚ(√5)`,
  whose ring of integers is a principal ideal domain by Minkowski's bound).
* `G12_of_odd_even`: `G12_of_parts` with `hzero` discharged by `KN_D7`.
* `KN_D8` (and `KN_D8_of_legendre` for general `A` with `legendreSym r A = -1`): if
  `unitClass r (Units.map g u) = 0` for some `g : Fg r (Ar r) →+* Fl r (Ar r)`, then `u` is an
  `r`-th power in `𝔓.adicCompletion (Fg r (Ar r))` at every prime `𝔓` above `r`, the exact local
  hypothesis of `Known.KummerRadicalClass`. Under `(A / r) = -1`, `X ^ 2 - A` is irreducible over
  `Kl r = ℚ_r(ζ_r)` (`irreducible_X_sq_sub_Kl`, proved via `Gal(Kl r / ℚ_r)` and the quadratic
  Gauss sum), so `Fl r A` is a field and every completion above `r` receives an embedding of
  `Fl r A` compatible with `g`.
* `KN_D9_not_pow`, `KN_D9_val`, `KN_D9_eigen`: from `unitClass r u ≠ 0`, `inQStd r A (unitClass r u)`
  and the `galAut`-eigenvector condition, deduce the non-`r`-th-power, valuation, and full
  `Aut(Fg r A)`-eigenvector hypotheses of `Known.KummerRadicalClass`.
* `hstd_of_kummerRadicalClass`, `G09_of_known`: assemble `KN_D4`, `KN_D5`, `KN_D8`, `KN_D9` with
  `Known.KummerRadicalClass` and `G09_of_std` to prove the exact hypothesis `hstd` of `G09_of_std`
  and the skeleton's `G09_kummer_duality` from `Known.KummerRadicalClass`.
-/

@[expose] public section

open Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain Finset
open GenFermat.FiveFive
open scoped nonZeroDivisors Pointwise

namespace GenFermat.Bridge

/-! ## 1. KN-D7: `ν ≡ 0 (mod r - 1)` in `Cl(ℚ(ζ_r, √A_r))[r]` (`hzero` of `G12_of_parts`) -/

section D7

/-- Irreducibility of `X ^ 2 - A_r` over `ℚ(ζ_r)` implies irreducibility over `ℚ`. -/
theorem irreducible_X_sq_sub_Ar_rat {r : ℕ} [NeZero r]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] :
    Irreducible (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X]) := by
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two ?_
  intro b hb
  have hbK : (algebraMap ℚ (Kg r) b) ^ 2 = ((Ar r : ℤ) : Kg r) := by
    have := congrArg (algebraMap ℚ (Kg r)) hb
    simpa [map_pow] using this
  have hirr := (Fact.out : Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))
  have hdeg := Polynomial.degree_eq_one_of_irreducible_of_root hirr
    (x := algebraMap ℚ (Kg r) b) (by rw [IsRoot.def, eval_sub, eval_X_pow, eval_C, hbK, sub_self])
  rw [degree_X_pow_sub_C (by norm_num)] at hdeg
  exact absurd hdeg (by decide)

/-- `[S6]`: for odd `r`, the ring of integers of `ℚ[X] / (X ^ 2 - A_r) ≅ ℚ(√5)` is a principal
ideal domain (`h(ℚ(√5)) = 1`), via its embedding into `ℚ(ζ_5)` (`|discr| = 125`) and Minkowski's
bound. -/
theorem isPrincipalIdealRing_adjoinRoot_Ar {r : ℕ} [Fact (Odd r)]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X]))] :
    let E := AdjoinRoot (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X])
    have : NumberField E := by
      have hmon : (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
      have : Module.Finite ℚ E := (AdjoinRoot.powerBasis' hmon).finite
      exact ⟨⟩
    IsPrincipalIdealRing (𝓞 E) := by
  let E := AdjoinRoot (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X])
  have hmonE : (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have : Module.Finite ℚ E := (AdjoinRoot.powerBasis' hmonE).finite
  have : NumberField E := ⟨⟩
  have hfinE : Module.finrank ℚ E = 2 := by
    rw [(AdjoinRoot.powerBasis' hmonE).finrank, AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
  let M₅ := CyclotomicField 5 ℚ
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : NeZero (5 : ℕ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {5} ℚ M₅ := by
    have h : CyclotomicField.algebra 5 ℚ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    have i : @IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) _ _ (CyclotomicField.algebra 5 ℚ) :=
      inferInstance
    rwa [h] at i
  let ζ₅ : M₅ := IsCyclotomicExtension.zeta 5 ℚ M₅
  have hζ₅ : IsPrimitiveRoot ζ₅ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ M₅
  have hp5 : ζ₅ ^ 5 - 1 = 0 := sub_eq_zero.mpr hζ₅.pow_eq_one
  have hne : ζ₅ - 1 ≠ 0 := sub_ne_zero.mpr (hζ₅.ne_one (by norm_num))
  have hsum : 1 + ζ₅ + ζ₅ ^ 2 + ζ₅ ^ 3 + ζ₅ ^ 4 = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination hp5
  let g₅ : M₅ := 1 + 2 * (ζ₅ + ζ₅ ^ 4)
  have hg₅ : g₅ ^ 2 = 5 := by
    have : g₅ ^ 2 - 5 = 0 := by
      dsimp [g₅]
      linear_combination (8 + 4 * ζ₅ ^ 3) * hp5 + 4 * hsum
    exact eq_of_sub_eq_zero this
  let s₅ : M₅ := ((2 ^ (r - 1) * 5 ^ ((r - 1) / 2) : ℤ) : M₅) * g₅
  have hs₅ : eval₂ (algebraMap ℚ M₅) s₅ (X ^ 2 - C ((Ar r : ℤ) : ℚ)) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_intCast, sub_eq_zero]
    dsimp [s₅]
    rw [mul_pow, hg₅, Ar_eq_sq_mul_five (Fact.out : Odd r)]
    push_cast
    rfl
  let ιEM₅ : E →+* M₅ := AdjoinRoot.lift (algebraMap ℚ M₅) s₅ hs₅
  let _ : Algebra E M₅ := ιEM₅.toAlgebra
  let _ : Algebra (𝓞 E) (𝓞 M₅) := (RingOfIntegers.mapRingHom ιEM₅).toAlgebra
  have : IsScalarTower (𝓞 E) E M₅ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 E) (𝓞 M₅) M₅ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul (𝓞 E) (𝓞 M₅) := FaithfulSMul.of_field_isFractionRing (𝓞 E) (𝓞 M₅) E M₅
  have : Module.Finite (𝓞 E) (𝓞 M₅) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 E) (𝓞 M₅)
  have hfinM5 : Module.finrank ℚ M₅ = 4 := by
    rw [IsCyclotomicExtension.finrank (n := 5) M₅ (cyclotomic.irreducible_rat (n := 5) (by norm_num)),
      Nat.totient_prime Nat.prime_five]
  have hfinRel : Module.finrank E M₅ = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ E M₅
    rw [hfinE, hfinM5] at hmul
    omega
  have hdM5 : (NumberField.discr M₅).natAbs = 125 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 5 M₅]
    norm_num
  have hdiv := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    E (𝓞 E) M₅ (𝓞 M₅)
  rw [hdM5, hfinRel] at hdiv
  have hd12 : (NumberField.discr E).natAbs < 12 := by
    by_contra hge
    push Not at hge
    have h144 : 144 ≤ (NumberField.discr E).natAbs ^ 2 := by nlinarith
    have hpos : 1 ≤ Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 M₅)) := by
      by_contra h0
      have h0' : Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 M₅)) = 0 := by omega
      rw [h0', zero_mul] at hdiv
      omega
    nlinarith
  have hdle : (NumberField.discr E).natAbs ≤ 5 := by
    interval_cases (NumberField.discr E).natAbs <;> omega
  have habs : |NumberField.discr E| ≤ 5 := by
    have := Int.natCast_natAbs (NumberField.discr E)
    omega
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have hr2 : 2 * InfinitePlace.nrComplexPlaces E ≤ 2 := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank E
    rw [hfinE] at this
    omega
  have hc : InfinitePlace.nrComplexPlaces E ≤ 1 := by omega
  rw [hfinE]
  have habsR : ((|NumberField.discr E| : ℤ) : ℝ) ≤ 5 := by exact_mod_cast habs
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac]
  interval_cases InfinitePlace.nrComplexPlaces E
  · simp only [pow_zero, mul_one]
    linarith
  · simp only [pow_one]
    nlinarith

/-- **KN-D7** (`hzero` of `G12_of_parts` in `GenFermat/FiveFiveBridgeKnown.lean`, word for word):
for `(r - 1) ∣ ν`, `¬ ClNonzeroStd r (Ar r) ν`. Every `r`-torsion class of `F = ℚ(ζ_r, √A_r)` in
the `χ₅ ω ^ ν`-part with `(r - 1) ∣ ν` is fixed by `Gal(F / ℚ(√A_r))` of order `r - 1`; its norm to
`ℚ(√A_r)` is principal (`isPrincipalIdealRing_adjoinRoot_Ar`), so `c ^ (r - 1) = 1`, which with
`c ^ r = 1` forces `c = 1`. -/
theorem KN_D7 {r : ℕ} [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (ν : ℤ) (hd : (r : ℤ) - 1 ∣ ν) :
    ¬ClNonzeroStd r (Ar r) ν := by
  classical
  rintro ⟨c, hc1, hcr, hact⟩
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X])) := ⟨irreducible_X_sq_sub_Ar_rat⟩
  let E := AdjoinRoot (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X])
  let F := Fg r (Ar r)
  have hmonE : (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have : Module.Finite ℚ E := (AdjoinRoot.powerBasis' hmonE).finite
  have : NumberField E := ⟨⟩
  have hfinE : Module.finrank ℚ E = 2 := by
    rw [(AdjoinRoot.powerBasis' hmonE).finrank, AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
  have : IsPrincipalIdealRing (𝓞 E) := isPrincipalIdealRing_adjoinRoot_Ar (r := r)
  let ιEF : E →+* F := descentAlgMap (algebraMap ℚ (Kg r)) (map_intCast (algebraMap ℚ (Kg r)) (Ar r))
  have hι_root : ιEF (AdjoinRoot.root (X ^ 2 - C ((Ar r : ℤ) : ℚ) : ℚ[X])) =
      sqrtA (Kg r) ((Ar r : ℤ) : Kg r) := descentAlgMap_sqrtA _ _
  let _ : Algebra E F := ιEF.toAlgebra
  let _ : Algebra (𝓞 E) (𝓞 F) := (RingOfIntegers.mapRingHom ιEF).toAlgebra
  have : IsScalarTower (𝓞 E) E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 E) (𝓞 F) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul (𝓞 E) (𝓞 F) := FaithfulSMul.of_field_isFractionRing (𝓞 E) (𝓞 F) E F
  have : Module.Finite (𝓞 E) (𝓞 F) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 E) (𝓞 F)
  have : FiniteDimensional E F := Module.Finite.of_restrictScalars_finite ℚ E F
  have hfinEF : Module.finrank E F = r - 1 := by
    have hmul := Module.finrank_mul_finrank ℚ E F
    rw [hfinE, KN_D4] at hmul
    omega
  have := isCyclotomicExtension_Kg (r := r)
  let ζ : Kg r := IsCyclotomicExtension.zeta r ℚ (Kg r)
  have hζ : IsPrimitiveRoot ζ r := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  let toGal : (ZMod r)ˣ → (F ≃ₐ[E] F) := fun x =>
    AlgEquiv.ofRingEquiv (f := galAutEquiv (A := Ar r) ζ hζ x) (fun y => by
      have hext : ((galAutEquiv (A := Ar r) ζ hζ x : F ≃+* F) : F →+* F).comp ιEF = ιEF := by
        apply AdjoinRoot.ringHom_ext
        · ext q
          change galAut ζ hζ x (ιEF (AdjoinRoot.of _ q)) = ιEF (AdjoinRoot.of _ q)
          rw [descentAlgMap_of]
          change galAut ζ hζ x (algebraMap (Kg r) F (algebraMap ℚ (Kg r) q)) = _
          rw [galAut_algebraMap, AlgEquiv.commutes]
          rfl
        · change galAut ζ hζ x (ιEF (AdjoinRoot.root _)) = ιEF (AdjoinRoot.root _)
          rw [hι_root, galAut_sqrtA]
      exact congrArg (fun φ : E →+* F => φ y) hext)
  have hbij : Function.Bijective toGal := by
    refine ⟨fun x y hxy => ?_, fun g => ?_⟩
    · have hxy' : galAut ζ hζ x (AdjoinRoot.of _ ζ) = galAut ζ hζ y (AdjoinRoot.of _ ζ) :=
        congrArg (fun φ : F ≃ₐ[E] F => φ (AdjoinRoot.of _ ζ)) hxy
      rw [galAut_of] at hxy'
      exact aut_exp_unique (galAutEquiv (A := Ar r) ζ hζ y) hζ hζ hxy'.symm (galAut_of ζ hζ y)
    · obtain ⟨x, hx⟩ := aut_zeta_pow g.toRingEquiv hζ
      refine ⟨x, AlgEquiv.ext fun z => ?_⟩
      have hroot : g.toRingEquiv (sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) =
          sqrtA (Kg r) ((Ar r : ℤ) : Kg r) := by
        rw [← hι_root]
        exact g.commutes (AdjoinRoot.root _)
      have heq : (toGal x : F →+* F) = (g.toRingEquiv : F →+* F) :=
        ringHom_ext_Fg hζ ((galAut_of ζ hζ x).trans hx.symm)
          ((galAut_sqrtA ζ hζ x).trans hroot.symm)
      exact congrArg (fun φ : F →+* F => φ z) heq
  let eGal : (ZMod r)ˣ ≃ (F ≃ₐ[E] F) := Equiv.ofBijective toGal hbij
  have hcard : Nat.card (F ≃ₐ[E] F) = r - 1 := by
    rw [← Nat.card_congr eGal, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hr.out]
  have : IsGalois E F := IsGalois.of_card_aut_eq_finrank E F (hcard.trans hfinEF.symm)
  let _ : Fintype (F ≃ₐ[E] F) := Fintype.ofEquiv (ZMod r)ˣ eGal
  have hfcard : Fintype.card (F ≃ₐ[E] F) = r - 1 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hfix : ∀ g : F ≃ₐ[E] F,
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv g.toRingEquiv) c = c := by
    intro g
    obtain ⟨k, hk⟩ := aut_zeta_pow g.toRingEquiv hζ
    have hroot : g.toRingEquiv (sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) =
        sqrtA (Kg r) ((Ar r : ℤ) : Kg r) := by
      rw [← hι_root]
      exact g.commutes (AdjoinRoot.root _)
    have hknu : (k ^ ν : (ZMod r)ˣ) = 1 := by
      obtain ⟨m, rfl⟩ := hd
      have hr1 : 1 ≤ r := hr.out.one_lt.le
      have hk1 : k ^ ((r : ℤ) - 1) = 1 := by
        rw [show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        exact Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one]
          exact ZMod.pow_card_sub_one_eq_one k.ne_zero)
      rw [zpow_mul, hk1, one_zpow]
    have : Fact (1 < r) := ⟨hr.out.one_lt⟩
    rw [(hact g.toRingEquiv k ζ hζ hk).1 hroot, hknu, Units.val_one, ZMod.val_one, pow_one]
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hprod := Ideal.prod_smul_eq_map_relNorm (𝓞 E) (F ≃ₐ[E] F) I.val
  obtain ⟨α, hα⟩ := IsPrincipalIdealRing.principal (Ideal.relNorm (𝓞 E) I.val)
  rw [Ideal.submodule_span_eq] at hα
  have hmap_prin : Ideal.map (algebraMap (𝓞 E) (𝓞 F)) (Ideal.relNorm (𝓞 E) I.val) =
      Ideal.span {algebraMap (𝓞 E) (𝓞 F) α} := by
    rw [hα, Ideal.map_span, Set.image_singleton]
  have hmap_apply : ∀ (g : F ≃ₐ[E] F) (y : 𝓞 F),
      RingOfIntegers.mapRingEquiv g.toRingEquiv y = g • y := fun _ _ => Subtype.ext rfl
  have hsmul_eq : ∀ g : F ≃ₐ[E] F,
      g • I.val = Ideal.map (RingOfIntegers.mapRingEquiv g.toRingEquiv) I.val := by
    intro g
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective]
    constructor
    · intro hx
      exact ⟨g⁻¹ • x, hx, by rw [hmap_apply, smul_inv_smul]⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [hmap_apply, inv_smul_smul]
  let gI : (F ≃ₐ[E] F) → (Ideal (𝓞 F))⁰ := fun g =>
    ⟨g • I.val, mem_nonZeroDivisors_iff_ne_zero.mpr (by
      rw [hsmul_eq g]
      exact (Ideal.map_eq_bot_iff_of_injective
        (RingOfIntegers.mapRingEquiv g.toRingEquiv).injective).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp I.property))⟩
  have hcoe_prod : ((∏ g : F ≃ₐ[E] F, gI g : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) =
      ∏ g : F ≃ₐ[E] F, g • I.val := by
    simp [gI]
  have hprin_prod : ((∏ g : F ≃ₐ[E] F, gI g : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)).IsPrincipal := by
    rw [hcoe_prod, hprod, hmap_prin]
    exact ⟨⟨_, rfl⟩⟩
  have hmk_prod : ClassGroup.mk0 (∏ g : F ≃ₐ[E] F, gI g) = 1 :=
    (ClassGroup.mk0_eq_one_iff _).mpr hprin_prod
  have hmk_each : ∀ g : F ≃ₐ[E] F, ClassGroup.mk0 (gI g) = ClassGroup.mk0 I := by
    intro g
    rw [← hfix g, ClassGroup.mulEquiv_mk0]
    exact congrArg ClassGroup.mk0 (Subtype.ext (hsmul_eq g))
  rw [map_prod, Finset.prod_congr rfl (fun g _ => hmk_each g), Finset.prod_const,
    Finset.card_univ, hfcard] at hmk_prod
  apply hc1
  have hr_eq : r - 1 + 1 = r := by have := hr.out.one_lt; omega
  calc ClassGroup.mk0 I = 1 * ClassGroup.mk0 I := (one_mul _).symm
    _ = ClassGroup.mk0 I ^ (r - 1) * ClassGroup.mk0 I := by rw [hmk_prod]
    _ = ClassGroup.mk0 I ^ (r - 1 + 1) := (pow_succ _ _).symm
    _ = ClassGroup.mk0 I ^ r := congrArg (ClassGroup.mk0 I ^ ·) hr_eq
    _ = 1 := hcr

/-- **`G12_of_parts` with `hzero` discharged by `KN_D7`**: only `hodd` and `heven` remain. -/
theorem G12_of_odd_even {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (hodd : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ν : ℤ), Odd ν → ¬ClNonzeroStd r (Ar r) ν)
    (heven : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ν : ℤ), Even ν → ¬((r : ℤ) - 1 ∣ ν) →
        ¬ClNonzeroStd r (Ar r) (1 - ν) → ¬ClNonzeroStd r (Ar r) ν)
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (hC4 : BernoulliTest r)
    (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClAll :=
  G12_of_parts hodd heven KN_D7 h7 hC2 hC4 S a 𝔇 b

end D7

/-! ## 2. KN-D8: local `r`-th powers in `adicCompletion` above `r` -/

section D8

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

omit [Fact (Odd r)] in
/-- `galL` is multiplicative in `x : (ZMod r)ˣ`. -/
theorem galL_mul {μ : Kl r} (hμ : IsPrimitiveRoot μ r) (x y : (ZMod r)ˣ) :
    galL μ hμ (x * y) = (galL μ hμ y).trans (galL μ hμ x) := by
  have := isCyclotomicExtension_Kl (r := r)
  have hext : (galL μ hμ (x * y)).toAlgHom = ((galL μ hμ y).trans (galL μ hμ x)).toAlgHom := by
    apply (hμ.powerBasis ℚ_[r]).algHom_ext
    change galL μ hμ (x * y) (hμ.powerBasis ℚ_[r]).gen =
      galL μ hμ x (galL μ hμ y (hμ.powerBasis ℚ_[r]).gen)
    rw [IsPrimitiveRoot.powerBasis_gen, galL_apply, galL_apply, map_pow, galL_apply, ← pow_mul,
      Units.val_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hμ.pow_eq_one]
  exact AlgEquiv.ext fun z => congrArg (fun φ : Kl r →ₐ[ℚ_[r]] Kl r => φ z) hext

omit [Fact (Odd r)] in
/-- Fixed points of `galL` in `Kl r = ℚ_r(ζ_r)` lie in `ℚ_r`. -/
theorem mem_range_algebraMap_of_forall_galL {μ : Kl r} (hμ : IsPrimitiveRoot μ r) (z : Kl r)
    (hz : ∀ x : (ZMod r)ˣ, galL μ hμ x z = z) :
    ∃ q : ℚ_[r], algebraMap ℚ_[r] (Kl r) q = z := by
  have := isCyclotomicExtension_Kl (r := r)
  let pb := hμ.powerBasis ℚ_[r]
  have hz_sum := pb.basis.sum_repr z
  have hsum_lhs : ∑ x : (ZMod r)ˣ, galL μ hμ x z = ((r - 1 : ℕ) : Kl r) * z := by
    simp only [hz, sum_const, card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hr.out,
      nsmul_eq_mul]
  have hterm : ∀ i : Fin pb.dim,
      ∃ c : ℚ_[r], ∑ x : (ZMod r)ˣ, galL μ hμ x (pb.basis.repr z i • pb.basis i) =
        algebraMap ℚ_[r] (Kl r) c := by
    intro i
    have hstep : ∀ x : (ZMod r)ˣ, galL μ hμ x (pb.basis.repr z i • pb.basis i) =
        algebraMap ℚ_[r] (Kl r) (pb.basis.repr z i) * μ ^ ((x : ZMod r).val * (i : ℕ)) := by
      intro x
      rw [PowerBasis.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen, Algebra.smul_def, map_mul,
        AlgEquiv.commutes, map_pow, galL_apply, ← pow_mul]
    simp only [hstep, ← mul_sum]
    by_cases hi0 : (i : ℕ) = 0
    · refine ⟨pb.basis.repr z i * (r - 1 : ℕ), ?_⟩
      simp [hi0, ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
    · have hidim : pb.dim = r - 1 := by
        rw [← pb.finrank, IsCyclotomicExtension.finrank (n := r) (Kl r)
          (cyclotomic_irreducible_padic r), Nat.totient_prime hr.out]
      have hilt : (i : ℕ) < r := lt_of_lt_of_le i.isLt (by omega)
      have hicop : Nat.Coprime (i : ℕ) r :=
        (Nat.coprime_comm.trans hr.out.coprime_iff_not_dvd).mpr fun hd =>
          absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hd) (by omega)
      have hμi : IsPrimitiveRoot (μ ^ (i : ℕ)) r := hμ.pow_of_coprime i hicop
      have hgeom : ∑ k ∈ range r, (μ ^ (i : ℕ)) ^ k = 0 := hμi.geom_sum_eq_zero hr.out.one_lt
      have hsplit : ∑ k ∈ range r, (μ ^ (i : ℕ)) ^ k =
          1 + ∑ x : (ZMod r)ˣ, (μ ^ (i : ℕ)) ^ (x : ZMod r).val := by
        have hbij : ∑ a : ZMod r, (μ ^ (i : ℕ)) ^ a.val = ∑ k ∈ range r, (μ ^ (i : ℕ)) ^ k :=
          sum_zmod_val (fun k => (μ ^ (i : ℕ)) ^ k)
        rw [← hbij, ← Finset.sum_erase_add _ _ (mem_univ (0 : ZMod r)), ZMod.val_zero, pow_zero,
          add_comm]
        congr 1
        exact (Finset.sum_bij (fun (x : (ZMod r)ˣ) _ => (x : ZMod r))
          (fun x _ => mem_erase.mpr ⟨Units.ne_zero x, mem_univ _⟩)
          (fun x _ y _ h => Units.ext h)
          (fun a ha => ⟨Units.mk0 (G₀ := ZMod r) a (mem_erase.mp ha).1, mem_univ _,
            Units.val_mk0 (mem_erase.mp ha).1⟩)
          (fun _ _ => rfl)).symm
      have hsum_neg : ∑ x : (ZMod r)ˣ, μ ^ ((x : ZMod r).val * (i : ℕ)) = -1 := by
        have hrew : ∑ x : (ZMod r)ˣ, μ ^ ((x : ZMod r).val * (i : ℕ)) =
            ∑ x : (ZMod r)ˣ, (μ ^ (i : ℕ)) ^ (x : ZMod r).val :=
          sum_congr rfl fun x _ => by rw [← pow_mul, mul_comm]
        rw [hrew]
        linear_combination hgeom - hsplit
      refine ⟨pb.basis.repr z i * (-1), ?_⟩
      rw [hsum_neg, map_mul, map_neg, map_one]
  choose c hc using hterm
  have hsum_rhs : ∑ x : (ZMod r)ˣ, galL μ hμ x z =
      algebraMap ℚ_[r] (Kl r) (∑ i : Fin pb.dim, c i) := by
    conv_lhs => rw [← hz_sum]
    simp only [map_sum]
    rw [Finset.sum_comm]
    simp only [hc]
  have hr1_ne : ((r - 1 : ℕ) : ℚ_[r]) ≠ 0 := by
    have : r - 1 ≠ 0 := by have := hr.out.one_lt; omega
    exact_mod_cast this
  refine ⟨(∑ i : Fin pb.dim, c i) / ((r - 1 : ℕ) : ℚ_[r]), ?_⟩
  have hr1_K : ((r - 1 : ℕ) : Kl r) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[r] (Kl r))]
    exact (map_ne_zero (algebraMap ℚ_[r] (Kl r))).mpr hr1_ne
  apply mul_left_cancel₀ hr1_K
  rw [← hsum_lhs, hsum_rhs, map_div₀, map_natCast, mul_div_cancel₀ _ hr1_K]

/-- `X ^ 2 - A` is irreducible over `Kl r = ℚ_r(ζ_r)` when `legendreSym r A = -1`. -/
theorem irreducible_X_sq_sub_Kl {A : ℤ} (hA : legendreSym r A = -1) :
    Irreducible (X ^ 2 - C (A : Kl r) : (Kl r)[X]) := by
  classical
  have := isCyclotomicExtension_Kl (r := r)
  let μ : Kl r := IsCyclotomicExtension.zeta r ℚ_[r] (Kl r)
  have hμ : IsPrimitiveRoot μ r := IsCyclotomicExtension.zeta_spec r ℚ_[r] (Kl r)
  have hAzmod : ((A : ℤ) : ZMod r) ≠ 0 := by
    intro h0
    have hleg : legendreSym r A = 0 := by rw [legendreSym, h0, quadraticChar_zero]
    omega
  have hAnorm : ‖(A : ℚ_[r])‖ = 1 := by
    have h := norm_eq_one_of_toZMod_ne_zero (r := r) (x := (A : ℤ_[r])) (by
      rw [map_intCast]; exact hAzmod)
    rwa [PadicInt.norm_def, PadicInt.coe_intCast] at h
  have hA0 : (A : Kl r) ≠ 0 := by
    intro h0
    have hAQ : (A : ℚ_[r]) = 0 :=
      (map_eq_zero_iff (algebraMap ℚ_[r] (Kl r)) (algebraMap ℚ_[r] (Kl r)).injective).mp
        (by simpa using h0)
    rw [hAQ, norm_zero] at hAnorm
    exact zero_ne_one hAnorm
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two ?_
  intro b hb
  have hb0 : b ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero] at hb; exact hA0 hb.symm
  have hex : ∀ x : (ZMod r)ˣ, ∃ e : ℤˣ, galL μ hμ x b = ((e : ℤ) : Kl r) * b := by
    intro x
    have hsq : (galL μ hμ x b) ^ 2 = b ^ 2 := by
      rw [← map_pow, hb, show galL μ hμ x (A : Kl r) = (A : Kl r) from map_intCast _ _]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose e he using hex
  have he_mul : ∀ x y : (ZMod r)ˣ, e (x * y) = e x * e y := by
    intro x y
    have h1 : ((e (x * y) : ℤ) : Kl r) * b = ((e x * e y : ℤˣ) : ℤ) * b := by
      rw [← he (x * y), galL_mul, AlgEquiv.trans_apply, he y, map_mul, map_intCast, he x,
        Units.val_mul, Int.cast_mul]
      ring
    have h2 := mul_right_cancel₀ hb0 h1
    have : CharZero (Kl r) := charZero_of_injective_algebraMap (algebraMap ℚ_[r] (Kl r)).injective
    exact Units.ext (Int.cast_injective h2)
  let ε : (ZMod r)ˣ →* ℤˣ := MonoidHom.mk' e he_mul
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_monoid_generator (α := (ZMod r)ˣ)
  rcases Int.units_eq_one_or (ε g₀) with hg1 | hgm1
  · have hfix : ∀ x : (ZMod r)ˣ, galL μ hμ x b = b := by
      intro x
      obtain ⟨n, rfl⟩ := hg₀ x
      have hen : ε (g₀ ^ n) = 1 := by rw [map_pow, hg1, one_pow]
      change galL μ hμ (g₀ ^ n) b = b
      rw [he (g₀ ^ n)]
      change ((ε (g₀ ^ n) : ℤ) : Kl r) * b = b
      rw [hen]; simp
    obtain ⟨q, hq⟩ := mem_range_algebraMap_of_forall_galL hμ b hfix
    have hq2 : q ^ 2 = (A : ℚ_[r]) :=
      (algebraMap ℚ_[r] (Kl r)).injective (by rw [map_pow, hq, hb, map_intCast])
    have hqn : ‖q‖ ≤ 1 := by
      have hqn2 : ‖q‖ ^ 2 = 1 := by rw [← norm_pow, hq2, hAnorm]
      nlinarith [norm_nonneg q]
    let z : ℤ_[r] := ⟨q, hqn⟩
    have hz2 : z ^ 2 = (A : ℤ_[r]) := Subtype.ext (by
      change q ^ 2 = (A : ℚ_[r]); exact hq2)
    have hsqZ : IsSquare ((A : ℤ) : ZMod r) :=
      ⟨PadicInt.toZMod z, by
        have := congrArg PadicInt.toZMod hz2
        rw [map_pow, map_intCast, sq] at this
        exact this.symm⟩
    have hleg1 : legendreSym r A = 1 := by
      rw [legendreSym]; exact (quadraticChar_one_iff_isSquare hAzmod).mpr hsqZ
    omega
  · have hchar : ringChar (ZMod r) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      have : Odd r := Fact.out
      rintro rfl; exact absurd this (by decide)
    let χ₀ : MulChar (ZMod r) ℤ := quadraticChar (ZMod r)
    have hχg₀ : χ₀ (g₀ : ZMod r) = -1 := by
      obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
      obtain ⟨m, rfl⟩ := hg₀ u
      rcases quadraticChar_dichotomy (Units.ne_zero g₀) with h1 | hm1
      · exfalso
        change χ₀ ((g₀ ^ m : (ZMod r)ˣ) : ZMod r) = -1 at hu
        rw [Units.val_pow_eq_pow_val, map_pow, h1, one_pow] at hu
        omega
      · exact hm1
    have hεχ : ∀ x : (ZMod r)ˣ, (ε x : ℤ) = χ₀ (x : ZMod r) := by
      intro x
      obtain ⟨n, rfl⟩ := hg₀ x
      rw [map_pow, hgm1, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, hχg₀]
      rfl
    let χ : MulChar (ZMod r) (Kl r) := χ₀.ringHomComp (Int.castRingHom (Kl r))
    let ψ : AddChar (ZMod r) (Kl r) := AddChar.zmodChar r hμ.pow_eq_one
    have hψ_prim : AddChar.IsPrimitive ψ :=
      AddChar.zmodChar_primitive_of_primitive_root r hμ
    have : CharZero (Kl r) := charZero_of_injective_algebraMap (algebraMap ℚ_[r] (Kl r)).injective
    have hχ_ne : χ ≠ 1 := by
      refine MulChar.ne_one_iff.mpr ⟨g₀, ?_⟩
      change ((χ₀ (g₀ : ZMod r) : ℤ) : Kl r) ≠ 1
      rw [hχg₀]
      norm_num
    have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod r)).comp _
    let G : Kl r := gaussSum χ ψ
    have hG_sq : G ^ 2 = ((χ₀ (-1) : ℤ) : Kl r) * (r : Kl r) := by
      have hsq := gaussSum_sq hχ_ne hχ_quad hψ_prim
      simpa [G, χ, ZMod.card] using hsq
    have hgal_G : ∀ x : (ZMod r)ˣ, galL μ hμ x G = χ (x : ZMod r) * G := by
      intro x
      have hshift : galL μ hμ x G = gaussSum χ (ψ.mulShift (x : ZMod r)) := by
        simp only [G, gaussSum, map_sum, map_mul]
        refine sum_congr rfl fun a _ => ?_
        have hχa : galL μ hμ x (χ a) = χ a := by
          simp [χ, MulChar.ringHomComp_apply]
        have hψa : galL μ hμ x (ψ a) = (ψ.mulShift (x : ZMod r)) a := by
          simp only [ψ, AddChar.mulShift_apply, AddChar.zmodChar_apply, map_pow, galL_apply,
            ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hμ.pow_eq_one]
        rw [hχa, hψa]
      rw [hshift, gaussSum_mulShift_eq χ ψ x, hχ_quad.inv]
    have hfix_bG : ∀ x : (ZMod r)ˣ, galL μ hμ x (b * G) = b * G := by
      intro x
      rw [map_mul, he x, hgal_G x]
      have hεx : ((e x : ℤ) : Kl r) = χ (x : ZMod r) := by
        change ((ε x : ℤ) : Kl r) = ((χ₀ (x : ZMod r) : ℤ) : Kl r)
        rw [hεχ x]
      have hsq1 : χ (x : ZMod r) * χ (x : ZMod r) = 1 := by
        change ((χ₀ (x : ZMod r) : ℤ) : Kl r) * ((χ₀ (x : ZMod r) : ℤ) : Kl r) = 1
        rw [← Int.cast_mul, ← sq, quadraticChar_sq_one (Units.ne_zero x), Int.cast_one]
      rw [hεx]
      linear_combination (b * G) * hsq1
    obtain ⟨q, hq⟩ := mem_range_algebraMap_of_forall_galL hμ (b * G) hfix_bG
    have hq2 : q ^ 2 = (A : ℚ_[r]) * (χ₀ (-1) : ℚ_[r]) * (r : ℚ_[r]) := by
      apply (algebraMap ℚ_[r] (Kl r)).injective
      rw [map_pow, hq, mul_pow, hb, hG_sq]
      simp only [map_mul, map_intCast, map_natCast]
      ring
    have hχm1_norm : ‖(χ₀ (-1) : ℚ_[r])‖ = 1 := by
      have hm1_ne : (-1 : ZMod r) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      rcases quadraticChar_dichotomy hm1_ne with h1 | hm1
      · simp [χ₀, h1]
      · simp [χ₀, hm1]
    have hnorm_rhs : ‖q ^ 2‖ = (r : ℝ)⁻¹ := by
      rw [hq2, norm_mul, norm_mul, hAnorm, hχm1_norm, one_mul, one_mul, Padic.norm_p]
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr.out.pos
    have hq0 : q ≠ 0 := by
      rintro rfl; rw [zero_pow two_ne_zero, norm_zero] at hnorm_rhs
      exact absurd hnorm_rhs.symm (inv_ne_zero hr_pos.ne')
    rw [norm_pow, Padic.norm_eq_zpow_neg_valuation hq0, ← zpow_natCast,
      ← zpow_mul] at hnorm_rhs
    have hr1 : (1 : ℝ) < r := by exact_mod_cast hr.out.one_lt
    have hexp : (-q.valuation) * (2 : ℤ) = (-1 : ℤ) := by
      rw [← zpow_neg_one (r : ℝ)] at hnorm_rhs
      exact zpow_right_injective₀ hr_pos hr1.ne' hnorm_rhs
    omega

omit [NeZero r] [Fact (Odd r)] in
/-- Any completion of a number field `K` at a prime `𝔓` above `r` receives a ring homomorphism
from `ℚ_[r]`. -/
theorem exists_padicToAdicCompletion {K : Type*} [Field K] [NumberField K]
    (𝔓 : HeightOneSpectrum (𝓞 K)) (hr𝔓 : (r : 𝓞 K) ∈ 𝔓.asIdeal) :
    Nonempty (ℚ_[r] →+* 𝔓.adicCompletion K) := by
  let p : Nat.Primes := ⟨r, hr.out⟩
  let vℤ : HeightOneSpectrum ℤ := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p
  have hmap_int : ∀ (I : Ideal ℤ) (e : ℤ ≃+* ℤ), I.map e = I := by
    intro I e
    have hid : (e : ℤ →+* ℤ) = RingHom.id ℤ := RingHom.ext fun x => by simp
    change I.map (e : ℤ →+* ℤ) = I
    rw [hid, Ideal.map_id]
  have hle : vℤ.asIdeal ≤ 𝔓.asIdeal.under ℤ := by
    have hvℤ_eq : vℤ.asIdeal = Ideal.span {(r : ℤ)} := by
      have hsp := Rat.HeightOneSpectrum.span_natGenerator vℤ
      have heq : Rat.HeightOneSpectrum.primesEquiv vℤ = p :=
        (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply p
      have hval : Rat.HeightOneSpectrum.natGenerator vℤ = r := congrArg Subtype.val heq
      rw [hval, hmap_int] at hsp
      exact hsp.symm
    rw [hvℤ_eq, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa only [eq_intCast, Int.cast_natCast] using hr𝔓
  have : 𝔓.asIdeal.LiesOver vℤ.asIdeal :=
    ⟨vℤ.isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle⟩
  let extHom : vℤ.adicCompletion ℚ →+* 𝔓.adicCompletion K :=
    (HeightOneSpectrum.adicCompletion.equiv K 𝔓).symm.toRingHom.comp <|
      (UniformSpace.Completion.mapRingHom
        (algebraMap (WithVal (vℤ.valuation ℚ)) (WithVal (𝔓.valuation K)))
        (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := ℚ) (L := K) vℤ 𝔓).continuous).comp
        (HeightOneSpectrum.adicCompletion.equiv ℚ vℤ).toRingHom
  exact ⟨extHom.comp (Padic.adicCompletionEquiv ℤ p).toRingHom⟩

/-- **KN-D8, general `A`**: when `legendreSym r A = -1`, if `unitClass r (Units.map g u) = 0` for
some `g : Fg r A →+* Fl r A`, then `u` becomes an `r`-th power in `𝔓.adicCompletion (Fg r A)` at
every prime `𝔓` above `r`. -/
theorem KN_D8_of_legendre {A : ℤ} (hA : legendreSym r A = -1)
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] (u : (Fg r A)ˣ)
    (hloc : ∃ g : Fg r A →+* Fl r A,
      unitClass r (Units.map (g : Fg r A →* Fl r A) u) = 0) :
    ∀ 𝔓 : HeightOneSpectrum (𝓞 (Fg r A)), (r : 𝓞 (Fg r A)) ∈ 𝔓.asIdeal →
      ∃ b : 𝔓.adicCompletion (Fg r A),
        b ^ r = algebraMap (Fg r A) (𝔓.adicCompletion (Fg r A)) u := by
  obtain ⟨g, hg⟩ := hloc
  obtain ⟨v, hv⟩ := (unitClass_eq_zero_iff r _).mp hg
  have : Fact (Irreducible (X ^ 2 - C (A : Kl r) : (Kl r)[X])) := ⟨irreducible_X_sq_sub_Kl hA⟩
  have := isCyclotomicExtension_Kg (r := r)
  have := isCyclotomicExtension_Kl (r := r)
  let ζ : Kg r := IsCyclotomicExtension.zeta r ℚ (Kg r)
  have hζ : IsPrimitiveRoot ζ r := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  have hζF : IsPrimitiveRoot (AdjoinRoot.of (X ^ 2 - C (A : Kg r)) ζ) r :=
    isPrimitiveRoot_of_Fg (A := A) hζ
  have hgζ : IsPrimitiveRoot (g (AdjoinRoot.of _ ζ)) r := hζF.map_of_injective g.injective
  let μ : Kl r := IsCyclotomicExtension.zeta r ℚ_[r] (Kl r)
  have hμ : IsPrimitiveRoot μ r := IsCyclotomicExtension.zeta_spec r ℚ_[r] (Kl r)
  have hμFl : IsPrimitiveRoot (AdjoinRoot.of (X ^ 2 - C (A : Kl r)) μ) r :=
    hμ.map_of_injective (AdjoinRoot.of (X ^ 2 - C (A : Kl r))).injective
  obtain ⟨i, -, hi⟩ := hμFl.eq_pow_of_pow_eq_one hgζ.pow_eq_one
  rw [← map_pow] at hi
  let μ' : Kl r := μ ^ i
  have hμ' : IsPrimitiveRoot μ' r := by
    have h1 : IsPrimitiveRoot (AdjoinRoot.of (X ^ 2 - C (A : Kl r)) μ') r := hi ▸ hgζ
    exact (IsPrimitiveRoot.map_iff_of_injective (AdjoinRoot.of (X ^ 2 - C (A : Kl r))).injective).mp h1
  have hgs : g (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kl r) (A : Kl r) ∨
      g (sqrtA (Kg r) (A : Kg r)) = -sqrtA (Kl r) (A : Kl r) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, sqrtA_sq, sqrtA_sq,
      show AdjoinRoot.of (X ^ 2 - C (A : Kg r)) (A : Kg r) = (A : Fg r A) from map_intCast _ _,
      show AdjoinRoot.of (X ^ 2 - C (A : Kl r)) (A : Kl r) = (A : Fl r A) from map_intCast _ _,
      map_intCast]
  intro 𝔓 hr𝔓
  obtain ⟨ι₀⟩ := exists_padicToAdicCompletion 𝔓 hr𝔓
  let _ : Algebra ℚ_[r] (𝔓.adicCompletion (Fg r A)) := ι₀.toAlgebra
  let α : Fg r A →+* 𝔓.adicCompletion (Fg r A) := algebraMap (Fg r A) (𝔓.adicCompletion (Fg r A))
  have : CharZero (𝔓.adicCompletion (Fg r A)) := charZero_of_injective_algebraMap α.injective
  let ζC : 𝔓.adicCompletion (Fg r A) := α (AdjoinRoot.of _ ζ)
  have hζC : IsPrimitiveRoot ζC r := hζF.map_of_injective α.injective
  let pb := hμ'.powerBasis ℚ_[r]
  have hroot : aeval ζC (minpoly ℚ_[r] pb.gen) = 0 := by
    rw [IsPrimitiveRoot.powerBasis_gen, minpoly_Kl hμ', aeval_def, ← eval_map, map_cyclotomic]
    exact hζC.isRoot_cyclotomic (NeZero.pos r)
  let ψK : Kl r →+* 𝔓.adicCompletion (Fg r A) := (pb.lift ζC hroot).toRingHom
  have hψK_μ' : ψK μ' = ζC := by
    change pb.lift ζC hroot μ' = ζC
    have hg_eq : pb.gen = μ' := IsPrimitiveRoot.powerBasis_gen ℚ_[r] hμ'
    exact (congrArg (pb.lift ζC hroot) hg_eq.symm).trans (PowerBasis.lift_gen _ _ _)
  let sC : 𝔓.adicCompletion (Fg r A) := α (sqrtA (Kg r) (A : Kg r))
  have hsC_sq : sC ^ 2 = ψK (A : Kl r) := by
    dsimp [sC]
    rw [← map_pow, sqrtA_sq,
      show AdjoinRoot.of (X ^ 2 - C (A : Kg r)) (A : Kg r) = (A : Fg r A) from map_intCast _ _,
      map_intCast α, map_intCast ψK]
  obtain ⟨ψ, hψg⟩ : ∃ ψ : Fl r A →+* 𝔓.adicCompletion (Fg r A), ψ.comp g = α := by
    rcases hgs with hpos | hneg
    · let ψ : Fl r A →+* 𝔓.adicCompletion (Fg r A) :=
        AdjoinRoot.lift ψK sC (by rw [eval₂_sub, eval₂_X_pow, eval₂_C, hsC_sq, sub_self])
      refine ⟨ψ, ?_⟩
      apply AdjoinRoot.ringHom_ext
      · have hKg : ((ψ.comp g).comp (AdjoinRoot.of _)).toRatAlgHom =
            (α.comp (AdjoinRoot.of _)).toRatAlgHom := by
          apply (hζ.powerBasis ℚ).algHom_ext
          rw [IsPrimitiveRoot.powerBasis_gen]
          change ψ (g (AdjoinRoot.of _ ζ)) = α (AdjoinRoot.of _ ζ)
          rw [← hi]
          change AdjoinRoot.lift ψK sC _ (AdjoinRoot.of _ μ') = ζC
          rw [AdjoinRoot.lift_of, hψK_μ']
        exact RingHom.ext fun c =>
          congrArg (fun φ : Kg r →ₐ[ℚ] 𝔓.adicCompletion (Fg r A) => φ c) hKg
      · change ψ (g (sqrtA (Kg r) (A : Kg r))) = α (sqrtA (Kg r) (A : Kg r))
        rw [hpos]
        exact AdjoinRoot.lift_root _
    · let ψ : Fl r A →+* 𝔓.adicCompletion (Fg r A) :=
        AdjoinRoot.lift ψK (-sC) (by rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, hsC_sq, sub_self])
      refine ⟨ψ, ?_⟩
      apply AdjoinRoot.ringHom_ext
      · have hKg : ((ψ.comp g).comp (AdjoinRoot.of _)).toRatAlgHom =
            (α.comp (AdjoinRoot.of _)).toRatAlgHom := by
          apply (hζ.powerBasis ℚ).algHom_ext
          rw [IsPrimitiveRoot.powerBasis_gen]
          change ψ (g (AdjoinRoot.of _ ζ)) = α (AdjoinRoot.of _ ζ)
          rw [← hi]
          change AdjoinRoot.lift ψK (-sC) _ (AdjoinRoot.of _ μ') = ζC
          rw [AdjoinRoot.lift_of, hψK_μ']
        exact RingHom.ext fun c =>
          congrArg (fun φ : Kg r →ₐ[ℚ] 𝔓.adicCompletion (Fg r A) => φ c) hKg
      · change ψ (g (sqrtA (Kg r) (A : Kg r))) = α (sqrtA (Kg r) (A : Kg r))
        rw [hneg, map_neg]
        change -(AdjoinRoot.lift ψK (-sC) _ (AdjoinRoot.root _)) = sC
        rw [AdjoinRoot.lift_root, neg_neg]
  refine ⟨ψ (v : Fl r A), ?_⟩
  have hv' : (v : Fl r A) ^ r = g (u : Fg r A) := by
    have := congrArg Units.val hv
    simpa using this
  rw [← map_pow, hv']
  exact congrArg (fun φ : Fg r A →+* 𝔓.adicCompletion (Fg r A) => φ (u : Fg r A)) hψg

/-- **KN-D8** (for `A = Ar r` under `7 ≤ r` and `NonResidueFive r`): matches the local `r`-th power
hypothesis of `Known.KummerRadicalClass` from the local condition of `G09_of_std`. -/
theorem KN_D8 (h7 : 7 ≤ r) (hC2 : NonResidueFive r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (u : (Fg r (Ar r))ˣ)
    (hloc : ∃ g : Fg r (Ar r) →+* Fl r (Ar r),
      unitClass r (Units.map (g : Fg r (Ar r) →* Fl r (Ar r)) u) = 0) :
    ∀ 𝔓 : HeightOneSpectrum (𝓞 (Fg r (Ar r))), (r : 𝓞 (Fg r (Ar r))) ∈ 𝔓.asIdeal →
      ∃ b : 𝔓.adicCompletion (Fg r (Ar r)),
        b ^ r = algebraMap (Fg r (Ar r)) (𝔓.adicCompletion (Fg r (Ar r))) u :=
  KN_D8_of_legendre (G18_legendre_Ar h7 hC2) u hloc

end D8

/-! ## 3. KN-D9: valuation, non-`r`-th-power, and full `Aut(F)`-eigenvector hypotheses -/

section D9

/-- **KN-D9, non-`r`-th-power part**: `unitClass r u ≠ 0` implies `u` is not an `r`-th power in
`Fˣ` (exact binder of `Known.KummerRadicalClass`). -/
theorem KN_D9_not_pow {K : Type*} [Field K] {A : K} {r : ℕ}
    (u : (DescentAlg K A)ˣ) (hne : unitClass r u ≠ 0) :
    ¬∃ b : (DescentAlg K A)ˣ, u = b ^ r := by
  rintro ⟨b, rfl⟩
  exact hne (unitClass_pow r b)

/-- **KN-D9, valuation part**: `inQStd r A (unitClass r u)` gives the valuation hypothesis of
`Known.KummerRadicalClass` at every prime `𝔓` of `𝓞 (Fg r A)`. -/
theorem KN_D9_val {r : ℕ} [NeZero r] {A : ℤ}
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] (u : (Fg r A)ˣ) (hQ : inQStd r A (unitClass r u)) :
    ∀ 𝔓 : HeightOneSpectrum (𝓞 (Fg r A)),
      𝔓.valuationOfNeZeroMod r (QuotientGroup.mk u) = 1 :=
  hQ.2

/-- Scalar multiplication by `m : ℕ` on `unitClass r u` is `unitClass r (u ^ m)`. -/
theorem nsmul_unitClass {K : Type*} [Field K] {A : K} (r : ℕ) (m : ℕ) (u : (DescentAlg K A)ˣ) :
    m • unitClass r u = unitClass r (u ^ m) := by
  induction m with
  | zero => simp [unitClass]
  | succ k ih =>
    have hp : u ^ (k + 1) = u ^ k * u := pow_succ u k
    rw [succ_nsmul, ih, hp, unitClass_mul]

/-- Equality of `unitClass` gives multiplication by an `r`-th power. -/
theorem exists_mul_pow_of_unitClass_eq {K : Type*} [Field K] {A : K} {r : ℕ}
    {u v : (DescentAlg K A)ˣ} (h : unitClass r u = unitClass r v) :
    ∃ b : (DescentAlg K A)ˣ, u = v * b ^ r := by
  have h' := congrArg Additive.toMul h.symm
  simp only [unitClass, toMul_ofMul] at h'
  obtain ⟨b, hb⟩ := QuotientGroup.eq.mp h'
  refine ⟨b, ?_⟩
  simp only [powMonoidHom_apply] at hb
  rw [hb, mul_inv_cancel_left]

/-- Product with the `K`-conjugate `√A ↦ -√A` in `K[y] / (y ^ 2 - A)` is the norm to `K`. -/
theorem mul_conj_eq_norm {K : Type*} [Field K] {A : K} (y : DescentAlg K A) :
    y * AdjoinRoot.lift (AdjoinRoot.of (X ^ 2 - C A)) (-sqrtA K A)
      (by rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, sqrtA_sq, sub_self]) y =
      AdjoinRoot.of (X ^ 2 - C A) (Algebra.norm K y) := by
  classical
  have hmon : (X ^ 2 - C A : K[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  let pb := AdjoinRoot.powerBasis' hmon
  have hd : pb.dim = 2 := by rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
  let b₂ : Module.Basis (Fin 2) K (DescentAlg K A) := pb.basis.reindex (finCongr hd)
  have hb0 : b₂ 0 = 1 := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    simp
  have hb1 : b₂ 1 = sqrtA K A := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    simp
    exact AdjoinRoot.powerBasis'_gen hmon
  have hy_sum := b₂.sum_repr y
  rw [Fin.sum_univ_two, hb0, hb1] at hy_sum
  set c₀ : K := b₂.repr y 0
  set c₁ : K := b₂.repr y 1
  have hy_eq : y = AdjoinRoot.of (X ^ 2 - C A) c₀ + AdjoinRoot.of (X ^ 2 - C A) c₁ * sqrtA K A := by
    rw [← hy_sum, Algebra.smul_def, Algebra.smul_def, mul_one]; rfl
  have hM0 : y * b₂ 0 = c₀ • b₂ 0 + c₁ • b₂ 1 := by
    rw [hb0, hb1, mul_one, hy_sum]
  have hM1 : y * b₂ 1 = (A * c₁) • b₂ 0 + c₀ • b₂ 1 := by
    have hAc : (A * c₁) • (1 : DescentAlg K A) =
        AdjoinRoot.of (X ^ 2 - C A) A * AdjoinRoot.of (X ^ 2 - C A) c₁ := by
      rw [Algebra.smul_def, mul_one]; exact map_mul _ _ _
    have hc0 : c₀ • sqrtA K A = AdjoinRoot.of (X ^ 2 - C A) c₀ * sqrtA K A :=
      Algebra.smul_def _ _
    rw [hb1, hb0, hAc, hc0, hy_eq]
    linear_combination (AdjoinRoot.of (X ^ 2 - C A) c₁) * (sqrtA_sq K A)
  have h00 : Algebra.leftMulMatrix b₂ y 0 0 = c₀ := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hM0]; simp
  have h10 : Algebra.leftMulMatrix b₂ y 1 0 = c₁ := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hM0]; simp
  have h01 : Algebra.leftMulMatrix b₂ y 0 1 = A * c₁ := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hM1]; simp
  have h11 : Algebra.leftMulMatrix b₂ y 1 1 = c₀ := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hM1]; simp
  have hnorm : Algebra.norm K y = c₀ * c₀ - (A * c₁) * c₁ := by
    rw [Algebra.norm_eq_matrix_det b₂, Matrix.det_fin_two, h00, h01, h10, h11]
  let τ : DescentAlg K A →+* DescentAlg K A :=
    AdjoinRoot.lift (AdjoinRoot.of (X ^ 2 - C A)) (-sqrtA K A)
      (by rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, sqrtA_sq, sub_self])
  change y * τ y = AdjoinRoot.of (X ^ 2 - C A) (Algebra.norm K y)
  have hτ : τ y = AdjoinRoot.of (X ^ 2 - C A) c₀ - AdjoinRoot.of (X ^ 2 - C A) c₁ * sqrtA K A := by
    rw [hy_eq, map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_of]
    change _ + _ * τ (AdjoinRoot.root _) = _
    rw [AdjoinRoot.lift_root]
    ring
  rw [hnorm, hτ, hy_eq, map_sub, map_mul, map_mul, map_mul]
  linear_combination -(AdjoinRoot.of (X ^ 2 - C A) c₁ ^ 2) * (sqrtA_sq K A)

/-- **KN-D9, eigenvector part**: from `inQStd` (norm is an `r`-th power, so `√A ↦ -√A` inverts
classes) and the `galAut`-eigenvector property, `u` is a `Ψ`-eigenvector modulo `r`-th powers for
every `f : Fg r A ≃+* Fg r A`, with `Ψ f = (ε f mod r) * ω f ^ ν`. -/
theorem KN_D9_eigen {r : ℕ} [hr : Fact r.Prime] [NeZero r] {A : ℤ}
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r)
    (ω : (Fg r A ≃+* Fg r A) →* (ZMod r)ˣ)
    (hω : ∀ f : Fg r A ≃+* Fg r A, f (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ (ω f : ZMod r).val)
    (ε : (Fg r A ≃+* Fg r A) →* ℤˣ)
    (hε : ∀ f : Fg r A ≃+* Fg r A,
      f (sqrtA (Kg r) (A : Kg r)) = ((ε f : ℤ) : Fg r A) * sqrtA (Kg r) (A : Kg r))
    (ν : ℤ) (u : (Fg r A)ˣ) (hQ : inQStd r A (unitClass r u))
    (heig : ∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := A) ζ hζ x :
        Fg r A →+* Fg r A) : Fg r A →* Fg r A) u)
      = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u) :
    ∀ f : Fg r A ≃+* Fg r A, ∃ b : (Fg r A)ˣ, Units.map f.toMonoidHom u
      = u ^ ((Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r) (ε f) * ω f ^ ν :
          (ZMod r)ˣ) : ZMod r).val * b ^ r := by
  have := isCyclotomicExtension_Kg (r := r)
  let τ : Fg r A →+* Fg r A :=
    AdjoinRoot.lift (AdjoinRoot.of (X ^ 2 - C (A : Kg r))) (-sqrtA (Kg r) (A : Kg r))
      (by rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, sqrtA_sq, sub_self])
  have hτ_inv : ∀ v : (Fg r A)ˣ, inQStd r A (unitClass r v) →
      unitClass r (Units.map (τ : Fg r A →* Fg r A) v) = -unitClass r v := by
    intro v hvQ
    obtain ⟨⟨v', c, hv', hc⟩, -⟩ := hvQ
    obtain ⟨d, rfl⟩ := exists_mul_pow_of_unitClass_eq hv'.symm
    have hprod : ((v' * d ^ r : (Fg r A)ˣ) : Fg r A) *
        τ ((v' * d ^ r : (Fg r A)ˣ) : Fg r A) =
        (AdjoinRoot.of (X ^ 2 - C (A : Kg r)) (c * Algebra.norm (Kg r) (d : Fg r A))) ^ r := by
      rw [mul_conj_eq_norm, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hc,
        ← mul_pow, map_pow]
    set w0 : Fg r A := AdjoinRoot.of (X ^ 2 - C (A : Kg r)) (c * Algebra.norm (Kg r) (d : Fg r A))
    have hw0_unit : IsUnit w0 := by
      have hpow_unit : IsUnit (w0 ^ r) := by
        rw [← hprod]
        exact ((v' * d ^ r).isUnit).mul ((Units.map (τ : Fg r A →* Fg r A) (v' * d ^ r)).isUnit)
      exact (isUnit_pow_iff (NeZero.ne r)).mp hpow_unit
    have hmul_eq : (v' * d ^ r) * Units.map (τ : Fg r A →* Fg r A) (v' * d ^ r) =
        hw0_unit.unit ^ r := Units.ext (by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      exact hprod)
    have hsum0 : unitClass r (v' * d ^ r) +
        unitClass r (Units.map (τ : Fg r A →* Fg r A) (v' * d ^ r)) = 0 := by
      rw [← unitClass_mul, hmul_eq, unitClass_pow]
    have key : ∀ {G : Type} [AddCommGroup G] {a b : G}, a + b = 0 → b = -a :=
      fun h => eq_neg_of_add_eq_zero_right h
    exact key (G := DescentTarget (Kg r) (A : Kg r) r) hsum0
  have hm : Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r) (-1) = -1 := Units.ext (by simp)
  intro f
  apply exists_mul_pow_of_unitClass_eq
  rw [← nsmul_unitClass]
  rcases Int.units_eq_one_or (ε f) with hε1 | hεm1
  · have hfs : f (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kg r) (A : Kg r) := by
      rw [hε f, hε1]; simp
    have hfeq : (f : Fg r A →+* Fg r A) = galAut (A := A) ζ hζ (ω f) :=
      ringHom_ext_Fg hζ ((hω f).trans (galAut_of ζ hζ (ω f)).symm)
        (hfs.trans (galAut_sqrtA ζ hζ (ω f)).symm)
    have hmap_eq : Units.map f.toMonoidHom u =
        Units.map ((galAut (A := A) ζ hζ (ω f) : Fg r A →+* Fg r A) : Fg r A →* Fg r A) u := by
      ext; exact congrArg (fun φ : Fg r A →+* Fg r A => φ (u : Fg r A)) hfeq
    rw [hmap_eq]
    erw [heig (ω f)]
    rw [hε1, map_one, one_mul]
  · have hfs : f (sqrtA (Kg r) (A : Kg r)) = -sqrtA (Kg r) (A : Kg r) := by
      rw [hε f, hεm1]; simp
    have hfeq : (f : Fg r A →+* Fg r A) = τ.comp (galAut (A := A) ζ hζ (ω f)) :=
      ringHom_ext_Fg hζ
        ((hω f).trans (by
          rw [RingHom.comp_apply, galAut_of, map_pow]
          change _ = (AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ ζ)) ^ _
          rw [AdjoinRoot.lift_of]))
        (hfs.trans (by
          rw [RingHom.comp_apply, galAut_sqrtA]
          exact (AdjoinRoot.lift_root _).symm))
    let u₁ := Units.map ((galAut (A := A) ζ hζ (ω f) : Fg r A →+* Fg r A) : Fg r A →* Fg r A) u
    have hmap_eq : Units.map f.toMonoidHom u = Units.map (τ : Fg r A →* Fg r A) u₁ := by
      ext; exact congrArg (fun φ : Fg r A →+* Fg r A => φ (u : Fg r A)) hfeq
    have hu₁Q : inQStd r A (unitClass r u₁) := inQStd_galAut ζ hζ (ω f) u hQ
    rw [hmap_eq, hτ_inv u₁ hu₁Q]
    erw [heig (ω f)]
    rw [hεm1, hm, neg_one_mul]
    have key : ∀ {G : Type} [AddCommGroup G] (hG : ∀ t : G, r • t = 0) (y : (ZMod r)ˣ) (t : G),
        -((y : ZMod r).val • t) = ((-y : (ZMod r)ˣ) : ZMod r).val • t := fun hG y t => by
      let _ := AddCommGroup.zmodModule hG
      rw [val_nsmul_eq_smul hG, val_nsmul_eq_smul hG, Units.val_neg, neg_smul]
    exact key (G := DescentTarget (Kg r) (A : Kg r) r) (nsmul_descentTarget r) (ω f ^ ν)
      (unitClass r u)

end D9

/-! ## 4. Assembly for G09: `hstd` of `G09_of_std`, and `G09_of_known` -/

section G09Assembly

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **The standard hypothesis `hstd` of `G09_of_std` from `Known.KummerRadicalClass`** (combining
`hdeg_of_KN_D4`, `KN_D5_comm`, `KN_D5_zeta_hom`, `KN_D5_sign_hom`, `KN_D5_eigen`, `KN_D8`,
`KN_D9_not_pow`, `KN_D9_val`, and `KN_D9_eigen`). -/
theorem hstd_of_kummerRadicalClass (hKRC : Known.KummerRadicalClass) (h7 : 7 ≤ r)
    (hC2 : NonResidueFive r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (ν : ℤ)
    (u : (Fg r (Ar r))ˣ) (hQ : inQStd r (Ar r) (unitClass r u)) (hne : unitClass r u ≠ 0)
    (heig : ∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := Ar r) ζ hζ x :
        Fg r (Ar r) →+* Fg r (Ar r)) : Fg r (Ar r) →* Fg r (Ar r)) u)
      = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u)
    (hloc : ∃ g : Fg r (Ar r) →+* Fl r (Ar r),
      unitClass r (Units.map (g : Fg r (Ar r) →* Fl r (Ar r)) u) = 0) :
    ClNonzeroStd r (Ar r) (1 - ν) := by
  have hl2 : r ≠ 2 := by omega
  have hdeg : ¬ r ∣ Module.finrank ℚ (Fg r (Ar r)) := hdeg_of_KN_D4 (by omega)
  have hζF : IsPrimitiveRoot (AdjoinRoot.of (X ^ 2 - C ((Ar r : ℤ) : Kg r)) ζ) r :=
    isPrimitiveRoot_of_Fg (A := Ar r) hζ
  obtain ⟨ω, hω⟩ := KN_D5_zeta_hom (A := Ar r) hζ
  obtain ⟨ε, hε⟩ := KN_D5_sign_hom (r := r) (A := Ar r)
  let castSign : ℤˣ →* (ZMod r)ˣ := Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r)
  let Ψ : (Fg r (Ar r) ≃+* Fg r (Ar r)) →* (ZMod r)ˣ :=
    MonoidHom.mk' (fun f => castSign (ε f) * ω f ^ ν) (fun f g => by
      rw [map_mul, map_mul, map_mul, mul_zpow]
      exact mul_mul_mul_comm _ _ _ _)
  obtain ⟨c, hc1, hcr, hact⟩ := hKRC (Fg r (Ar r)) r hl2 hdeg
    (AdjoinRoot.of (X ^ 2 - C ((Ar r : ℤ) : Kg r)) ζ) hζF
    (KN_D5_comm (r := r) (A := Ar r)) ω Ψ hω u
    (KN_D9_not_pow u hne) (KN_D9_val u hQ) (KN_D8 h7 hC2 u hloc)
    (KN_D9_eigen hζ ω hω ε hε ν u hQ heig)
  refine (KN_D5_eigen hζ ω hω ε hε (1 - ν)).mpr ⟨c, hc1, hcr, fun f => ?_⟩
  have hexp : ω f * (Ψ f)⁻¹ = castSign (ε f) * ω f ^ (1 - ν) := by
    have hs_inv : (castSign (ε f))⁻¹ = castSign (ε f) := by
      rcases Int.units_eq_one_or (ε f) with h1 | hm1
      · rw [h1, map_one, inv_one]
      · have hm : castSign (-1) = -1 := Units.ext (by simp [castSign])
        rw [hm1, hm, inv_neg, inv_one]
    change ω f * (castSign (ε f) * ω f ^ ν)⁻¹ = castSign (ε f) * ω f ^ (1 - ν)
    rw [mul_inv, hs_inv, ← zpow_neg, show (1 : ℤ) - ν = 1 + (-ν) by ring, zpow_add, zpow_one]
    ac_rfl
  rw [hact f, hexp]

/-- **G09 from `Known.KummerRadicalClass`**: the skeleton's `G09_kummer_duality` statement in
the bridge specification, word for word, with `hKRC : Known.KummerRadicalClass` first. -/
theorem G09_of_known (hKRC : Known.KummerRadicalClass)
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.Kummer :=
  G09_of_std (hstd_of_kummerRadicalClass hKRC h7 hC2) h7 hC2 S a 𝔇 b

end G09Assembly

end GenFermat.Bridge

end
