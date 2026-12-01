/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeLocalInj
public import GenFermat.FiveFiveBridgeDescentData
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.FractionalIdeal.Operations
import Mathlib.Tactic

/-!
# Gap G10c of the bridge: the class-group half of Lemma 8.4

skeleton the bridge specification;

Every proof in this file is complete, with no new definitions; nothing here
proves any case of `GenFermat.Conjecture` by itself.

## Mechanism (`G10c_classPart_gen`, `G10c_classPart_proved`, `G10_units_odd_proved`)

In `F = K(√A)` (`K = ℚ(ζ_r)`, `R = 𝓞 F`), let `u ∈ Fˣ` have `unitClass r u` in `𝒬` (`inQStd`)
and lie in the `ν`-eigenspace for `galAut ζ hζ`:

1. **Ideal `r`-th root (`exists_pow_eq_toPrincipalIdeal_of_inQStd`).** The valuation condition of
   `inQStd` (`𝔔.valuationOfNeZeroMod r [u] = 1` at every height-one prime `𝔔` of `R`) gives
   `r ∣ ord_𝔔(u)` (`HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff`), hence
   `r ∣ count F 𝔔 (u)` (`FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation`). Dividing
   every exponent in the unique prime factorization `FractionalIdeal.finprod_unitOfPrime_zpow_count`
   by `r` produces an invertible fractional ideal `𝔞 : (FractionalIdeal R⁰ F)ˣ` with
   `𝔞 ^ r = toPrincipalIdeal R F u`, so `c₀ = ClassGroup.mk F 𝔞` satisfies `c₀ ^ r = 1`.
2. **Equivariance on `𝔞` (`mulEquiv_mk_of_pow_eq`).** For any ring automorphism `f : F ≃+* F`,
   `e = RingOfIntegers.mapRingEquiv f` induces `f` on `F`, and `ClassGroup.mulEquiv e (mk F 𝔞)` is
   the class of `φ 𝔞 = ringEquivOfRingEquiv F F e 𝔞` (`classGroup_mulEquiv_mk`). Whenever
   `f u = v * w ^ r` and `𝔟 ^ r = (v)`, comparing `r`-th powers in the torsion-free group
   `(FractionalIdeal R⁰ F)ˣ` (`fractionalIdeal_units_pow_injective`) gives `φ 𝔞 = 𝔟 * (w)`, hence
   `ClassGroup.mulEquiv e c₀ = ClassGroup.mk F 𝔟`.
3. **Action of every automorphism of `F` in `ClNonzeroStd`.** Given `f : F ≃+* F`, `k : (ZMod r)ˣ`,
   and any primitive `r`-th root `ζ' ∈ K` with `f ζ' = ζ' ^ k`, writing `ζ = ζ' ^ j` gives
   `f ζ = ζ ^ k`.
   * If `f √A = √A`, then `f = galAut ζ hζ k` (`AdjoinRoot.ringHom_ext`, `ringHom_ext_Kg'`), so
     `heig k` gives `f u = u ^ ((k ^ ν).val) * w ^ r`, and step 2 with `𝔟 = 𝔞 ^ ((k ^ ν).val)`
     yields `e_* c₀ = c₀ ^ ((k ^ ν).val)`.
   * If `f √A = -√A`, put `g = galAut ζ hζ k` (bijective by `algHom_bijective`) and
     `τ = f.trans g.symm`. Then `τ` fixes `K` and negates `√A`, so `y * τ y = N_{F/K}(y)` for all
     `y ∈ F` (`algebraMap_norm_eq_mul_conj`). The norm condition of `inQStd` makes `N_{F/K}(u)` an
     `r`-th power in `K`, hence `u * τ u` an `r`-th power in `Fˣ`, so
     `unitClass r (τ u) = -unitClass r u` and
     `unitClass r (f u) = unitClass r (g (τ u)) = -((k ^ ν).val) • unitClass r u`. Step 2 with
     `𝔟 = (𝔞 ^ ((k ^ ν).val))⁻¹` yields `e_* c₀ = (c₀ ^ ((k ^ ν).val))⁻¹`.
4. **Principality.** Under `¬ClNonzeroStd r A ν`, `c₀ = 1`. By `ClassGroup.mk_eq_one_iff_exists`
   and `FractionalIdeal.toPrincipalIdeal_eq_one_iff`, `𝔞 = (w)` and `u = ε * w ^ r` for some
   `ε ∈ Rˣ` and `w ∈ Fˣ`, giving `unitClass r u = unitClass r ε`. Combining with
   `G10_units_odd_of_classPart` also closes `G10_units_odd` unconditionally
   (`G10_units_odd_proved`).
-/

@[expose] public section

namespace GenFermat.Bridge

section Helpers

open Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain
open scoped nonZeroDivisors

universe u

/-- Raising to a non-zero natural power `n` is injective on invertible fractional ideals of a
Dedekind domain. -/
private theorem fractionalIdeal_units_pow_injective {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ} (hn : n ≠ 0)
    {I J : (FractionalIdeal R⁰ K)ˣ} (h : I ^ n = J ^ n) : I = J := by
  refine FractionalIdeal.units_ext_count fun v => ?_
  have hv : FractionalIdeal.count K v ((I ^ n : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      FractionalIdeal.count K v ((J ^ n : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
    rw [h]
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    FractionalIdeal.count_pow, FractionalIdeal.count_pow] at hv
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hv

/-- `ClassGroup.mulEquiv` on the class of an invertible fractional ideal over `FractionRing R`. -/
private theorem classGroup_mulEquiv_mk_fractionRing {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (f : R ≃+* S) (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.mulEquiv f (ClassGroup.mk (FractionRing R) I) =
      ClassGroup.mk (FractionRing S)
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv
          (FractionRing R) (FractionRing S) f).toMulEquiv I) := by
  erw [← ClassGroup.Quot_mk_eq_mk, ← ClassGroup.Quot_mk_eq_mk,
    ClassGroup.mulEquiv_apply, ClassGroup.map_quotientMk]
  congr 1
  apply Units.ext
  simp only [Units.coe_map, Units.coe_mapEquiv, MonoidHom.coe_ofClass,
    RingHom.toMonoidHom_eq_coe, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv]
  apply FractionalIdeal.coeToSubmodule_injective
  dsimp only
  rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.coeToSubmodule_extended_eq_span,
    ← FractionalIdeal.val_eq_coe, FractionalIdeal.ringEquivOfRingEquiv_apply_val]
  simp only [FractionalIdeal.val_eq_coe]
  rw [← Submodule.span_eq (I : Submodule R (FractionRing R)), Submodule.map_span]
  apply congrArg (Submodule.span S)
  apply congrArg (fun g : FractionRing R → FractionRing S => g '' (I : Set (FractionRing R)))
  funext x
  erw [LinearEquiv.coe_toLinearMap]
  rw [IsFractionRing.semilinearEquivOfRingEquiv_apply,
    IsFractionRing.ringEquivOfRingEquiv_apply]

/-- `ClassGroup.mulEquiv` on the class of an invertible fractional ideal over any fraction field. -/
private theorem classGroup_mulEquiv_mk {R S K L : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Field K] [Field L] [Algebra R K] [Algebra S L]
    [IsFractionRing R K] [IsFractionRing S L] (f : R ≃+* S) (I : (FractionalIdeal R⁰ K)ˣ) :
    ClassGroup.mulEquiv f (ClassGroup.mk K I) =
      ClassGroup.mk L (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K L f).toMulEquiv I) := by
  rw [← ClassGroup.mk_canonicalEquiv (K := K) (FractionRing R) I,
    classGroup_mulEquiv_mk_fractionRing, ← ClassGroup.mk_canonicalEquiv (K := FractionRing S) L]
  congr 1
  apply Units.ext
  have key (J : FractionalIdeal R⁰ K) :
      FractionalIdeal.ringEquivOfRingEquiv (FractionRing S) L (RingEquiv.refl S)
          (FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) f
            (FractionalIdeal.ringEquivOfRingEquiv K (FractionRing R) (RingEquiv.refl R) J)) =
        FractionalIdeal.ringEquivOfRingEquiv K L f J := by
    have hf : ((RingEquiv.refl R).trans f).trans (RingEquiv.refl S) = f := by ext; rfl
    rw [← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K (FractionRing R) (FractionRing S),
      ← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K (FractionRing S) L, hf]
  simpa only [Units.coe_mapEquiv, Units.coe_map,
    FractionalIdeal.canonicalEquiv_eq_ringEquivOfRingEquiv, MonoidHom.coe_ofClass,
    RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv] using key I

/-- Two units with equal `unitClass ℓ` differ by an `ℓ`-th power. -/
private theorem exists_mul_pow_of_unitClass_eq {K : Type u} [Field K] {A : K} {ℓ : ℕ}
    {a b : (DescentAlg K A)ˣ} (h : unitClass ℓ a = unitClass ℓ b) :
    ∃ w : (DescentAlg K A)ˣ, a = b * w ^ ℓ := by
  have hz : unitClass ℓ (a * b⁻¹) = 0 := by
    have h1 : unitClass ℓ (a * b⁻¹) + unitClass ℓ b = 0 + unitClass ℓ b := by
      rw [← unitClass_mul, inv_mul_cancel_right, h]
      exact (zero_add (M := DescentTarget K A ℓ) _).symm
    have key : ∀ {G : Type u} [AddCommGroup G] (x y : G), x + y = 0 + y → x = 0 :=
      fun x y hxy => by simpa using hxy
    exact key (G := DescentTarget K A ℓ) _ _ h1
  obtain ⟨w, hw⟩ := (unitClass_eq_zero_iff ℓ (a * b⁻¹)).mp hz
  refine ⟨w, ?_⟩
  rw [hw, mul_comm b, inv_mul_cancel_right]

/-- `unitClass ℓ (u ^ e) = e • unitClass ℓ u` for natural `e`. -/
private theorem unitClass_pow_eq_nsmul {K : Type*} [Field K] {A : K} (ℓ : ℕ)
    (u : (DescentAlg K A)ˣ) (e : ℕ) : unitClass ℓ (u ^ e) = e • unitClass ℓ u := by
  induction e with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact (unitClass_eq_zero_iff ℓ 1).mpr ⟨1, one_pow ℓ⟩
  | succ k ih =>
    rw [pow_succ, unitClass_mul, ih, succ_nsmul]

/-- `unitClass ℓ (u⁻¹) = -unitClass ℓ u`. -/
private theorem unitClass_inv {K : Type*} [Field K] {A : K} (ℓ : ℕ) (u : (DescentAlg K A)ˣ) :
    unitClass ℓ (u⁻¹) = -unitClass ℓ u := by
  unfold unitClass
  rw [QuotientGroup.mk_inv, ofMul_inv]

/-- Every element of `DescentAlg K A = K[X] / (X ^ 2 - C A)` is `of c + of d * sqrtA`. -/
private theorem exists_eq_of_add_mul_sqrtA {K : Type*} [Field K] (A : K) (y : DescentAlg K A) :
    ∃ c d : K, y = AdjoinRoot.of (X ^ 2 - C A) c + AdjoinRoot.of (X ^ 2 - C A) d * sqrtA K A := by
  induction y using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C c =>
      refine ⟨c, 0, ?_⟩
      rw [AdjoinRoot.mk_C, map_zero, zero_mul, add_zero]
    | add p q hp hq =>
      obtain ⟨c₁, d₁, hp'⟩ := hp
      obtain ⟨c₂, d₂, hq'⟩ := hq
      refine ⟨c₁ + c₂, d₁ + d₂, ?_⟩
      rw [map_add, hp', hq', map_add, map_add]
      ring
    | monomial n c ih =>
      obtain ⟨c₁, d₁, h₁⟩ := ih
      refine ⟨d₁ * A, c₁, ?_⟩
      have he : AdjoinRoot.mk (X ^ 2 - C A) (C c * X ^ (n + 1)) =
          AdjoinRoot.mk (X ^ 2 - C A) (C c * X ^ n) * sqrtA K A := by
        rw [show C c * X ^ (n + 1) = (C c * X ^ n) * X by ring, map_mul, AdjoinRoot.mk_X]
      rw [he, h₁, map_mul]
      linear_combination AdjoinRoot.of (X ^ 2 - C A) d₁ * sqrtA_sq K A

/-- In `L = K[X] / (X ^ 2 - C A)`, for any ring endomorphism `τ` fixing `K` and negating `sqrtA`,
`of (N_{L/K}(y)) = y * τ y`. -/
private theorem algebraMap_norm_eq_mul_conj {K : Type*} [Field K] (A : K)
    (τ : DescentAlg K A →+* DescentAlg K A)
    (hτK : ∀ c : K, τ (AdjoinRoot.of (X ^ 2 - C A) c) = AdjoinRoot.of (X ^ 2 - C A) c)
    (hτs : τ (sqrtA K A) = -sqrtA K A) (y : DescentAlg K A) :
    AdjoinRoot.of (X ^ 2 - C A) (Algebra.norm K y) = y * τ y := by
  set P : K[X] := X ^ 2 - C A
  have hmon : P.Monic := monic_X_pow_sub_C A (by norm_num)
  let pb := AdjoinRoot.powerBasis' hmon
  have hdim : pb.dim = 2 :=
    (AdjoinRoot.powerBasis'_dim hmon).trans (natDegree_X_pow_sub_C (n := 2) (a := A))
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let B : Module.Basis (Fin 2) K (DescentAlg K A) := pb.basis.reindex e
  have hB0 : B 0 = 1 := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    change pb.gen ^ (0 : ℕ) = 1
    exact pow_zero _
  have hB1 : B 1 = sqrtA K A := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    change pb.gen ^ (1 : ℕ) = sqrtA K A
    rw [pow_one, AdjoinRoot.powerBasis'_gen]
  obtain ⟨c, d, rfl⟩ := exists_eq_of_add_mul_sqrtA A y
  set z : DescentAlg K A := AdjoinRoot.of P c + AdjoinRoot.of P d * sqrtA K A
  have hsmul : ∀ (k : K) (w : DescentAlg K A), AdjoinRoot.of P k * w = k • w := fun k w => by
    rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  have hyB0 : z * B 0 = c • B 0 + d • B 1 := by
    rw [hB0, hB1, mul_one, ← hsmul, ← hsmul, mul_one]
  have hyB1 : z * B 1 = (d * A) • B 0 + c • B 1 := by
    change (AdjoinRoot.of P c + AdjoinRoot.of P d * sqrtA K A) * B 1 = (d * A) • B 0 + c • B 1
    rw [hB0, hB1, ← hsmul, ← hsmul, mul_one, map_mul]
    linear_combination AdjoinRoot.of P d * sqrtA_sq K A
  have hM00 : Algebra.leftMulMatrix B z 0 0 = c := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hyB0]
    simp
  have hM10 : Algebra.leftMulMatrix B z 1 0 = d := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hyB0]
    simp
  have hM01 : Algebra.leftMulMatrix B z 0 1 = d * A := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hyB1]
    simp
  have hM11 : Algebra.leftMulMatrix B z 1 1 = c := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hyB1]
    simp
  have hnorm : Algebra.norm K z = c * c - d * A * d := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two, hM00, hM11, hM01, hM10]
  change AdjoinRoot.of P (Algebra.norm K z) =
    (AdjoinRoot.of P c + AdjoinRoot.of P d * sqrtA K A) *
      τ (AdjoinRoot.of P c + AdjoinRoot.of P d * sqrtA K A)
  rw [hnorm, map_add, map_mul, hτK c, hτK d, hτs, map_sub, map_mul, map_mul, map_mul]
  linear_combination AdjoinRoot.of P d ^ 2 * sqrtA_sq K A

/-- Membership in `inQStd r A` gives an invertible fractional ideal `𝔞` with `(u) = 𝔞 ^ r`. -/
private theorem exists_pow_eq_toPrincipalIdeal_of_inQStd {r : ℕ} [NeZero r] {A : ℤ}
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)]
    {u : (Fg r A)ˣ} (hQ : inQStd r A (unitClass r u)) :
    ∃ 𝔞 : (FractionalIdeal (𝓞 (Fg r A))⁰ (Fg r A))ˣ,
      𝔞 ^ r = toPrincipalIdeal (𝓞 (Fg r A)) (Fg r A) u := by
  set R := 𝓞 (Fg r A)
  set F := Fg r A
  set I := toPrincipalIdeal R F u
  have hdiv : ∀ 𝔔 : HeightOneSpectrum R,
      (r : ℤ) ∣ FractionalIdeal.count F 𝔔 (I : FractionalIdeal R⁰ F) := by
    intro 𝔔
    have hv : (r : ℤ) ∣ Multiplicative.toAdd (𝔔.valuationOfNeZero u) :=
      (HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff 𝔔 r u).mp (hQ.2 𝔔)
    have hcount : FractionalIdeal.count F 𝔔 (I : FractionalIdeal R⁰ F) =
        -Multiplicative.toAdd (𝔔.valuationOfNeZero u) := by
      have h1 := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation F 𝔔 u
      rw [← HeightOneSpectrum.valuationOfNeZero_eq] at h1
      exact h1
    rw [hcount, Int.dvd_neg]
    exact hv
  have hfin : Function.HasFiniteMulSupport
      (fun 𝔔 : HeightOneSpectrum R =>
        𝔔.unitOfPrime F ^ (FractionalIdeal.count F 𝔔 (I : FractionalIdeal R⁰ F) / (r : ℤ))) := by
    refine (Filter.eventually_cofinite.mp
      (FractionalIdeal.finite_factors (I : FractionalIdeal R⁰ F))).subset fun 𝔔 h𝔔 => ?_
    by_contra hc
    have hc0 : FractionalIdeal.count F 𝔔 (I : FractionalIdeal R⁰ F) = 0 := not_not.mp hc
    exact h𝔔 (by dsimp only; rw [hc0, Int.zero_ediv, zpow_zero])
  refine ⟨∏ᶠ 𝔔 : HeightOneSpectrum R,
    𝔔.unitOfPrime F ^ (FractionalIdeal.count F 𝔔 (I : FractionalIdeal R⁰ F) / (r : ℤ)), ?_⟩
  rw [← powMonoidHom_apply r, MonoidHom.map_finprod _ hfin]
  conv_rhs => rw [FractionalIdeal.finprod_unitOfPrime_zpow_count I]
  refine finprod_congr fun 𝔔 => ?_
  rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (hdiv 𝔔)]

/-- If `𝔞 ^ r = (u)`, `𝔟 ^ r = (v)`, and `f u = v * w ^ r` for a ring automorphism `f` of `F`,
then `ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) [𝔞] = [𝔟]`. -/
private theorem mulEquiv_mk_of_pow_eq {r : ℕ} [NeZero r] {A : ℤ}
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)]
    (f : Fg r A ≃+* Fg r A)
    {𝔞 𝔟 : (FractionalIdeal (𝓞 (Fg r A))⁰ (Fg r A))ˣ} {u v w : (Fg r A)ˣ}
    (h𝔞 : 𝔞 ^ r = toPrincipalIdeal (𝓞 (Fg r A)) (Fg r A) u)
    (h𝔟 : 𝔟 ^ r = toPrincipalIdeal (𝓞 (Fg r A)) (Fg r A) v)
    (hw : Units.map (f : Fg r A →* Fg r A) u = v * w ^ r) :
    ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) (ClassGroup.mk (Fg r A) 𝔞) =
      ClassGroup.mk (Fg r A) 𝔟 := by
  set R := 𝓞 (Fg r A)
  set F := Fg r A
  set eR : R ≃+* R := RingOfIntegers.mapRingEquiv f
  have hf_eq : IsFractionRing.ringEquivOfRingEquiv (K := F) (L := F) eR = f := by
    apply RingEquiv.toRingHom_injective
    apply IsLocalization.ringHom_ext R⁰
    ext y
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  rw [classGroup_mulEquiv_mk (K := F) (L := F) eR 𝔞]
  set φ := Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv F F eR).toMulEquiv
  have hφ_prin : φ (toPrincipalIdeal R F u) =
      toPrincipalIdeal R F (Units.map (f : F →* F) u) := by
    apply Units.ext
    simp only [φ, Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv,
      coe_toPrincipalIdeal, Units.coe_map]
    rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton, hf_eq]
    rfl
  have hpow_eq : (φ 𝔞) ^ r = (𝔟 * toPrincipalIdeal R F w) ^ r := by
    rw [← map_pow, h𝔞, hφ_prin, hw, map_mul, map_pow, mul_pow, h𝔟]
  have hunit_eq : φ 𝔞 = 𝔟 * toPrincipalIdeal R F w :=
    fractionalIdeal_units_pow_injective (NeZero.ne r) hpow_eq
  change ClassGroup.mk F (φ 𝔞) = ClassGroup.mk F 𝔟
  rw [hunit_eq, map_mul, ClassGroup.mk_toPrincipalIdeal, mul_one]

/-- **The class-group half of Lemma 8.4, for general `A : ℤ`.** In `F = ℚ(ζ_r, √A)`, if
`¬ClNonzeroStd r A ν`, then any `u ∈ Fˣ` whose class lies in `𝒬` (`inQStd`) and is a
`ν`-eigenvector for `galAut ζ hζ` has the class of a unit of `𝓞 F`. Neither `Odd ν` nor `A = A_r`
is needed for this half. -/
theorem G10c_classPart_gen {r : ℕ} [Fact r.Prime] [NeZero r] (A : ℤ)
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (ν : ℤ)
    (u : (Fg r A)ˣ) (hcl : ¬ClNonzeroStd r A ν)
    (hQ : inQStd r A (unitClass r u))
    (heig : ∀ x : (ZMod r)ˣ, unitClass r
        (Units.map ((galAut (A := A) ζ hζ x : Fg r A →+* Fg r A) : Fg r A →* Fg r A) u) =
      (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u) :
    ∃ ε : (𝓞 (Fg r A))ˣ, unitClass r u =
      unitClass r (Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε) := by
  obtain ⟨𝔞, h𝔞⟩ := exists_pow_eq_toPrincipalIdeal_of_inQStd hQ
  set c₀ : ClassGroup (𝓞 (Fg r A)) := ClassGroup.mk (Fg r A) 𝔞
  have hc₀_pow : c₀ ^ r = 1 := by
    rw [← map_pow, h𝔞, ClassGroup.mk_toPrincipalIdeal]
  -- Extract the norm condition for `u` itself: `N_{F/K}(u) = d ^ r` for some `d : Kg r`.
  obtain ⟨⟨u', c_norm, hu', hc_norm⟩, -⟩ := hQ
  obtain ⟨v_norm, hv_norm⟩ := exists_mul_pow_of_unitClass_eq hu'.symm
  set d_norm : Kg r := c_norm * Algebra.norm (Kg r) (v_norm : Fg r A)
  have hu_norm : Algebra.norm (Kg r) (u : Fg r A) = d_norm ^ r := by
    rw [hv_norm, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hc_norm, mul_pow]
  -- Show `c₀ = 1` by contradiction against `¬ClNonzeroStd r A ν`.
  have hc₀ : c₀ = 1 := by
    by_contra hc₀_ne
    refine hcl ⟨c₀, hc₀_ne, hc₀_pow, ?_⟩
    intro f k ζ' hζ' hfζ'
    obtain ⟨j, -, hj⟩ := hζ'.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have hfζ : f (AdjoinRoot.of (X ^ 2 - C (A : Kg r)) ζ) =
        AdjoinRoot.of (X ^ 2 - C (A : Kg r)) ζ ^ (k : ZMod r).val := by
      rw [← hj, map_pow, map_pow, hfζ', pow_right_comm]
    set e : ℕ := ((k ^ ν : (ZMod r)ˣ) : ZMod r).val
    let g : Fg r A ≃+* Fg r A := RingEquiv.ofBijective (galAut (A := A) ζ hζ k)
      (Algebra.IsAlgebraic.algHom_bijective (galAut (A := A) ζ hζ k).toRatAlgHom)
    have hg_apply : ∀ y : Fg r A, g y = galAut (A := A) ζ hζ k y := fun _ => rfl
    have h𝔞e : (𝔞 ^ e) ^ r = toPrincipalIdeal (𝓞 (Fg r A)) (Fg r A) (u ^ e) := by
      rw [pow_right_comm, h𝔞, map_pow]
    constructor
    · -- Case 1: `f (sqrtA) = sqrtA`, so `f = galAut ζ hζ k`.
      intro hs
      have hfg : (f : Fg r A →+* Fg r A) = galAut (A := A) ζ hζ k := by
        apply AdjoinRoot.ringHom_ext
        · apply ringHom_ext_Kg' hζ
          simp only [RingHom.comp_apply]
          rw [RingEquiv.coe_toRingHom, hfζ, galAut_of]
        · change f (sqrtA (Kg r) (A : Kg r)) = galAut (A := A) ζ hζ k (sqrtA (Kg r) (A : Kg r))
          rw [hs, galAut_sqrtA]
      have heig_f : unitClass r (Units.map (f : Fg r A →* Fg r A) u) = unitClass r (u ^ e) := by
        have hmap : Units.map (f : Fg r A →* Fg r A) u =
            Units.map ((galAut (A := A) ζ hζ k : Fg r A →+* Fg r A) : Fg r A →* Fg r A) u := by
          ext; exact congrArg (fun φ : Fg r A →+* Fg r A => φ (u : Fg r A)) hfg
        exact (congrArg (unitClass r) hmap).trans
          ((heig k).trans (unitClass_pow_eq_nsmul r u e).symm)
      obtain ⟨w, hw⟩ := exists_mul_pow_of_unitClass_eq heig_f
      have hmul := mulEquiv_mk_of_pow_eq f h𝔞 h𝔞e hw
      rwa [map_pow] at hmul
    · -- Case 2: `f (sqrtA) = -sqrtA`, so `τ = f.trans g.symm` is quadratic conjugation of `F / K`.
      intro hs
      let τ : Fg r A ≃+* Fg r A := f.trans g.symm
      have hgf : ∀ y : Fg r A, g (τ y) = f y := fun y => g.apply_symm_apply (f y)
      have hτK : ∀ c : Kg r, τ (AdjoinRoot.of (X ^ 2 - C (A : Kg r)) c) =
          AdjoinRoot.of (X ^ 2 - C (A : Kg r)) c := by
        have hhom : (τ : Fg r A →+* Fg r A).comp (AdjoinRoot.of (X ^ 2 - C (A : Kg r))) =
            AdjoinRoot.of (X ^ 2 - C (A : Kg r)) := by
          apply ringHom_ext_Kg' hζ
          simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
          apply g.injective
          rw [hgf, hfζ, hg_apply, galAut_of]
        exact fun c => congrArg (fun φ : Kg r →+* Fg r A => φ c) hhom
      have hτs : τ (sqrtA (Kg r) (A : Kg r)) = -sqrtA (Kg r) (A : Kg r) := by
        apply g.injective
        rw [hgf, hs, map_neg, hg_apply, galAut_sqrtA]
      have hnorm_τ : AdjoinRoot.of (X ^ 2 - C (A : Kg r)) (d_norm ^ r) =
          (u : Fg r A) * τ (u : Fg r A) := by
        rw [← hu_norm]
        exact algebraMap_norm_eq_mul_conj (A : Kg r) (τ : Fg r A →+* Fg r A) hτK hτs (u : Fg r A)
      have hd_ne : AdjoinRoot.of (X ^ 2 - C (A : Kg r)) d_norm ≠ 0 := by
        intro hd0
        have h0 : AdjoinRoot.of (X ^ 2 - C (A : Kg r)) (d_norm ^ r) = 0 := by
          rw [map_pow, hd0, zero_pow (NeZero.ne r)]
        rw [hnorm_τ] at h0
        exact mul_ne_zero u.ne_zero ((map_ne_zero τ).mpr u.ne_zero) h0
      let w_norm : (Fg r A)ˣ := Units.mk0 (AdjoinRoot.of (X ^ 2 - C (A : Kg r)) d_norm) hd_ne
      have hτu_eq : Units.map (τ : Fg r A →* Fg r A) u = u⁻¹ * w_norm ^ r := by
        apply Units.ext
        change τ (u : Fg r A) = ((u⁻¹ * w_norm ^ r : (Fg r A)ˣ) : Fg r A)
        rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hnorm_τ,
          Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ u.ne_zero]
      have hτu_cls : unitClass r (Units.map (τ : Fg r A →* Fg r A) u) = unitClass r (u⁻¹) := by
        rw [hτu_eq, unitClass_mul, unitClass_pow]
        exact add_zero (M := DescentTarget (Kg r) (A : Kg r) r) _
      have hf_eq_gτ : Units.map (f : Fg r A →* Fg r A) u =
          Units.map ((galAut (A := A) ζ hζ k : Fg r A →+* Fg r A) : Fg r A →* Fg r A)
            (Units.map (τ : Fg r A →* Fg r A) u) :=
        Units.ext (hgf (u : Fg r A)).symm
      have heig_f : unitClass r (Units.map (f : Fg r A →* Fg r A) u) = unitClass r ((u ^ e)⁻¹) := by
        rw [hf_eq_gτ, unitClass_map_congr _ hτu_cls, map_inv, unitClass_inv]
        exact (congrArg Neg.neg (heig k)).trans
          ((congrArg Neg.neg (unitClass_pow_eq_nsmul r u e).symm).trans (unitClass_inv r (u ^ e)).symm)
      obtain ⟨w, hw⟩ := exists_mul_pow_of_unitClass_eq heig_f
      have h𝔞e_inv : ((𝔞 ^ e)⁻¹) ^ r = toPrincipalIdeal (𝓞 (Fg r A)) (Fg r A) ((u ^ e)⁻¹) := by
        rw [inv_pow, h𝔞e, map_inv]
      have hmul := mulEquiv_mk_of_pow_eq f h𝔞 h𝔞e_inv hw
      rwa [map_inv, map_pow] at hmul
  -- From `c₀ = 1`, `𝔞 = (w)` for some `w ∈ Fˣ`, hence `u = ε * w ^ r` for some `ε ∈ Rˣ`.
  obtain ⟨w, hw⟩ := ClassGroup.mk_eq_one_iff_exists.mp hc₀
  have h1 : toPrincipalIdeal (𝓞 (Fg r A)) (Fg r A) (u * (w ^ r)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, hw, ← h𝔞, mul_inv_cancel]
  obtain ⟨ε, hε⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp h1
  refine ⟨ε, ?_⟩
  have hu_eq : u = Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε * w ^ r := by
    calc u = u * (w ^ r)⁻¹ * w ^ r := (inv_mul_cancel_right u (w ^ r)).symm
      _ = Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε * w ^ r := by
        rw [← hε]
        rfl
  rw [hu_eq, unitClass_mul, unitClass_pow]
  exact add_zero (M := DescentTarget (Kg r) (A : Kg r) r) _

end Helpers

section Main

open GenFermat.FiveFive

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

set_option linter.unusedVariables false in
open Polynomial GenFermat.OddHyperelliptic NumberField in
omit [Fact (Odd r)] in
/-- **G10c (kind T: the class-group half of Lemma 8.4, proved).** The statement
`G10c_classPart` of the bridge specification, word for word, with no extra hypothesis. -/
theorem G10c_classPart_proved (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (ν : ℤ)
    (u : (Fg r (Ar r))ˣ) (hν : Odd ν) (hcl : ¬ClNonzeroStd r (Ar r) ν)
    (hQ : inQStd r (Ar r) (unitClass r u))
    (heig : ∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := Ar r) ζ hζ x : Fg r (Ar r) →+* Fg r (Ar r)) :
        Fg r (Ar r) →* Fg r (Ar r)) u) = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u) :
    ∃ ε : (𝓞 (Fg r (Ar r)))ˣ, unitClass r u =
      unitClass r (Units.map (algebraMap (𝓞 (Fg r (Ar r))) (Fg r (Ar r))).toMonoidHom ε) :=
  G10c_classPart_gen (Ar r) ζ hζ ν u hcl hQ heig

/-- **G10 (kind T; matches `G10_units_odd` of the bridge specification word for word. -/
theorem G10_units_odd_proved (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.UnitsOdd :=
  G10_units_odd_of_classPart h7 hC2 (fun ζ hζ ν u hν hcl hQ heig =>
    G10c_classPart_proved h7 ζ hζ ν u hν hcl hQ heig) S a 𝔇 b

end Main

end GenFermat.Bridge

end
