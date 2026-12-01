/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeSetting
public import GenFermat.FiveFiveBridgeAnchor
public import GenFermat.FiveFiveBridgeKnown
public import GenFermat.FiveFiveKnownD6
public import GenFermat.FiveFiveKnownD789
public import GenFermat.FiveFiveKnownD12
public import GenFermat.FiveFiveStickelbergerA12
import Mathlib.Tactic

/-!
# Closure of G12 from narrowed Galois Leopoldt reflection

Every proof in this file is complete; `Known.LeopoldtReflectionZeroGalois` is a `def … : Prop`,
a published theorem entered as a named hypothesis.

* **Section 1 (Narrowed Galois `Known` and Galoisness of `ℚ(ζ_r, √A)`)**:
  - `Known.LeopoldtReflectionZeroGalois`: narrows `Known.LeopoldtReflectionZero`
    (`GenFermat/FiveFiveBridgeKnown.lean`) by adding `[IsGalois ℚ K]`, matching the standing hypothesis
    (0) of H.-W. Leopoldt, *Zur Struktur der `l`-Klassengruppe galoisscher Zahlkörper*, J. reine
    angew. Math. 199 (1958) 165–174, p. 165 (`doi:10.1515/crll.1958.199.165`).
  - `isGalois_Fg_leo`, `isGalois_Fg_G12`: self-contained proof that `Fg r A = ℚ(ζ_r, √A)` is Galois
    over `ℚ` whenever `X ^ 2 - A` is irreducible over `ℚ(ζ_r)`, by constructing all `2(r - 1)`
    `ℚ`-algebra automorphisms and comparing with `Module.finrank ℚ (Fg r A)`.
  - `not_clNonzeroStd_even_of_leopoldtGalois`, `heven_of_leopoldtGalois`: the even-`ν` reflection
    step `heven` of `G12_of_parts` from `Known.LeopoldtReflectionZeroGalois`.
* **Section 2 (Condition `(D)` and Stickelberger annihilation without `Known.MazurWilesUnit`)**:
  - `chi5Omega_inv`: `(chi5Omega r ν)⁻¹ = chi5Omega r (-ν)`.
  - `BernoulliUnitTest`: condition `(D)` (`‖B1 (chi5Omega r k)‖ = 1`
    for all odd `1 ≤ k ≤ r - 2`).
  - `bernoulliUnitTest_iff_forall_odd`: equivalence with `∀ ν : ℤ, Odd ν → ‖B1 (chi5Omega r ν)⁻¹‖ = 1`.
  - `not_clNonzeroStd_odd_of_bernoulliUnit`: eliminates `Known.MazurWilesUnit` via
    `not_clNonzeroStd_of_stickelberger` (`GenFermat/FiveFiveStickelbergerA12.lean`).
  - `bernoulliUnitTest_of_h5Reduced`, `bernoulliTest_of_h5Reduced`,
    `not_clNonzeroStd_odd_of_h5Reduced`: links `(C4)` and `(D)` under `H5Reduced`.
* **Section 3 (Unconditional proof of `H5Reduced` for all `2 ≤ n ≤ r - 1`)**:
  - `norm_bernoulli_le_one`: `r`-integrality of `bernoulli k` for `k ≤ r - 2` by strong induction
    from `sum_bernoulli`.
  - `H5Reduced_proved`, `H5Reduced_even`: unconditional proof of `H5Reduced r n` for every prime
    `r ≥ 7` and `2 ≤ n ≤ r - 1`, via Faulhaber's formula (`sum_range_pow`) and a CRT multiplier lift
    (`b = 2` at `n = r - 1`, cyclic generator of `(ZMod r)ˣ` lifted with `b ≡ 1 (mod 5)` for
    `n < r - 1`).
  - `KN_D3_proved`, `bernoulliTest_iff_bernoulliUnitTest`: unconditional Kummer/Voronoi congruence
    and unconditional equivalence `(C4) ↔ (D)` for every prime `r ≥ 7`.
* **Section 4 (Assembled `G12` theorems)**:
  - `G12_of_bernoulliUnit`: `G12` from `Known.LeopoldtReflectionZeroGalois` and `BernoulliUnitTest r`
    (condition `(D)`).
  - `G12_of_h5Reduced`: separate route from `Known.LeopoldtReflectionZeroGalois`, `(C4)`, and
    `H5Reduced`.
  - `G12_class_group_all_of_galoisKnown`: the bridge specification's `G12_class_group_all`
    word for word with only `(hLeo : Known.LeopoldtReflectionZeroGalois)` added.
-/

@[expose] public section

open Finset Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

namespace GenFermat.Bridge

/-! ## 1. Narrowed Galois `Known` and `IsGalois ℚ (Fg r A)` -/

namespace Known

/-- **Leopoldt's reflection inequality for Galois number fields, rank-zero abelian case**
(H.-W. Leopoldt, *Zur Struktur der `l`-Klassengruppe galoisscher Zahlkörper*, J. reine angew.
Math. 199 (1958) 165–174, `doi:10.1515/crll.1958.199.165`; standing hypotheses (0) on p. 165:
`ζ_l ∈ K`, `K` Galois over `ℚ`, `(K : ℚ) ≢ 0 mod l`; idempotent `1_Φ` on p. 166 (2); cyclotomic
character `ζ ^ σ = ζ ^ χ*(σ)` and mirror `Φ̄ = χ* Φ̂` on p. 167 (7), (8); primary unit classes `𝔈₀`
of rank `δ_Φ` on p. 169 (7); Satz 1 and p. 170: "Insbesondere ist demnach `e_Φ̄ ≥ e_Φ − δ_Φ̄`").

Narrows `Known.LeopoldtReflectionZero` (`GenFermat/FiveFiveBridgeKnown.lean`) by adding `[IsGalois ℚ K]`
so that `K ≃+* K` is `Gal(K/ℚ)` on a Galois extension over `ℚ`, matching the printed domain on
p. 165. -/
def LeopoldtReflectionZeroGalois : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    ¬ l ∣ Module.finrank ℚ K → ∀ ζ : K, IsPrimitiveRoot ζ l →
    (∀ f g : K ≃+* K, f * g = g * f) →
    ∀ ω Φ Φbar : (K ≃+* K) →* (ZMod l)ˣ, (∀ f, f ζ = ζ ^ ((ω f : (ZMod l)ˣ) : ZMod l).val) →
      (∀ f, Φbar f = ω f * (Φ f)⁻¹) →
      (∀ u : (𝓞 K)ˣ, (∀ f : K ≃+* K, ∃ v : (𝓞 K)ˣ,
          Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom u
            = u ^ ((Φbar f : (ZMod l)ˣ) : ZMod l).val * v ^ l) → ∃ w : (𝓞 K)ˣ, u = w ^ l) →
      (∀ c : ClassGroup (𝓞 K), c ^ l = 1 → (∀ f : K ≃+* K,
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
            = c ^ ((Φbar f : (ZMod l)ˣ) : ZMod l).val) → c = 1) →
      ∀ c : ClassGroup (𝓞 K), c ^ l = 1 → (∀ f : K ≃+* K,
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
            = c ^ ((Φ f : (ZMod l)ˣ) : ZMod l).val) → c = 1

end Known

/-- `Known.LeopoldtReflectionZeroGalois` is a weakening of `Known.LeopoldtReflectionZero`. -/
theorem leopoldtReflectionZeroGalois_of_unrestricted (h : Known.LeopoldtReflectionZero) :
    Known.LeopoldtReflectionZeroGalois :=
  fun K _ _ _ l _ => h K l

section GaloisFg

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r]

attribute [local instance] isCyclotomicExtension_Kg

/-- Self-contained proof that `Fg r A = ℚ(ζ_r, √A)` is Galois over `ℚ` whenever `X ^ 2 - A` is
irreducible over `Kg r = ℚ(ζ_r)`. Every pair `(x, s) ∈ (ZMod r)ˣ × Bool` defines an automorphism
acting on `ζ_r` by `x` and on `√A` by `±1`, so `#Aut_ℚ(Fg r A) = 2(r - 1) = [Fg r A : ℚ]`. -/
theorem isGalois_Fg_leo {A : ℤ} [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] : IsGalois ℚ (Fg r A) := by
  classical
  let ζ : Kg r := IsCyclotomicExtension.zeta r ℚ (Kg r)
  have hζ : IsPrimitiveRoot ζ r := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  have hs0 : sqrtA (Kg r) (A : Kg r) ≠ 0 := sqrtA_ne_zero (r := r) (A := A)
  have : CharZero (Fg r A) := charZero_of_injective_algebraMap (algebraMap ℚ (Fg r A)).injective
  have h20 : (2 : Fg r A) ≠ 0 := two_ne_zero
  let mkHom : (ZMod r)ˣ × Bool → (Fg r A →+* Fg r A) := fun ⟨x, s⟩ =>
    AdjoinRoot.lift ((AdjoinRoot.of (X ^ 2 - C (A : Kg r))).comp (galK ζ hζ x).toRingHom)
      ((if s then (1 : Fg r A) else -1) * sqrtA (Kg r) (A : Kg r)) (by
        have hsq : (if s then (1 : Fg r A) else -1) ^ 2 = 1 := by cases s <;> norm_num
        rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, hsq, one_mul, RingHom.comp_apply,
          show (galK ζ hζ x).toRingHom (A : Kg r) = (A : Kg r) from map_intCast _ _]
        exact sub_eq_zero.mpr (sqrtA_sq (Kg r) (A : Kg r)))
  let toGal : (ZMod r)ˣ × Bool → (Fg r A ≃ₐ[ℚ] Fg r A) := fun p =>
    AlgEquiv.ofRingEquiv
      (f := RingEquiv.ofBijective (mkHom p)
        (Algebra.IsAlgebraic.algHom_bijective (mkHom p).toRatAlgHom))
      (fun q => by simp [eq_ratCast])
  have htoGal_zeta : ∀ p : (ZMod r)ˣ × Bool,
      toGal p (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ (p.1 : ZMod r).val := by
    rintro ⟨x, s⟩
    change mkHom (x, s) (AdjoinRoot.of _ ζ) = _
    dsimp only [mkHom]
    rw [AdjoinRoot.lift_of, RingHom.comp_apply]
    change AdjoinRoot.of _ (galK ζ hζ x ζ) = _
    rw [galK_apply, map_pow]
  have htoGal_sqrt : ∀ p : (ZMod r)ˣ × Bool,
      toGal p (sqrtA (Kg r) (A : Kg r)) =
        (if p.2 then (1 : Fg r A) else -1) * sqrtA (Kg r) (A : Kg r) := by
    rintro ⟨x, s⟩
    change mkHom (x, s) (AdjoinRoot.root _) = _
    exact AdjoinRoot.lift_root _
  have hbij : Function.Bijective toGal := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ hfg
      have hz : toGal (x₁, s₁) (AdjoinRoot.of _ ζ) = toGal (x₂, s₂) (AdjoinRoot.of _ ζ) :=
        congrArg (fun φ : Fg r A ≃ₐ[ℚ] Fg r A => φ (AdjoinRoot.of _ ζ)) hfg
      rw [htoGal_zeta (x₁, s₁), htoGal_zeta (x₂, s₂)] at hz
      have hζF := isPrimitiveRoot_of_Fg (A := A) hζ
      have hx : x₁ = x₂ :=
        Units.ext (ZMod.val_injective _ (hζF.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hz))
      have hs : toGal (x₁, s₁) (sqrtA (Kg r) (A : Kg r)) =
          toGal (x₂, s₂) (sqrtA (Kg r) (A : Kg r)) :=
        congrArg (fun φ : Fg r A ≃ₐ[ℚ] Fg r A => φ (sqrtA (Kg r) (A : Kg r))) hfg
      rw [htoGal_sqrt (x₁, s₁), htoGal_sqrt (x₂, s₂)] at hs
      have hs_eq : s₁ = s₂ := by
        cases s₁ <;> cases s₂
        · rfl
        · exfalso; apply hs0
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          have : (2 : Fg r A) * sqrtA (Kg r) (A : Kg r) = 0 := by linear_combination -hs
          exact (mul_eq_zero.mp this).resolve_left h20
        · exfalso; apply hs0
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          have : (2 : Fg r A) * sqrtA (Kg r) (A : Kg r) = 0 := by linear_combination hs
          exact (mul_eq_zero.mp this).resolve_left h20
        · rfl
      exact Prod.ext hx hs_eq
    · intro g
      obtain ⟨x, hx⟩ := aut_zeta_pow g.toRingEquiv hζ
      rcases aut_sqrtA (r := r) (A := A) g.toRingEquiv with hs | hs
      · refine ⟨(x, true), AlgEquiv.ext fun z => ?_⟩
        have heq : (toGal (x, true) : Fg r A →+* Fg r A) = (g.toRingEquiv : Fg r A →+* Fg r A) :=
          ringHom_ext_Fg hζ ((htoGal_zeta (x, true)).trans hx.symm) (by
            change toGal (x, true) (sqrtA (Kg r) (A : Kg r)) =
              g.toRingEquiv (sqrtA (Kg r) (A : Kg r))
            rw [htoGal_sqrt (x, true)]
            simp [hs])
        exact congrArg (fun φ : Fg r A →+* Fg r A => φ z) heq
      · refine ⟨(x, false), AlgEquiv.ext fun z => ?_⟩
        have heq : (toGal (x, false) : Fg r A →+* Fg r A) = (g.toRingEquiv : Fg r A →+* Fg r A) :=
          ringHom_ext_Fg hζ ((htoGal_zeta (x, false)).trans hx.symm) (by
            change toGal (x, false) (sqrtA (Kg r) (A : Kg r)) =
              g.toRingEquiv (sqrtA (Kg r) (A : Kg r))
            rw [htoGal_sqrt (x, false)]
            simp [hs])
        exact congrArg (fun φ : Fg r A →+* Fg r A => φ z) heq
  let eGal : ((ZMod r)ˣ × Bool) ≃ (Fg r A ≃ₐ[ℚ] Fg r A) := Equiv.ofBijective toGal hbij
  have hcard : Nat.card (Fg r A ≃ₐ[ℚ] Fg r A) = 2 * (r - 1) := by
    rw [← Nat.card_congr eGal, Nat.card_eq_fintype_card, Fintype.card_prod,
      ZMod.card_units_eq_totient, Nat.totient_prime hr.out, Fintype.card_bool, mul_comm]
  have hfin : Module.finrank ℚ (Fg r A) = 2 * (r - 1) := by
    rw [← Module.finrank_mul_finrank ℚ (Kg r) (Fg r A), finrank_Kg, finrank_Fg]; ring
  exact IsGalois.of_card_aut_eq_finrank ℚ (Fg r A) (hcard.trans hfin.symm)

/-- Specialisation of `isGalois_Fg_leo` to `A = A_r`: `ℚ(ζ_r, √A_r)` is Galois over `ℚ`. -/
theorem isGalois_Fg_G12 [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] : IsGalois ℚ (Fg r (Ar r)) :=
  isGalois_Fg_leo

/-- **Even-`ν` reflection on `ClNonzeroStd` from `Known.LeopoldtReflectionZeroGalois`**: given
`r ≥ 3` prime, `A > 0` with `X ^ 2 - A` irreducible over `ℚ(ζ_r)`, and even `ν : ℤ`,
`¬ ClNonzeroStd r A (1 - ν)` implies `¬ ClNonzeroStd r A ν`. -/
theorem not_clNonzeroStd_even_of_leopoldtGalois (hLeo : Known.LeopoldtReflectionZeroGalois)
    (h3 : 3 ≤ r) {A : ℤ} (hA : 0 < A) [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] (ν : ℤ) (he : Even ν) (h1ν : ¬ClNonzeroStd r A (1 - ν)) :
    ¬ClNonzeroStd r A ν := by
  have : IsGalois ℚ (Fg r A) := isGalois_Fg_leo
  have h2 : r ≠ 2 := by omega
  have hdeg : ¬ r ∣ Module.finrank ℚ (Fg r A) := by
    have hfin : Module.finrank ℚ (Fg r A) = 2 * (r - 1) := by
      rw [← Module.finrank_mul_finrank ℚ (Kg r) (Fg r A), finrank_Kg, finrank_Fg]; ring
    rw [hfin]
    rintro ⟨m, hm⟩
    have hm2 : m < 2 := by
      by_contra h
      push Not at h
      have : r * 2 ≤ r * m := Nat.mul_le_mul_left r h
      omega
    interval_cases m <;> omega
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta r ℚ (Kg r)) r :=
    IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  set ζ := IsCyclotomicExtension.zeta r ℚ (Kg r)
  obtain ⟨ω, hω⟩ := KN_D5_zeta_hom (A := A) hζ
  obtain ⟨ε, hε⟩ := KN_D5_sign_hom (r := r) (A := A)
  set εr : (Fg r A ≃+* Fg r A) →* (ZMod r)ˣ :=
    (Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r)).comp ε
  let Φ : (Fg r A ≃+* Fg r A) →* (ZMod r)ˣ :=
    MonoidHom.mk' (fun f => εr f * ω f ^ ν) (fun f g => by
      rw [map_mul, map_mul, mul_zpow]
      exact mul_mul_mul_comm _ _ _ _)
  let Φbar : (Fg r A ≃+* Fg r A) →* (ZMod r)ˣ :=
    MonoidHom.mk' (fun f => εr f * ω f ^ (1 - ν)) (fun f g => by
      rw [map_mul, map_mul, mul_zpow]
      exact mul_mul_mul_comm _ _ _ _)
  have hεr_inv : ∀ f : Fg r A ≃+* Fg r A, (εr f)⁻¹ = εr f := by
    intro f
    simp only [εr, MonoidHom.comp_apply]
    rcases Int.units_eq_one_or (ε f) with h | h
    · rw [h, map_one, inv_one]
    · rw [h]
      have hm : Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r) (-1) = -1 :=
        Units.ext (by simp)
      rw [hm]
      exact Units.ext (by simp)
  have hmirror : ∀ f : Fg r A ≃+* Fg r A, Φbar f = ω f * (Φ f)⁻¹ := by
    intro f
    show εr f * ω f ^ (1 - ν) = ω f * (εr f * ω f ^ ν)⁻¹
    rw [mul_inv, hεr_inv f, ← zpow_neg, show (1 : ℤ) - ν = 1 + -ν by ring, zpow_add, zpow_one,
      mul_left_comm (ω f) (εr f) (ω f ^ (-ν))]
  have hU := KN_D6_leopoldt h3 hA hζ ω hω ε hε Φbar he (fun _ => rfl)
  have hCl_bar : ∀ c : ClassGroup (𝓞 (Fg r A)), c ^ r = 1 →
      (∀ f : Fg r A ≃+* Fg r A,
        ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
          = c ^ ((Φbar f : (ZMod r)ˣ) : ZMod r).val) → c = 1 := by
    intro c hcr hact
    by_contra hc1
    exact h1ν ((KN_D5_eigen hζ ω hω ε hε (1 - ν)).mpr ⟨c, hc1, hcr, hact⟩)
  have hCl := hLeo (Fg r A) r h2 hdeg (AdjoinRoot.of _ ζ) (isPrimitiveRoot_of_Fg hζ)
    KN_D5_comm ω Φ Φbar hω hmirror hU hCl_bar
  rw [KN_D5_eigen hζ ω hω ε hε ν]
  rintro ⟨c, hc1, hcr, hact⟩
  exact hc1 (hCl c hcr hact)

/-- **The hypothesis `heven` of `G12_of_parts` (`GenFermat/FiveFiveBridgeKnown.lean`), word for word**,
proved from the narrowed Galois hypothesis `Known.LeopoldtReflectionZeroGalois`. -/
theorem heven_of_leopoldtGalois (hLeo : Known.LeopoldtReflectionZeroGalois) (h3 : 3 ≤ r) :
    ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ν : ℤ), Even ν → ¬((r : ℤ) - 1 ∣ ν) →
        ¬ClNonzeroStd r (Ar r) (1 - ν) → ¬ClNonzeroStd r (Ar r) ν := by
  intro _ _ ν he _hd h1ν
  have hApos : 0 < Ar r := by unfold Ar; positivity
  exact not_clNonzeroStd_even_of_leopoldtGalois hLeo h3 hApos ν he h1ν

end GaloisFg

/-! ## 2. Condition `(D)` (`BernoulliUnitTest`) and Stickelberger annihilation -/

section ConditionD

/-- Since `χ₅` is quadratic (`χ₅² = 1` on units), the inverse of `chi5Omega r ν` is
`chi5Omega r (-ν)`. -/
theorem chi5Omega_inv {r : ℕ} [Fact r.Prime] [NeZero r] (ν : ℤ) :
    (chi5Omega r ν)⁻¹ = chi5Omega r (-ν) := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  refine MulChar.ext fun a => ?_
  have h1 : (chi5Omega r ν)⁻¹ (a : ZMod (5 * r)) * chi5Omega r ν (a : ZMod (5 * r)) = 1 := by
    have h := congrArg (fun f : DirichletCharacter ℤ_[r] (5 * r) => f (a : ZMod (5 * r)))
      (MulChar.inv_mul (chi5Omega r ν))
    simp only [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply_coe] at h
    exact h
  have h2 : chi5Omega r (-ν) (a : ZMod (5 * r)) * chi5Omega r ν (a : ZMod (5 * r)) = 1 := by
    rw [chi5Omega_apply_unit, chi5Omega_apply_unit]
    set k : (ZMod r)ˣ := ZMod.unitsMap (dvd_mul_left r 5) a
    have hchi_sq : (chi5 (a : ZMod (5 * r)).val : ℤ_[r]) *
        (chi5 (a : ZMod (5 * r)).val : ℤ_[r]) = 1 := by
      rcases chi5_unit a with h | h <;> rw [h] <;> norm_num
    have hω_mul : (teichmullerUnits r (k ^ (-ν)) : ℤ_[r]) *
        (teichmullerUnits r (k ^ ν) : ℤ_[r]) = 1 := by
      rw [← Units.val_mul, ← map_mul, zpow_neg, inv_mul_cancel, map_one, Units.val_one]
    linear_combination (teichmullerUnits r (k ^ (-ν)) : ℤ_[r]) *
      (teichmullerUnits r (k ^ ν) : ℤ_[r]) * hchi_sq + hω_mul
  have hne : chi5Omega r ν (a : ZMod (5 * r)) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- **Condition `(D)`**: for every odd `k` with
`1 ≤ k ≤ r - 2`, the generalised Bernoulli number `B_{1, χ₅ ω ^ k}` has `r`-adic norm `1`
(`v_r(B_{1, χ₅ ω ^ k}) = 0`). -/
def BernoulliUnitTest (r : ℕ) [Fact r.Prime] [NeZero r] : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ r - 2 → Odd k → ‖B1 (chi5Omega r (k : ℤ))‖ = 1

/-- Equivalence of `BernoulliUnitTest r` (condition `(D)` on `1 ≤ k ≤ r - 2`) with the unit
condition `‖B1 (chi5Omega r ν)⁻¹‖ = 1` for every odd `ν : ℤ` required by
`not_clNonzeroStd_of_stickelberger`. -/
theorem bernoulliUnitTest_iff_forall_odd {r : ℕ} [hr : Fact r.Prime] [NeZero r] (h3 : 3 ≤ r) :
    BernoulliUnitTest r ↔ ∀ ν : ℤ, Odd ν → ‖B1 (chi5Omega r ν)⁻¹‖ = 1 := by
  have hrodd : Odd r := hr.out.odd_of_ne_two (by omega)
  constructor
  · intro hD ν hν
    rw [chi5Omega_inv]
    set d : ℤ := ((r - 1 : ℕ) : ℤ) with hd_def
    have hd_pos : 0 < d := by omega
    set m : ℤ := (-ν) % d with hm_def
    have hm_nonneg : 0 ≤ m := Int.emod_nonneg _ (by omega)
    have hm_lt : m < d := Int.emod_lt_of_pos _ hd_pos
    have hdiv : m + d * ((-ν) / d) = -ν := Int.emod_add_mul_ediv (-ν) d
    have hm_odd : Odd m := by
      obtain ⟨kr, hkr⟩ := hrodd
      obtain ⟨kν, hkν⟩ := hν
      have hd2 : d = 2 * (kr : ℤ) := by rw [hd_def, hkr]; omega
      refine ⟨-kν - 1 - (kr : ℤ) * ((-ν) / d), ?_⟩
      linear_combination hdiv - ((-ν) / d) * hd2 - hkν
    set k : ℕ := m.toNat with hk_def
    have hkm : (k : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
    have hk_odd : Odd k := by
      obtain ⟨jm, hjm⟩ := hm_odd
      exact ⟨jm.toNat, by omega⟩
    have hk1 : 1 ≤ k := by
      obtain ⟨jm, hjm⟩ := hk_odd
      omega
    have hkr : k ≤ r - 2 := by omega
    have hcongr : d ∣ (-ν) - (k : ℤ) := ⟨(-ν) / d, by linarith⟩
    rw [chi5Omega_congr_mod hcongr]
    exact hD k hk1 hkr hk_odd
  · intro hall k _hk1 _hkr hk_odd
    have hneg_odd : Odd (-(k : ℤ)) := by
      obtain ⟨j, rfl⟩ := hk_odd
      exact ⟨-(j : ℤ) - 1, by push_cast; ring⟩
    have h := hall (-(k : ℤ)) hneg_odd
    rwa [chi5Omega_inv, neg_neg] at h

/-- **Odd-`ν` annihilation from Condition `(D)` (`BernoulliUnitTest r`) alone**, with no `Known`
hypothesis: combines `KN_D1`, `KN_D2`, `KN_D4`, and Tau Ceti's Stickelberger theorem
`not_clNonzeroStd_of_stickelberger` (`GenFermat/FiveFiveStickelbergerA12.lean`), eliminating
`Known.MazurWilesUnit`. -/
theorem not_clNonzeroStd_odd_of_bernoulliUnit {r : ℕ} [Fact r.Prime] [NeZero r]
    (h7 : 7 ≤ r) (hD : BernoulliUnitTest r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (ν : ℤ) (hν : Odd ν) :
    ¬ClNonzeroStd r (Ar r) ν := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  have : NeZero ((5 * r : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne (5 * r)⟩
  have hB : ‖B1 (chi5Omega r ν)⁻¹‖ = 1 :=
    (bernoulliUnitTest_iff_forall_odd (by omega)).mp hD ν hν
  obtain ⟨ξ, hξ, ι, ρ, hρ, hρζ, hρs⟩ := KN_D1 (r := r) h7
  exact not_clNonzeroStd_of_stickelberger h7 (CyclotomicField (5 * r) ℚ)
    ξ hξ ι ρ hρ hρζ hρs ν (chi5Omega r ν) (KN_D2_hprim_odd h7 hν) (KN_D2_hodd h7 hν)
    (KN_D2_hfac ν ρ hρζ hρs) (KN_D2_hχ ν) (KN_D2_hω h7 ν) hB (hdeg_of_KN_D4 (by omega))

/-- Under `H5Reduced` for even `2 ≤ n ≤ r - 1`, test `(C4)` (`BernoulliTest r`) implies condition
`(D)` (`BernoulliUnitTest r`). -/
theorem bernoulliUnitTest_of_h5Reduced {r : ℕ} [Fact r.Prime] [NeZero r] (h7 : 7 ≤ r)
    (hH5 : ∀ n, 2 ≤ n → n ≤ r - 1 → Even n → H5Reduced r n) (hC4 : BernoulliTest r) :
    BernoulliUnitTest r := by
  intro k hk1 hkr hk_odd
  set n : ℕ := k + 1
  have hn2 : 2 ≤ n := by omega
  have hnr : n ≤ r - 1 := by omega
  have hn_even : Even n := by
    obtain ⟨j, rfl⟩ := hk_odd
    exact ⟨j + 1, by ring⟩
  have hred : H5Reduced r n := hH5 n hn2 hnr hn_even
  have hc := KN_D3_of_reduced hn2 (chi5Omega r ((1 : ℤ) - n)) (KN_D2_hχ ((1 : ℤ) - n)) hred
  have hinv_eq : (chi5Omega r ((1 : ℤ) - n))⁻¹ = chi5Omega r (k : ℤ) := by
    rw [chi5Omega_inv]
    congr 1
    dsimp [n]
    omega
  rw [hinv_eq] at hc
  obtain ⟨_, _, _, _, hβ_le, -⟩ := hred
  have hnn : ¬r ∣ n := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnorm_n : ‖(n : ℚ_[r])‖ = 1 := norm_natCast_eq_one hnn
  have hBq_le : ‖(Bchi5 n : ℚ_[r])‖ ≤ 1 := by
    have : ‖((Bchi5 n / n : ℚ) : ℚ_[r])‖ = ‖(Bchi5 n : ℚ_[r])‖ := by
      rw [Rat.cast_div, Rat.cast_natCast, norm_div, hnorm_n, div_one]
    rwa [← this]
  have hBq_one : ‖(Bchi5 n : ℚ_[r])‖ = 1 :=
    norm_rat_eq_one_of_le_one_of_not_dvd_num hBq_le (hC4 n hn2 hnr hn_even)
  have hβ_one : ‖((Bchi5 n / n : ℚ) : ℚ_[r])‖ = 1 := by
    rw [Rat.cast_div, Rat.cast_natCast, norm_div, hBq_one, hnorm_n, div_one]
  set β := ((Bchi5 n / n : ℚ) : ℚ_[r])
  apply le_antisymm
  · calc ‖B1 (chi5Omega r (k : ℤ))‖ = ‖(B1 (chi5Omega r (k : ℤ)) - β) + β‖ := by
          rw [sub_add_cancel]
      _ ≤ max ‖B1 (chi5Omega r (k : ℤ)) - β‖ ‖β‖ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le hc.le hβ_one.le
  · by_contra hlt
    push Not at hlt
    have : ‖β‖ < 1 := calc
      ‖β‖ = ‖B1 (chi5Omega r (k : ℤ)) + -(B1 (chi5Omega r (k : ℤ)) - β)‖ := by ring_nf
      _ ≤ max ‖B1 (chi5Omega r (k : ℤ))‖ ‖-(B1 (chi5Omega r (k : ℤ)) - β)‖ :=
            Padic.nonarchimedean _ _
      _ < 1 := by rw [norm_neg]; exact max_lt hlt hc
    rw [hβ_one] at this
    exact lt_irrefl _ this

/-- Converse under `H5Reduced`: condition `(D)` (`BernoulliUnitTest r`) implies test `(C4)`
(`BernoulliTest r`). -/
theorem bernoulliTest_of_h5Reduced {r : ℕ} [hr : Fact r.Prime] [NeZero r] (_h7 : 7 ≤ r)
    (hH5 : ∀ n, 2 ≤ n → n ≤ r - 1 → Even n → H5Reduced r n) (hD : BernoulliUnitTest r) :
    BernoulliTest r := by
  intro n hn2 hnr hn_even hdvd
  set k : ℕ := n - 1
  have hk1 : 1 ≤ k := by omega
  have hkr : k ≤ r - 2 := by omega
  have hk_odd : Odd k := by
    obtain ⟨j, hj⟩ := hn_even
    have hj1 : 1 ≤ j := by omega
    exact ⟨j - 1, by omega⟩
  have hB1 : ‖B1 (chi5Omega r (k : ℤ))‖ = 1 := hD k hk1 hkr hk_odd
  have hred : H5Reduced r n := hH5 n hn2 hnr hn_even
  have hc := KN_D3_of_reduced hn2 (chi5Omega r ((1 : ℤ) - n)) (KN_D2_hχ ((1 : ℤ) - n)) hred
  have hinv_eq : (chi5Omega r ((1 : ℤ) - n))⁻¹ = chi5Omega r (k : ℤ) := by
    rw [chi5Omega_inv]
    congr 1
    dsimp [k]
    omega
  rw [hinv_eq] at hc
  have hnn : ¬r ∣ n := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnorm_n : ‖(n : ℚ_[r])‖ = 1 := norm_natCast_eq_one hnn
  -- From `hdvd : (r : ℤ) ∣ (Bchi5 n).num` and coprimality of `num` and `den`, `‖Bchi5 n‖ < 1`
  set q : ℚ := Bchi5 n
  have hden_ndvd : ¬r ∣ q.den := by
    intro hden
    have hnum_nat : r ∣ q.num.natAbs := Int.natCast_dvd.mp hdvd
    have hgcd : r ∣ q.num.natAbs.gcd q.den := Nat.dvd_gcd hnum_nat hden
    rw [q.reduced] at hgcd
    have := Nat.le_of_dvd one_pos hgcd
    exact absurd this (not_le.mpr hr.out.one_lt)
  have hden_norm : ‖(q.den : ℚ_[r])‖ = 1 := norm_natCast_eq_one hden_ndvd
  have hnum_lt : ‖(q.num : ℚ_[r])‖ < 1 := by
    have hz : PadicInt.toZMod (q.num : ℤ_[r]) = 0 := by
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    have hlt := norm_lt_one_of_toZMod_eq_zero hz
    rwa [PadicInt.norm_def, PadicInt.coe_intCast] at hlt
  have hq_lt : ‖(q : ℚ_[r])‖ < 1 := by
    rw [Rat.cast_def, norm_div, hden_norm, div_one]
    exact hnum_lt
  have hβ_lt : ‖((Bchi5 n / n : ℚ) : ℚ_[r])‖ < 1 := by
    rw [Rat.cast_div, Rat.cast_natCast, norm_div, hnorm_n, div_one]
    exact hq_lt
  have hB_lt : ‖B1 (chi5Omega r (k : ℤ))‖ < 1 := calc
    ‖B1 (chi5Omega r (k : ℤ))‖
        = ‖(B1 (chi5Omega r (k : ℤ)) - ((Bchi5 n / n : ℚ) : ℚ_[r])) +
            ((Bchi5 n / n : ℚ) : ℚ_[r])‖ := by rw [sub_add_cancel]
    _ ≤ max ‖B1 (chi5Omega r (k : ℤ)) - ((Bchi5 n / n : ℚ) : ℚ_[r])‖
            ‖((Bchi5 n / n : ℚ) : ℚ_[r])‖ := Padic.nonarchimedean _ _
    _ < 1 := max_lt hc hβ_lt
  rw [hB1] at hB_lt
  exact lt_irrefl 1 hB_lt

/-- **Odd-`ν` annihilation from `(C4)` (`BernoulliTest r`) and `H5Reduced`**, with no `Known`
hypothesis (`Known.MazurWilesUnit` eliminated via Stickelberger). -/
theorem not_clNonzeroStd_odd_of_h5Reduced {r : ℕ} [Fact r.Prime] [NeZero r]
    (h7 : 7 ≤ r) (hC4 : BernoulliTest r)
    (hH5 : ∀ n, 2 ≤ n → n ≤ r - 1 → Even n → H5Reduced r n)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (ν : ℤ) (hν : Odd ν) :
    ¬ClNonzeroStd r (Ar r) ν :=
  not_clNonzeroStd_odd_of_bernoulliUnit h7 (bernoulliUnitTest_of_h5Reduced h7 hH5 hC4) ν hν

end ConditionD

/-! ## 3. Unconditional proof of `H5Reduced` for all `2 ≤ n ≤ r - 1` -/

section H5Proof

/-- Non-archimedean bound on a finite sum in `ℚ_[r]`. -/
private theorem padic_norm_sum_le {r : ℕ} [Fact r.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ_[r]) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hC]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Every integer cast to `ℚ_[r]` has norm at most `1`. -/
private theorem norm_intCast_le_one {r : ℕ} [Fact r.Prime] (z : ℤ) : ‖(z : ℚ_[r])‖ ≤ 1 := by
  rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]
  exact PadicInt.norm_le_one _

/-- Every natural number cast to `ℚ_[r]` has norm at most `1`. -/
private theorem norm_natCast_le_one {r : ℕ} [Fact r.Prime] (m : ℕ) : ‖(m : ℚ_[r])‖ ≤ 1 := by
  rw [← PadicInt.coe_natCast, ← PadicInt.norm_def]
  exact PadicInt.norm_le_one _

/-- **Elementary `r`-integrality of Bernoulli numbers below `r - 1`**: for every prime `r` and
`k ≤ r - 2`, `‖(_root_.bernoulli k : ℚ_[r])‖ ≤ 1`, proved by strong induction on `k` from
`sum_bernoulli` since `k + 1 < r` is invertible in `ℤ_[r]`. -/
theorem norm_bernoulli_le_one {r : ℕ} [hr : Fact r.Prime] {k : ℕ} (hk : k ≤ r - 2) :
    ‖(_root_.bernoulli k : ℚ_[r])‖ ≤ 1 := by
  revert hk
  refine Nat.strong_induction_on k fun k ih hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hk1_ne : k + 1 ≠ 1 := by omega
    have hsum := _root_.sum_bernoulli (k + 1)
    rw [ite_eq_right hk1_ne, Finset.sum_range_succ, Nat.choose_succ_self_right] at hsum
    have hrek : ((k + 1 : ℕ) : ℚ) * _root_.bernoulli k =
        -∑ j ∈ range k, ((k + 1).choose j : ℚ) * _root_.bernoulli j := by
      push_cast at hsum ⊢
      linarith
    have hrek_p := congrArg (fun q : ℚ => (q : ℚ_[r])) hrek
    push_cast at hrek_p
    have hndvd : ¬r ∣ k + 1 := fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      have := hr.out.two_le
      omega
    have hk1_norm : ‖((k + 1 : ℕ) : ℚ_[r])‖ = 1 := norm_natCast_eq_one hndvd
    have hlhs : ‖(((k : ℚ_[r]) + 1) * (_root_.bernoulli k : ℚ_[r]))‖ =
        ‖(_root_.bernoulli k : ℚ_[r])‖ := by
      have hcast : ((k : ℚ_[r]) + 1) = ((k + 1 : ℕ) : ℚ_[r]) := by push_cast; rfl
      rw [hcast, norm_mul, hk1_norm, one_mul]
    rw [← hlhs, hrek_p, norm_neg]
    refine padic_norm_sum_le (range k) _ zero_le_one fun j hj => ?_
    rw [mem_range] at hj
    rw [norm_mul]
    calc ‖(((k + 1).choose j : ℕ) : ℚ_[r])‖ * ‖(_root_.bernoulli j : ℚ_[r])‖
        ≤ 1 * 1 := mul_le_mul (norm_natCast_le_one _)
            (ih j hj (by omega)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **Faulhaber congruence modulo `r ^ 2`**: for `p ≤ r - 3` (`p + 1 < r`),
`∑_{m < r} m ^ p - r · B_p` has `r`-adic norm at most `‖r‖ ^ 2`. -/
theorem sum_range_pow_sub_bernoulli_norm_le {r : ℕ} [hr : Fact r.Prime] {p : ℕ}
    (hp : p ≤ r - 3) :
    ‖(((∑ m ∈ range r, (m : ℚ) ^ p) - (r : ℚ) * _root_.bernoulli p : ℚ) : ℚ_[r])‖ ≤
      ‖(r : ℚ_[r])‖ ^ 2 := by
  have hp1_ne_q : ((p : ℚ) + 1) ≠ 0 := by positivity
  have htop : _root_.bernoulli p * ((p + 1).choose p : ℚ) * (r : ℚ) ^ (p + 1 - p) / (p + 1) =
      (r : ℚ) * _root_.bernoulli p := by
    rw [Nat.choose_succ_self_right, show p + 1 - p = 1 by omega, pow_one]
    push_cast
    field_simp
  have hfaul : (∑ m ∈ range r, (m : ℚ) ^ p) - (r : ℚ) * _root_.bernoulli p =
      ∑ i ∈ range p, _root_.bernoulli i * ((p + 1).choose i : ℚ) *
        (r : ℚ) ^ (p + 1 - i) / (p + 1) := by
    rw [sum_range_pow r p, Finset.sum_range_succ, htop, add_sub_cancel_right]
  rw [hfaul]
  push_cast
  have hndvd : ¬r ∣ p + 1 := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    have := hr.out.two_le
    omega
  have hp1_norm : ‖((p : ℚ_[r]) + 1)‖ = 1 := by
    have hcast : ((p : ℚ_[r]) + 1) = ((p + 1 : ℕ) : ℚ_[r]) := by push_cast; rfl
    rw [hcast]
    exact norm_natCast_eq_one hndvd
  refine padic_norm_sum_le (range p) _ (sq_nonneg _) fun i hi => ?_
  rw [mem_range] at hi
  rw [norm_div, hp1_norm, div_one, norm_mul, norm_mul, norm_pow]
  have hbi : ‖(_root_.bernoulli i : ℚ_[r])‖ ≤ 1 := norm_bernoulli_le_one (by omega)
  have hch : ‖(((p + 1).choose i : ℕ) : ℚ_[r])‖ ≤ 1 := norm_natCast_le_one _
  have hr_le : ‖(r : ℚ_[r])‖ ≤ 1 := norm_natCast_le_one r
  have hpow : ‖(r : ℚ_[r])‖ ^ (p + 1 - i) ≤ ‖(r : ℚ_[r])‖ ^ 2 := by
    have hexp : p + 1 - i = 2 + (p - 1 - i) := by omega
    rw [hexp, pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hr_le)
  calc ‖(_root_.bernoulli i : ℚ_[r])‖ * ‖(((p + 1).choose i : ℕ) : ℚ_[r])‖ *
        ‖(r : ℚ_[r])‖ ^ (p + 1 - i)
      ≤ 1 * 1 * ‖(r : ℚ_[r])‖ ^ 2 := by gcongr
    _ = ‖(r : ℚ_[r])‖ ^ 2 := by ring

/-- `∑_{u < 5} χ₅(u) u ^ s = chiPowSum s` for every `s : ℕ` (including `s = 0`). -/
private theorem sum_range_five_chi5_pow (s : ℕ) :
    ∑ u ∈ range 5, (chi5 u : ℚ) * (u : ℚ) ^ s = (chiPowSum s : ℚ) := by
  simp only [sum_range_succ, sum_range_zero, chiPowSum]
  have h0 : chi5 0 = 0 := by decide
  have h1 : chi5 1 = 1 := by decide
  have h2 : chi5 2 = -1 := by decide
  have h3 : chi5 3 = -1 := by decide
  have h4 : chi5 4 = 1 := by decide
  rw [h0, h1, h2, h3, h4]
  push_cast
  ring

/-- Splitting `∑_{j < 5 r} χ₅(j) j ^ n` by `j = 5 m + u` and expanding `(u + 5 m) ^ n`. -/
private theorem sum_chi5_pow_eq_sum_faulhaber (r n : ℕ) :
    ((∑ j ∈ range (5 * r), chi5 j * (j : ℤ) ^ n : ℤ) : ℚ) =
      ∑ s ∈ range (n + 1), (n.choose s : ℚ) * 5 ^ (n - s) * (chiPowSum s : ℚ) *
        (∑ m ∈ range r, (m : ℚ) ^ (n - s)) := by
  have hsplit : ∑ j ∈ range (5 * r), (chi5 j : ℚ) * (j : ℚ) ^ n =
      ∑ m ∈ range r, ∑ u ∈ range 5, (chi5 (5 * m + u) : ℚ) * ((5 * m + u : ℕ) : ℚ) ^ n := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h5 : 5 * (r + 1) = 5 * r + 5 := by ring
      rw [h5, sum_range_add, ih, sum_range_succ _ r]
  push_cast
  rw [hsplit]
  have hinner : ∀ m : ℕ, ∑ u ∈ range 5, (chi5 (5 * m + u) : ℚ) * ((5 * m + u : ℕ) : ℚ) ^ n =
      ∑ s ∈ range (n + 1), (n.choose s : ℚ) * 5 ^ (n - s) * (chiPowSum s : ℚ) *
        (m : ℚ) ^ (n - s) := by
    intro m
    have hstep : ∀ u ∈ range 5,
        (chi5 (5 * m + u) : ℚ) * ((5 * m + u : ℕ) : ℚ) ^ n =
          ∑ s ∈ range (n + 1), (chi5 u : ℚ) * (u : ℚ) ^ s *
            ((n.choose s : ℚ) * 5 ^ (n - s) * (m : ℚ) ^ (n - s)) := by
      intro u _
      rw [chi5_five_mul_add]
      have hcast : ((5 * m + u : ℕ) : ℚ) = (u : ℚ) + 5 * (m : ℚ) := by push_cast; ring
      rw [hcast, add_pow, Finset.mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_pow]
      ring
    rw [sum_congr rfl hstep, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul, sum_range_five_chi5_pow]
    ring
  simp_rw [hinner]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum]

/-- **Congruence between `∑_{j < 5 r} χ₅(j) j ^ n` and `5 r B_{n, χ₅}` modulo `r ^ 2`**:
for `r ≥ 7` prime and `2 ≤ n ≤ r - 1`, their difference in `ℚ_[r]` has norm at most `‖r‖ ^ 2`. -/
theorem sum_chi5_pow_sub_Bchi5_norm_le {r : ℕ} [Fact r.Prime] (_h7 : 7 ≤ r) {n : ℕ}
    (_hn2 : 2 ≤ n) (hnr : n ≤ r - 1) :
    ‖((((∑ j ∈ range (5 * r), chi5 j * (j : ℤ) ^ n : ℤ) : ℚ) -
        (5 : ℚ) * (r : ℚ) * Bchi5 n : ℚ) : ℚ_[r])‖ ≤ ‖(r : ℚ_[r])‖ ^ 2 := by
  have hB : (5 : ℚ) * (r : ℚ) * Bchi5 n =
      ∑ s ∈ range (n + 1), (n.choose s : ℚ) * 5 ^ (n - s) * (chiPowSum s : ℚ) *
        ((r : ℚ) * _root_.bernoulli (n - s)) := by
    rw [← bchi5With_eq (fun k _ => rfl : ∀ k ≤ n, _root_.bernoulli k = _root_.bernoulli k)]
    unfold bchi5With
    rw [sumTo_eq]
    have hmul5 : (5 : ℚ) * (r : ℚ) *
        ((∑ s ∈ range (n + 1),
          (n.choose s : ℚ) * _root_.bernoulli (n - s) * 5 ^ (n - s) * (chiPowSum s : ℚ)) / 5) =
        (r : ℚ) * ∑ s ∈ range (n + 1),
          (n.choose s : ℚ) * _root_.bernoulli (n - s) * 5 ^ (n - s) * (chiPowSum s : ℚ) := by ring
    rw [hmul5, Finset.mul_sum]
    refine sum_congr rfl fun s _ => by ring
  rw [sum_chi5_pow_eq_sum_faulhaber, hB, ← Finset.sum_sub_distrib]
  push_cast
  refine padic_norm_sum_le (range (n + 1)) _ (sq_nonneg _) fun s hs => ?_
  rw [mem_range] at hs
  by_cases hs2 : s < 2
  · interval_cases s
    · have hc0 : chiPowSum 0 = 0 := by decide
      simp [hc0]
    · have hc1 : chiPowSum 1 = 0 := by decide
      simp [hc1]
  · have hdiff :
        ((n.choose s : ℚ_[r]) * 5 ^ (n - s) * (chiPowSum s : ℚ_[r]) *
            ∑ m ∈ range r, (m : ℚ_[r]) ^ (n - s) -
          (n.choose s : ℚ_[r]) * 5 ^ (n - s) * (chiPowSum s : ℚ_[r]) *
            ((r : ℚ_[r]) * (_root_.bernoulli (n - s) : ℚ_[r]))) =
        ((n.choose s : ℚ_[r]) * 5 ^ (n - s) * (chiPowSum s : ℚ_[r])) *
          ((((∑ m ∈ range r, (m : ℚ) ^ (n - s)) -
            (r : ℚ) * _root_.bernoulli (n - s) : ℚ) : ℚ_[r])) := by
      push_cast
      ring
    rw [hdiff, norm_mul]
    have hcoeff : ‖(n.choose s : ℚ_[r]) * 5 ^ (n - s) * (chiPowSum s : ℚ_[r])‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_pow]
      have h1 : ‖(n.choose s : ℚ_[r])‖ ≤ 1 := norm_natCast_le_one _
      have h2 : ‖(5 : ℚ_[r])‖ ^ (n - s) ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_natCast_le_one 5)
      have h3 : ‖(chiPowSum s : ℚ_[r])‖ ≤ 1 := norm_intCast_le_one _
      calc ‖(n.choose s : ℚ_[r])‖ * ‖(5 : ℚ_[r])‖ ^ (n - s) * ‖(chiPowSum s : ℚ_[r])‖
          ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    have hrem := sum_range_pow_sub_bernoulli_norm_le (r := r) (p := n - s) (by omega)
    calc ‖(n.choose s : ℚ_[r]) * 5 ^ (n - s) * (chiPowSum s : ℚ_[r])‖ *
          ‖(((∑ m ∈ range r, (m : ℚ) ^ (n - s)) -
            (r : ℚ) * _root_.bernoulli (n - s) : ℚ) : ℚ_[r])‖
        ≤ 1 * ‖(r : ℚ_[r])‖ ^ 2 := mul_le_mul hcoeff hrem (norm_nonneg _) zero_le_one
      _ = ‖(r : ℚ_[r])‖ ^ 2 := one_mul _

/-- **`r`-integrality of `B_{n, χ₅} / n`** for every prime `r ≥ 7` and `2 ≤ n ≤ r - 1`. -/
theorem norm_Bchi5_div_le_one {r : ℕ} [Fact r.Prime] (h7 : 7 ≤ r) {n : ℕ} (hn2 : 2 ≤ n)
    (hnr : n ≤ r - 1) :
    ‖((Bchi5 n / n : ℚ) : ℚ_[r])‖ ≤ 1 := by
  have h5 : ¬r ∣ 5 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hn : ¬r ∣ n := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnorm5 : ‖(5 : ℚ_[r])‖ = 1 := norm_natCast_eq_one h5
  have hnorm_n : ‖(n : ℚ_[r])‖ = 1 := norm_natCast_eq_one hn
  rw [← bchi5With_eq (fun k _ => rfl : ∀ k ≤ n, _root_.bernoulli k = _root_.bernoulli k)]
  unfold bchi5With
  rw [sumTo_eq]
  push_cast
  rw [norm_div, norm_div, hnorm5, hnorm_n, div_one, div_one]
  refine padic_norm_sum_le (range (n + 1)) _ zero_le_one fun s hs => ?_
  rw [mem_range] at hs
  by_cases hs2 : s < 2
  · interval_cases s
    · have hc0 : chiPowSum 0 = 0 := by decide
      simp [hc0]
    · have hc1 : chiPowSum 1 = 0 := by decide
      simp [hc1]
  · rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have h1 : ‖(n.choose s : ℚ_[r])‖ ≤ 1 := norm_natCast_le_one _
    have h2 : ‖(_root_.bernoulli (n - s) : ℚ_[r])‖ ≤ 1 := norm_bernoulli_le_one (by omega)
    have h3 : ‖(5 : ℚ_[r])‖ ^ (n - s) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_natCast_le_one 5)
    have h4 : ‖(chiPowSum s : ℚ_[r])‖ ≤ 1 := norm_intCast_le_one _
    calc ‖(n.choose s : ℚ_[r])‖ * ‖(_root_.bernoulli (n - s) : ℚ_[r])‖ *
          ‖(5 : ℚ_[r])‖ ^ (n - s) * ‖(chiPowSum s : ℚ_[r])‖
        ≤ 1 * 1 * 1 * 1 := by gcongr
      _ = 1 := by ring

/--Multiplicativity of `chi5` on all natural numbers. -/
private theorem chi5_mul (a b : ℕ) : chi5 (a * b) = chi5 a * chi5 b := by
  rw [chi5_mod5 (a * b), Nat.mul_mod, chi5_mod5 a, chi5_mod5 b]
  have ha : a % 5 < 5 := Nat.mod_lt a (by norm_num)
  have hb : b % 5 < 5 := Nat.mod_lt b (by norm_num)
  set x := a % 5
  set y := b % 5
  interval_cases x <;> interval_cases y <;> decide

/-- First-order binomial divisibility: `y ^ 2 ∣ (x + y) ^ n - x ^ n - n * x ^ (n - 1) * y` in `ℤ`
for every `n : ℕ`. -/
private theorem sq_dvd_add_pow_sub (x y : ℤ) : ∀ n : ℕ,
    y ^ 2 ∣ (x + y) ^ n - x ^ n - (n : ℤ) * x ^ (n - 1) * y
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    obtain ⟨c, hc⟩ := sq_dvd_add_pow_sub x y (n + 1)
    refine ⟨((n + 1 : ℕ) : ℤ) * x ^ n + c * (x + y), ?_⟩
    show (x + y) ^ (n + 2) - x ^ (n + 2) - ((n + 2 : ℕ) : ℤ) * x ^ (n + 1) * y = _
    push_cast at hc ⊢
    linear_combination (x + y) * hc

/-- Zeroth-order binomial divisibility: `y ∣ (x + y) ^ k - x ^ k` in `ℤ`. -/
private theorem dvd_add_pow_sub (x y : ℤ) (k : ℕ) : y ∣ (x + y) ^ k - x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨x * c + (x + y) ^ k, ?_⟩
    linear_combination x * hc

/-- **Integer multiplier congruence modulo `(5 r) ^ 2` (hence modulo `r ^ 2`)**: for `n : ℕ` and
`b` coprime to `5 r`,
`(r : ℤ) ^ 2 ∣ (χ₅(b) b ^ n - 1) ∑_{j < 5 r} χ₅(j) j ^ n - 5 r n χ₅(b) b ^ (n - 1) H5Eint r n b`. -/
theorem sq_dvd_mul_sum_chi5_pow_sub_H5Eint {r n b : ℕ} [NeZero r]
    (hcop : Nat.Coprime b (5 * r)) :
    (r : ℤ) ^ 2 ∣
      (chi5 b * (b : ℤ) ^ n - 1) * (∑ j ∈ range (5 * r), chi5 j * (j : ℤ) ^ n) -
        5 * (r : ℤ) * (n : ℤ) * chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  set N : ℕ := 5 * r with hN_def
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime b hcop
  -- 1. Permutation of `range N` by `i ↦ b * i % N`
  have hperm_sum : ∑ i ∈ range N, chi5 (b * i % N) * ((b * i % N : ℕ) : ℤ) ^ n =
      ∑ j ∈ range N, chi5 j * (j : ℤ) ^ n := by
    rw [← sum_zmod_val (N := N) (fun j => chi5 j * (j : ℤ) ^ n)]
    have hbij := Equiv.sum_comp (Units.mulLeft u) (fun a : ZMod N => chi5 a.val * (a.val : ℤ) ^ n)
    rw [← hbij, ← sum_zmod_val (N := N) (fun i => chi5 (b * i % N) * ((b * i % N : ℕ) : ℤ) ^ n)]
    refine sum_congr rfl fun a _ => ?_
    have hval : (Units.mulLeft u a).val = b * a.val % N := by
      rw [Units.mulLeft_apply, ZMod.coe_unitOfCoprime, ZMod.val_mul, ZMod.val_natCast,
        Nat.mod_mul_mod]
    rw [hval]
  -- 3. `chi5 (b * i % N) = chi5 b * chi5 i`
  have hchi_rem : ∀ i : ℕ, chi5 (b * i % N) = chi5 b * chi5 i := by
    intro i
    have hmod5 : (b * i % (5 * r)) % 5 = (b * i) % 5 := by
      have hdiv := Nat.mod_add_div (b * i) (5 * r)
      have h5 : (b * i % (5 * r) + 5 * (r * (b * i / (5 * r)))) % 5 = (b * i) % 5 := by
        have hrew : 5 * (r * (b * i / (5 * r))) = 5 * r * (b * i / (5 * r)) := by ring
        rw [hrew, hdiv]
      rwa [Nat.add_mul_mod_self_left] at h5
    rw [chi5_mod5 (b * i % N), hN_def, hmod5, ← chi5_mod5 (b * i), chi5_mul]
  -- 4. Termwise divisibility by `(r : ℤ) ^ 2`
  have hrew :
      (chi5 b * (b : ℤ) ^ n - 1) * (∑ j ∈ range N, chi5 j * (j : ℤ) ^ n) -
        5 * (r : ℤ) * (n : ℤ) * chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b =
      ∑ i ∈ range N, chi5 b * chi5 i *
        (((b * i : ℕ) : ℤ) ^ n - ((b * i % N : ℕ) : ℤ) ^ n -
          (N : ℤ) * (n : ℤ) * ((b * i : ℕ) : ℤ) ^ (n - 1) * ((b * i / N : ℕ) : ℤ)) := by
    have h1 : chi5 b * (b : ℤ) ^ n * (∑ i ∈ range N, chi5 i * (i : ℤ) ^ n) =
        ∑ i ∈ range N, chi5 b * chi5 i * ((b * i : ℕ) : ℤ) ^ n := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring
    have h2 : ∑ j ∈ range N, chi5 j * (j : ℤ) ^ n =
        ∑ i ∈ range N, chi5 b * chi5 i * ((b * i % N : ℕ) : ℤ) ^ n := by
      rw [← hperm_sum]
      refine sum_congr rfl fun i _ => by rw [hchi_rem i]
    have h3 : 5 * (r : ℤ) * (n : ℤ) * chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b =
        ∑ i ∈ range N, chi5 b * chi5 i *
          ((N : ℤ) * (n : ℤ) * ((b * i : ℕ) : ℤ) ^ (n - 1) * ((b * i / N : ℕ) : ℤ)) := by
      unfold H5Eint
      rw [mul_sum]
      dsimp [N]
      refine sum_congr rfl fun i _ => ?_
      ring
    have hsub1 : (chi5 b * (b : ℤ) ^ n - 1) * (∑ j ∈ range N, chi5 j * (j : ℤ) ^ n) =
        chi5 b * (b : ℤ) ^ n * (∑ i ∈ range N, chi5 i * (i : ℤ) ^ n) -
          ∑ j ∈ range N, chi5 j * (j : ℤ) ^ n := by ring
    rw [hsub1, h1, h2, h3, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => by ring
  rw [hrew]
  refine Finset.dvd_sum fun i _ => ?_
  apply dvd_mul_of_dvd_right
  set mi : ℤ := ((b * i % N : ℕ) : ℤ)
  set qi : ℤ := ((b * i / N : ℕ) : ℤ)
  have hbi_eq : ((b * i : ℕ) : ℤ) = mi + (N : ℤ) * qi := by
    have := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (b * i) N)
    push_cast at this
    exact this.symm
  rw [hbi_eq]
  have hr2_N2 : (r : ℤ) ^ 2 ∣ (N : ℤ) ^ 2 := ⟨25, by rw [hN_def]; push_cast; ring⟩
  have hr2_y2 : (r : ℤ) ^ 2 ∣ ((N : ℤ) * qi) ^ 2 :=
    dvd_trans hr2_N2 ⟨qi ^ 2, by ring⟩
  have hdvd1 : (r : ℤ) ^ 2 ∣
      (mi + (N : ℤ) * qi) ^ n - mi ^ n - (n : ℤ) * mi ^ (n - 1) * ((N : ℤ) * qi) :=
    dvd_trans hr2_y2 (sq_dvd_add_pow_sub mi ((N : ℤ) * qi) n)
  obtain ⟨d, hd⟩ := dvd_add_pow_sub mi ((N : ℤ) * qi) (n - 1)
  have hdvd2 : (r : ℤ) ^ 2 ∣
      (N : ℤ) * (n : ℤ) * ((mi + (N : ℤ) * qi) ^ (n - 1) - mi ^ (n - 1)) * qi := by
    rw [hd]
    refine ⟨25 * (n : ℤ) * d * qi ^ 2, ?_⟩
    rw [hN_def]
    push_cast
    ring
  have hcomb := dvd_sub hdvd1 hdvd2
  convert hcomb using 1
  ring

/-- **Choice of the multiplier `b` for `H5Reduced`**: at `n = r - 1` take `b = 2` (`χ₅(2) = -1` and
`2 ^ (r - 1) ≡ 1 (mod r)`); at `2 ≤ n < r - 1` take a generator `g` of `(ZMod r)ˣ` lifted via
`crtUnit` with `b ≡ 1 (mod 5)` (`χ₅(b) = 1` and `b ^ n ≡ g ^ n ≠ 1 (mod r)`). -/
theorem exists_multiplier_H5 {r : ℕ} [hr : Fact r.Prime] [NeZero r] (h7 : 7 ≤ r) {n : ℕ}
    (hn2 : 2 ≤ n) (hnr : n ≤ r - 1) :
    ∃ b : ℕ, b < 5 * r ∧ Nat.Coprime b (5 * r) ∧ ¬(r : ℤ) ∣ chi5 b * (b : ℤ) ^ n - 1 := by
  by_cases htop : n = r - 1
  · subst htop
    refine ⟨2, by omega, ?_, ?_⟩
    · exact Nat.Coprime.mul_right (by norm_num)
        ((Nat.coprime_primes Nat.prime_two hr.out).2 (by omega))
    · have hc2 : chi5 2 = -1 := by decide
      rw [hc2, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have h2ne : (2 : ZMod r) ≠ 0 := by
        intro h0
        have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h0
        have := Nat.le_of_dvd (by norm_num) hd
        omega
      rw [ZMod.pow_card_sub_one_eq_one h2ne]
      intro h0
      have h20 : ((2 : ℕ) : ZMod r) = 0 := by linear_combination -h0
      exact h2ne h20
  · have hn_lt : n < r - 1 := by omega
    have hr5 : r ≠ 5 := by omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
    let u := crtUnit hr5 1 g
    refine ⟨(u : ZMod (5 * r)).val, ZMod.val_lt _, ZMod.val_coe_unit_coprime u, ?_⟩
    have hchi1 : chi5 (u : ZMod (5 * r)).val = 1 := by
      rw [chi5_mod5, crtUnit_val_mod5 hr5 1 g]
      decide
    rw [hchi1, one_mul, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hub_r : (((u : ZMod (5 * r)).val : ℕ) : ZMod r) = (g : ZMod r) := by
      have h := congrArg Units.val (crtUnit_mod_r hr5 1 g)
      rwa [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
        ZMod.cast_eq_val] at h
    rw [hub_r, sub_eq_zero]
    intro hgn
    have hgu : g ^ n = 1 := Units.ext (by rwa [Units.val_pow_eq_pow_val, Units.val_one])
    have hord : orderOf g = r - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hdvd : orderOf g ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hgu
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- **Unconditional proof of `H5Reduced r n`** for every prime `r ≥ 7` and every `2 ≤ n ≤ r - 1`. -/
theorem H5Reduced_proved {r : ℕ} [hr : Fact r.Prime] (h7 : 7 ≤ r) {n : ℕ}
    (hn2 : 2 ≤ n) (hnr : n ≤ r - 1) :
    H5Reduced r n := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  obtain ⟨b, hbN, hcop, hbr⟩ := exists_multiplier_H5 h7 hn2 hnr
  refine ⟨b, hbN, hcop, hbr, norm_Bchi5_div_le_one h7 hn2 hnr, ?_⟩
  -- Combine `D1` (multiplier congruence mod `r ^ 2`) and `D2` (Faulhaber congruence mod `r ^ 2`)
  set Sn : ℤ := ∑ j ∈ range (5 * r), chi5 j * (j : ℤ) ^ n
  obtain ⟨z, hz⟩ := sq_dvd_mul_sum_chi5_pow_sub_H5Eint (r := r) (n := n) (b := b) hcop
  set D1 : ℚ_[r] :=
    ((((chi5 b * (b : ℤ) ^ n - 1) * Sn -
        5 * (r : ℤ) * (n : ℤ) * chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b : ℤ) : ℚ) : ℚ_[r])
  have hD1_norm : ‖D1‖ ≤ ‖(r : ℚ_[r])‖ ^ 2 := by
    have hD1_eq : D1 = (r : ℚ_[r]) ^ 2 * (z : ℚ_[r]) := by
      dsimp [D1]
      rw [hz]
      push_cast
      ring
    rw [hD1_eq, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (norm_intCast_le_one z)
  set D2 : ℚ_[r] := ((((Sn : ℚ) - 5 * (r : ℚ) * Bchi5 n : ℚ)) : ℚ_[r])
  have hD2_norm : ‖D2‖ ≤ ‖(r : ℚ_[r])‖ ^ 2 :=
    sum_chi5_pow_sub_Bchi5_norm_le h7 hn2 hnr
  set X : ℚ_[r] :=
    ((((chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b : ℤ) : ℚ) +
        Bchi5 n / n * ((1 - chi5 b * (b : ℤ) ^ n : ℤ) : ℚ) : ℚ) : ℚ_[r])
  have hn_ne_q : (n : ℚ) ≠ 0 := by positivity
  have hid_q : -(5 * (r : ℚ) * (n : ℚ)) *
      (((chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b : ℤ) : ℚ) +
        Bchi5 n / n * ((1 - chi5 b * (b : ℤ) ^ n : ℤ) : ℚ)) =
      (((chi5 b * (b : ℤ) ^ n - 1) * Sn -
          5 * (r : ℤ) * (n : ℤ) * chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b : ℤ) : ℚ) -
        ((chi5 b * (b : ℤ) ^ n - 1 : ℤ) : ℚ) * ((Sn : ℚ) - 5 * (r : ℚ) * Bchi5 n) := by
    push_cast
    field_simp
    ring
  have hid_p := congrArg (fun q : ℚ => (q : ℚ_[r])) hid_q
  have hlhs_p : (((-(5 * (r : ℚ) * (n : ℚ)) *
      (((chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b : ℤ) : ℚ) +
        Bchi5 n / n * ((1 - chi5 b * (b : ℤ) ^ n : ℤ) : ℚ)) : ℚ)) : ℚ_[r]) =
      -(5 * (r : ℚ_[r]) * (n : ℚ_[r])) * X := by
    dsimp [X]
    push_cast
    ring
  have hrhs_p : ((((((chi5 b * (b : ℤ) ^ n - 1) * Sn -
          5 * (r : ℤ) * (n : ℤ) * chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b : ℤ) : ℚ) -
        ((chi5 b * (b : ℤ) ^ n - 1 : ℤ) : ℚ) * ((Sn : ℚ) - 5 * (r : ℚ) * Bchi5 n) : ℚ)) : ℚ_[r]) =
      D1 - ((chi5 b * (b : ℤ) ^ n - 1 : ℤ) : ℚ_[r]) * D2 := by
    dsimp [D1, D2]
    push_cast
    rfl
  rw [hlhs_p, hrhs_p] at hid_p
  have h5_ndvd : ¬r ∣ 5 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hn_ndvd : ¬r ∣ n := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnorm5 : ‖(5 : ℚ_[r])‖ = 1 := norm_natCast_eq_one h5_ndvd
  have hnorm_n : ‖(n : ℚ_[r])‖ = 1 := norm_natCast_eq_one hn_ndvd
  have hr_pos : 0 < ‖(r : ℚ_[r])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hr.out.ne_zero)
  have hr_lt_one : ‖(r : ℚ_[r])‖ < 1 := by
    have hz : PadicInt.toZMod (r : ℤ_[r]) = 0 := by rw [map_natCast, ZMod.natCast_self]
    have hlt := norm_lt_one_of_toZMod_eq_zero hz
    rwa [PadicInt.norm_def, PadicInt.coe_natCast] at hlt
  have hmul_norm : ‖(r : ℚ_[r])‖ * ‖X‖ ≤ ‖(r : ℚ_[r])‖ ^ 2 := by
    have hleft : ‖-(5 * (r : ℚ_[r]) * (n : ℚ_[r])) * X‖ = ‖(r : ℚ_[r])‖ * ‖X‖ := by
      rw [norm_mul, norm_neg, norm_mul, norm_mul, hnorm5, hnorm_n, one_mul, mul_one]
    rw [← hleft, hid_p]
    have hsub_add : D1 - ((chi5 b * (b : ℤ) ^ n - 1 : ℤ) : ℚ_[r]) * D2 =
        D1 + -(((chi5 b * (b : ℤ) ^ n - 1 : ℤ) : ℚ_[r]) * D2) := sub_eq_add_neg _ _
    rw [hsub_add]
    refine (Padic.nonarchimedean _ _).trans (max_le hD1_norm ?_)
    rw [norm_neg, norm_mul]
    calc ‖((chi5 b * (b : ℤ) ^ n - 1 : ℤ) : ℚ_[r])‖ * ‖D2‖
        ≤ 1 * ‖(r : ℚ_[r])‖ ^ 2 :=
          mul_le_mul (norm_intCast_le_one _) hD2_norm (norm_nonneg _) zero_le_one
      _ = ‖(r : ℚ_[r])‖ ^ 2 := one_mul _
  have hX_le : ‖X‖ ≤ ‖(r : ℚ_[r])‖ := by
    rw [sq] at hmul_norm
    exact le_of_mul_le_mul_left hmul_norm hr_pos
  exact lt_of_le_of_lt hX_le hr_lt_one

/-- **Unconditional `H5Reduced` for even `n`** (matching the exact `hH5` binder of
`not_clNonzeroStd_odd_of_mazurWiles` and `not_clNonzeroStd_odd_of_h5Reduced`). -/
theorem H5Reduced_even {r : ℕ} [Fact r.Prime] (h7 : 7 ≤ r) (n : ℕ)
    (hn2 : 2 ≤ n) (hnr : n ≤ r - 1) (_he : Even n) :
    H5Reduced r n :=
  H5Reduced_proved h7 hn2 hnr

/-- **Unconditional Kummer/Voronoi congruence H5 (`KN_D3`)** for every prime `r ≥ 7` and every
`2 ≤ n ≤ r - 1`: `B_{1, χ₅ ω ^ (n - 1)} ≡ B_{n, χ₅} / n (mod r)`. -/
theorem KN_D3_proved {r : ℕ} [Fact r.Prime] [NeZero r] (h7 : 7 ≤ r) {n : ℕ}
    (hn2 : 2 ≤ n) (hnr : n ≤ r - 1) :
    ‖B1 (chi5Omega r ((n : ℤ) - 1)) - ((Bchi5 n / n : ℚ) : ℚ_[r])‖ < 1 := by
  have hc := KN_D3_of_reduced hn2 (chi5Omega r ((1 : ℤ) - n)) (KN_D2_hχ ((1 : ℤ) - n))
    (H5Reduced_proved h7 hn2 hnr)
  have hinv : (chi5Omega r ((1 : ℤ) - n))⁻¹ = chi5Omega r ((n : ℤ) - 1) := by
    rw [chi5Omega_inv]
    congr 1
    ring
  rwa [hinv] at hc

/-- **Unconditional equivalence `(C4) ↔ (D)`** for every prime `r ≥ 7`: `BernoulliTest r` holds if
and only if `BernoulliUnitTest r` holds. -/
theorem bernoulliTest_iff_bernoulliUnitTest {r : ℕ} [Fact r.Prime] [NeZero r] (h7 : 7 ≤ r) :
    BernoulliTest r ↔ BernoulliUnitTest r :=
  ⟨bernoulliUnitTest_of_h5Reduced h7 (H5Reduced_even h7),
    bernoulliTest_of_h5Reduced h7 (H5Reduced_even h7)⟩

end H5Proof

/-! ## 4. Assembled `G12` theorems -/

section G12Assembly

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **`G12` from Condition `(D)` (`BernoulliUnitTest r`) and `Known.LeopoldtReflectionZeroGalois`**: `Known.MazurWilesUnit` and `H5Reduced` are not used. -/
theorem G12_of_bernoulliUnit (hLeo : Known.LeopoldtReflectionZeroGalois)
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (hD : BernoulliUnitTest r)
    (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClAll := by
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X])) :=
    ⟨C05_irreducible_global' r h7⟩
  have : NumberField (Fg r (Ar r)) := numberField_Fg (Ar r)
  have _ := hC2
  intro ν
  rw [b.Cl_tie]
  by_cases hd : (r : ℤ) - 1 ∣ ν
  · exact KN_D7 ν hd
  rcases Int.even_or_odd ν with he | ho
  · refine heven_of_leopoldtGalois hLeo (by omega) ν he hd
      (not_clNonzeroStd_odd_of_bernoulliUnit h7 hD (1 - ν) ?_)
    obtain ⟨k, hk⟩ := he
    exact ⟨-k, by omega⟩
  · exact not_clNonzeroStd_odd_of_bernoulliUnit h7 hD ν ho

/-- **Separate route from `(C4)` (`BernoulliTest r`) through `H5Reduced`** and
`Known.LeopoldtReflectionZeroGalois`. -/
theorem G12_of_h5Reduced (hLeo : Known.LeopoldtReflectionZeroGalois)
    (hH5 : ∀ n, 2 ≤ n → n ≤ r - 1 → Even n → H5Reduced r n)
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (hC4 : BernoulliTest r)
    (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClAll :=
  G12_of_odd_even (not_clNonzeroStd_odd_of_h5Reduced h7 hC4 hH5)
    (heven_of_leopoldtGalois hLeo (by omega)) h7 hC2 hC4 S a 𝔇 b

/-- **`G12_class_group_all` (the bridge specification) from
`Known.LeopoldtReflectionZeroGalois` alone**, word for word: `Known.MazurWilesUnit` is eliminated
via `not_clNonzeroStd_of_stickelberger`, and `H5Reduced` is discharged unconditionally by
`H5Reduced_even`. -/
theorem G12_class_group_all_of_galoisKnown (hLeo : Known.LeopoldtReflectionZeroGalois)
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (hC4 : BernoulliTest r)
    (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClAll :=
  G12_of_h5Reduced hLeo (H5Reduced_even h7) h7 hC2 hC4 S a 𝔇 b

end G12Assembly

end GenFermat.Bridge

end
