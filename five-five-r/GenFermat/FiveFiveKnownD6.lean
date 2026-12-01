/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBernoulliH5
import Mathlib.Tactic

/-!
# Deduction KN-D6 (odd character components of units) and the even-`ν` part of G12

Every proof in this file is complete.

* `KN_D6`, `KN_D6_leopoldt`: for a prime `r ≥ 3`, `A > 0` with `X ^ 2 - A` irreducible over `K =
  ℚ(ζ_r)`, and even `ν : ℤ`, the `χ_A ω ^ (1 - ν)`-part of `(𝓞 F)ˣ / ((𝓞 F)ˣ) ^ r` is zero (`F =
  K(√A)`). Since `ν` is even, `1 - ν` is odd, so `c` acts on a `χ_A ω ^ (1 - ν)`-eigenunit as
  `-1`, making `u` congruent modulo `r`-th powers to an `r`-th root of unity `ζ ^ i` (`r ^ 2`
  cannot divide the order of a root of unity of `F` by `not_primitive_sq`). On `ζ ^ i`, the
  quadratic conjugation `τ : √A ↦ -√A` over `K` acts trivially whereas `χ_A ω ^ (1 - ν)`
  evaluates at `τ` to `-1`, forcing `ζ ^ i` to be an `r`-th power and hence `u` to be an `r`-th
  power in `(𝓞 F)ˣ` (by integral closure).
* `not_clNonzeroStd_even_of_leopoldt`: combines `KN_D4`, `KN_D5_comm`, `KN_D5_zeta_hom`,
  `KN_D5_sign_hom`, `KN_D5_eigen` (`GenFermat/FiveFiveBernoulliH5.lean`) and `KN_D6_leopoldt` with
  `Known.LeopoldtReflectionZero` to deduce `¬ ClNonzeroStd r A ν` from
  `¬ ClNonzeroStd r A (1 - ν)` for every even `ν` when `A > 0`.
* `heven_of_leopoldt`: specialises to `A = A_r`, matching the hypothesis `heven` of
  `GenFermat.Bridge.G12_of_parts` (`GenFermat/FiveFiveBridgeKnown.lean`) word for word.
-/

@[expose] public section

open Polynomial GenFermat.OddHyperelliptic NumberField
open GenFermat.FiveFive

namespace GenFermat.Bridge

section Helpers

/-- If `x ^ 2 = y * z ^ r` in a commutative group with `r` odd, then `x` equals a power of `y`
times an `r`-th power. -/
theorem eq_pow_mul_pow_of_sq_eq {G : Type*} [CommGroup G] {r : ℕ} (hr : Odd r) {x y z : G}
    (h : x ^ 2 = y * z ^ r) : ∃ m : ℕ, ∃ b : G, x = y ^ m * b ^ r := by
  obtain ⟨k, rfl⟩ := hr
  have hk := congrArg (fun g : G => g ^ (k + 1)) h
  rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_pow, ← pow_mul,
    mul_comm (2 * k + 1) (k + 1), pow_mul] at hk
  refine ⟨k + 1, x⁻¹ * z ^ (k + 1), ?_⟩
  rw [mul_pow, inv_pow]
  calc x = (x ^ (2 * k + 1))⁻¹ * (x ^ (2 * k + 1) * x) := (inv_mul_cancel_left _ _).symm
    _ = (x ^ (2 * k + 1))⁻¹ * (y ^ (k + 1) * (z ^ (k + 1)) ^ (2 * k + 1)) := by rw [hk]
    _ = y ^ (k + 1) * ((x ^ (2 * k + 1))⁻¹ * (z ^ (k + 1)) ^ (2 * k + 1)) := by
          rw [mul_left_comm]

/-- In a commutative group, `E = η * (E ^ (r - 1) * V ^ r)` (`1 ≤ r`) implies
`E ^ 2 = η * (E * V) ^ r`. -/
theorem sq_eq_mul_pow_of_conj {G : Type*} [CommGroup G] {r : ℕ} (hr1 : 1 ≤ r) {E η V : G}
    (h : E = η * (E ^ (r - 1) * V ^ r)) : E ^ 2 = η * (E * V) ^ r := by
  have hr : r - 1 + 1 = r := by omega
  calc E ^ 2 = E * E := sq E
    _ = E * (η * (E ^ (r - 1) * V ^ r)) := by conv_lhs => rhs; rw [h]
    _ = η * ((E ^ (r - 1) * E) * V ^ r) := by
          rw [← mul_assoc, mul_comm E η, mul_assoc, ← mul_assoc E (E ^ (r - 1)), mul_comm E (E ^ (r - 1))]
    _ = η * (E ^ r * V ^ r) := by rw [← pow_succ, hr]
    _ = η * (E * V) ^ r := by rw [mul_pow]

/-- In a commutative group, if `θ ^ r = 1` (`1 ≤ r`) and `θ * B' ^ r = (θ * B ^ r) ^ (r - 1) * V ^ r`,
then `θ ^ 2 = 1 * (B ^ (r - 1) * V * B'⁻¹) ^ r`. -/
theorem sq_eq_one_mul_pow_of_conj {G : Type*} [CommGroup G] {r : ℕ} (hr1 : 1 ≤ r)
    {θ B B' V : G} (hθr : θ ^ r = 1) (h : θ * B' ^ r = (θ * B ^ r) ^ (r - 1) * V ^ r) :
    θ ^ 2 = 1 * (B ^ (r - 1) * V * B'⁻¹) ^ r := by
  have hr : r - 1 + 1 = r := by omega
  have hθ1 : θ ^ (r - 1) * θ = 1 := by rw [← pow_succ, hr, hθr]
  rw [one_mul, mul_pow, mul_pow, inv_pow]
  have h' : θ * B' ^ r = θ ^ (r - 1) * ((B ^ (r - 1)) ^ r * V ^ r) := by
    rw [h, mul_pow, ← pow_mul, mul_comm r (r - 1), pow_mul, mul_assoc]
  calc θ ^ 2 = θ * θ := sq θ
    _ = θ * ((θ * B' ^ r) * (B' ^ r)⁻¹) := by rw [mul_inv_cancel_right]
    _ = θ * ((θ ^ (r - 1) * ((B ^ (r - 1)) ^ r * V ^ r)) * (B' ^ r)⁻¹) := by rw [h']
    _ = (θ ^ (r - 1) * θ) * ((B ^ (r - 1)) ^ r * V ^ r * (B' ^ r)⁻¹) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm θ (θ ^ (r - 1)), mul_assoc]
    _ = (B ^ (r - 1)) ^ r * V ^ r * (B' ^ r)⁻¹ := by rw [hθ1, one_mul]

/-- A unit of `𝓞 L` that becomes an `r`-th power in `Lˣ` (`r ≠ 0`) is already an `r`-th power in
`(𝓞 L)ˣ`, because `𝓞 L` is integrally closed in `L`. -/
theorem unit_eq_pow_of_field {L : Type*} [Field L] [NumberField L] {r : ℕ} (hr : r ≠ 0)
    {u : (𝓞 L)ˣ} {b : Lˣ}
    (hb : b ^ r = Units.map (algebraMap (𝓞 L) L).toMonoidHom u) :
    ∃ w : (𝓞 L)ˣ, u = w ^ r := by
  have hb_val : (b : L) ^ r = algebraMap (𝓞 L) L (u : 𝓞 L) := by
    rw [← Units.val_pow_eq_pow_val, hb]; rfl
  have hbi_val : ((b⁻¹ : Lˣ) : L) ^ r = algebraMap (𝓞 L) L ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hb, ← map_inv]; rfl
  have hb1 : IsIntegral (𝓞 L) (b : L) :=
    ⟨X ^ r - C (u : 𝓞 L), monic_X_pow_sub_C _ hr, by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hb_val, sub_self]⟩
  have hb2 : IsIntegral (𝓞 L) ((b⁻¹ : Lˣ) : L) :=
    ⟨X ^ r - C ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L), monic_X_pow_sub_C _ hr, by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hbi_val, sub_self]⟩
  obtain ⟨w₁, hw₁⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb1
  obtain ⟨w₂, hw₂⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb2
  have h12 : w₁ * w₂ = 1 := RingOfIntegers.coe_injective (by
    rw [map_mul, map_one, hw₁, hw₂, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  have h21 : w₂ * w₁ = 1 := by rw [mul_comm, h12]
  refine ⟨⟨w₁, w₂, h12, h21⟩, Units.ext (RingOfIntegers.coe_injective ?_)⟩
  rw [Units.val_pow_eq_pow_val, map_pow,
    show ((⟨w₁, w₂, h12, h21⟩ : (𝓞 L)ˣ) : 𝓞 L) = w₁ from rfl, hw₁, hb_val]

end Helpers

section D6

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r]

attribute [local instance] isCyclotomicExtension_Kg

omit hr in
/-- The quadratic conjugation `τ` of `F = K(√A)` over `K`: fixes `K` and negates `√A`. -/
theorem exists_conj_Fg {A : ℤ} [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] :
    ∃ τ : Fg r A ≃+* Fg r A,
      (∀ c : Kg r, τ (AdjoinRoot.of _ c) = AdjoinRoot.of _ c) ∧
        τ (sqrtA (Kg r) (A : Kg r)) = -sqrtA (Kg r) (A : Kg r) := by
  let φ : Fg r A →+* Fg r A :=
    AdjoinRoot.lift (AdjoinRoot.of (X ^ 2 - C (A : Kg r))) (-sqrtA (Kg r) (A : Kg r)) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, sqrtA_sq, sub_self])
  have hφ2 : φ.comp φ = RingHom.id (Fg r A) := by
    apply AdjoinRoot.ringHom_ext
    · ext c
      simp [φ]
    · simp [φ, show AdjoinRoot.root (X ^ 2 - C (A : Kg r)) = sqrtA (Kg r) (A : Kg r) from rfl]
  refine ⟨RingEquiv.ofRingHom φ φ hφ2 hφ2, fun c => ?_, ?_⟩
  · show φ (AdjoinRoot.of _ c) = _
    simp [φ]
  · show φ (sqrtA (Kg r) (A : Kg r)) = _
    simp [φ]

/-- Every root of unity of `F = ℚ(ζ_r, √A)` (`r ≥ 3` prime) is an `r`-th root of unity `ζ ^ i`
times an `r`-th power in `Fˣ`, because `[F : ℚ] = 2(r - 1) < r(r - 1)` excludes primitive
`r ^ 2`-th roots of unity. -/
theorem root_eq_zeta_pow_mul_pow (h3 : 3 ≤ r) {A : ℤ}
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)]
    {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r) (η : (Fg r A)ˣ) {n : ℕ} (hn : 0 < n)
    (hηn : η ^ n = 1) :
    ∃ (θ b : (Fg r A)ˣ) (i : ℕ),
      i < r ∧ (θ : Fg r A) = AdjoinRoot.of _ ζ ^ i ∧ θ ^ r = 1 ∧ η = θ * b ^ r := by
  have hp : r.Prime := hr.out
  have hFdeg : Module.finrank ℚ (Fg r A) = 2 * (r - 1) := by
    rw [← Module.finrank_mul_finrank ℚ (Kg r) (Fg r A), finrank_Kg, finrank_Fg]; ring
  have hlt : 2 * (r - 1) < r * (r - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hζF : IsPrimitiveRoot (AdjoinRoot.of (X ^ 2 - C (A : Kg r)) ζ) r := isPrimitiveRoot_of_Fg hζ
  set x : Fg r A := (η : Fg r A)
  have hxn : x ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hηn, Units.val_one]
  have ho : 0 < orderOf x := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hxn⟩)
  have hx : IsPrimitiveRoot x (orderOf x) := IsPrimitiveRoot.orderOf x
  have hr2 : ¬ r ^ 2 ∣ orderOf x := by
    rintro ⟨k, hk⟩
    have := hx.pow (a := k) (b := r ^ 2) ho (by rw [hk, mul_comm])
    exact not_primitive_sq (r := r) (L := Fg r A) (by rw [hFdeg]; exact hlt) this
  obtain ⟨m, hmcop, hmpow⟩ : ∃ m, Nat.Coprime m r ∧ x ^ (m * r) = 1 := by
    by_cases hd : r ∣ orderOf x
    · obtain ⟨m, hm⟩ := hd
      refine ⟨m, (Nat.coprime_comm.trans hp.coprime_iff_not_dvd).mpr fun hm' => hr2 ?_, ?_⟩
      · rw [hm, sq]; exact mul_dvd_mul_left r hm'
      · rw [mul_comm, ← hm, pow_orderOf_eq_one]
    · refine ⟨orderOf x, (Nat.coprime_comm.trans hp.coprime_iff_not_dvd).mpr hd, ?_⟩
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have : Fact (1 < r) := ⟨hp.one_lt⟩
  set v := ((m : ZMod r)⁻¹).val
  have hmv : (m * v) % r = 1 := by
    have h1 : (((m * v : ℕ)) : ZMod r) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one m hmcop]
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_one] at h2
  obtain ⟨t, hmvt⟩ : ∃ t, m * v = r * t + 1 := by
    have h := Nat.div_add_mod (m * v) r
    rw [hmv] at h
    exact ⟨_, h.symm⟩
  set θ : (Fg r A)ˣ := η ^ (m * v)
  have hU1 : η ^ (m * r) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hmpow)
  have hθr : θ ^ r = 1 := by
    rw [← pow_mul, show m * v * r = (m * r) * v by ring, pow_mul, hU1, one_pow]
  have hθr_val : (θ : Fg r A) ^ r = 1 := by
    rw [← Units.val_pow_eq_pow_val, hθr, Units.val_one]
  obtain ⟨i, hi, hiθ⟩ := hζF.eq_pow_of_pow_eq_one hθr_val
  have hθ_eq : θ = (η ^ t) ^ r * η := by
    rw [← pow_mul, mul_comm t r, ← pow_succ, ← hmvt]
  refine ⟨θ, (η ^ t)⁻¹, i, hi, hiθ.symm, hθr, ?_⟩
  rw [inv_pow, hθ_eq, mul_comm ((η ^ t) ^ r) η, mul_inv_cancel_right]

/-- **KN-D6**: for `r ≥ 3` prime, `A > 0` with `X ^ 2 - A` irreducible over `ℚ(ζ_r)`, and even
`ν : ℤ`, every unit of `𝓞 F` (`F = ℚ(ζ_r, √A)`) in the `ε · ω ^ (1 - ν)`-eigenspace modulo `r`-th
powers is an `r`-th power in `(𝓞 F)ˣ`. -/
theorem KN_D6 (h3 : 3 ≤ r) {A : ℤ} (hA : 0 < A)
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)]
    {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r)
    (ω : (Fg r A ≃+* Fg r A) →* (ZMod r)ˣ)
    (hω : ∀ f : Fg r A ≃+* Fg r A, f (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ (ω f : ZMod r).val)
    (ε : (Fg r A ≃+* Fg r A) →* ℤˣ)
    (hε : ∀ f : Fg r A ≃+* Fg r A,
      f (sqrtA (Kg r) (A : Kg r)) = ((ε f : ℤ) : Fg r A) * sqrtA (Kg r) (A : Kg r))
    {ν : ℤ} (hν : Even ν) (u : (𝓞 (Fg r A))ˣ)
    (hu : ∀ f : Fg r A ≃+* Fg r A, ∃ v : (𝓞 (Fg r A))ˣ,
      Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom u
        = u ^ ((Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r) (ε f) *
            ω f ^ (1 - ν) : (ZMod r)ˣ) : ZMod r).val * v ^ r) :
    ∃ w : (𝓞 (Fg r A))ˣ, u = w ^ r := by
  have hp : r.Prime := hr.out
  have hodd_r : Odd r := hp.odd_of_ne_two (by omega)
  have : Fact (1 < r) := ⟨hp.one_lt⟩
  have hodd_1ν : Odd (1 - ν) := by
    obtain ⟨k, hk⟩ := hν
    exact ⟨-k, by omega⟩
  have hs : sqrtA (Kg r) (A : Kg r) ≠ 0 := sqrtA_ne_zero (r := r) (A := A)
  have : CharZero (Fg r A) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (Fg r A)).injective
  have h2_ne : (2 : Fg r A) ≠ 0 := two_ne_zero
  have hm_cast : Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r) (-1) = -1 :=
    Units.ext (by simp)
  have hval_neg1 : ((-1 : (ZMod r)ˣ) : ZMod r).val = r - 1 := by
    rw [Units.val_neg, Units.val_one]
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    subst hk
    rw [ZMod.val_neg_one]; omega
  -- 1. Evaluate at complex conjugation `c = galAutEquiv ζ hζ (-1)`.
  set c : Fg r A ≃+* Fg r A := galAutEquiv (A := A) ζ hζ (-1)
  have hωc : ω c = -1 :=
    (aut_exp_unique c hζ hζ (galAut_of (A := A) ζ hζ (-1)) (hω c)).symm
  have hεc : ε c = 1 := by
    rcases Int.units_eq_one_or (ε c) with h | h
    · exact h
    · exfalso; apply hs
      have hcs : c (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kg r) (A : Kg r) := galAut_sqrtA ζ hζ (-1)
      rw [hε c, h] at hcs
      have : (2 : Fg r A) * sqrtA (Kg r) (A : Kg r) = 0 := by
        push_cast at hcs; linear_combination -hcs
      exact (mul_eq_zero.mp this).resolve_left h2_ne
  obtain ⟨v₁, hv₁⟩ := hu c
  rw [hεc, map_one, one_mul, hωc, hodd_1ν.neg_one_zpow, hval_neg1] at hv₁
  -- 2. Evaluate at quadratic conjugation `τ` (`ζ ↦ ζ`, `√A ↦ -√A`).
  obtain ⟨τ, hτ_of, hτ_s⟩ := exists_conj_Fg (r := r) (A := A)
  have hτ_ζ : τ (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ ((1 : (ZMod r)ˣ) : ZMod r).val := by
    rw [hτ_of ζ, Units.val_one, ZMod.val_one, pow_one]
  have hωτ : ω τ = 1 := (aut_exp_unique τ hζ hζ hτ_ζ (hω τ)).symm
  have hετ : ε τ = -1 := by
    rcases Int.units_eq_one_or (ε τ) with h | h
    · exfalso; apply hs
      have hts := hτ_s
      rw [hε τ, h] at hts
      have : (2 : Fg r A) * sqrtA (Kg r) (A : Kg r) = 0 := by
        push_cast at hts; linear_combination hts
      exact (mul_eq_zero.mp this).resolve_left h2_ne
    · exact h
  obtain ⟨v₂, hv₂⟩ := hu τ
  rw [hετ, hm_cast, hωτ, one_zpow, mul_one, hval_neg1] at hv₂
  --
  set ι : (𝓞 (Fg r A))ˣ →* (Fg r A)ˣ := Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom
  set E : (Fg r A)ˣ := ι u
  have hmap : ∀ (f : Fg r A ≃+* Fg r A) (y : (𝓞 (Fg r A))ˣ),
      ι (Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom y) =
        Units.map (f : Fg r A →* Fg r A) (ι y) :=
    fun f y => Units.ext (RingOfIntegers.mapRingEquiv_apply f y)
  have hcE : Units.map (c : Fg r A →* Fg r A) E = E ^ (r - 1) * (ι v₁) ^ r := by
    have := congrArg ι hv₁
    rwa [hmap, map_mul, map_pow, map_pow] at this
  have hτE : Units.map (τ : Fg r A →* Fg r A) E = E ^ (r - 1) * (ι v₂) ^ r := by
    have := congrArg ι hv₂
    rwa [hmap, map_mul, map_pow, map_pow] at this
  obtain ⟨η, n, hn, hηn, hCM⟩ := unit_eq_root_mul_conj hA ζ hζ u
  have hc_eq : Units.map ((galAut (A := A) ζ hζ (-1) : Fg r A →+* Fg r A) : Fg r A →* Fg r A) E =
      Units.map (c : Fg r A →* Fg r A) E := rfl
  rw [show Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom u = E from rfl,
    hc_eq, hcE] at hCM
  have hE_sq : E ^ 2 = η * (E * ι v₁) ^ r := sq_eq_mul_pow_of_conj (by omega) hCM
  obtain ⟨m, b₁, hE_η⟩ := eq_pow_mul_pow_of_sq_eq hodd_r hE_sq
  have hηm : (η ^ m) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hηn, one_pow]
  -- 4. Reduce `η ^ m` to `θ = ζ ^ i`, then kill `θ` using `τ`.
  obtain ⟨θ, b_η, i, -, hθ_of, hθr, hη_θ⟩ := root_eq_zeta_pow_mul_pow h3 hζ (η ^ m) hn hηm
  set b₂ : (Fg r A)ˣ := b_η * b₁
  have hE_θ : E = θ * b₂ ^ r := by
    rw [hE_η, hη_θ, show b₂ = b_η * b₁ from rfl, mul_pow, mul_assoc]
  have hτθ : Units.map (τ : Fg r A →* Fg r A) θ = θ := by
    apply Units.ext
    show τ (θ : Fg r A) = (θ : Fg r A)
    rw [hθ_of, map_pow, hτ_of ζ]
  have hτE' : θ * (Units.map (τ : Fg r A →* Fg r A) b₂) ^ r =
      (θ * b₂ ^ r) ^ (r - 1) * (ι v₂) ^ r := by
    have h1 := hτE
    rw [hE_θ, map_mul, hτθ, map_pow] at h1
    exact h1
  have hθ_sq := sq_eq_one_mul_pow_of_conj (by omega) hθr hτE'
  obtain ⟨m', b₃, hθ_pow⟩ := eq_pow_mul_pow_of_sq_eq hodd_r hθ_sq
  rw [one_pow, one_mul] at hθ_pow
  have hE_pow : (b₃ * b₂) ^ r = E := by
    rw [mul_pow, ← hθ_pow, ← hE_θ]
  exact unit_eq_pow_of_field hp.ne_zero hE_pow

/-- **KN-D6 in the exact binder form of `Known.LeopoldtReflectionZero`'s unit hypothesis**
(at `K = Fg r A`, `l = r`). -/
theorem KN_D6_leopoldt (h3 : 3 ≤ r) {A : ℤ} (hA : 0 < A)
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)]
    {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r)
    (ω : (Fg r A ≃+* Fg r A) →* (ZMod r)ˣ)
    (hω : ∀ f : Fg r A ≃+* Fg r A, f (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ (ω f : ZMod r).val)
    (ε : (Fg r A ≃+* Fg r A) →* ℤˣ)
    (hε : ∀ f : Fg r A ≃+* Fg r A,
      f (sqrtA (Kg r) (A : Kg r)) = ((ε f : ℤ) : Fg r A) * sqrtA (Kg r) (A : Kg r))
    (Φbar : (Fg r A ≃+* Fg r A) →* (ZMod r)ˣ)
    {ν : ℤ} (hν : Even ν)
    (hΦbar : ∀ f : Fg r A ≃+* Fg r A,
      Φbar f = Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r) (ε f) * ω f ^ (1 - ν)) :
    ∀ u : (𝓞 (Fg r A))ˣ, (∀ f : Fg r A ≃+* Fg r A, ∃ v : (𝓞 (Fg r A))ˣ,
      Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom u
        = u ^ ((Φbar f : (ZMod r)ˣ) : ZMod r).val * v ^ r) → ∃ w : (𝓞 (Fg r A))ˣ, u = w ^ r := by
  intro u hu
  exact KN_D6 h3 hA hζ ω hω ε hε hν u (fun f => by simpa only [hΦbar f] using hu f)

/-- **Even-`ν` reflection on `ClNonzeroStd` (general `A > 0`)**: given
`Known.LeopoldtReflectionZero`, `r ≥ 3` prime, `A > 0` with `X ^ 2 - A` irreducible over `ℚ(ζ_r)`,
and even `ν : ℤ`, `¬ ClNonzeroStd r A (1 - ν)` implies `¬ ClNonzeroStd r A ν`. Assembles `KN_D5`
(`GenFermat/FiveFiveBernoulliH5.lean`) and `KN_D6_leopoldt`. -/
theorem not_clNonzeroStd_even_of_leopoldt (hLeo : Known.LeopoldtReflectionZero) (h3 : 3 ≤ r)
    {A : ℤ} (hA : 0 < A) [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] (ν : ℤ) (he : Even ν) (h1ν : ¬ClNonzeroStd r A (1 - ν)) :
    ¬ClNonzeroStd r A ν := by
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
proved from `Known.LeopoldtReflectionZero` via `KN_D5` and `KN_D6`. -/
theorem heven_of_leopoldt (hLeo : Known.LeopoldtReflectionZero) (h3 : 3 ≤ r) :
    ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ν : ℤ), Even ν → ¬((r : ℤ) - 1 ∣ ν) →
        ¬ClNonzeroStd r (Ar r) (1 - ν) → ¬ClNonzeroStd r (Ar r) ν := by
  intro _ _ ν he _hd h1ν
  have hApos : 0 < Ar r := by unfold Ar; positivity
  exact not_clNonzeroStd_even_of_leopoldt hLeo h3 hApos ν he h1ν

end D6

end GenFermat.Bridge

end
