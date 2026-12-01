/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeQStable
public import GenFermat.FiveFiveBridgeDescent
import Mathlib.Tactic

/-!
# Gaps G07 and C02 of the bridge: the descent values lie in `𝒬`

Skeleton the bridge specification;

Every proof in this file is complete. Neither `G07_descent_image_in_Q` nor
`C02_valuationDivisibleAny` is proved here; both are reduced to statements about maximal ideals
of the coordinate ring that are not ideals of rational points. What is proved:

* A. `valuationOfNeZeroMod_mk_eq_one_iff`: the valuation modulo `n` of the class of a unit is
  trivial exactly when `n` divides its valuation.
* B. `dvd_valuation_of_add_of_mul` (the local heart of Lemma 8.2a): for units `a`,
  `b` of the fraction field of a Dedekind domain with `a + b` and `a * b` both `r`-th powers,
  `r` odd, `r` divides the valuation of `a` at every prime.
* C. `two_sqrtA_eq_pow`: for `A = 4 ^ (r - 1) * 5 ^ r`, `2 √A = (2 √5) ^ r` in `F = K(√A)`;
  `norm_sqrtA_sub`: `N_{F/K}(√A - y₀) = y₀ ^ 2 - A`; `C02_pointIdeal`: the conclusion of C02
  for the ideal of one `K`-rational point with `y₀ ≠ 0`, at **every** prime of `F` (primes
  above 5 included).
* C'. `deltaClass_induction`: a property of descent values closed under `0` and `+` that holds
  on maximal ideals prime to `(x)` holds on every ideal prime to `(x)` (Dedekind factorisation);
  `C02_valuationDivisibleAny_of_maximal`, `C02_valuationDivisibleAny_of_nonpoint`: C02 (same
  binders, same conclusion) from its case for maximal ideals, resp. for maximal ideals that are
  not ideals of rational points.
* D. `G07_of_west`: G07 from the valuation condition at every prime and the norm condition for
  `deltaClass`; `G07_of_C02`: the same with C02 (alpha-renamed, as a hypothesis) and its case
  at the primes above 5; `G07_of_maximal`: G07 from `inQStd` on maximal ideals;
  `inQStd_pointIdeal`: `inQStd` holds for the ideal of a rational point with `y₀ ≠ 0`;
  `G07_of_maximal_nonpoint`: G07 from `inQStd` on the maximal ideals that are not such.
-/

@[expose] public section

namespace GenFermat.Bridge

open Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

/-! ### A. The valuation modulo `n` of the class of a unit -/

section ValMod

open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem valuationOfNeZeroMod_mk (n : ℕ) (x : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk x) =
      Multiplicative.ofAdd (((Multiplicative.toAdd (v.valuationOfNeZero x) : ℤ) : ZMod n)) := by
  erw [valuationOfNeZeroMod, MonoidHom.comp_apply, ← QuotientGroup.coe_mk',
    QuotientGroup.map_mk' (G := Kˣ) (N := MonoidHom.range (powMonoidHom n))]

theorem valuationOfNeZeroMod_mk_eq_one_iff (n : ℕ) (x : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk x) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero x) := by
  rw [valuationOfNeZeroMod_mk, ← ofAdd_zero, Multiplicative.ofAdd.apply_eq_iff_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-! ### B. The local heart of Lemma 8.2a -/

theorem valuation_unit_eq (x : Kˣ) :
    v.valuation K (x : K) =
      ((v.valuationOfNeZero x : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) :=
  (valuationOfNeZero_eq v x).symm

/-- **Lemma 8.2a at one point.** If `a + b = w ^ r` and `a * b = z ^ r` (units of `K`, `r` odd),
then `r` divides the valuation of `a` at every prime: if the valuations of `a` and `b` differ,
the smaller one (in the additive normalisation, the larger in `ℤᵐ⁰`) is that of `w ^ r`; if they
agree, twice it is that of `z ^ r`. -/
theorem dvd_valuation_of_add_of_mul {r : ℕ} (hr : Odd r) (a b w z : Kˣ)
    (hadd : (a : K) + b = (w : K) ^ r) (hmul : a * b = z ^ r) :
    (r : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero a) := by
  set α := Multiplicative.toAdd (v.valuationOfNeZero a) with hα
  set β := Multiplicative.toAdd (v.valuationOfNeZero b) with hβ
  set ω := Multiplicative.toAdd (v.valuationOfNeZero w) with hω
  set ζ := Multiplicative.toAdd (v.valuationOfNeZero z) with hζ
  have hab : α + β = r * ζ := by
    have h := congrArg (fun u => Multiplicative.toAdd (v.valuationOfNeZero u)) hmul
    simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul] at h
    exact h
  have hw : v.valuation K ((a : K) + b) =
      ((Multiplicative.ofAdd ((r : ℤ) * ω) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [hadd, ← Units.val_pow_eq_pow_val, valuation_unit_eq, map_pow]
    congr 1
  have hva : v.valuation K (a : K) =
      ((Multiplicative.ofAdd α : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) :=
    valuation_unit_eq v a
  have hvb : v.valuation K (b : K) =
      ((Multiplicative.ofAdd β : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) :=
    valuation_unit_eq v b
  obtain ⟨k, hk⟩ := hr
  rcases lt_trichotomy α β with h | h | h
  · have hlt : v.valuation K (a : K) < v.valuation K (b : K) := by
      rw [hva, hvb]
      exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr h)
    have e := (Valuation.map_add_eq_of_lt_right _ hlt).symm.trans hw
    rw [hvb] at e
    have e' : β = r * ω := Multiplicative.ofAdd.injective (WithZero.coe_injective e)
    exact ⟨ζ - ω, by linear_combination hab - e'⟩
  · have h2 : 2 * α = r * ζ := by linear_combination hab + h
    refine ⟨α - k * ζ, ?_⟩
    subst hk
    push_cast at h2 ⊢
    linear_combination (-(k : ℤ)) * h2
  · have hlt : v.valuation K (b : K) < v.valuation K (a : K) := by
      rw [hva, hvb]
      exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr h)
    have e := (Valuation.map_add_eq_of_lt_left _ hlt).symm.trans hw
    rw [hva] at e
    have e' : α = r * ω := Multiplicative.ofAdd.injective (WithZero.coe_injective e)
    exact ⟨ω, e'⟩

end ValMod

/-! ### C. The ideal of one rational point: C02 at every prime -/

section Point

variable {K : Type} [Field K] {r : ℕ} [Fact (Odd r)] {A : K}

/-- **`2 √A` is an `r`-th power in `F`** for `A = 4 ^ (r - 1) * 5 ^ r`: `2 √A = (2 √5) ^ r` with
`√5 = √A / (2 ^ (r - 1) * 5 ^ ((r - 1) / 2))`. -/
theorem two_sqrtA_eq_pow (hA : A = 4 ^ (r - 1) * 5 ^ r) (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) :
    ∃ w : DescentAlg K A, 2 * sqrtA K A = w ^ r := by
  obtain ⟨k, hk⟩ := (Fact.out : Odd r)
  subst hk
  set c : K := 2 ^ (2 * k) * 5 ^ k with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h5)
  have key : (2 : K) ^ (2 * k) * A ^ k = c ^ (2 * k + 1) := by
    have h4 : (4 : K) ^ (2 * k) = 2 ^ (4 * k) := by
      rw [show (4 : K) = 2 ^ 2 by norm_num, ← pow_mul]
      ring_nf
    rw [hA, Nat.add_sub_cancel, h4, hc]
    ring
  refine ⟨2 * sqrtA K A * AdjoinRoot.of _ c⁻¹, ?_⟩
  have hs : sqrtA K A ^ (2 * k + 1) = AdjoinRoot.of (X ^ 2 - C A : K[X]) A ^ k * sqrtA K A := by
    rw [pow_succ, pow_mul, sqrtA_sq]
  have hK : (2 : K) ^ (2 * k) * A ^ k * (c⁻¹) ^ (2 * k + 1) = 1 := by
    rw [key, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc0)]
  have hK' := congrArg (AdjoinRoot.of (X ^ 2 - C A : K[X])) hK
  simp only [map_mul, map_pow, map_one, map_ofNat] at hK'
  rw [mul_pow, mul_pow, hs]
  linear_combination (-2 * sqrtA K A) * hK'

omit [Fact (Odd r)] in
/-- `√A` is not in `K` when `X ^ 2 - A` is irreducible. -/
theorem sqrtA_ne_of [Fact (Irreducible (X ^ 2 - C A : K[X]))] (t : K) :
    sqrtA K A ≠ AdjoinRoot.of (X ^ 2 - C A : K[X]) t := by
  intro h1
  have h2 := sqrtA_sq K A
  rw [h1, ← map_pow] at h2
  have h3 := AdjoinRoot.of.injective_of_degree_ne_zero (f := (X ^ 2 - C A : K[X]))
    (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num) h2
  have hroot : (X ^ 2 - C A : K[X]).IsRoot t := by simp [IsRoot, h3]
  have hdeg := Polynomial.degree_eq_one_of_irreducible_of_root
    (Fact.out : Irreducible (X ^ 2 - C A : K[X])) hroot
  rw [degree_X_pow_sub_C (by norm_num)] at hdeg
  norm_num at hdeg

omit [Fact (Odd r)] in
/-- **The norm of `√A - y₀` to `K` is `y₀ ^ 2 - A`**, from the matrix of multiplication in the
basis `1, √A`. -/
theorem norm_sqrtA_sub (A y₀ : K) :
    Algebra.norm K (sqrtA K A - AdjoinRoot.of (X ^ 2 - C A : K[X]) y₀) = y₀ ^ 2 - A := by
  classical
  have hm : (X ^ 2 - C A : K[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hd : (X ^ 2 - C A : K[X]).natDegree = 2 := natDegree_X_pow_sub_C _
  let b := (AdjoinRoot.powerBasisAux' hm).reindex (finCongr hd)
  have hz : sqrtA K A - AdjoinRoot.of (X ^ 2 - C A : K[X]) y₀ =
      AdjoinRoot.mk (X ^ 2 - C A : K[X]) (X - C y₀) := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  have hb : ∀ j : Fin 2, b j = AdjoinRoot.mk (X ^ 2 - C A : K[X]) (X ^ (j : ℕ)) := by
    intro j
    rw [Module.Basis.reindex_apply, map_pow, AdjoinRoot.mk_X]
    exact (AdjoinRoot.powerBasis' hm).basis_eq_pow ((finCongr hd).symm j)
  have hrepr : ∀ (p : K[X]) (i : Fin 2),
      b.repr (AdjoinRoot.mk (X ^ 2 - C A : K[X]) p) i = (p %ₘ (X ^ 2 - C A)).coeff i := by
    intro p i
    rw [Module.Basis.repr_reindex_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
      AdjoinRoot.modByMonicHom_mk]
    rfl
  have hdeg2 : (X ^ 2 - C A : K[X]).degree = 2 := degree_X_pow_sub_C (by norm_num) _
  have m0 : (X - C y₀) * X ^ (0 : ℕ) %ₘ (X ^ 2 - C A) = X - C y₀ := by
    rw [pow_zero, mul_one, (modByMonic_eq_self_iff hm).mpr]
    rw [hdeg2, degree_X_sub_C]; norm_num
  have m1 : (X - C y₀) * X ^ (1 : ℕ) %ₘ (X ^ 2 - C A) = C A - C y₀ * X := by
    rw [modByMonic_eq_of_dvd_sub hm (p₂ := C A - C y₀ * X) ⟨1, by ring⟩,
      (modByMonic_eq_self_iff hm).mpr]
    rw [hdeg2]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
    · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two, hz]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hb, ← map_mul, hrepr]
  simp only [Fin.val_zero, Fin.val_one, m0, m1]
  simp [coeff_X, coeff_C]
  ring
/-- **C02 for the ideal of one `K`-rational point, at every prime of `F`.** For the curve
`y ^ 2 = x ^ r + A`, `A = 4 ^ (r - 1) * 5 ^ r`, a point `(x₀, y₀)` with `y₀ ≠ 0` whose ideal is
prime to `(x)`, and **any** prime `𝔔` of `F = K(√A)` (no condition at 5): `r` divides the
valuation at `𝔔` of the descent value `√A - y₀`. Lemma 8.2a for a divisor of one
point: `(√A - y₀) + (√A + y₀) = 2 √A = (2 √5) ^ r` and `(√A - y₀)(√A + y₀) = (-x₀) ^ r`. -/
theorem C02_pointIdeal (A : K) (hA : A = 4 ^ (r - 1) * 5 ^ r) [IsSmooth K r A]
    [Fact (Irreducible (X ^ 2 - C A : K[X]))] [NumberField (DescentAlg K A)]
    (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ r + A) (hy : y₀ ≠ 0)
    (hI : pointIdeal (ℓ := r) (A := A) x₀ y₀ ⊔ Ideal.span {CoordRing.x K r A} = ⊤)
    (𝔔 : HeightOneSpectrum (𝓞 (DescentAlg K A))) :
    𝔔.valuationOfNeZeroMod r
      (Additive.toMul (deltaClass (pointIdeal (ℓ := r) (A := A) x₀ y₀) hI)) = 1 := by
  have hr : Odd r := Fact.out
  have hsm := (inferInstance : IsSmooth K r A).ne_zero
  have h2 : (2 : K) ≠ 0 := by intro h0; apply hsm; rw [h0]; ring
  have hA0 : A ≠ 0 := by intro h0; apply hsm; rw [h0]; ring
  have h5 : (5 : K) ≠ 0 := by
    intro h0; apply hA0; rw [hA, h0, zero_pow hr.pos.ne', mul_zero]
  obtain ⟨w, hw⟩ := two_sqrtA_eq_pow hA h2 h5
  have ha0 : sqrtA K A - AdjoinRoot.of (X ^ 2 - C A : K[X]) y₀ ≠ 0 :=
    sub_ne_zero.mpr (sqrtA_ne_of y₀)
  have hb0 : sqrtA K A + AdjoinRoot.of (X ^ 2 - C A : K[X]) y₀ ≠ 0 := by
    rw [← sub_neg_eq_add, ← map_neg]
    exact sub_ne_zero.mpr (sqrtA_ne_of _)
  have hmul := pointValue_mul_conj (ℓ := r) x₀ y₀ h
  have hz0 : AdjoinRoot.of (X ^ 2 - C A : K[X]) x₀ ≠ 0 := by
    intro h0
    apply mul_ne_zero ha0 hb0
    rw [hmul, map_pow, h0, zero_pow hr.pos.ne', neg_zero]
  have hw0 : w ≠ 0 := by
    intro h0
    have hs0 : sqrtA K A ≠ 0 := by
      have := sqrtA_ne_of (A := A) 0
      rwa [map_zero] at this
    have h20 : (2 : DescentAlg K A) ≠ 0 := two_ne_zero
    apply mul_ne_zero h20 hs0
    rw [hw, h0, zero_pow hr.pos.ne']
  have hval : Additive.toMul (deltaClass (pointIdeal (ℓ := r) (A := A) x₀ y₀) hI) =
      (QuotientGroup.mk (Units.mk0 _ ha0) : (DescentAlg K A)ˣ ⧸
        (powMonoidHom r : (DescentAlg K A)ˣ →* (DescentAlg K A)ˣ).range) := by
    show (QuotientGroup.mk (isUnit_delta hI).unit : (DescentAlg K A)ˣ ⧸
        (powMonoidHom r : (DescentAlg K A)ˣ →* (DescentAlg K A)ˣ).range) = _
    congr 1
    exact Units.ext (delta_pointIdeal x₀ y₀ h hy)
  rw [hval, valuationOfNeZeroMod_mk_eq_one_iff]
  refine dvd_valuation_of_add_of_mul 𝔔 hr (Units.mk0 _ ha0) (Units.mk0 _ hb0) (Units.mk0 w hw0)
    (Units.mk0 _ (neg_ne_zero.mpr hz0)) ?_ ?_
  · simp only [Units.val_mk0]
    rw [← hw]
    ring
  · ext
    simp only [Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val]
    rw [hmul, hr.neg_pow, map_pow]

end Point

/-! ### C'. From maximal ideals to all ideals prime to `(x)` -/

section Factor

variable {K : Type} [Field K] {r : ℕ} [Fact (Odd r)] {A : K} [IsSmooth K r A]

omit [IsSmooth K r A] in
/-- `x` is not a unit of the coordinate ring (its reduction modulo `x` is `0`). -/
theorem span_x_ne_top [Nontrivial (DescentAlg K A)] :
    Ideal.span {CoordRing.x K r A} ≠ ⊤ := by
  intro h
  have hu : IsUnit (CoordRing.x K r A) := Ideal.span_singleton_eq_top.mp h
  have h0 := hu.map (modX (ℓ := r) (A := A))
  rw [modX_x] at h0
  exact not_isUnit_zero h0

theorem deltaClass_top (hI : (⊤ : Ideal (CoordRing K r A)) ⊔ Ideal.span {CoordRing.x K r A} = ⊤) :
    deltaClass (⊤ : Ideal (CoordRing K r A)) hI = 0 := by
  unfold deltaClass
  have h1 : (isUnit_delta hI).unit = 1 := Units.ext (delta_top (K := K) (ℓ := r) (A := A))
  rw [h1]
  exact (unitClass_eq_zero_iff r 1).mpr ⟨1, one_pow _⟩

/-- **Induction over the factorisation into maximal ideals.** A property of descent values that
holds at `0`, is closed under addition, and holds for the value of every maximal ideal prime to
`(x)`, holds for the value of every ideal prime to `(x)`: the coordinate ring is a Dedekind
domain, the descent value is additive (`deltaClass_mul`), and a factor of an ideal prime to `(x)`
is prime to `(x)`. -/
theorem deltaClass_induction [Nontrivial (DescentAlg K A)] (P : DescentTarget K A r → Prop)
    (h0 : P 0) (hadd : ∀ s t, P s → P t → P (s + t))
    (hmax : ∀ 𝔪 : Ideal (CoordRing K r A), 𝔪.IsMaximal →
      ∀ h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x K r A} = ⊤, P (deltaClass 𝔪 h𝔪))
    (I : Ideal (CoordRing K r A)) (hI : I ⊔ Ideal.span {CoordRing.x K r A} = ⊤) :
    P (deltaClass I hI) := by
  revert hI
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro hI
    rw [Submodule.zero_eq_bot, bot_sup_eq] at hI
    exact absurd hI span_x_ne_top
  | h₂ u hu =>
    intro hI
    obtain rfl : u = ⊤ := Ideal.isUnit_iff.mp hu
    rw [deltaClass_top]
    exact h0
  | h₃ a p ha hp ih =>
    intro hI
    have hpa : p ⊔ Ideal.span {CoordRing.x K r A} = ⊤ :=
      top_le_iff.mp (hI ▸ sup_le_sup_right Ideal.mul_le_left _)
    have haa : a ⊔ Ideal.span {CoordRing.x K r A} = ⊤ :=
      top_le_iff.mp (hI ▸ sup_le_sup_right Ideal.mul_le_right _)
    rw [deltaClass_mul hpa haa hI]
    refine hadd _ _ (hmax p ?_ hpa) (ih haa)
    exact Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp) hp.ne_zero

set_option maxHeartbeats 1000000 in
/-- **C02 reduced to maximal ideals.** The statement `C02_valuationDivisibleAny` (same binders,
same conclusion) from its case for maximal ideals of the coordinate ring. -/
theorem C02_valuationDivisibleAny_of_maximal (K : Type) [Field K] (r : ℕ) (hr : r.Prime)
    [Fact (Odd r)] (A : K) (hA : A = 4 ^ (r - 1) * 5 ^ r) [IsSmooth K r A]
    [Fact (Irreducible (X ^ 2 - C A : K[X]))] [NumberField (DescentAlg K A)]
    (I : Ideal (CoordRing K r A)) (hI : I ⊔ Ideal.span {CoordRing.x K r A} = ⊤)
    (𝔔 : HeightOneSpectrum (𝓞 (DescentAlg K A))) (h5 : (5 : 𝓞 (DescentAlg K A)) ∉ 𝔔.asIdeal)
    (hmax : ∀ 𝔪 : Ideal (CoordRing K r A), 𝔪.IsMaximal →
      ∀ h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x K r A} = ⊤,
      𝔔.valuationOfNeZeroMod (K := DescentAlg K A) r (Additive.toMul (deltaClass 𝔪 h𝔪)) = 1) :
    𝔔.valuationOfNeZeroMod r (Additive.toMul (deltaClass I hI)) = 1 := by
  let P : DescentTarget K A r → Prop := fun t =>
    𝔔.valuationOfNeZeroMod (K := DescentAlg K A) r (Additive.toMul t) = 1
  have h0 : P 0 := map_one (𝔔.valuationOfNeZeroMod (K := DescentAlg K A) r)
  have hadd : ∀ s t, P s → P t → P (s + t) := by
    intro s t hs ht
    show 𝔔.valuationOfNeZeroMod (K := DescentAlg K A) r (Additive.toMul s * Additive.toMul t) = 1
    rw [map_mul, hs, ht, one_mul]
  exact deltaClass_induction P h0 hadd hmax I hI

set_option maxHeartbeats 1000000 in
/-- **C02 reduced to the maximal ideals that are not ideals of rational points.** The statement
`C02_valuationDivisibleAny` (same binders, same conclusion) from its case for maximal ideals of
the coordinate ring that are not the ideal of a point `(x₀, y₀)` over `K` with `y₀ ≠ 0`; the
ideals of such points are covered by `C02_pointIdeal`. -/
theorem C02_valuationDivisibleAny_of_nonpoint (K : Type) [Field K] (r : ℕ) (hr : r.Prime)
    [Fact (Odd r)] (A : K) (hA : A = 4 ^ (r - 1) * 5 ^ r) [IsSmooth K r A]
    [Fact (Irreducible (X ^ 2 - C A : K[X]))] [NumberField (DescentAlg K A)]
    (I : Ideal (CoordRing K r A)) (hI : I ⊔ Ideal.span {CoordRing.x K r A} = ⊤)
    (𝔔 : HeightOneSpectrum (𝓞 (DescentAlg K A))) (h5 : (5 : 𝓞 (DescentAlg K A)) ∉ 𝔔.asIdeal)
    (hmax : ∀ 𝔪 : Ideal (CoordRing K r A), 𝔪.IsMaximal →
      (¬∃ x₀ y₀ : K, y₀ ^ 2 = x₀ ^ r + A ∧ y₀ ≠ 0 ∧ 𝔪 = pointIdeal (ℓ := r) (A := A) x₀ y₀) →
      ∀ h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x K r A} = ⊤,
      𝔔.valuationOfNeZeroMod (K := DescentAlg K A) r (Additive.toMul (deltaClass 𝔪 h𝔪)) = 1) :
    𝔔.valuationOfNeZeroMod r (Additive.toMul (deltaClass I hI)) = 1 := by
  refine C02_valuationDivisibleAny_of_maximal K r hr A hA I hI 𝔔 h5 (fun 𝔪 h𝔪 h𝔪x => ?_)
  by_cases hp : ∃ x₀ y₀ : K, y₀ ^ 2 = x₀ ^ r + A ∧ y₀ ≠ 0 ∧
      𝔪 = pointIdeal (ℓ := r) (A := A) x₀ y₀
  · obtain ⟨x₀, y₀, h, hy, rfl⟩ := hp
    exact C02_pointIdeal A hA x₀ y₀ h hy h𝔪x 𝔔
  · exact hmax 𝔪 h𝔪 hp h𝔪x

end Factor

/-! ### D. G07 from two statements about the west's `deltaClass` -/

section G07

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **G07 reduced to the west.** For the curve of the theorem: if (V) `r` divides the valuation
of `deltaClass I` at every prime of `F` and (N) `deltaClass I` has a representative whose norm to
`K` is an `r`-th power, for every ideal `I` prime to `(x)` of the coordinate ring over
`K = ℚ(ζ_r)`, then the descent values lie in `𝒬`. -/
theorem G07_of_west (h7 : 7 ≤ r) (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S)
    (b : 𝔇.Anchor a)
    (hval : ∀ [IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r)]
      [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
      (I : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r)))
      (hI : I ⊔ Ideal.span {CoordRing.x (Kg r) r ((Ar r : ℤ) : Kg r)} = ⊤)
      (𝔔 : HeightOneSpectrum (𝓞 (Fg r (Ar r)))),
      𝔔.valuationOfNeZeroMod (K := Fg r (Ar r)) r (Additive.toMul (deltaClass I hI)) = 1)
    (hnorm : ∀ [IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r)]
      (I : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r)))
      (hI : I ⊔ Ideal.span {CoordRing.x (Kg r) r ((Ar r : ℤ) : Kg r)} = ⊤),
      ∃ (u : (Fg r (Ar r))ˣ) (c : Kg r), unitClass r u = deltaClass I hI ∧
        Algebra.norm (Kg r) (u : Fg r (Ar r)) = c ^ r) :
    𝔇.PhiInQ := by
  have : IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r) :=
    isSmooth_intCast (Kg r) (NeZero.ne r) (Ar_ne_zero r)
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X])) :=
    ⟨C05_irreducible_global' r h7⟩
  have : NumberField (Fg r (Ar r)) := numberField_Fg (Ar r)
  intro D
  rw [b.inQ_tie]
  obtain ⟨m, y, hxy⟩ := Compl.exists_eq_of_add_smul r (a.eK D)
  obtain ⟨I, hI, rfl⟩ := exists_mk0_eq_and_primeToX m
  have hD : D = a.eK.symm (Compl.of r _ (Additive.ofMul (ClassGroup.mk0 I))) +
      (r : ℤ) • a.eK.symm y := by
    apply a.eK.injective
    rw [map_add, map_zsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hxy]
  have hΦ : b.eT (𝔇.Φ D) = deltaClass (I : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r))) hI := by
    rw [hD, map_add, map_zsmul, b.zsmul_T, add_zero, b.Φ_tie I hI]
  rw [hΦ]
  exact ⟨hnorm _ hI, fun 𝔔 => hval _ hI 𝔔⟩

set_option maxHeartbeats 1000000 in
/-- **G07 from C02.** The valuation condition of `G07_of_west` split at 5: C02 (the skeleton's
statement, word for word, as a hypothesis) for the primes of `F` not above 5, and the same
divisibility at the primes above 5 (Lemma 8.3(a) derives it from the norm condition
and the ramification of 5 in `F / K`). -/
theorem G07_of_C02 (h7 : 7 ≤ r)
    (hC02 : ∀ (K : Type) [Field K] (ℓ : ℕ) (_hℓ : ℓ.Prime) [Fact (Odd ℓ)]
      (A : K) (_hA : A = 4 ^ (ℓ - 1) * 5 ^ ℓ) [IsSmooth K ℓ A]
      [Fact (Irreducible (X ^ 2 - C A : K[X]))] [NumberField (DescentAlg K A)]
      (I : Ideal (CoordRing K ℓ A)) (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
      (𝔔 : HeightOneSpectrum (𝓞 (DescentAlg K A))) (_h5 : (5 : 𝓞 (DescentAlg K A)) ∉ 𝔔.asIdeal),
      𝔔.valuationOfNeZeroMod (K := DescentAlg K A) ℓ (Additive.toMul (deltaClass I hI)) = 1)
    (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S)
    (b : 𝔇.Anchor a)
    (hfive : ∀ [IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r)]
      [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
      (I : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r)))
      (hI : I ⊔ Ideal.span {CoordRing.x (Kg r) r ((Ar r : ℤ) : Kg r)} = ⊤)
      (𝔔 : HeightOneSpectrum (𝓞 (Fg r (Ar r)))) (_h5 : (5 : 𝓞 (Fg r (Ar r))) ∈ 𝔔.asIdeal),
      𝔔.valuationOfNeZeroMod (K := Fg r (Ar r)) r
        (Additive.toMul (deltaClass (K := Kg r) (ℓ := r) (A := ((Ar r : ℤ) : Kg r)) I hI)) = 1)
    (hnorm : ∀ [IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r)]
      (I : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r)))
      (hI : I ⊔ Ideal.span {CoordRing.x (Kg r) r ((Ar r : ℤ) : Kg r)} = ⊤),
      ∃ (u : (Fg r (Ar r))ˣ) (c : Kg r), unitClass r u = deltaClass I hI ∧
        Algebra.norm (Kg r) (u : Fg r (Ar r)) = c ^ r) :
    𝔇.PhiInQ := by
  refine G07_of_west h7 S a 𝔇 b (fun I hI 𝔔 => ?_) hnorm
  by_cases h5 : (5 : 𝓞 (Fg r (Ar r))) ∈ 𝔔.asIdeal
  · exact hfive I hI 𝔔 h5
  · exact hC02 (Kg r) r Fact.out ((Ar r : ℤ) : Kg r) (by push_cast [Ar]; ring) I hI 𝔔 h5

/-- **G07 reduced to maximal ideals.** For the curve of the theorem: if the descent value of
every maximal ideal prime to `(x)` of the coordinate ring over `K = ℚ(ζ_r)` lies in `𝒬`
(`inQStd`), then every descent value lies in `𝒬`. -/
theorem G07_of_maximal (h7 : 7 ≤ r) (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S)
    (b : 𝔇.Anchor a)
    (hmax : ∀ [IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r)]
      [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
      (𝔪 : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r))), 𝔪.IsMaximal →
      ∀ h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x (Kg r) r ((Ar r : ℤ) : Kg r)} = ⊤,
      inQStd r (Ar r) (deltaClass 𝔪 h𝔪)) :
    𝔇.PhiInQ := by
  have : IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r) :=
    isSmooth_intCast (Kg r) (NeZero.ne r) (Ar_ne_zero r)
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X])) :=
    ⟨C05_irreducible_global' r h7⟩
  have : NumberField (Fg r (Ar r)) := numberField_Fg (Ar r)
  intro D
  rw [b.inQ_tie]
  obtain ⟨m, y, hxy⟩ := Compl.exists_eq_of_add_smul r (a.eK D)
  obtain ⟨I, hI, rfl⟩ := exists_mk0_eq_and_primeToX m
  have hD : D = a.eK.symm (Compl.of r _ (Additive.ofMul (ClassGroup.mk0 I))) +
      (r : ℤ) • a.eK.symm y := by
    apply a.eK.injective
    rw [map_add, map_zsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hxy]
  have hΦ : b.eT (𝔇.Φ D) = deltaClass (I : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r))) hI := by
    rw [hD, map_add, map_zsmul, b.zsmul_T, add_zero, b.Φ_tie I hI]
  rw [hΦ]
  exact deltaClass_induction (inQStd r (Ar r)) inQStd_zero' (fun _ _ hs ht => inQStd_add hs ht)
    (fun 𝔪 h𝔪 h𝔪x => hmax 𝔪 h𝔪 h𝔪x) _ hI

omit [Fact r.Prime] in
/-- **The descent value of the ideal of one rational point lies in `𝒬`.** For a point
`(x₀, y₀)` of `y ^ 2 = x ^ r + A_r` over `K = ℚ(ζ_r)` with `y₀ ≠ 0` whose ideal is prime to
`(x)`: the representative `√A - y₀` has norm `y₀ ^ 2 - A_r = x₀ ^ r`, and `r` divides its
valuation at every prime of `F` (`C02_pointIdeal`). -/
theorem inQStd_pointIdeal [IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r)]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
    (x₀ y₀ : Kg r) (h : y₀ ^ 2 = x₀ ^ r + ((Ar r : ℤ) : Kg r)) (hy : y₀ ≠ 0)
    (hI : pointIdeal (ℓ := r) (A := ((Ar r : ℤ) : Kg r)) x₀ y₀ ⊔
      Ideal.span {CoordRing.x (Kg r) r ((Ar r : ℤ) : Kg r)} = ⊤) :
    inQStd r (Ar r) (deltaClass (pointIdeal (ℓ := r) (A := ((Ar r : ℤ) : Kg r)) x₀ y₀) hI) := by
  refine ⟨⟨(isUnit_delta hI).unit, x₀, rfl, ?_⟩, fun 𝔔 => ?_⟩
  · rw [IsUnit.unit_spec, delta_pointIdeal x₀ y₀ h hy, norm_sqrtA_sub, h]
    ring
  · exact C02_pointIdeal ((Ar r : ℤ) : Kg r) (by push_cast [Ar]; ring) x₀ y₀ h hy hI 𝔔

/-- **G07 reduced to the maximal ideals that are not ideals of rational points.** As
`G07_of_maximal`, with the hypothesis only for maximal ideals prime to `(x)` that are not the
ideal of a point `(x₀, y₀)` over `K` with `y₀ ≠ 0` (those are covered by
`inQStd_pointIdeal`). -/
theorem G07_of_maximal_nonpoint (h7 : 7 ≤ r) (S : Setting r (Ar r)) (a : S.Anchor)
    (𝔇 : DescentData S) (b : 𝔇.Anchor a)
    (hmax : ∀ [IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r)]
      [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
      (𝔪 : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r))), 𝔪.IsMaximal →
      (¬∃ x₀ y₀ : Kg r, y₀ ^ 2 = x₀ ^ r + ((Ar r : ℤ) : Kg r) ∧ y₀ ≠ 0 ∧
        𝔪 = pointIdeal (ℓ := r) (A := ((Ar r : ℤ) : Kg r)) x₀ y₀) →
      ∀ h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x (Kg r) r ((Ar r : ℤ) : Kg r)} = ⊤,
      inQStd r (Ar r) (deltaClass 𝔪 h𝔪)) :
    𝔇.PhiInQ := by
  refine G07_of_maximal h7 S a 𝔇 b (fun 𝔪 h𝔪 h𝔪x => ?_)
  by_cases hp : ∃ x₀ y₀ : Kg r, y₀ ^ 2 = x₀ ^ r + ((Ar r : ℤ) : Kg r) ∧ y₀ ≠ 0 ∧
      𝔪 = pointIdeal (ℓ := r) (A := ((Ar r : ℤ) : Kg r)) x₀ y₀
  · obtain ⟨x₀, y₀, h, hy, rfl⟩ := hp
    exact inQStd_pointIdeal x₀ y₀ h hy h𝔪x
  · exact hmax 𝔪 h𝔪 hp h𝔪x

end G07


end GenFermat.Bridge

end
