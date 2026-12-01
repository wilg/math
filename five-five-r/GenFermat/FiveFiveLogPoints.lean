/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeLogData
public import GenFermat.FiveFiveBridgeAnchor
public import GenFermat.OddHyperellipticDescentMap
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
# LOG-e1 reduced to two smaller statements

Skeleton the bridge specification, statement `LOGe1_points`;

Every proof in this file is complete. The theorem
`LOGe1_points_of_kummer_point` is the skeleton's statement `LOGe1_points`, word for word, with
two hypotheses added after its own:

* `KummerUnr r A` (textbook fact, local Kummer theory in the unramified quadratic ring
  `U = ℤ_r[√A]`): a `u ∈ U` with `u ^ (r ^ 2 - 1) = 1 + r e` and `e ≡ 0 (mod r)` is an `r`-th
  power in `U`.
* `PointCong r A` (ours; formulas (7.1), (7.2) and the comparison, made into one
  congruence): for a `ℤ_r`-point `(x, y)` with `y` a unit,
  `(√A - y) ^ (r ^ 2 - 1) = 1 + r e` with `e ≡ -(1/2) Ω₁((x ^ m / (m y))_m) · √A (mod r)`.

Neither mentions the Jacobian, the field `K_λ` or a sum over points. What is proved here: the
descent value of each point is the class of `√A - y` (`J.descent_ofPoint`), the integers `n_i`
may be replaced by their residues modulo `r`, the "first-order part modulo `r`" of
`u ^ (r ^ 2 - 1)` is additive along products, and an `r`-th power in `U` maps to an `r`-th power
in `L = K_λ(√A)`.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false

open Finset Polynomial
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag GenFermat.OddHyperelliptic

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-! ### The rings -/

variable (r) in
/-- The ring `U = ℤ_r[√A] = ℤ_r[X] / (X ^ 2 - A)`. -/
abbrev UA (A : ℤ) : Type := AdjoinRoot (X ^ 2 - C (A : ℤ_[r]))

variable (r) in
/-- Its reduction `U / r U = 𝔽_r[X] / (X ^ 2 - A)`. -/
abbrev UAbar (A : ℤ) : Type := AdjoinRoot (X ^ 2 - C (A : ZMod r))

variable (r) in
/-- Reduction modulo `r`, `U → U / r U`, coefficientwise. -/
noncomputable def rhoA (A : ℤ) : UA r A →+* UAbar r A :=
  AdjoinRoot.map PadicInt.toZMod _ _ (by simp)

variable (r) in
/-- The ring map `ℤ_r → K_λ`. -/
noncomputable def toKl : ℤ_[r] →+* Kl r := (algebraMap ℚ_[r] (Kl r)).comp PadicInt.Coe.ringHom

variable (r) in
/-- The ring map `U → L = K_λ[X] / (X ^ 2 - A)`, `√A ↦ √A`. -/
noncomputable def iotaA (A : ℤ) : UA r A →+* DescentAlg (Kl r) (A : Kl r) :=
  AdjoinRoot.map (toKl r) _ _ (by simp)

/-- The vector `(x ^ m / (m y))_m` modulo `r`, the one the skeleton's statement uses. -/
noncomputable def pointVec (x y : ℤ_[r]) : ℕ → ZMod r :=
  fun m => PadicInt.toZMod x ^ m * ((m : ZMod r) * PadicInt.toZMod y)⁻¹

/-! ### The two hypotheses -/

variable (r) in
/-- **Local Kummer theory in `ℤ_r[√A]`, `A` a non-residue (textbook fact).** If
`u ^ (r ^ 2 - 1) = 1 + r e` with `e ≡ 0 (mod r)`, then `u` is an `r`-th power in `U`. (On paper:
`u ^ (r ^ 2 - 1) ∈ 1 + r ^ 2 U`, which consists of `r`-th powers by the binomial series, and
`u = (u ^ r) ^ r · (u ^ (r ^ 2 - 1))⁻¹`.) -/
def KummerUnr (A : ℤ) : Prop :=
  legendreSym r A = -1 → ∀ u : UA r A,
    (∃ e : UA r A, u ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧ rhoA r A e = 0) →
      ∃ v : UA r A, v ^ r = u

variable (r) in
/-- **The congruence at one point (ours: (7.1), (7.2) and the comparison).** For a
`ℤ_r`-point `(x, y)` of `y ^ 2 = x ^ r + A` with `y` a unit,
`(√A - y) ^ (r ^ 2 - 1) = 1 + r e` with `e ≡ -(1/2) Ω₁((x ^ m / (m y))_m) · √A (mod r)`.
Computed at 5,004 points on nine curves. -/
def PointCong (A : ℤ) : Prop :=
  legendreSym r A = -1 → ∀ x y : ℤ_[r], y ^ 2 = x ^ r + (A : ℤ_[r]) → IsUnit y →
    ∃ e : UA r A, (AdjoinRoot.root _ - AdjoinRoot.of _ y) ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧
      rhoA r A e = (-(2 : ZMod r)⁻¹ * Omega1 r (A : ZMod r) (gammaA r A) (pointVec x y)) •
        AdjoinRoot.root (X ^ 2 - C (A : ZMod r))

/-! ### The first-order part is additive -/

theorem rhoA_natCast_r (A : ℤ) : rhoA r A (r : UA r A) = 0 := by
  rw [map_natCast, ← map_natCast (AdjoinRoot.of (X ^ 2 - C (A : ZMod r))) r, ZMod.natCast_self,
    map_zero]

theorem good_one (A : ℤ) :
    ∃ e : UA r A, (1 : UA r A) ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧ rhoA r A e = 0 :=
  ⟨0, by simp, by simp⟩

theorem good_mul {A : ℤ} {u v : UA r A} {a b : UAbar r A}
    (hu : ∃ e : UA r A, u ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧ rhoA r A e = a)
    (hv : ∃ e : UA r A, v ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧ rhoA r A e = b) :
    ∃ e : UA r A, (u * v) ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧ rhoA r A e = a + b := by
  obtain ⟨e, he, rfl⟩ := hu
  obtain ⟨f, hf, rfl⟩ := hv
  refine ⟨e + f + (r : UA r A) * e * f, ?_, ?_⟩
  · rw [mul_pow, he, hf]; ring
  · rw [map_add, map_add, map_mul, map_mul, rhoA_natCast_r, zero_mul, zero_mul, add_zero]

theorem good_pow {A : ℤ} {u : UA r A} {a : UAbar r A}
    (hu : ∃ e : UA r A, u ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧ rhoA r A e = a) (k : ℕ) :
    ∃ e : UA r A, (u ^ k) ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧ rhoA r A e = k • a := by
  induction k with
  | zero => simpa using good_one (r := r) A
  | succ k ih => rw [pow_succ u k, succ_nsmul a k]; exact good_mul ih hu

theorem good_prod {A : ℤ} {ι : Type*} (s : Finset ι) (u : ι → UA r A) (a : ι → UAbar r A)
    (k : ι → ℕ)
    (hu : ∀ i, ∃ e : UA r A, u i ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧ rhoA r A e = a i) :
    ∃ e : UA r A, (∏ i ∈ s, u i ^ k i) ^ (r ^ 2 - 1) = 1 + (r : UA r A) * e ∧
      rhoA r A e = ∑ i ∈ s, k i • a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_one (r := r) A
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    exact good_mul (good_pow (hu j) (k j)) ih

/-! ### Classes in the descent target -/

theorem unitClass_npow' {K : Type} [Field K] {B : K} (ℓ : ℕ) (u : (DescentAlg K B)ˣ) (n : ℕ) :
    unitClass ℓ (u ^ n) = n • unitClass ℓ u := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; rfl
  | succ n ih => rw [pow_succ, unitClass_mul, ih, succ_nsmul]

theorem unitClass_prod' {K : Type} [Field K] {B : K} {ι : Type*} (ℓ : ℕ) (s : Finset ι)
    (u : ι → (DescentAlg K B)ˣ) (k : ι → ℕ) :
    unitClass ℓ (∏ i ∈ s, u i ^ k i) = ∑ i ∈ s, k i • unitClass ℓ (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty]; rfl
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj, unitClass_mul, ih, unitClass_npow']

/-- In a group killed by `r`, `n • t = (n % r).toNat • t`. -/
theorem zsmul_eq_mod {M : Type*} [AddCommGroup M] {t : M} (ht : r • t = 0) (n : ℤ) :
    n • t = (n % (r : ℤ)).toNat • t := by
  have hr : (r : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  have h0 : 0 ≤ n % (r : ℤ) := Int.emod_nonneg n hr
  conv_lhs => rw [← Int.mul_ediv_add_emod n r]
  rw [add_zsmul, mul_comm, mul_smul, natCast_zsmul, ht, smul_zero, zero_add,
    ← natCast_zsmul, Int.toNat_of_nonneg h0]

/-! ### The theorem -/

/-- **LOG-e1, from `KummerUnr` and `PointCong`.** The statement of `LOGe1_points` in
the bridge specification, word for word, with the two hypotheses in front. -/
theorem LOGe1_points_of_kummer_point (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth (Kl r) r (A : Kl r)] (k : ℕ) (px py : Fin k → ℤ_[r]) (n : Fin k → ℤ)
    (hc : ∀ i, py i ^ 2 = px i ^ r + (A : ℤ_[r])) (hu : ∀ i, IsUnit (py i))
    (h : ∑ i, (n i : ZMod r) * Omega1 r (A : ZMod r) (gammaA r A)
        (fun m => PadicInt.toZMod (px i) ^ m * ((m : ZMod r) * PadicInt.toZMod (py i))⁻¹) = 0)
    (hK : KummerUnr r A) (hP : PointCong r A) :
    ∑ i, n i • J.descent (ofPoint (ℓ := r) (A := (A : Kl r))
      (algebraMap ℚ_[r] (Kl r) (px i)) (algebraMap ℚ_[r] (Kl r) (py i))) = 0 := by
  have hr0 : r ≠ 0 := NeZero.ne r
  have hinj : Function.Injective (toKl r) := by
    intro a b hab
    exact Subtype.ext ((algebraMap ℚ_[r] (Kl r)).injective hab)
  -- the curve, `x ≠ 0` and `y ≠ 0` over `K_λ`
  have hcK : ∀ i, toKl r (py i) ^ 2 = toKl r (px i) ^ r + (A : Kl r) := by
    intro i
    have := congrArg (toKl r) (hc i)
    rwa [map_add, map_pow, map_pow, map_intCast] at this
  have hxK : ∀ i, toKl r (px i) ≠ 0 := by
    intro i hx
    have hx0 : px i = 0 := hinj (by rw [hx, map_zero])
    have h1 := congrArg PadicInt.toZMod (hc i)
    rw [hx0, zero_pow hr0, zero_add, map_pow, map_intCast] at h1
    exact (legendreSym.eq_neg_one_iff r).mp hA ⟨PadicInt.toZMod (py i), by rw [← h1, sq]⟩
  have hyK : ∀ i, toKl r (py i) ≠ 0 := by
    intro i hy
    have hy0 : py i = 0 := hinj (by rw [hy, map_zero])
    exact not_isUnit_zero (hy0 ▸ hu i)
  -- the descent value of each point
  set u : Fin k → (DescentAlg (Kl r) (A : Kl r))ˣ :=
    fun i => (isUnit_pointValue (hcK i) (hxK i)).unit with hu_def
  have hdesc : ∀ i, J.descent (ofPoint (ℓ := r) (A := (A : Kl r))
      (algebraMap ℚ_[r] (Kl r) (px i)) (algebraMap ℚ_[r] (Kl r) (py i))) = unitClass r (u i) :=
    fun i => J.descent_ofPoint (hcK i) (hxK i) (hyK i)
  simp_rw [hdesc]
  -- replace `n i` by its residue modulo `r`
  set kk : Fin k → ℕ := fun i => (n i % (r : ℤ)).toNat with hkk
  have hn : ∀ i, n i • unitClass r (u i) = kk i • unitClass r (u i) :=
    fun i => zsmul_eq_mod (M := DescentTarget (Kl r) (A : Kl r) r) (nsmul_descentTarget r _) (n i)
  simp_rw [hn]
  rw [← unitClass_prod']
  -- the first-order part of the product
  set w : Fin k → UA r A := fun i => AdjoinRoot.root _ - AdjoinRoot.of _ (py i) with hw
  obtain ⟨e, he, hρ⟩ := good_prod (r := r) (A := A) univ w
    (fun i => (-(2 : ZMod r)⁻¹ * Omega1 r (A : ZMod r) (gammaA r A) (pointVec (px i) (py i))) •
      AdjoinRoot.root (X ^ 2 - C (A : ZMod r))) kk
    (fun i => hP hA (px i) (py i) (hc i) (hu i))
  have hρ0 : rhoA r A e = 0 := by
    rw [hρ]
    have hkn : ∀ i, ((kk i : ℕ) : ZMod r) = (n i : ZMod r) := by
      intro i
      have h0 : 0 ≤ n i % (r : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hr0)
      rw [hkk]
      simp only
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, ZMod.intCast_mod]
    have : ∀ i, kk i • ((-(2 : ZMod r)⁻¹ * Omega1 r (A : ZMod r) (gammaA r A)
        (pointVec (px i) (py i))) • AdjoinRoot.root (X ^ 2 - C (A : ZMod r))) =
        ((-(2 : ZMod r)⁻¹) * ((n i : ZMod r) * Omega1 r (A : ZMod r) (gammaA r A)
          (pointVec (px i) (py i)))) • AdjoinRoot.root (X ^ 2 - C (A : ZMod r)) := by
      intro i
      rw [← Nat.cast_smul_eq_nsmul (ZMod r), smul_smul, hkn]
      congr 1; ring
    simp_rw [this]
    rw [← sum_smul, ← mul_sum]
    have h' : ∑ i, (n i : ZMod r) * Omega1 r (A : ZMod r) (gammaA r A) (pointVec (px i) (py i))
        = 0 := h
    rw [h', mul_zero, zero_smul]
  obtain ⟨v, hv⟩ := hK hA _ ⟨e, he, hρ0⟩
  -- map to `L`
  have hιw : ∀ i, iotaA r A (w i) = (u i : DescentAlg (Kl r) (A : Kl r)) := by
    intro i
    simp only [hw, hu_def, IsUnit.unit_spec, map_sub, iotaA, AdjoinRoot.map_root,
      AdjoinRoot.map_of]
  have hvL : (iotaA r A v) ^ r = ((∏ i, u i ^ kk i : (DescentAlg (Kl r) (A : Kl r))ˣ) :
      DescentAlg (Kl r) (A : Kl r)) := by
    rw [← map_pow, hv, map_prod, Units.coe_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow, hιw, Units.val_pow_eq_pow_val]
  have hunit : IsUnit (iotaA r A v) :=
    (isUnit_pow_iff hr0).mp (hvL ▸ Units.isUnit _)
  exact (unitClass_eq_zero_iff r _).mpr ⟨hunit.unit, Units.ext (by simpa using hvL)⟩

/-! ### `KummerUnr` from a smaller statement -/

theorem adjoinRoot_map_mk {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X])
    (q : S[X]) (h : q ∣ p.map f) (g : R[X]) :
    AdjoinRoot.map f p q h (AdjoinRoot.mk p g) = AdjoinRoot.mk q (g.map f) := by
  simp only [AdjoinRoot.map, AdjoinRoot.lift_mk]
  rw [← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]

theorem rhoA_eq_zero {A : ℤ} {e : UA r A} (he : rhoA r A e = 0) :
    ∃ f : UA r A, e = (r : UA r A) * f := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective e
  rw [rhoA, adjoinRoot_map_mk, AdjoinRoot.mk_eq_zero] at he
  obtain ⟨c', hc'⟩ := he
  obtain ⟨c, rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective PadicInt.toZMod) c'
  set d := p - (X ^ 2 - C (A : ℤ_[r])) * c with hd
  have hcoef : ∀ n, d.coeff n ∈ Ideal.span {(r : ℤ_[r])} := by
    intro n
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    have : d.map PadicInt.toZMod = 0 := by
      rw [hd, Polynomial.map_sub, Polynomial.map_mul, hc']; simp
    rw [← Polynomial.coeff_map, this, coeff_zero]
  have hdC : d ∈ Ideal.span {C (r : ℤ_[r])} := by
    rw [← Set.image_singleton, ← Ideal.map_span]
    exact (Ideal.mem_map_C_iff).mpr hcoef
  obtain ⟨d', hd'⟩ := Ideal.mem_span_singleton.mp hdC
  refine ⟨AdjoinRoot.mk _ d', ?_⟩
  have hp : p = (X ^ 2 - C (A : ℤ_[r])) * c + C (r : ℤ_[r]) * d' := by
    rw [← hd']; ring
  rw [hp, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, map_mul, AdjoinRoot.mk_C,
    map_natCast]

variable (r) in
/-- **Every element of `1 + r ^ 2 U` has an inverse that is an `r`-th power (textbook fact).**
On paper: the binomial series of `(1 + t) ^ (-1/r)` converges for `t ∈ r ^ 2 U`, or Hensel's
lemma for `((1 + r Y) ^ r (1 + r ^ 2 f) - 1) / r ^ 2`, whose reduction is `Y + f`. -/
def InvPowUnr (A : ℤ) : Prop :=
  legendreSym r A = -1 → ∀ f : UA r A, ∃ v : UA r A, v ^ r * (1 + (r : UA r A) ^ 2 * f) = 1

/-- `KummerUnr` follows from `InvPowUnr`: `u = (u ^ r v) ^ r` when `u ^ (r ^ 2 - 1) = 1 + r ^ 2 f`
and `v ^ r (1 + r ^ 2 f) = 1`. -/
theorem kummerUnr_of_invPow {A : ℤ} (h : InvPowUnr r A) : KummerUnr r A := by
  intro hA u ⟨e, he, hρ⟩
  obtain ⟨f, rfl⟩ := rhoA_eq_zero hρ
  obtain ⟨v, hv⟩ := h hA f
  refine ⟨u ^ r * v, ?_⟩
  have h1 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne r))
  have hN : u ^ (r ^ 2) = u * u ^ (r ^ 2 - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc (u ^ r * v) ^ r = u ^ (r ^ 2) * v ^ r := by rw [mul_pow, ← pow_mul, ← sq r]
    _ = u * (v ^ r * (1 + (r : UA r A) ^ 2 * f)) := by rw [hN, he]; ring
    _ = u := by rw [hv, mul_one]

/-- **LOG-e1, from `InvPowUnr` and `PointCong`.** The statement of `LOGe1_points`, word for word,
with the two hypotheses added after its own. -/
theorem LOGe1_points_of_invPow_point (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth (Kl r) r (A : Kl r)] (k : ℕ) (px py : Fin k → ℤ_[r]) (n : Fin k → ℤ)
    (hc : ∀ i, py i ^ 2 = px i ^ r + (A : ℤ_[r])) (hu : ∀ i, IsUnit (py i))
    (h : ∑ i, (n i : ZMod r) * Omega1 r (A : ZMod r) (gammaA r A)
        (fun m => PadicInt.toZMod (px i) ^ m * ((m : ZMod r) * PadicInt.toZMod (py i))⁻¹) = 0)
    (hK : InvPowUnr r A) (hP : PointCong r A) :
    ∑ i, n i • J.descent (ofPoint (ℓ := r) (A := (A : Kl r))
      (algebraMap ℚ_[r] (Kl r) (px i)) (algebraMap ℚ_[r] (Kl r) (py i))) = 0 :=
  LOGe1_points_of_kummer_point h7 A hA k px py n hc hu h (kummerUnr_of_invPow hK) hP

end GenFermat.Bridge
