/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeDescentQ
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm
import Mathlib.Tactic

/-!
# Gaps C02n and G07n of the bridge: maximal ideals that are not rational points

Skeleton the bridge specification;

Every proof in this file is complete. Proved: `C02n_valuationDivisible_nonpoint_proved`
and `G07n_inQ_nonpoint_proved`, the skeleton's `C02n` and `G07n` word for word (neither uses
`h5` or `hnp`). For a maximal ideal `𝔪` prime to `(x)` with `𝔪 ∩ K[y] = (P)`: if `y ^ 2 - A` is
not an `r`-th power modulo `P`, then `𝔪 = (P(y))` and its class is `0`; otherwise its descent
value is `P(√A) ^ k`, `P` divides some `g ^ r - (y ^ 2 - A)`, and Lemma 8.2a is run in
`F[X] / (Q)` for each monic irreducible factor `Q` of `P` over `F`, with Tau Ceti's
`valuation_norm` for the norm back to `F`. The norm of `P(√A)` to `K` is an `r`-th power in `K`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain

/-! ### N. The valuation of a norm -/

section NormVal

open IsDedekindDomain.HeightOneSpectrum

/-- **`n` divides the valuation of a norm** in an extension of number fields `E / F`, when it
divides the valuation of the element at every prime of `E` (Tau Ceti's `valuation_norm`:
`ord_v (N z) = Σ_{w ∣ v} f(w ∣ v) ord_w z`). -/
theorem dvd_valuation_norm {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (n : ℕ) (z : Eˣ)
    (hz : ∀ w : HeightOneSpectrum (𝓞 E), (n : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero z))
    (v : HeightOneSpectrum (𝓞 F)) :
    (n : ℤ) ∣ Multiplicative.toAdd
      (v.valuationOfNeZero (Units.map (Algebra.norm F : E →* F) z)) := by
  classical
  have hfin : Finite {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal} := by
    refine Finite.of_injective (β := v.asIdeal.primesOver (𝓞 E))
      (fun w => ⟨w.val.asIdeal, w.val.isPrime, w.property⟩) ?_
    intro a b hab
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    exact congrArg Subtype.val hab
  letI : Fintype {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal} :=
    Fintype.ofFinite _
  have h := v.valuation_norm (K := F) (L := E) (B := 𝓞 E) (z : E)
  have e1 : v.valuation F (Algebra.norm F (z : E)) =
      ((v.valuationOfNeZero (Units.map (Algebra.norm F : E →* F) z) : Multiplicative ℤ) :
        WithZero (Multiplicative ℤ)) := by
    rw [valuationOfNeZero_eq]; rfl
  have e2 : ∀ w : HeightOneSpectrum (𝓞 E), w.valuation E (z : E) =
      ((w.valuationOfNeZero z : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) :=
    fun w => (valuationOfNeZero_eq w z).symm
  simp only [e2] at h
  rw [e1] at h
  have h' : v.valuationOfNeZero (Units.map (Algebra.norm F : E →* F) z) =
      ∏ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal},
        (w.val.valuationOfNeZero z) ^ w.val.asIdeal.inertiaDeg (𝓞 F) := by
    apply WithZero.coe_injective
    rw [h]
    have hm := map_prod (WithZero.coeMonoidHom (α := Multiplicative ℤ))
      (fun w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal} =>
        (w.val.valuationOfNeZero z) ^ w.val.asIdeal.inertiaDeg (𝓞 F)) Finset.univ
    simp only [WithZero.coeMonoidHom_apply, WithZero.coe_pow] at hm
    exact hm.symm
  rw [h', toAdd_prod]
  refine Finset.dvd_sum (fun w _ => ?_)
  rw [toAdd_pow, nsmul_eq_mul]
  exact Dvd.dvd.mul_left (hz w.val) _

end NormVal

/-! ### P. One irreducible factor over `F` -/

section Core

variable {F : Type*} [Field F]

/-- **The norm of `s - β`** for `β` the root of a monic `Q` in `F[X] / (Q)`: `Q(s)`. -/
theorem norm_of_sub_root_adjoin (Q : F[X]) (hQ : Q.Monic) (s : F) :
    Algebra.norm F (AdjoinRoot.of Q s - AdjoinRoot.root Q) = Q.eval s := by
  classical
  have h := Matrix.eval_charpoly (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hQ).basis
    (AdjoinRoot.powerBasis' hQ).gen) s
  have hmin : minpoly F (AdjoinRoot.powerBasis' hQ).gen = Q := by
    rw [AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hQ.ne_zero, hQ.leadingCoeff,
      inv_one, C_1, mul_one]
  rw [charpoly_leftMulMatrix, hmin] at h
  have hsc : Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hQ).basis
      (AdjoinRoot.of Q s) = Matrix.scalar _ s := by
    rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  rw [h, Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hQ).basis, map_sub, hsc,
    AdjoinRoot.powerBasis'_gen]

/-- `F[X] / (Q)` is a number field for `Q` irreducible over a number field `F`. -/
theorem numberField_adjoinRoot [NumberField F] (Q : F[X]) [Fact (Irreducible Q)] :
    NumberField (AdjoinRoot Q) := by
  have hQ0 : Q ≠ 0 := (Fact.out : Irreducible Q).ne_zero
  have : Module.Finite F (AdjoinRoot Q) := (AdjoinRoot.powerBasis hQ0).finite
  exact NumberField.of_module_finite F (AdjoinRoot Q)

open IsDedekindDomain.HeightOneSpectrum in
/-- **Lemma 8.2a for one irreducible factor.** Over a number field `F` with `s ≠ 0` and
`2 s = w ^ r` (`r` odd): for a monic irreducible `Q` dividing `h ^ r - (X ^ 2 - s ^ 2)` with
`Q(s) ≠ 0`, `r` divides the valuation of `Q(s)` at every prime of `F`. In `E = F[X] / (Q)` with
`β` the root, `(s - β) + (s + β) = w ^ r` and `(s - β)(s + β) = (-h(β)) ^ r`, so `r` divides the
valuation of `s - β` at every prime of `E`; its norm to `F` is `Q(s)`. -/
theorem dvd_valuation_eval_factor [NumberField F] {r : ℕ} (hr : Odd r) (s w : F)
    (hs : s ≠ 0) (hw : 2 * s = w ^ r) (Q h : F[X]) (hQ : Irreducible Q) (hQm : Q.Monic)
    (hdvd : Q ∣ h ^ r - (X ^ 2 - C (s ^ 2))) (hQs : Q.eval s ≠ 0)
    (v : HeightOneSpectrum (𝓞 F)) :
    (r : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero (Units.mk0 (Q.eval s) hQs)) := by
  haveI : Fact (Irreducible Q) := ⟨hQ⟩
  haveI : NumberField (AdjoinRoot Q) := numberField_adjoinRoot Q
  set β : AdjoinRoot Q := AdjoinRoot.root Q
  set ι := AdjoinRoot.of Q
  have hN := norm_of_sub_root_adjoin Q hQm s
  have hz : ι s - β ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hN
    exact hQs hN.symm
  have hrel : AdjoinRoot.mk Q h ^ r - (β ^ 2 - ι (s ^ 2)) = 0 := by
    have := AdjoinRoot.mk_eq_zero.mpr hdvd
    rwa [map_sub, map_sub, map_pow, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow hr.pos.ne'] at hw
    exact hs ((mul_eq_zero.mp hw).resolve_left two_ne_zero)
  have hιw : ι w ≠ 0 := (map_ne_zero ι).mpr hw0
  have hsum : (ι s - β) + (ι s + β) = ι w ^ r := by
    rw [← map_pow, ← hw, map_mul, map_ofNat]; ring
  have hall : ∀ 𝔓 : HeightOneSpectrum (𝓞 (AdjoinRoot Q)),
      (r : ℤ) ∣ Multiplicative.toAdd (𝔓.valuationOfNeZero (Units.mk0 _ hz)) := by
    intro 𝔓
    by_cases hz' : ι s + β = 0
    · have e : Units.mk0 _ hz = (Units.mk0 _ hιw) ^ r := by
        ext
        simp only [Units.val_mk0, Units.val_pow_eq_pow_val]
        rw [← hsum, hz', add_zero]
      rw [e, map_pow, toAdd_pow, nsmul_eq_mul]
      exact Dvd.intro _ rfl
    · have hhb : -AdjoinRoot.mk Q h ≠ 0 := by
        intro h0
        apply mul_ne_zero hz hz'
        have : AdjoinRoot.mk Q h = 0 := neg_eq_zero.mp h0
        rw [this, zero_pow hr.pos.ne', zero_sub, neg_eq_zero, map_pow] at hrel
        linear_combination -hrel
      refine dvd_valuation_of_add_of_mul 𝔓 hr (Units.mk0 _ hz) (Units.mk0 _ hz')
        (Units.mk0 _ hιw) (Units.mk0 _ hhb) ?_ ?_
      · simpa using hsum
      · ext
        simp only [Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val]
        rw [hr.neg_pow]
        rw [map_pow] at hrel
        linear_combination hrel
  have key := dvd_valuation_norm (F := F) r (Units.mk0 _ hz) hall v
  have e : Units.map (Algebra.norm F : AdjoinRoot Q →* F) (Units.mk0 _ hz) =
      Units.mk0 (Q.eval s) hQs := by
    ext
    simp only [Units.coe_map, Units.val_mk0, MonoidHom.coe_ofClass]
    exact hN
  rwa [e] at key

open IsDedekindDomain.HeightOneSpectrum in
/-- **Lemma 8.2a for a monic divisor.** As `dvd_valuation_eval_factor`, for any monic `P`
dividing `h ^ r - (X ^ 2 - s ^ 2)` with `P(s) ≠ 0`: factor `P` into monic irreducibles. -/
theorem dvd_valuation_eval_monic [NumberField F] {r : ℕ} (hr : Odd r) (s w : F)
    (hs : s ≠ 0) (hw : 2 * s = w ^ r) (h : F[X]) (v : HeightOneSpectrum (𝓞 F)) :
    ∀ (P : F[X]), P.Monic → P ∣ h ^ r - (X ^ 2 - C (s ^ 2)) → ∀ (hPs : P.eval s ≠ 0),
      (r : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero (Units.mk0 (P.eval s) hPs)) := by
  intro P
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  intro hPm hPd hPs
  by_cases h0 : P.natDegree = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm h0
    subst hP1
    have e : Units.mk0 ((1 : F[X]).eval s) hPs = 1 := Units.ext (by simp)
    rw [e, map_one, toAdd_one]
    exact dvd_zero _
  · have hnu : ¬IsUnit P := by
      rw [hPm.isUnit_iff]
      rintro rfl
      exact h0 natDegree_one
    obtain ⟨Q, hQm, hQi, ⟨P₂, rfl⟩⟩ := Polynomial.exists_monic_irreducible_factor P hnu
    have hP₂m : P₂.Monic := hQm.of_mul_monic_left hPm
    have hdeg : (Q * P₂).natDegree = Q.natDegree + P₂.natDegree := hQm.natDegree_mul hP₂m
    have hQpos : 0 < Q.natDegree := hQi.natDegree_pos
    rw [eval_mul] at hPs
    have hQs : Q.eval s ≠ 0 := left_ne_zero_of_mul hPs
    have hP₂s : P₂.eval s ≠ 0 := right_ne_zero_of_mul hPs
    have e : Units.mk0 ((Q * P₂).eval s) (by rwa [eval_mul]) =
        Units.mk0 (Q.eval s) hQs * Units.mk0 (P₂.eval s) hP₂s := Units.ext (by simp)
    have hfac := dvd_valuation_eval_factor hr s w hs hw Q h hQi hQm
      (dvd_trans (dvd_mul_right Q P₂) hPd) hQs v
    have hrest := ih P₂.natDegree (by omega) P₂ rfl hP₂m
      (dvd_trans (dvd_mul_left P₂ Q) hPd) hP₂s
    convert dvd_add hfac hrest using 1
    rw [← toAdd_mul, ← map_mul, ← e]

end Core

/-! ### K. From `K` to `F = K(√A)` -/

section ToL

variable {K : Type} [Field K] {r : ℕ} [Fact (Odd r)] {A : K}

open IsDedekindDomain.HeightOneSpectrum in
/-- **Lemma 8.2a for the descent value `P(√A)` of a monic `P ∈ K[y]`** dividing
`g ^ r - (y ^ 2 - A)`: `r` divides its valuation at every prime of `F` (no condition at 5). -/
theorem dvd_valuation_toL (hA : A = 4 ^ (r - 1) * 5 ^ r) [IsSmooth K r A]
    [Fact (Irreducible (X ^ 2 - C A : K[X]))] [NumberField (DescentAlg K A)]
    (P g : K[X]) (hPm : P.Monic) (hdvd : P ∣ g ^ r - (X ^ 2 - C A)) (hP0 : toL K A P ≠ 0)
    (𝔔 : HeightOneSpectrum (𝓞 (DescentAlg K A))) :
    (r : ℤ) ∣ Multiplicative.toAdd (𝔔.valuationOfNeZero (Units.mk0 (toL K A P) hP0)) := by
  have hr : Odd r := Fact.out
  have hsm := (inferInstance : IsSmooth K r A).ne_zero
  have h2 : (2 : K) ≠ 0 := by intro h0; apply hsm; rw [h0]; ring
  have hA0 : A ≠ 0 := by intro h0; apply hsm; rw [h0]; ring
  have h5 : (5 : K) ≠ 0 := by
    intro h0; apply hA0; rw [hA, h0, zero_pow hr.pos.ne', mul_zero]
  obtain ⟨w, hw⟩ := two_sqrtA_eq_pow hA h2 h5
  have hs0 : sqrtA K A ≠ 0 := by
    have := sqrtA_ne_of (A := A) 0
    rwa [map_zero] at this
  set ι := algebraMap K (DescentAlg K A)
  have hev : ∀ Q : K[X], (Q.map ι).eval (sqrtA K A) = toL K A Q := by
    intro Q
    rw [eval_map_algebraMap, AdjoinRoot.aeval_eq]
  have hd' : P.map ι ∣ (g.map ι) ^ r - (X ^ 2 - C (sqrtA K A ^ 2)) := by
    have := Polynomial.map_dvd ι hdvd
    rwa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow,
      map_X, map_C, sqrtA_sq, ← AdjoinRoot.algebraMap_eq] at *
  have hPs : (P.map ι).eval (sqrtA K A) ≠ 0 := by rwa [hev]
  have key := dvd_valuation_eval_monic hr (sqrtA K A) w hs0 hw (g.map ι) 𝔔 (P.map ι)
    (hPm.map ι) hd' hPs
  have e : Units.mk0 ((P.map ι).eval (sqrtA K A)) hPs = Units.mk0 (toL K A P) hP0 :=
    Units.ext (by simp only [Units.val_mk0]; exact hev P)
  rwa [e] at key

end ToL

/-! ### M. The descent value of a maximal ideal -/

section Maximal

variable {K : Type} [Field K] {r : ℕ} [Fact (Odd r)] {A : K} [IsSmooth K r A]

theorem monicPart_of_monic {p : K[X]} (hp : p.Monic) : monicPart p = p := by
  rw [monicPart, hp.leadingCoeff, inv_one, C_1, one_mul]

/-- **The prime of `K[y]` below a maximal ideal, and the norm.** For a maximal ideal `𝔪` of the
coordinate ring, the prime `𝔭 = 𝔪 ∩ K[y]` is generated by a monic `P`, and the norm of `𝔪` to
`K[y]` is a power of `𝔭` (Mathlib's `exists_relNorm_eq_pow_of_isPrime`), so the monic generator
of that norm is `P ^ k`. -/
theorem exists_descentPoly_maximal (𝔪 : Ideal (CoordRing K r A)) (hm : 𝔪.IsMaximal) :
    ∃ P : K[X], P.Monic ∧
      Ideal.span {P} = (𝔪.map (swap : CoordRing K r A ≃+* CoordRingY K r A)).under K[X] ∧
      ∃ k : ℕ, descentPoly 𝔪 = P ^ k := by
  set 𝔪' := 𝔪.map (swap : CoordRing K r A ≃+* CoordRingY K r A) with h𝔪'
  haveI : 𝔪'.IsMaximal := Ideal.map_isMaximal_of_equiv _
  set 𝔭 := 𝔪'.under K[X]
  have h𝔭 : 𝔭.IsMaximal := inferInstance
  have h𝔭0 : 𝔭 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h𝔭 (Polynomial.not_isField K)
  set q := Submodule.IsPrincipal.generator 𝔭
  have hq : Ideal.span {q} = 𝔭 := Ideal.span_singleton_generator 𝔭
  have hq0 : q ≠ 0 := by
    intro h0; apply h𝔭0; rw [← hq, h0, Ideal.span_singleton_eq_bot]
  have hP : Ideal.span {monicPart q} = 𝔭 := by
    rw [← hq, monicPart]
    exact Ideal.span_singleton_mul_left_unit
      (isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0)))) q
  refine ⟨monicPart q, monicPart_monic hq0, hP, ?_⟩
  obtain ⟨k, hk⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime 𝔪' 𝔭
  refine ⟨k, ?_⟩
  have hN : normIdealY 𝔪 = Ideal.span {monicPart q ^ k} := by
    show Ideal.relNorm K[X] 𝔪' = _
    rw [hk, ← hP, Ideal.span_singleton_pow]
  unfold descentPoly
  rw [monicPart_generator hN, monicPart_of_monic ((monicPart_monic hq0).pow k)]

/-- `(R[X] / (f)) / I = (R / I)[X] / (f mod I)` is a field when `I` is maximal and `f mod I`
is irreducible. -/
theorem isMaximal_map_of_irreducible {R : Type*} [CommRing R] (f : R[X]) (I : Ideal R)
    [I.IsMaximal] (h : Irreducible (f.map (Ideal.Quotient.mk I))) :
    (I.map (AdjoinRoot.of f)).IsMaximal := by
  letI := Ideal.Quotient.field I
  have hmaxq : (Ideal.span {f.map (Ideal.Quotient.mk I)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible h
  have hfield := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmaxq
  exact Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField hfield (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I f).toMulEquiv)

/-- Kummer over a quotient field: `X ^ p - c` is irreducible over `R / I` when no `g ^ p - c`
lies in `I` (`p` prime). -/
theorem irreducible_X_pow_sub_C_quot {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (I : Ideal R) [I.IsMaximal] (c : R) (h : ∀ g : R, g ^ p - c ∉ I) :
    Irreducible (X ^ p - C (Ideal.Quotient.mk I c)) := by
  letI := Ideal.Quotient.field I
  refine irreducible_X_pow_sub_C_of_prime hp (fun b hb => ?_)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply h g
  rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hb
  exact hb

/-- Kummer for a prime exponent over a quotient field of `K[y]`. -/
theorem irreducible_map_polyY (hr : r.Prime) (𝔭 : Ideal K[X]) [𝔭.IsMaximal]
    (hng : ∀ g : K[X], g ^ r - (X ^ 2 - C A) ∉ 𝔭) :
    Irreducible ((polyY K r A).map (Ideal.Quotient.mk 𝔭)) := by
  have hf : (polyY K r A).map (Ideal.Quotient.mk 𝔭) =
      X ^ r - C (Ideal.Quotient.mk 𝔭 (X ^ 2 - C A)) := by
    simp only [polyY, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  rw [hf]
  exact irreducible_X_pow_sub_C_quot hr 𝔭 _ hng

/-- **When `y ^ 2 - A` is not an `r`-th power modulo `P`, the maximal ideal is `(P(y))`.** Then
`R / (P) ≅ (K[y] / P)[x] / (x ^ r - (y ^ 2 - A))` is a field (Kummer: `X ^ r - a` is
irreducible for `a` not an `r`-th power, `r` prime). -/
theorem eq_span_of_not_pow (hr : r.Prime) (𝔪 : Ideal (CoordRing K r A)) (hm : 𝔪.IsMaximal)
    (P : K[X])
    (hP : Ideal.span {P} = (𝔪.map (swap : CoordRing K r A ≃+* CoordRingY K r A)).under K[X])
    (hng : ∀ g : K[X], ¬P ∣ g ^ r - (X ^ 2 - C A)) :
    𝔪 = Ideal.span {(swap (K := K) (ℓ := r) (A := A)).symm (AdjoinRoot.of (polyY K r A) P)} := by
  set 𝔪' := 𝔪.map (swap : CoordRing K r A ≃+* CoordRingY K r A) with h𝔪'
  haveI : 𝔪'.IsMaximal := Ideal.map_isMaximal_of_equiv _
  set 𝔭 := 𝔪'.under K[X]
  haveI h𝔭 : 𝔭.IsMaximal := inferInstance
  set f := polyY K r A
  have hmax' : (𝔭.map (AdjoinRoot.of f)).IsMaximal :=
    isMaximal_map_of_irreducible f 𝔭 (irreducible_map_polyY hr 𝔭 (fun g hg => hng g (by
      rw [← Ideal.mem_span_singleton, hP]; exact hg)))
  have hle : 𝔭.map (AdjoinRoot.of f) ≤ 𝔪' := by
    rw [Ideal.map_le_iff_le_comap, ← AdjoinRoot.algebraMap_eq]
  have heq : 𝔭.map (AdjoinRoot.of f) = 𝔪' := hmax'.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hle
  have h1 : 𝔪 = 𝔪'.map ((swap (K := K) (ℓ := r) (A := A)).symm : CoordRingY K r A →+* CoordRing K r A) :=
    (Ideal.map_of_equiv (I := 𝔪) swap).symm
  rw [h1, ← heq, ← hP, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  rfl

/-- **The two cases for a maximal ideal prime to `(x)`.** Either its descent class is `0` (when
`y ^ 2 - A` is not an `r`-th power modulo the prime `(P)` below it, the ideal is `(P(y))`), or its
descent value is `P(√A) ^ k` for a monic `P` dividing some `g ^ r - (y ^ 2 - A)`. -/
theorem deltaClass_maximal_cases [Fact (Irreducible (X ^ 2 - C A : K[X]))] (hr : r.Prime)
    (𝔪 : Ideal (CoordRing K r A)) (hm : 𝔪.IsMaximal)
    (h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x K r A} = ⊤) :
    deltaClass 𝔪 h𝔪 = 0 ∨
      ∃ (P g : K[X]) (k : ℕ) (hP0 : toL K A P ≠ 0), P.Monic ∧ P ∣ g ^ r - (X ^ 2 - C A) ∧
        (isUnit_delta h𝔪).unit = (Units.mk0 _ hP0) ^ k := by
  obtain ⟨P, hPm, hP, k, hk⟩ := exists_descentPoly_maximal 𝔪 hm
  have hd : delta 𝔪 = toL K A P ^ k := by unfold delta; rw [hk, map_pow]
  by_cases hg : ∃ g : K[X], P ∣ g ^ r - (X ^ 2 - C A)
  · obtain ⟨g, hg⟩ := hg
    by_cases hk0 : k = 0
    · left
      have h1 : (isUnit_delta h𝔪).unit = 1 :=
        Units.ext (by rw [IsUnit.unit_spec, hd, hk0, pow_zero]; rfl)
      unfold deltaClass
      rw [h1]
      exact (unitClass_eq_zero_iff r 1).mpr ⟨1, one_pow _⟩
    · right
      have hu : IsUnit (toL K A P) := by
        have := isUnit_delta h𝔪
        rw [hd] at this
        exact (isUnit_pow_iff hk0).mp this
      refine ⟨P, g, k, hu.ne_zero, hPm, hg, Units.ext ?_⟩
      rw [IsUnit.unit_spec, hd, Units.val_pow_eq_pow_val, Units.val_mk0]
  · left
    push_neg at hg
    have heq := eq_span_of_not_pow hr 𝔪 hm P hP hg
    subst heq
    refine deltaClass_span_singleton h𝔪 1 ?_
    have hℓ : r ≠ 0 := hr.ne_zero
    have hn : normY ((swap (K := K) (ℓ := r) (A := A)).symm (AdjoinRoot.of (polyY K r A) P)) =
        P ^ r := by
      unfold normY
      rw [RingEquiv.apply_symm_apply, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
        finrank_coordRingY hℓ]
    rw [hn, (hPm.pow r).leadingCoeff, Units.val_one, one_pow]

set_option maxHeartbeats 1000000 in
/-- **C02 for a maximal ideal, at every prime of `F`.** For the curve `y ^ 2 = x ^ r + A`,
`A = 4 ^ (r - 1) * 5 ^ r`, `r` prime, and a maximal ideal prime to `(x)`: `r` divides the
valuation of its descent value at **every** prime of `F` (primes above 5 included). -/
theorem valuationDivisible_maximal (K : Type) [Field K] (r : ℕ) (hr : r.Prime) [Fact (Odd r)]
    (A : K) (hA : A = 4 ^ (r - 1) * 5 ^ r) [IsSmooth K r A]
    [Fact (Irreducible (X ^ 2 - C A : K[X]))] [NumberField (DescentAlg K A)]
    (𝔔 : HeightOneSpectrum (𝓞 (DescentAlg K A)))
    (𝔪 : Ideal (CoordRing K r A)) (hm : 𝔪.IsMaximal)
    (h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x K r A} = ⊤) :
    𝔔.valuationOfNeZeroMod (K := DescentAlg K A) r (Additive.toMul (deltaClass 𝔪 h𝔪)) = 1 := by
  rcases deltaClass_maximal_cases hr 𝔪 hm h𝔪 with h0 | ⟨P, g, k, hP0, hPm, hg, hu⟩
  · rw [h0, toMul_zero, map_one]
  · have e : Additive.toMul (deltaClass 𝔪 h𝔪) =
        (QuotientGroup.mk ((Units.mk0 _ hP0) ^ k) : (DescentAlg K A)ˣ ⧸
          (powMonoidHom r : (DescentAlg K A)ˣ →* (DescentAlg K A)ˣ).range) := by
      show (QuotientGroup.mk (isUnit_delta h𝔪).unit : (DescentAlg K A)ˣ ⧸
        (powMonoidHom r : (DescentAlg K A)ˣ →* (DescentAlg K A)ˣ).range) = _
      rw [hu]
    rw [e, valuationOfNeZeroMod_mk_eq_one_iff, map_pow, toAdd_pow, nsmul_eq_mul]
    exact Dvd.dvd.mul_left (dvd_valuation_toL hA P g hPm hg hP0 𝔔) _

set_option maxHeartbeats 1000000 in
/-- **C02n (the skeleton's statement, word for word).** Proved without using `h5` or `hnp`:
`valuationDivisible_maximal`. -/
theorem C02n_valuationDivisible_nonpoint_proved (K : Type) [Field K] (r : ℕ) (hr : r.Prime) [Fact (Odd r)]
    (A : K) (hA : A = 4 ^ (r - 1) * 5 ^ r) [IsSmooth K r A]
    [Fact (Irreducible (X ^ 2 - C A : K[X]))] [NumberField (DescentAlg K A)]
    (𝔔 : HeightOneSpectrum (𝓞 (DescentAlg K A))) (h5 : (5 : 𝓞 (DescentAlg K A)) ∉ 𝔔.asIdeal)
    (𝔪 : Ideal (CoordRing K r A)) (hm : 𝔪.IsMaximal)
    (hnp : ¬∃ x₀ y₀ : K, y₀ ^ 2 = x₀ ^ r + A ∧ y₀ ≠ 0 ∧ 𝔪 = pointIdeal (ℓ := r) (A := A) x₀ y₀)
    (h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x K r A} = ⊤) :
    𝔔.valuationOfNeZeroMod (K := DescentAlg K A) r (Additive.toMul (deltaClass 𝔪 h𝔪)) = 1 :=
  valuationDivisible_maximal K r hr A hA 𝔔 𝔪 hm h𝔪

end Maximal

/-! ### Q. The norm condition -/

section Norm

/-- **Over `F`, `Q(s) Q(-s)` is an `r`-th power** for a monic `Q` dividing
`h ^ r - (X ^ 2 - s ^ 2)`: for one irreducible factor, `Q(s) Q(-s)` is the norm from `F[X] / (Q)`
of `(s - β)(-s - β) = β ^ 2 - s ^ 2 = h(β) ^ r`. -/
theorem eval_mul_eval_neg_eq_pow {F : Type*} [Field F] {r : ℕ} (s : F) (h : F[X]) :
    ∀ (P : F[X]), P.Monic → P ∣ h ^ r - (X ^ 2 - C (s ^ 2)) →
      ∃ d : F, P.eval s * P.eval (-s) = d ^ r := by
  intro P
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  intro hPm hPd
  by_cases h0 : P.natDegree = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm h0
    subst hP1
    exact ⟨1, by simp⟩
  · have hnu : ¬IsUnit P := by
      rw [hPm.isUnit_iff]
      rintro rfl
      exact h0 natDegree_one
    obtain ⟨Q, hQm, hQi, ⟨P₂, rfl⟩⟩ := Polynomial.exists_monic_irreducible_factor P hnu
    have hP₂m : P₂.Monic := hQm.of_mul_monic_left hPm
    have hdeg : (Q * P₂).natDegree = Q.natDegree + P₂.natDegree := hQm.natDegree_mul hP₂m
    have hQpos : 0 < Q.natDegree := hQi.natDegree_pos
    obtain ⟨d₂, hd₂⟩ := ih P₂.natDegree (by omega) P₂ rfl hP₂m
      (dvd_trans (dvd_mul_left P₂ Q) hPd)
    haveI : Fact (Irreducible Q) := ⟨hQi⟩
    set β : AdjoinRoot Q := AdjoinRoot.root Q
    set ι := AdjoinRoot.of Q
    have hrel : AdjoinRoot.mk Q h ^ r - (β ^ 2 - ι (s ^ 2)) = 0 := by
      have := AdjoinRoot.mk_eq_zero.mpr (dvd_trans (dvd_mul_right Q P₂) hPd)
      rwa [map_sub, map_sub, map_pow, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
    have e1 := norm_of_sub_root_adjoin Q hQm s
    have e2 := norm_of_sub_root_adjoin Q hQm (-s)
    have hprod : (ι s - β) * (ι (-s) - β) = AdjoinRoot.mk Q h ^ r := by
      rw [map_neg, map_pow] at *
      linear_combination -hrel
    refine ⟨Algebra.norm F (AdjoinRoot.mk Q h) * d₂, ?_⟩
    rw [eval_mul, eval_mul, mul_pow, ← hd₂, ← map_pow, ← hprod, map_mul, e1, e2]
    ring

variable {K : Type} [Field K] {A : K}

theorem finrank_descentAlg : Module.finrank K (DescentAlg K A) = 2 := by
  have hm : (X ^ 2 - C A : K[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  rw [(AdjoinRoot.powerBasis' hm).finrank, AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]

/-- **The norm of `F = K(√A)` over `K`**, read in `F`: `N(t) = t · t̄`, with `t̄` the image under
`√A ↦ -√A`. Written for `t = P(√A)`: `N(P(√A)) = P(√A) · P(-√A)`. -/
theorem algebraMap_norm_toL (P : K[X]) :
    AdjoinRoot.of (X ^ 2 - C A : K[X]) (Algebra.norm K (toL K A P)) =
      (P.map (algebraMap K (DescentAlg K A))).eval (sqrtA K A) *
        (P.map (algebraMap K (DescentAlg K A))).eval (-sqrtA K A) := by
  classical
  set ι := AdjoinRoot.of (X ^ 2 - C A : K[X])
  set s := sqrtA K A
  have hs2 := sqrtA_sq K A
  have hm : (X ^ 2 - C A : K[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hd : (X ^ 2 - C A : K[X]).natDegree = 2 := natDegree_X_pow_sub_C _
  let b := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  have hb : ∀ j : Fin 2, b j = s ^ (j : ℕ) := by
    intro j
    rw [Module.Basis.reindex_apply]
    rw [(AdjoinRoot.powerBasis' hm).basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    rfl
  have hσ : eval₂ (Algebra.ofId K (DescentAlg K A) : K →+* DescentAlg K A) (-s)
      (X ^ 2 - C A) = 0 := by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq]
    rw [hs2]
    exact sub_self _
  set σ := AdjoinRoot.liftAlgHom (X ^ 2 - C A : K[X]) (Algebra.ofId K (DescentAlg K A)) (-s) hσ
  have hev : ∀ (t : DescentAlg K A) (P : K[X]), t = toL K A P →
      (P.map (algebraMap K (DescentAlg K A))).eval s = t ∧
      (P.map (algebraMap K (DescentAlg K A))).eval (-s) = σ t := by
    intro t P ht
    subst ht
    constructor
    · rw [eval_map_algebraMap, AdjoinRoot.aeval_eq]
    · rw [AdjoinRoot.liftAlgHom_mk, eval_map]
      rfl
  obtain ⟨h1, h2⟩ := hev (toL K A P) P rfl
  rw [h1, h2]
  set t := toL K A P
  have hrepr := b.sum_repr t
  rw [Fin.sum_univ_two, hb, hb] at hrepr
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Algebra.smul_def] at hrepr
  set a := b.repr t 0
  set c := b.repr t 1
  have halg : ∀ u : K, algebraMap K (DescentAlg K A) u = ι u := fun u => rfl
  rw [halg, halg, mul_one] at hrepr
  have hσt : σ t = ι a - ι c * s := by
    rw [← hrepr, map_add, map_mul, AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_of,
      AdjoinRoot.liftAlgHom_root, Algebra.ofId_apply, Algebra.ofId_apply]
    rw [halg, halg]; ring
  have hN : Algebra.norm K t = a ^ 2 - A * c ^ 2 := by
    by_cases hc : c = 0
    · rw [← hrepr, hc, map_zero, zero_mul, add_zero, ← halg, Algebra.norm_algebraMap,
        finrank_descentAlg]
      ring
    · have e : t = ι c * (s - ι (-a / c)) := by
        rw [mul_sub, ← map_mul, show c * (-a / c) = -a by field_simp, map_neg, ← hrepr]
        ring
      have e2 : c ^ 2 * ((-a / c) ^ 2 - A) = a ^ 2 - A * c ^ 2 := by
        first | (field_simp; ring) | field_simp
      rw [e, map_mul, norm_sqrtA_sub, ← halg, Algebra.norm_algebraMap, finrank_descentAlg, e2]
  rw [hσt, hN, ← hrepr]
  simp only [map_sub, map_mul, map_pow]
  rw [← hs2]
  ring

/-- **The norm of `P(√A)` is an `r`-th power in `K`** for a monic `P` dividing
`g ^ r - (y ^ 2 - A)` (`r` odd, `X ^ 2 - A` irreducible): it is an `r`-th power `d ^ r` in `F`
(`eval_mul_eval_neg_eq_pow`); then `a ^ 2 = N(d) ^ r` and `a = (N(d) ^ ((r + 1) / 2) / a) ^ r`. -/
theorem norm_toL_eq_pow {r : ℕ} [Fact (Odd r)] [Fact (Irreducible (X ^ 2 - C A : K[X]))]
    (P g : K[X]) (hPm : P.Monic) (hdvd : P ∣ g ^ r - (X ^ 2 - C A)) :
    ∃ c : K, Algebra.norm K (toL K A P) = c ^ r := by
  set ι := algebraMap K (DescentAlg K A)
  have hd' : P.map ι ∣ (g.map ι) ^ r - (X ^ 2 - C (sqrtA K A ^ 2)) := by
    have := Polynomial.map_dvd ι hdvd
    rwa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow,
      map_X, map_C, sqrtA_sq, ← AdjoinRoot.algebraMap_eq] at *
  obtain ⟨d, hd⟩ := eval_mul_eval_neg_eq_pow (sqrtA K A) (g.map ι) (P.map ι) (hPm.map ι) hd'
  set a := Algebra.norm K (toL K A P)
  have ha : ι a = d ^ r := by
    rw [← hd]
    exact algebraMap_norm_toL P
  have hsq : a ^ 2 = Algebra.norm K d ^ r := by
    have := congrArg (Algebra.norm K) ha
    rwa [Algebra.norm_algebraMap, finrank_descentAlg, map_pow] at this
  obtain ⟨k, hk⟩ := (Fact.out : Odd r)
  by_cases ha0 : a = 0
  · exact ⟨0, by rw [ha0, hk, zero_pow (by omega)]⟩
  · refine ⟨Algebra.norm K d ^ (k + 1) / a, ?_⟩
    rw [div_pow, ← pow_mul, eq_div_iff (pow_ne_zero _ ha0)]
    have e : (k + 1) * r = r * k + r := by rw [hk]; ring
    rw [e, pow_add, pow_mul, ← hsq, hk]
    ring

end Norm

/-! ### G. G07n -/

section G07

open GenFermat.FiveFive

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

set_option maxHeartbeats 1000000 in
/-- **G07n (the skeleton's statement, word for word).** For a maximal ideal of the coordinate
ring over `K = ℚ(ζ_r)`, prime to `(x)`, its descent class lies in `𝒬`: by
`deltaClass_maximal_cases` it is `0` or the class of `P(√A) ^ k` with `P` monic dividing some
`g ^ r - (y ^ 2 - A)`; the norm of `P(√A)` is an `r`-th power (`norm_toL_eq_pow`) and `r`
divides its valuation at every prime (`valuationDivisible_maximal`). Proved without using
`hnp`. -/
theorem G07n_inQ_nonpoint_proved (h7 : 7 ≤ r) [IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r)]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
    (𝔪 : Ideal (CoordRing (Kg r) r ((Ar r : ℤ) : Kg r))) (hm : 𝔪.IsMaximal)
    (hnp : ¬∃ x₀ y₀ : Kg r, y₀ ^ 2 = x₀ ^ r + ((Ar r : ℤ) : Kg r) ∧ y₀ ≠ 0 ∧
      𝔪 = pointIdeal (ℓ := r) (A := ((Ar r : ℤ) : Kg r)) x₀ y₀)
    (h𝔪 : 𝔪 ⊔ Ideal.span {CoordRing.x (Kg r) r ((Ar r : ℤ) : Kg r)} = ⊤) :
    inQStd r (Ar r) (deltaClass 𝔪 h𝔪) := by
  refine ⟨?_, fun 𝔔 => valuationDivisible_maximal (Kg r) r Fact.out ((Ar r : ℤ) : Kg r)
    (by push_cast [Ar]; ring) 𝔔 𝔪 hm h𝔪⟩
  rcases deltaClass_maximal_cases (Fact.out : r.Prime) 𝔪 hm h𝔪 with
    h0 | ⟨P, g, k, hP0, hPm, hg, hu⟩
  · refine ⟨1, 1, ?_, by rw [Units.val_one, map_one, one_pow]⟩
    rw [h0]
    exact (unitClass_eq_zero_iff r 1).mpr ⟨1, one_pow _⟩
  · obtain ⟨c, hc⟩ := norm_toL_eq_pow P g hPm hg
    refine ⟨(Units.mk0 _ hP0) ^ k, c ^ k, ?_, ?_⟩
    · unfold deltaClass
      rw [hu]
    · rw [Units.val_pow_eq_pow_val, map_pow, Units.val_mk0, hc, ← pow_mul, ← pow_mul,
        mul_comm]

end G07

end GenFermat.Bridge

end
