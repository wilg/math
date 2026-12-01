/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeDescent
public import GenFermat.FiveFiveBridgeLogData
public import GenFermat.FiveFiveBridgeQStable
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic

/-!
# Gaps G13 and G10 of the bridge, reduced

Skeleton the bridge specification;

Every proof in this file is complete. Neither `G13_descent_injective_local` nor
`G10_units_odd` is proved here; each is proved from one explicit hypothesis about the standard
objects (no interface, no completion):

* `G13_descent_injective_local_of_J`: G13 for every anchored instance, from the injectivity of
  the west's descent map `J.descent` on `J(K_λ) / (1 - ζ) J(K_λ)` (H3(b) for `k = K_λ`).
* `G10_units_odd_of_classPart`: G10 for every anchored instance, from the class-group half of
  Lemma 8.4 (a `ν`-eigen class of `𝒬` with zero `χ ω ^ ν`-class part is a unit
  class). The unit half is proved: `unit_eq_root_mul_conj` (every unit of `F` is a root of unity
  times its complex conjugate; `galAut (-1)` is complex conjugation, `galAut_neg_one_conj`) and
  `root_class_zero` (a root of unity of `F` with class in `𝒬` has class zero), assembled by
  `G10_unitPart_of`.
-/

@[expose] public section

namespace GenFermat.Bridge

section Roots


open Polynomial GenFermat.OddHyperelliptic NumberField

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r]

attribute [local instance] isCyclotomicExtension_Kg

omit [NeZero r] in
/-- A field of degree less than `r (r - 1)` over `ℚ` has no primitive `r ^ 2`-th root of unity. -/
theorem not_primitive_sq {L : Type*} [Field L] [CharZero L] [FiniteDimensional ℚ L]
    (hdeg : Module.finrank ℚ L < r * (r - 1)) {μ : L} (hμ : IsPrimitiveRoot μ (r ^ 2)) : False := by
  have hint : IsIntegral ℚ μ := Algebra.IsIntegral.isIntegral μ
  have h1 := minpoly.natDegree_le (A := ℚ) μ
  rw [← cyclotomic_eq_minpoly_rat hμ (pow_pos hr.out.pos 2), natDegree_cyclotomic,
    Nat.totient_prime_pow hr.out (by norm_num), pow_one] at h1
  omega

omit [NeZero r] in
/-- An element whose `r`-th power is a primitive `r`-th root of unity is a primitive `r ^ 2`-th
root of unity. -/
theorem primitive_sq_of_pow {L : Type*} [Field L] {d θ : L} (hθ : IsPrimitiveRoot θ r)
    (hd : d ^ r = θ) : IsPrimitiveRoot d (r ^ 2) := by
  have hd2 : d ^ (r ^ 2) = 1 := by rw [sq, pow_mul, hd, hθ.pow_eq_one]
  have ho : orderOf d ∣ r ^ 2 := orderOf_dvd_of_pow_eq_one hd2
  obtain ⟨i, hi, hoi⟩ := (Nat.dvd_prime_pow hr.out).mp ho
  have : i = 2 := by
    by_contra hne
    have hdr : d ^ r = 1 := by
      have : orderOf d ∣ r := by
        rw [hoi]
        have : i ≤ 1 := by omega
        calc r ^ i ∣ r ^ 1 := pow_dvd_pow r this
          _ = r := pow_one r
      exact orderOf_dvd_iff_pow_eq_one.mp this
    rw [hd] at hdr
    exact hθ.ne_one hr.out.one_lt hdr
  rw [this] at hoi
  rw [← hoi]
  exact IsPrimitiveRoot.orderOf d

theorem finrank_Kg : Module.finrank ℚ (Kg r) = r - 1 := by
  rw [IsCyclotomicExtension.finrank (Kg r) (cyclotomic.irreducible_rat (NeZero.pos r)),
    Nat.totient_prime hr.out]

omit hr in
theorem finrank_Fg (A : ℤ) [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] :
    Module.finrank (Kg r) (Fg r A) = 2 := by
  have hmon : (X ^ 2 - C (A : Kg r) : (Kg r)[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  rw [(AdjoinRoot.powerBasis' hmon).finrank, AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]


omit hr [NeZero r] in
/-- `unitClass` of `1` is zero. -/
theorem unitClass_one' {K : Type*} [Field K] {A : K} : unitClass (K := K) (A := A) r 1 = 0 := by
  simp [unitClass]

/-- **The roots of unity of `F` in `𝒬`** (the cyclotomic half of Lemma 8.4, [S5]):
the class of a root of unity of `F = K(√A)` that lies in `𝒬` is zero. Only the norm condition of
`𝒬` is used: the `r`-primary roots of unity of `F` are the `r`-th roots of unity of `K`, and the
norm `ζ ^ (2 j)` of `ζ ^ j` is an `r`-th power in `K` only for `r ∣ j`. -/
theorem root_class_zero {A : ℤ} (h3 : 3 ≤ r) [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (η : (Fg r A)ˣ) (n : ℕ)
    (hn : 0 < n) (hηn : η ^ n = 1) (hQ : inQStd r A (unitClass r η)) : unitClass r η = 0 := by
  have hp : r.Prime := hr.out
  have hFdeg : Module.finrank ℚ (Fg r A) = 2 * (r - 1) := by
    rw [← Module.finrank_mul_finrank ℚ (Kg r) (Fg r A), finrank_Kg, finrank_Fg]; ring
  have hlt : 2 * (r - 1) < r * (r - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hKlt : r - 1 < r * (r - 1) := by nlinarith
  set ζF : Fg r A := algebraMap (Kg r) (Fg r A) ζ
  have hζF : IsPrimitiveRoot ζF r := hζ.map_of_injective (algebraMap (Kg r) (Fg r A)).injective
  -- the order of `η`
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
      refine ⟨m, (Nat.coprime_comm.trans (hp.coprime_iff_not_dvd)).mpr fun hm' => hr2 ?_, ?_⟩
      · rw [hm, sq]; exact mul_dvd_mul_left r hm'
      · rw [mul_comm, ← hm, pow_orderOf_eq_one]
    · refine ⟨orderOf x, (Nat.coprime_comm.trans (hp.coprime_iff_not_dvd)).mpr hd, ?_⟩
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
  -- `m v = r t + 1`
  have hr1 : Fact (1 < r) := ⟨hp.one_lt⟩
  set v := ((m : ZMod r)⁻¹).val
  have hmv : (m * v) % r = 1 := by
    have h1 : (((m * v : ℕ)) : ZMod r) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one m hmcop]
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_one] at h2
  obtain ⟨t, hmvt⟩ : ∃ t, m * v = r * t + 1 := by
    have h := Nat.div_add_mod (m * v) r
    rw [hmv] at h; exact ⟨_, h.symm⟩
  set θ : (Fg r A)ˣ := η ^ (m * v)
  have hθη : unitClass r η = unitClass r θ := by
    have : θ = (η ^ t) ^ r * η := by
      rw [← pow_mul, mul_comm t r, ← pow_succ, ← hmvt]
    rw [this, unitClass_mul, unitClass_pow]
    exact (zero_add (M := DescentTarget (Kg r) (A : Kg r) r) _).symm
  have hU1 : η ^ (m * r) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hmpow)
  have hθr' : θ ^ r = 1 := by
    rw [← pow_mul, show m * v * r = (m * r) * v by ring, pow_mul, hU1, one_pow]
  have hθr : (θ : Fg r A) ^ r = 1 := by
    rw [← Units.val_pow_eq_pow_val, hθr', Units.val_one]
  obtain ⟨i, hi, hiθ⟩ := hζF.eq_pow_of_pow_eq_one hθr
  -- the norm condition
  rw [hθη] at hQ ⊢
  obtain ⟨⟨u', c, hu', hc⟩, -⟩ := hQ
  have hz : unitClass r (u' * θ⁻¹) = 0 := by
    have h : unitClass r (u' * θ⁻¹) + unitClass r θ = 0 + unitClass r θ := by
      rw [← unitClass_mul, inv_mul_cancel_right, hu']
      exact (zero_add (M := DescentTarget (Kg r) (A : Kg r) r) _).symm
    have key : ∀ {G : Type} [AddCommGroup G] (a b : G), a + b = 0 + b → a = 0 :=
      fun a b h => by simpa using h
    exact key (G := DescentTarget (Kg r) (A : Kg r) r) _ _ h
  obtain ⟨β, hβ⟩ := (unitClass_eq_zero_iff r _).mp hz
  have hu'eq : (u' : Fg r A) = (β : Fg r A) ^ r * algebraMap (Kg r) (Fg r A) (ζ ^ i) := by
    have : u' = β ^ r * θ := by rw [hβ, inv_mul_cancel_right]
    rw [this, Units.val_mul, Units.val_pow_eq_pow_val, ← hiθ, map_pow]
  rw [hu'eq, map_mul, map_pow, Algebra.norm_algebraMap, finrank_Fg] at hc
  have hNβ : Algebra.norm (Kg r) (β : Fg r A) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff]; exact β.ne_zero
  have hd : (c / Algebra.norm (Kg r) (β : Fg r A)) ^ r = ζ ^ (2 * i) := by
    rw [div_pow, ← hc, mul_div_cancel_left₀ _ (pow_ne_zero _ hNβ), ← pow_mul, mul_comm]
  by_cases hri : r ∣ i
  · have hi0 : i = 0 := by
      rcases Nat.eq_zero_or_pos i with h | h
      · exact h
      · exact absurd (Nat.le_of_dvd h hri) (by omega)
    rw [hi0, pow_zero] at hiθ
    rw [show θ = 1 from Units.ext (by rw [← hiθ, Units.val_one])]
    exact unitClass_one'
  · exfalso
    have hcop : Nat.Coprime (2 * i) r := by
      refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
      · exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
      · exact (Nat.coprime_comm.trans (hp.coprime_iff_not_dvd)).mpr hri
    exact not_primitive_sq (L := Kg r) (by rw [finrank_Kg]; exact hKlt)
      (primitive_sq_of_pow (hζ.pow_of_coprime _ hcop) hd)

end Roots

section CM


open Polynomial GenFermat.OddHyperelliptic NumberField

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

attribute [local instance] isCyclotomicExtension_Kg

omit [Fact (Odd r)] in
/-- Two ring homomorphisms `ℚ(ζ_r) → ℂ` that agree at a primitive root agree. -/
theorem ringHom_Kg_ext {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r) (f g : Kg r →+* ℂ)
    (h : f ζ = g ζ) : f = g := by
  have := (hζ.powerBasis ℚ).algHom_ext (f := f.toRatAlgHom) (g := g.toRatAlgHom)
    (by rw [IsPrimitiveRoot.powerBasis_gen]; exact h)
  ext x
  exact congrArg (fun F : Kg r →ₐ[ℚ] ℂ => F x) this

omit [Fact (Odd r)] in
/-- **`galAut (-1)` is complex conjugation in every complex embedding of `F = K(√A)`, `A > 0`.** -/
theorem galAut_neg_one_conj {A : ℤ} (hA : 0 < A) (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r)
    (φ : Fg r A →+* ℂ) (y : Fg r A) :
    φ (galAut (A := A) ζ hζ (-1) y) = starRingEnd ℂ (φ y) := by
  have key : φ.comp (galAut (A := A) ζ hζ (-1)) = (starRingEnd ℂ).comp φ := by
    apply AdjoinRoot.ringHom_ext
    · apply ringHom_Kg_ext hζ
      simp only [RingHom.comp_apply]
      have h1 := galAut_of (A := A) ζ hζ (-1)
      rw [h1, map_pow]
      set w := φ (AdjoinRoot.of _ ζ)
      have hw : w ^ r = 1 := by
        rw [← map_pow, ← map_pow, hζ.pow_eq_one, map_one, map_one]
      have hw0 : w ≠ 0 := by rintro h; rw [h, zero_pow hr.out.ne_zero] at hw; exact zero_ne_one hw
      have hn : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw hr.out.ne_zero
      have hval : ((-1 : (ZMod r)ˣ) : ZMod r).val = r - 1 := by
        rw [Units.val_neg, Units.val_one]
        obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := hr.out.one_lt; omega⟩
        subst hk; rw [ZMod.val_neg_one]; omega
      rw [hval]
      have hc : starRingEnd ℂ w * w = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
      have hp : w ^ (r - 1) * w = 1 := by
        rw [← pow_succ, show r - 1 + 1 = r by have := hr.out.one_lt; omega, hw]
      exact mul_right_cancel₀ hw0 (hp.trans hc.symm)
    · simp only [RingHom.comp_apply]
      rw [show AdjoinRoot.root (X ^ 2 - C (A : Kg r)) = sqrtA (Kg r) (A : Kg r) from rfl,
        galAut_sqrtA]
      set z := φ (sqrtA (Kg r) (A : Kg r))
      have hz : z ^ 2 = (A : ℂ) := by
        rw [← map_pow, sqrtA_sq, show (AdjoinRoot.of (X ^ 2 - C (A : Kg r) : (Kg r)[X]) (A : Kg r))
          = ((A : ℤ) : Fg r A) from map_intCast _ _, map_intCast]
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im] at hre him
      have hAr : (0 : ℝ) < A := by exact_mod_cast hA
      have him0 : z.im = 0 := by
        by_contra hne
        have : z.re = 0 := by
          have : 2 * z.re * z.im = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hne
        rw [this] at hre
        nlinarith [sq_nonneg z.im]
      exact (Complex.conj_eq_iff_im.mpr him0).symm
  exact congrArg (fun F : Fg r A →+* ℂ => F y) key

omit [Fact (Odd r)] in
/-- **The CM property of `F`, in the form used for Lemma 8.4**: every unit of `𝓞 F` is a root of
unity times its image under `galAut (-1)`, when `A > 0` and `F` is a number field. -/
theorem unit_eq_root_mul_conj {A : ℤ} (hA : 0 < A)
    [Fact (Irreducible (X ^ 2 - C ((A : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (ε : (𝓞 (Fg r A))ˣ) :
    ∃ (η : (Fg r A)ˣ) (n : ℕ), 0 < n ∧ η ^ n = 1 ∧
      Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε =
        η * Units.map ((galAut (A := A) ζ hζ (-1) : Fg r A →+* Fg r A) : Fg r A →* Fg r A)
          (Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε) := by
  set c : Fg r A →+* Fg r A := galAut (A := A) ζ hζ (-1)
  set E := Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε
  set cE := Units.map (c : Fg r A →* Fg r A) E
  have hint : IsIntegral ℤ ((E * cE⁻¹ : (Fg r A)ˣ) : Fg r A) := by
    have h1 : IsIntegral ℤ (E : Fg r A) := (ε : 𝓞 (Fg r A)).isIntegral_coe
    have h2 : IsIntegral ℤ (((ε⁻¹ : (𝓞 (Fg r A))ˣ) : 𝓞 (Fg r A)) : Fg r A) :=
      ((ε⁻¹ : (𝓞 (Fg r A))ˣ) : 𝓞 (Fg r A)).isIntegral_coe
    have h3 : IsIntegral ℤ (c (((ε⁻¹ : (𝓞 (Fg r A))ˣ) : 𝓞 (Fg r A)) : Fg r A)) :=
      h2.map c.toIntAlgHom
    have h4 : ((cE⁻¹ : (Fg r A)ˣ) : Fg r A) = c (((ε⁻¹ : (𝓞 (Fg r A))ˣ) : 𝓞 (Fg r A)) : Fg r A) := by
      rw [← map_inv, ← map_inv]
      rfl
    rw [Units.val_mul, h4]
    exact h1.mul h3
  obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one (Fg r A) ℂ hint
    (fun φ => by
      rw [Units.val_mul, map_mul]
      have h4 : ((cE⁻¹ : (Fg r A)ˣ) : Fg r A) = (c (E : Fg r A))⁻¹ := by
        rw [Units.val_inv_eq_inv_val]; rfl
      rw [h4, map_inv₀, galAut_neg_one_conj hA ζ hζ φ, norm_mul, norm_inv, Complex.norm_conj]
      have : ‖φ (E : Fg r A)‖ ≠ 0 := by
        rw [norm_ne_zero_iff]; exact (map_ne_zero φ).mpr E.ne_zero
      field_simp)
  refine ⟨E * cE⁻¹, n, hn, Units.ext (by rw [Units.val_pow_eq_pow_val, hpow]; rfl), ?_⟩
  rw [inv_mul_cancel_right]

end CM

section Main


open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag
open Polynomial GenFermat.OddHyperelliptic

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

omit [NeZero r] [Fact (Odd r)] in
/-- In `JL`, `r` times an element is `lam` times an element. -/
theorem Setting.zsmul_r_eq_lam_smul {A : ℤ} (S : Setting r A) (h2 : 2 ≤ r) (z : S.JL) :
    ∃ w : S.JL, (r : ℤ) • z = S.lam • w := by
  refine ⟨((S.v : S.O) * S.lam ^ (r - 2)) • z, ?_⟩
  rw [smul_smul, ← mul_assoc, mul_comm S.lam, mul_assoc, ← pow_succ',
    show r - 2 + 1 = r - 1 by omega, ← S.natCast_eq]
  rw [show ((r : ℤ) • z) = ((r : ℕ) • z) by exact natCast_zsmul _ _, ← Nat.cast_smul_eq_nsmul S.O]

theorem G13_descent_injective_local_of_J (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hJ : ∀ [IsSmooth (Kl r) r (A : Kl r)] (ζ : Kl r) (hζ : ζ ^ r = 1), ζ ≠ 1 →
      ∀ D : J (Kl r) r (A : Kl r), J.descent D = 0 → ∃ D₁, D = J.lam ζ hζ D₁)
    (S : Setting r A) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.PhilocInj := by
  have : IsSmooth (Kl r) r (A : Kl r) :=
    isSmooth_intCast (Kl r) (NeZero.ne r) (ne_zero_of_legendre hA)
  intro E hE
  obtain ⟨m, y, hm⟩ := Compl.exists_eq_of_add_smul r (a.eL E)
  have hE' : E = a.eL.symm (Compl.of r _ m) + (r : ℤ) • a.eL.symm y := by
    rw [← map_zsmul, ← map_add, ← hm, AddEquiv.symm_apply_apply]
  have hr0 : 𝔇.Φloc ((r : ℤ) • a.eL.symm y) = 0 := by
    rw [map_zsmul]; exact b.zsmul_Tloc _
  have hm0 : J.descent m = 0 := by
    rw [← b.Φloc_J m]
    have : 𝔇.Φloc (a.eL.symm (Compl.of r _ m)) = 0 := by
      have h := hE
      rw [hE', map_add, hr0, add_zero] at h
      exact h
    rw [this, map_zero]
  have hζ1 : a.ζL ≠ 1 := a.ζL_prim.ne_one (Fact.out : r.Prime).one_lt
  obtain ⟨m₁, rfl⟩ := hJ a.ζL a.ζL_prim.pow_eq_one hζ1 m hm0
  set w := a.eL.symm (Compl.of r _ m₁)
  have hw : a.eL.symm (Compl.of r _ (J.lam a.ζL a.ζL_prim.pow_eq_one m₁)) = S.lam • w := by
    rw [a.lam_eq, sub_smul, one_smul, J.lam_apply, map_sub, map_sub]
    congr 1
    apply a.eL.injective
    rw [a.eL_ζ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, Compl.map_of]
    rfl
  obtain ⟨w', hw'⟩ := S.zsmul_r_eq_lam_smul (by omega) (a.eL.symm y)
  exact ⟨w + w', by rw [hE', hw, hw', smul_add]⟩


/-- `u σ ^ ν` acts as the integer `(gal σ) ^ ν` on a module killed by `lam` and by `r`, for
every integer `ν`. -/
theorem Setting.Anchor.u_zpow_smul' {A : ℤ} {S : Setting r A} (a : S.Anchor) {M : Type*}
    [AddCommGroup M] [Module S.O M] (hM : ∀ t : M, S.lam • t = 0) (hT : ∀ t : M, r • t = 0)
    (σ : S.G) (ν : ℤ) (t : M) :
    ((S.u σ ^ ν : S.Oˣ) : S.O) • t = (((a.gal σ : (ZMod r)ˣ) ^ ν : (ZMod r)ˣ) : ZMod r).val • t := by
  rcases ν with n | n
  · rw [Int.ofNat_eq_natCast, a.u_zpow_smul hM hT σ n t, zpow_natCast, Units.val_pow_eq_pow_val]
  · let _ := AddCommGroup.zmodModule hT
    set k : (ZMod r)ˣ := (a.gal σ) ^ (n + 1)
    have hs : ∀ t' : M, ((S.u σ ^ ((n + 1 : ℕ) : ℤ) : S.Oˣ) : S.O) • t' = (k : ZMod r) • t' := by
      intro t'
      rw [a.u_zpow_smul hM hT σ (n + 1) t', val_nsmul_eq_smul hT, Units.val_pow_eq_pow_val]
    have hk : (((a.gal σ : (ZMod r)ˣ) ^ (Int.negSucc n) : (ZMod r)ˣ) : ZMod r) = ((k⁻¹ : (ZMod r)ˣ) : ZMod r) := by
      rw [zpow_negSucc]
    rw [hk, val_nsmul_eq_smul hT]
    have hu : (S.u σ ^ (Int.negSucc n) : S.Oˣ) = (S.u σ ^ ((n + 1 : ℕ) : ℤ))⁻¹ := by
      rw [zpow_negSucc, zpow_natCast]
    rw [hu]
    have h1 : ((S.u σ ^ ((n + 1 : ℕ) : ℤ) : S.Oˣ) : S.O) • (((k⁻¹ : (ZMod r)ˣ) : ZMod r) • t) = t := by
      rw [hs, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    conv_lhs => rw [← h1]
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]


open NumberField in
/-- **The unit half of Lemma 8.4, reduced.** For an odd `ν`, the class of a unit of `F` that lies
in `𝒬` and is in the `ν`-eigenspace for the automorphisms fixing `√A` is zero, provided (a) every
unit of `F` is a root of unity times its image under `galAut (-1)` (complex conjugation; the CM
property), and (b) a root of unity of `F` whose class lies in `𝒬` has class zero. -/
theorem G10_unitPart_of {A : ℤ} [Fact (Irreducible (X ^ 2 - C ((A : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r)
    (hUa : ∀ ε : (𝓞 (Fg r A))ˣ, ∃ (η : (Fg r A)ˣ) (n : ℕ), 0 < n ∧ η ^ n = 1 ∧
      Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε =
        η * Units.map ((galAut (A := A) ζ hζ (-1) : Fg r A →+* Fg r A) : Fg r A →* Fg r A)
          (Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε))
    (hUb : ∀ (η : (Fg r A)ˣ) (n : ℕ), 0 < n → η ^ n = 1 → inQStd r A (unitClass r η) →
      unitClass r η = 0)
    (ν : ℤ) (ε : (𝓞 (Fg r A))ˣ) (hν : Odd ν)
    (hQ : inQStd r A (unitClass r (Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε)))
    (heig : ∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := A) ζ hζ x : Fg r A →+* Fg r A) :
          Fg r A →* Fg r A) (Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε))
        = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) •
          unitClass r (Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε)) :
    unitClass r (Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε) = 0 := by
  set E := Units.map (algebraMap (𝓞 (Fg r A)) (Fg r A)).toMonoidHom ε with hEdef
  have hr : r.Prime := Fact.out
  have hT : ∀ t : DescentTarget (Kg r) (A : Kg r) r, r • t = 0 := fun t => nsmul_descentTarget r t
  obtain ⟨η, n, hn, hηn, hE⟩ := hUa ε
  rw [← hEdef] at hE
  have hc := heig (-1)
  rw [hν.neg_one_zpow, Units.val_neg, Units.val_one] at hc
  have hval : (-1 : ZMod r).val = r - 1 := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := hr.one_lt; omega⟩
    subst hk
    rw [ZMod.val_neg_one]; omega
  rw [hval] at hc
  have h2 : 2 • unitClass r E = unitClass r η := by
    have h := congrArg (unitClass r) hE
    rw [unitClass_mul, hc] at h
    have key : ∀ {G : Type} [AddCommGroup G] (p q : G), r • q = 0 → q = p + (r - 1) • q →
        2 • q = p := by
      intro G _ p q hq h
      calc 2 • q = q + q := two_nsmul _
        _ = (p + (r - 1) • q) + q := by rw [← h]
        _ = p + r • q := by
          rw [add_assoc, ← succ_nsmul, show r - 1 + 1 = r by have := hr.one_lt; omega]
        _ = p := by rw [hq, add_zero]
    exact key (G := DescentTarget (Kg r) (A : Kg r) r) _ _ (hT _) h
  have hodd : Odd r := Fact.out
  obtain ⟨m, hm⟩ := hodd
  have hEη : unitClass r E = unitClass r (η ^ (m + 1)) := by
    have hpow : unitClass r (η ^ (m + 1)) = (m + 1) • unitClass r η := by
      induction m + 1 with
      | zero => simp [unitClass]
      | succ k ih => rw [pow_succ, unitClass_mul, ih, succ_nsmul]
    rw [hpow, ← h2, ← mul_nsmul', show (m + 1) * 2 = r + 1 by omega, succ_nsmul, hT]
    exact (zero_add (M := DescentTarget (Kg r) (A : Kg r) r) _).symm
  have hη' : (η ^ (m + 1)) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hηn, one_pow]
  rw [hEη]
  exact hUb _ n hn hη' (hEη ▸ hQ)

open NumberField in
theorem G10_units_odd_of_parts (h7 : 7 ≤ r) (hC2 : NonResidueFive r)
    (hCl : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (ν : ℤ)
      (u : (Fg r (Ar r))ˣ), Odd ν → ¬ClNonzeroStd r (Ar r) ν → inQStd r (Ar r) (unitClass r u) →
      (∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := Ar r) ζ hζ x : Fg r (Ar r) →+* Fg r (Ar r)) :
          Fg r (Ar r) →* Fg r (Ar r)) u) = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u) →
      ∃ ε : (𝓞 (Fg r (Ar r)))ˣ, unitClass r u =
        unitClass r (Units.map (algebraMap (𝓞 (Fg r (Ar r))) (Fg r (Ar r))).toMonoidHom ε))
    (hU : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (ν : ℤ)
      (ε : (𝓞 (Fg r (Ar r)))ˣ), Odd ν →
      inQStd r (Ar r) (unitClass r (Units.map (algebraMap (𝓞 (Fg r (Ar r))) (Fg r (Ar r))).toMonoidHom ε)) →
      (∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := Ar r) ζ hζ x : Fg r (Ar r) →+* Fg r (Ar r)) :
          Fg r (Ar r) →* Fg r (Ar r)) (Units.map (algebraMap (𝓞 (Fg r (Ar r))) (Fg r (Ar r))).toMonoidHom ε))
        = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) •
          unitClass r (Units.map (algebraMap (𝓞 (Fg r (Ar r))) (Fg r (Ar r))).toMonoidHom ε)) →
      unitClass r (Units.map (algebraMap (𝓞 (Fg r (Ar r))) (Fg r (Ar r))).toMonoidHom ε) = 0)
    (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) :
    𝔇.UnitsOdd := by
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X])) :=
    ⟨C05_irreducible_global' r h7⟩
  have : NumberField (Fg r (Ar r)) := numberField_Fg (Ar r)
  intro ν t hν hcl hQ heig
  have hT : ∀ t : 𝔇.T, r • t = 0 := fun t => b.eT.injective (by
    rw [map_nsmul, map_zero]; exact nsmul_descentTarget r _)
  obtain ⟨u, rfl⟩ := b.exists_eq t
  rw [b.Cl_tie] at hcl
  rw [b.inQ_tie, AddEquiv.apply_symm_apply] at hQ
  have hE : ∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := Ar r) a.ζK a.ζK_prim x :
      Fg r (Ar r) →+* Fg r (Ar r)) : Fg r (Ar r) →* Fg r (Ar r)) u)
      = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u := by
    intro x
    have h := heig (a.gal.symm x)
    rw [b.sT_eT_symm (a.gal.symm x) (galAut a.ζK a.ζK_prim x)
      (by rw [Equiv.apply_symm_apply, galAut_of]) (galAut_sqrtA _ _ _),
      a.u_zpow_smul' b.T_lam hT, Equiv.apply_symm_apply] at h
    have h' := congrArg b.eT h
    rwa [AddEquiv.apply_symm_apply, map_nsmul, AddEquiv.apply_symm_apply] at h'
  obtain ⟨ε, hε⟩ := hCl a.ζK a.ζK_prim ν u hν hcl hQ hE
  have h0 := hU a.ζK a.ζK_prim ν ε hν (hε ▸ hQ) (fun x =>
    (unitClass_map_congr _ hε).symm.trans ((hE x).trans (by rw [hε])))
  rw [hε, h0, map_zero]


open NumberField in
/-- **G10 reduced to the class-group half of Lemma 8.4.** For every anchored descent
datum over an anchored `Setting` for `A_r`: `DescentData.UnitsOdd` holds provided `hCl`: for odd
`ν`, if the `χ ω ^ ν`-part of the `r`-torsion of `Cl(F)` is zero (`¬ClNonzeroStd`), then every
class of `𝒬` in the `ν`-eigenspace (for the automorphisms of `F` fixing `√A`) is the class of a
unit of `𝓞 F`. The unit half (the CM property and the roots of unity of `F`) is proved here
(`unit_eq_root_mul_conj`, `root_class_zero`). -/
theorem G10_units_odd_of_classPart (h7 : 7 ≤ r) (hC2 : NonResidueFive r)
    (hCl : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (ν : ℤ)
      (u : (Fg r (Ar r))ˣ), Odd ν → ¬ClNonzeroStd r (Ar r) ν → inQStd r (Ar r) (unitClass r u) →
      (∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := Ar r) ζ hζ x : Fg r (Ar r) →+* Fg r (Ar r)) :
          Fg r (Ar r) →* Fg r (Ar r)) u) = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u) →
      ∃ ε : (𝓞 (Fg r (Ar r)))ˣ, unitClass r u =
        unitClass r (Units.map (algebraMap (𝓞 (Fg r (Ar r))) (Fg r (Ar r))).toMonoidHom ε))
    (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) :
    𝔇.UnitsOdd := by
  have hApos : 0 < Ar r := by unfold Ar; positivity
  refine G10_units_odd_of_parts h7 hC2 hCl ?_ S a 𝔇 b
  intro _ _ ζ hζ ν ε hν hQ heig
  exact G10_unitPart_of ζ hζ (fun ε => unit_eq_root_mul_conj hApos ζ hζ ε)
    (fun η n hn hηn hQ' => root_class_zero (by omega) ζ hζ η n hn hηn hQ') ν ε hν hQ heig

end Main

end GenFermat.Bridge

end
