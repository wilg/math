/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstructJoin
public import GenFermat.FiveFiveLogCM3
public import GenFermat.FiveFiveLogCH2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# Direct proof of Mattuck's finite-index `ℤ_r^g` subgroup and `FixedGen` for `y² = x^r + A`

1. The special-fibre reduction `tubeParamHom : OInt r A →+* (ZMod r)[X]` maps every tube ideal `I`
   to a principal ideal `(tubePoly I)` of `(ZMod r)[X]` with `(tubePoly I).eval 0 ≠ 0`,
   `(tubePoly I).natDegree = finrank ℤ_[r] (OInt r A ⧸ I)`, and
   `tubePoly (I₁ * I₂) = tubePoly I₁ * tubePoly I₂`.
2. The kernel-of-reduction subgroup `K_tube ≤ J(ℚ_r)` — classes represented by tube ideals `I`
   whose `tubePoly I` has zero odd-degree coefficients below `r` (`EvenLow r`) — has finite index
   (`≤ r ^ g`) in `J(ℚ_r)`, witnessed by the `g = (r - 1) / 2` explicit `ℤ_r`-points
   `P_i = (k_i² - A, y_i)` (`1 ≤ k_i ≤ g`).
3. **Even-polynomial rigidity:** for every `D ∈ K_tube`, Mumford reduction of `D + ∑ [P_i]` produces
   a degree-`g` Mumford ideal `(u, y - v)` whose coordinates lift `u_0 = ∏ (X - x_i)` and `v_0`
   modulo `r`, so `K_tube` coincides with the `g`-parameter Hensel disc
   `Φ((r ℤ_r)^g) = {∑ ([Q_i(t_i)] - [P_i]) : t_i ∈ r ℤ_r}`.
4. Restricting the tube logarithm `L₀` (via `LogTie` and Vandermonde invertibility of
   `x_i^(m-1) / y_i` plus Banach contraction on `Fin g → ℤ_r`) gives an additive group isomorphism
   `K_tube ≃+ (Fin g → ℤ_[r])`.
5. Combining with `exists_mod_r_gen`, `LOGs0_torsion_proved`, `LOGq1_dense_proved`, and the
   already-audited leaves `LOGh_weierstrass_proved`, `LOGh_lb_proved`, `LOGm_inf_proved`, and
   `LOGm_cusp_proved` proves `mattuck_unconditional`, `FixedGen_unconditional`, and
   `D01L_logData_proved` directly and unconditionally — eliminating `LOGM_mattuck` from
   `D01L_logData` with zero `Known` statements.

Every proof in this file is complete. Statements have not been independently
reviewed.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag
open scoped nonZeroDivisors

namespace LogMattuck

/-! ## 1. Special-fibre polynomial `tubePoly` of a tube ideal -/

/-- A polynomial over `ZMod r` whose odd-degree coefficients below `r` vanish. -/
def EvenLow (r : ℕ) (f : (ZMod r)[X]) : Prop :=
  ∀ k : ℕ, k < r → Odd k → f.coeff k = 0

theorem EvenLow.zero {r : ℕ} : EvenLow r 0 := fun _ _ _ => by simp

theorem EvenLow.C {r : ℕ} (c : ZMod r) : EvenLow r (Polynomial.C c) := fun k _ hk => by
  rw [coeff_C]
  split_ifs with h
  · subst h; exact absurd hk (by decide)
  · rfl

theorem EvenLow.one {r : ℕ} : EvenLow r 1 := by
  simpa using EvenLow.C (r := r) 1

theorem EvenLow.add {r : ℕ} {f g : (ZMod r)[X]} (hf : EvenLow r f) (hg : EvenLow r g) :
    EvenLow r (f + g) := fun k hk hodd => by
  rw [coeff_add, hf k hk hodd, hg k hk hodd, add_zero]

theorem EvenLow.mul {r : ℕ} {f g : (ZMod r)[X]} (hf : EvenLow r f) (hg : EvenLow r g) :
    EvenLow r (f * g) := fun k hk hodd => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  rw [Finset.mem_antidiagonal] at hab
  rcases Nat.even_or_odd ab.1 with h1 | h1
  · have h2 : Odd ab.2 := by
      obtain ⟨m, hm⟩ := h1
      obtain ⟨n, hn⟩ := hodd
      exact ⟨n - m, by omega⟩
    rw [hg ab.2 (by omega) h2, mul_zero]
  · rw [hf ab.1 (by omega) h1, zero_mul]

theorem EvenLow.of_mul {r : ℕ} [Fact r.Prime] {f g : (ZMod r)[X]} (hf0 : f.eval 0 ≠ 0)
    (hf : EvenLow r f) (hfg : EvenLow r (f * g)) : EvenLow r g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hodd
    have hmul := hfg k hk hodd
    rw [coeff_mul] at hmul
    have hsplit : ∑ ab ∈ Finset.antidiagonal k, f.coeff ab.1 * g.coeff ab.2 =
        f.coeff 0 * g.coeff k := by
      rw [Finset.sum_eq_single (0, k)]
      · intro ab hab hne
        rw [Finset.mem_antidiagonal] at hab
        rcases Nat.even_or_odd ab.1 with h1 | h1
        · have h2 : Odd ab.2 := by
            obtain ⟨m, hm⟩ := h1
            obtain ⟨n, hn⟩ := hodd
            exact ⟨n - m, by omega⟩
          have hab1_pos : 0 < ab.1 := by
            by_contra h0
            have h0' : ab.1 = 0 := by omega
            have h2' : ab.2 = k := by omega
            exact hne (Prod.ext h0' h2')
          rw [ih ab.2 (by omega) (by omega) h2, mul_zero]
        · rw [hf ab.1 (by omega) h1, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot
    rw [hsplit] at hmul
    have hf0' : f.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hf0'

theorem EvenLow.comp_sq_sub_C {r : ℕ} (p : (ZMod r)[X]) (a : ZMod r) :
    EvenLow r (p.comp (X ^ 2 - Polynomial.C a)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_comp]; exact ih₁.add ih₂
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    refine (EvenLow.C c).mul ?_
    induction n with
    | zero => rw [pow_zero]; exact EvenLow.one
    | succ m ih =>
      rw [pow_succ]
      refine ih.mul (fun k _ hodd => ?_)
      rw [coeff_sub, coeff_X_pow, coeff_C]
      have hk2 : k ≠ 2 := by obtain ⟨t, ht⟩ := hodd; omega
      have hk0 : k ≠ 0 := by obtain ⟨t, ht⟩ := hodd; omega
      simp [hk2, hk0]

section SpecialFibre

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

noncomputable def ofO (A : ℤ) : ℤ_[r][X] →+* OInt r A :=
  AdjoinRoot.of (X ^ 2 - C (X ^ r + C (A : ℤ_[r])) : (ℤ_[r][X])[X])

theorem ofO_C (A : ℤ) (c : ℤ_[r]) :
    ofO r A (C c) = algebraMap ℤ_[r] (OInt r A) c := by
  unfold ofO
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]

theorem ofO_X (A : ℤ) : ofO r A X = OInt.x r A := rfl

theorem tubeParamHom_ofO (A : ℤ) (f : ℤ_[r][X]) :
    tubeParamHom r A (ofO r A f) = (f.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add (ofO r A), map_add (tubeParamHom r A), Polynomial.map_add, add_comp, hf₁, hf₂]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul (ofO r A), map_pow (ofO r A),
      map_mul (tubeParamHom r A), map_pow (tubeParamHom r A), Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, mul_comp, C_comp, pow_comp, X_comp,
      ofO_C, tubeParamHom_algebraMap, ofO_X, tubeParamHom_x]

theorem evenLow_tubeParamHom (A : ℤ) (z : OInt r A) : EvenLow r (tubeParamHom r A z) := by
  obtain ⟨p, q, rfl⟩ := OInt.exists_rep r A z
  rw [map_add (tubeParamHom r A), map_mul (tubeParamHom r A)]
  change EvenLow r (tubeParamHom r A (ofO r A p) +
    tubeParamHom r A (ofO r A q) * tubeParamHom r A (OInt.y r A))
  rw [tubeParamHom_ofO, tubeParamHom_ofO, tubeParamHom_y]
  refine (EvenLow.comp_sq_sub_C _ _).add (fun k hk _ => ?_)
  rw [coeff_mul_X_pow']
  simp [show ¬ r ≤ k by omega]

theorem exists_unique_monic_span_of_ne_bot {J : Ideal (ZMod r)[X]} (hJ : J ≠ ⊥) :
    ∃! f : (ZMod r)[X], f.Monic ∧ J = Ideal.span {f} := by
  have hgen_ne : Submodule.IsPrincipal.generator J ≠ 0 := by
    intro h0
    apply hJ
    rw [← Submodule.IsPrincipal.span_singleton_generator J, h0, Ideal.span_singleton_eq_bot]
  set g := Submodule.IsPrincipal.generator J
  set f : (ZMod r)[X] := Polynomial.C g.leadingCoeff⁻¹ * g
  have hf_m : f.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hgen_ne)]
  have hf_span : J = Ideal.span {f} := by
    rw [← Submodule.IsPrincipal.span_singleton_generator J]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨Polynomial.C g.leadingCoeff, ?_⟩
      change g = Polynomial.C g.leadingCoeff⁻¹ * g * Polynomial.C g.leadingCoeff
      calc g = 1 * g := (one_mul g).symm
        _ = (Polynomial.C g.leadingCoeff⁻¹ * Polynomial.C g.leadingCoeff) * g := by
            rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hgen_ne), C_1]
        _ = Polynomial.C g.leadingCoeff⁻¹ * g * Polynomial.C g.leadingCoeff := by ring
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨Polynomial.C g.leadingCoeff⁻¹, by change Polynomial.C g.leadingCoeff⁻¹ * g = g * Polynomial.C g.leadingCoeff⁻¹; ring⟩
  refine ⟨f, ⟨hf_m, hf_span⟩, ?_⟩
  rintro f' ⟨hf'_m, hf'_span⟩
  have hspan : Ideal.span {f'} = Ideal.span {f} := hf'_span.symm.trans hf_span
  have h1 : f' ∣ f := Ideal.mem_span_singleton.mp (by rw [hspan]; exact Ideal.subset_span rfl)
  have h2 : f ∣ f' := Ideal.mem_span_singleton.mp (by rw [← hspan]; exact Ideal.subset_span rfl)
  exact Polynomial.eq_of_monic_of_associated hf'_m hf_m (associated_of_dvd_dvd h1 h2)

private theorem eval_map_toZMod_neg (A : ℤ) (p : ℤ_[r][X]) :
    (p.map PadicInt.toZMod).eval (-(A : ZMod r)) = PadicInt.toZMod (p.eval (-(A : ℤ_[r]))) := by
  have h1 : (-(A : ZMod r)) = PadicInt.toZMod (-(A : ℤ_[r])) := by simp [map_neg, map_intCast]
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_hom]

theorem map_tubeParamHom_ne_bot (A : ℤ) {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I) :
    Ideal.map (tubeParamHom r A) I ≠ ⊥ := by
  have hmem := Ideal.mem_map_of_mem (tubeParamHom r A) (of_tubeCharpoly_mem r A I hI)
  intro hbot
  rw [hbot, Ideal.mem_bot] at hmem
  have hval := congrArg (eval (0 : ZMod r)) hmem
  rw [eval_zero] at hval
  change eval 0 (tubeParamHom r A (ofO r A (tubeCharpoly r A I hI))) = 0 at hval
  rw [tubeParamHom_ofO, eval_comp, eval_sub, eval_pow, eval_X, eval_C, zero_pow two_ne_zero,
    zero_sub, eval_map_toZMod_neg] at hval
  exact (padic_isUnit_iff_toZMod _).mp (isUnit_tubeCharpoly_eval r A I hI) hval

/-- The unique monic polynomial `tubePoly r A I hI ∈ (ZMod r)[X]` generating
`Ideal.map (tubeParamHom r A) I`. -/
noncomputable def tubePoly (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    (ZMod r)[X] :=
  (exists_unique_monic_span_of_ne_bot r (map_tubeParamHom_ne_bot r A hI)).choose

theorem tubePoly_monic (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    (tubePoly r A I hI).Monic :=
  (exists_unique_monic_span_of_ne_bot r (map_tubeParamHom_ne_bot r A hI)).choose_spec.1.1

theorem tubePoly_span (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    Ideal.map (tubeParamHom r A) I = Ideal.span {tubePoly r A I hI} :=
  (exists_unique_monic_span_of_ne_bot r (map_tubeParamHom_ne_bot r A hI)).choose_spec.1.2

theorem tubePoly_eq_of_monic_span (A : ℤ) {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I)
    {f : (ZMod r)[X]} (hfm : f.Monic) (hspan : Ideal.map (tubeParamHom r A) I = Ideal.span {f}) :
    tubePoly r A I hI = f :=
  ((exists_unique_monic_span_of_ne_bot r (map_tubeParamHom_ne_bot r A hI)).choose_spec.2
    f ⟨hfm, hspan⟩).symm

theorem tubePoly_dvd_of_mem (A : ℤ) {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I)
    {z : OInt r A} (hz : z ∈ I) :
    tubePoly r A I hI ∣ tubeParamHom r A z := by
  have hmem : tubeParamHom r A z ∈ Ideal.span {tubePoly r A I hI} := by
    rw [← tubePoly_span r A I hI]
    exact Ideal.mem_map_of_mem _ hz
  exact Ideal.mem_span_singleton.mp hmem

theorem tubePoly_eval_zero_ne (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    (tubePoly r A I hI).eval 0 ≠ 0 := by
  have hdvd := tubePoly_dvd_of_mem r A hI (of_tubeCharpoly_mem r A I hI)
  intro h0
  obtain ⟨q, hq⟩ := hdvd
  have hval := congrArg (eval (0 : ZMod r)) hq
  rw [eval_mul, h0, zero_mul] at hval
  change eval 0 (tubeParamHom r A (ofO r A (tubeCharpoly r A I hI))) = 0 at hval
  rw [tubeParamHom_ofO, eval_comp, eval_sub, eval_pow, eval_X, eval_C, zero_pow two_ne_zero,
    zero_sub, eval_map_toZMod_neg] at hval
  exact (padic_isUnit_iff_toZMod _).mp (isUnit_tubeCharpoly_eval r A I hI) hval

theorem tubePoly_top (A : ℤ) (hI : IsTubeIdeal r A (⊤ : Ideal (OInt r A))) :
    tubePoly r A ⊤ hI = 1 := by
  refine tubePoly_eq_of_monic_span r A hI monic_one ?_
  rw [Ideal.map_top, Ideal.span_singleton_one]

theorem tubePoly_mul (A : ℤ) {I₁ I₂ : Ideal (OInt r A)}
    (h₁ : IsTubeIdeal r A I₁) (h₂ : IsTubeIdeal r A I₂) (h₁₂ : IsTubeIdeal r A (I₁ * I₂)) :
    tubePoly r A (I₁ * I₂) h₁₂ = tubePoly r A I₁ h₁ * tubePoly r A I₂ h₂ := by
  refine tubePoly_eq_of_monic_span r A h₁₂
    ((tubePoly_monic r A I₁ h₁).mul (tubePoly_monic r A I₂ h₂)) ?_
  rw [Ideal.map_mul, tubePoly_span r A I₁ h₁, tubePoly_span r A I₂ h₂,
    Ideal.span_singleton_mul_span_singleton]

theorem tubePoly_span_of_monic (A : ℤ) {h : ℤ_[r][X]} (hm : h.Monic)
    (hu : IsUnit (h.eval (-(A : ℤ_[r]))))
    (hI : IsTubeIdeal r A (Ideal.span {ofO r A h})) :
    tubePoly r A (Ideal.span {ofO r A h}) hI =
      (h.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) := by
  have hcomp_m : ((h.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r))).Monic :=
    (hm.map PadicInt.toZMod).comp (monic_X_pow_sub_C _ two_ne_zero) (by
      rw [natDegree_X_pow_sub_C]; norm_num)
  refine tubePoly_eq_of_monic_span r A hI hcomp_m ?_
  rw [Ideal.map_span, Set.image_singleton, tubeParamHom_ofO]

/-- For a `ℤ_[r]`-point `(x₀, y₀)` with `y₀ ≡ k (mod r)` (`k ≠ 0`) and `x₀ ≡ k² - A (mod r)`,
`tubePoly (ptIdeal x₀ y₀) = X - C k`. -/
theorem tubePoly_ptIdeal (A : ℤ) {x₀ y₀ : ℤ_[r]} (hpt : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]))
    (hu : IsUnit y₀) {k : ZMod r} (hyk : PadicInt.toZMod y₀ = k)
    (hxk : PadicInt.toZMod x₀ = k ^ 2 - (A : ZMod r)) :
    tubePoly r A (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal hpt hu) = X - C k := by
  have hk0 : k ≠ 0 := by
    rw [← hyk]; exact (padic_isUnit_iff_toZMod _).mp hu
  have h2 : (2 : ZMod r) ≠ 0 := by
    obtain ⟨m, hm⟩ := (Fact.out : Odd r)
    have hlt : 2 < r := by have := hr.out.two_le; omega
    exact natCast_ne_zero' (by norm_num) hlt
  refine tubePoly_eq_of_monic_span r A (isTubeIdeal_ptIdeal hpt hu) (monic_X_sub_C k) ?_
  have hmap : Ideal.map (tubeParamHom r A) (ptIdeal r A x₀ y₀) =
      Ideal.span {X ^ 2 - C (k ^ 2), X ^ r - C k} := by
    unfold ptIdeal
    rw [Ideal.map_span, Set.image_pair]
    have h1 : tubeParamHom r A (OInt.x r A - algebraMap ℤ_[r] (OInt r A) x₀) =
        X ^ 2 - C (k ^ 2) := by
      rw [map_sub (tubeParamHom r A), tubeParamHom_x, tubeParamHom_algebraMap, hxk, map_sub]
      ring
    have h2' : tubeParamHom r A (OInt.y r A - algebraMap ℤ_[r] (OInt r A) y₀) =
        X ^ r - C k := by
      rw [map_sub (tubeParamHom r A), tubeParamHom_y, tubeParamHom_algebraMap, hyk]
    rw [h1, h2']
  rw [hmap]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨X + C k, by rw [map_pow]; ring⟩
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      have hsub : (X : (ZMod r)[X]) ^ r - C k = (X - C k) ^ r := by
        have h1 := add_pow_char (X : (ZMod r)[X]) (-C k) r
        rw [Odd.neg_pow (Fact.out : Odd r), ← C_pow, ZMod.pow_card] at h1
        simpa [sub_eq_add_neg] using h1.symm
      rw [hsub]
      exact dvd_pow_self _ hr.out.ne_zero
  · rw [Ideal.span_singleton_le_iff_mem]
    -- Show `X - C k ∈ Ideal.span {X^2 - C (k^2), X^r - C k}` via `IsCoprime (X + C k) ((X - C k)^(r-1))`
    have hsub : (X : (ZMod r)[X]) ^ r - C k = (X - C k) ^ r := by
      have h1 := add_pow_char (X : (ZMod r)[X]) (-C k) r
      rw [Odd.neg_pow (Fact.out : Odd r), ← C_pow, ZMod.pow_card] at h1
      simpa [sub_eq_add_neg] using h1.symm
    have hcop1 : IsCoprime (X + C k : (ZMod r)[X]) (X - C k) := by
      refine ⟨C ((2 * k)⁻¹), -C ((2 * k)⁻¹), ?_⟩
      have h2k : (2 : ZMod r) * k ≠ 0 := mul_ne_zero h2 hk0
      have h1 : C ((2 * k)⁻¹) * (X + C k) + -C ((2 * k)⁻¹) * (X - C k) =
          C ((2 * k)⁻¹ * (2 * k)) := by
        rw [map_mul, map_mul, map_ofNat]; ring
      rw [h1, inv_mul_cancel₀ h2k, C_1]
    obtain ⟨a, b, hab⟩ := hcop1.pow_right (n := r - 1)
    have hmem1 : (X - C k) * (X + C k) ∈ Ideal.span {X ^ 2 - C (k ^ 2), X ^ r - C k} := by
      have heq : (X - C k) * (X + C k) = X ^ 2 - C (k ^ 2) := by rw [map_pow]; ring
      rw [heq]; exact Ideal.subset_span (Set.mem_insert _ _)
    have hmem2 : (X - C k) * (X - C k) ^ (r - 1) ∈ Ideal.span {X ^ 2 - C (k ^ 2), X ^ r - C k} := by
      have heq : (X - C k) * (X - C k) ^ (r - 1) = X ^ r - C k := by
        rw [← pow_succ', Nat.sub_add_cancel hr.out.one_le, hsub]
      rw [heq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hcomb : a * ((X - C k) * (X + C k)) + b * ((X - C k) * (X - C k) ^ (r - 1)) = X - C k := by
      calc a * ((X - C k) * (X + C k)) + b * ((X - C k) * (X - C k) ^ (r - 1))
        _ = (X - C k) * (a * (X + C k) + b * (X - C k) ^ (r - 1)) := by ring
        _ = X - C k := by rw [hab, mul_one]
    rw [← hcomb]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem1) (Ideal.mul_mem_left _ _ hmem2)

/-- Every element of `Ideal.map (tubeParamHom r A) I` becomes `tubeParamHom w` (`w ∈ I`) after
multiplying by `X ^ (2 * k)` for some `k : ℕ`. -/
theorem exists_pow_X_sq_mul_mem_tubeParamHom (A : ℤ) (I : Ideal (OInt r A))
    {y : (ZMod r)[X]} (hy : y ∈ Ideal.map (tubeParamHom r A) I) :
    ∃ (k : ℕ) (w : OInt r A), w ∈ I ∧ X ^ (2 * k) * y = tubeParamHom r A w := by
  refine Submodule.span_induction (p := fun y _ => ∃ (k : ℕ) (w : OInt r A),
      w ∈ I ∧ X ^ (2 * k) * y = tubeParamHom r A w) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨0, w, hw, by simp⟩
  · exact ⟨0, 0, I.zero_mem, by simp⟩
  · rintro y₁ y₂ _ _ ⟨k₁, w₁, hw₁, h1⟩ ⟨k₂, w₂, hw₂, h2⟩
    refine ⟨k₁ + k₂, (OInt.x r A + (A : OInt r A)) ^ k₂ * w₁ +
        (OInt.x r A + (A : OInt r A)) ^ k₁ * w₂,
      I.add_mem (Ideal.mul_mem_left I _ hw₁) (Ideal.mul_mem_left I _ hw₂), ?_⟩
    rw [map_add (tubeParamHom r A), map_mul (tubeParamHom r A), map_mul (tubeParamHom r A),
      map_pow (tubeParamHom r A), map_pow (tubeParamHom r A), tubeParamHom_x_add,
      ← h1, ← h2]
    ring
  · rintro a y _ ⟨k, w, hw, h1⟩
    obtain ⟨q, hq⟩ := exists_X_pow_mul_eq_tubeParamHom r A a
    refine ⟨(r - 1) / 2 + k, q * w, Ideal.mul_mem_left I q hw, ?_⟩
    rw [map_mul (tubeParamHom r A), ← hq, ← h1, smul_eq_mul]
    ring

/-- The canonical isomorphism `(OInt r A) ⧸ (I ⊔ (r)) ≃+* (ZMod r)[X] ⧸ (tubePoly I)`. -/
noncomputable def quotModREquiv (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    (OInt r A ⧸ (I ⊔ Ideal.span {(r : OInt r A)})) ≃+*
      ((ZMod r)[X] ⧸ Ideal.span {tubePoly r A I hI}) := by
  let f := tubePoly r A I hI
  let ψ : OInt r A →+* ((ZMod r)[X] ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.mk (Ideal.span {f})).comp (tubeParamHom r A)
  have hu_mod : IsUnit (Ideal.Quotient.mk (I ⊔ Ideal.span {(r : OInt r A)})
      (OInt.x r A + (A : OInt r A))) := by
    have := hI.2.2.map (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {(r : OInt r A)}))
    simpa [Ideal.Quotient.factor_mk] using this
  have hker : RingHom.ker ψ = I ⊔ Ideal.span {(r : OInt r A)} := by
    refine le_antisymm ?_ ?_
    · intro z hz
      rw [RingHom.mem_ker] at hz
      have hmem : tubeParamHom r A z ∈ Ideal.span {f} :=
        Ideal.Quotient.eq_zero_iff_mem.mp hz
      rw [← tubePoly_span r A I hI] at hmem
      obtain ⟨k, w, hw, hkw⟩ := exists_pow_X_sq_mul_mem_tubeParamHom r A I hmem
      have hdiff_ker : (OInt.x r A + (A : OInt r A)) ^ k * z - w ∈
          RingHom.ker (tubeParamHom r A) := by
        rw [RingHom.mem_ker, map_sub (tubeParamHom r A), map_mul (tubeParamHom r A),
          map_pow (tubeParamHom r A), tubeParamHom_x_add, ← pow_mul, hkw, sub_self]
      rw [ker_tubeParamHom r A] at hdiff_ker
      have hmul_mem : (OInt.x r A + (A : OInt r A)) ^ k * z ∈ I ⊔ Ideal.span {(r : OInt r A)} := by
        have h1 : w ∈ I ⊔ Ideal.span {(r : OInt r A)} := Ideal.mem_sup_left hw
        have h2 : (OInt.x r A + (A : OInt r A)) ^ k * z - w ∈ I ⊔ Ideal.span {(r : OInt r A)} :=
          Ideal.mem_sup_right hdiff_ker
        simpa using Ideal.add_mem _ h1 h2
      have hmk0 : Ideal.Quotient.mk (I ⊔ Ideal.span {(r : OInt r A)})
          ((OInt.x r A + (A : OInt r A)) ^ k * z) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmul_mem
      rw [map_mul, map_pow] at hmk0
      have hzk0 : Ideal.Quotient.mk (I ⊔ Ideal.span {(r : OInt r A)}) z = 0 := by
        obtain ⟨u, hu⟩ := (hu_mod.pow k).exists_left_inv
        calc Ideal.Quotient.mk _ z
          _ = u * (Ideal.Quotient.mk _ (OInt.x r A + (A : OInt r A)) ^ k *
              Ideal.Quotient.mk _ z) := by rw [← mul_assoc, hu, one_mul]
          _ = 0 := by rw [hmk0, mul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hzk0
    · exact sup_le (fun z hz => by
          rw [RingHom.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
            rw [← tubePoly_span r A I hI]; exact Ideal.mem_map_of_mem _ hz))
        (by
          rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
          change Ideal.Quotient.mk _ (tubeParamHom r A (r : OInt r A)) = 0
          have hr0 : tubeParamHom r A (r : OInt r A) = 0 := by
            rw [← RingHom.mem_ker, ker_tubeParamHom]; exact Ideal.subset_span rfl
          rw [hr0, map_zero])
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨b, hb⟩ := exists_X_pow_mul_eq_tubeParamHom r A P
    obtain ⟨u_inv, hu_inv⟩ := hI.2.2.exists_left_inv
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u_inv
    have hu_one : Ideal.Quotient.mk I (u * (OInt.x r A + (A : OInt r A)) - 1) = 0 := by
      rw [map_sub, map_mul, map_one]; exact sub_eq_zero.mpr hu_inv
    have hu_mem : u * (OInt.x r A + (A : OInt r A)) - 1 ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp hu_one
    have hu_ψ : ψ (u * (OInt.x r A + (A : OInt r A))) = 1 := by
      have h0 : ψ (u * (OInt.x r A + (A : OInt r A)) - 1) = 0 := by
        rw [← RingHom.mem_ker, hker]; exact Ideal.mem_sup_left hu_mem
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0
    refine ⟨u ^ ((r - 1) / 2) * b, ?_⟩
    have hu_pow : ψ (u ^ ((r - 1) / 2)) *
        Ideal.Quotient.mk (Ideal.span {f}) (X ^ (2 * ((r - 1) / 2))) = 1 := by
      have h1 : ψ (u * (OInt.x r A + (A : OInt r A))) ^ ((r - 1) / 2) = 1 := by
        rw [hu_ψ, one_pow]
      rw [map_mul, mul_pow, ← map_pow] at h1
      have h2 : ψ (OInt.x r A + (A : OInt r A)) ^ ((r - 1) / 2) =
          Ideal.Quotient.mk (Ideal.span {f}) (X ^ (2 * ((r - 1) / 2))) := by
        change (Ideal.Quotient.mk (Ideal.span {f})
          (tubeParamHom r A (OInt.x r A + (A : OInt r A)))) ^ ((r - 1) / 2) = _
        rw [tubeParamHom_x_add, ← map_pow, ← pow_mul]
      rwa [h2] at h1
    rw [map_mul]
    change ψ (u ^ ((r - 1) / 2)) * Ideal.Quotient.mk (Ideal.span {f}) (tubeParamHom r A b) = _
    rw [← hb, map_mul, ← mul_assoc, hu_pow, one_mul]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

private theorem finsupp_sum_apply {ι κ B : Type*} [AddCommMonoid B] (s : Finset ι)
    (h : ι → κ →₀ B) (i : κ) : (∑ k ∈ s, h k) i = ∑ k ∈ s, h k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- Ring isomorphism `K[X] ⧸ Ideal.span {f} ≃+* AdjoinRoot f` for any `f : K[X]`. -/
noncomputable def quotSpanEquivAdjoinRoot {K : Type*} [CommRing K] (f : K[X]) :
    (K[X] ⧸ Ideal.span {f}) ≃+* AdjoinRoot f :=
  RingEquiv.ofBijective
    (Ideal.Quotient.lift (Ideal.span {f}) (AdjoinRoot.mk f) (fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, AdjoinRoot.mk_self, zero_mul]))
    ⟨fun x y hxy => by
        obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective y
        simp only [Ideal.Quotient.lift_mk] at hxy
        have hsub : AdjoinRoot.mk f (p₁ - p₂) = 0 := by rw [map_sub, hxy, sub_self]
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (AdjoinRoot.mk_eq_zero.mp hsub)),
      fun y => by
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
        exact ⟨Ideal.Quotient.mk _ p, rfl⟩⟩

theorem tubePoly_natDegree (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    (tubePoly r A I hI).natDegree = (tubeCharpoly r A I hI).natDegree := by
  have := hI.1
  have := hI.2.1
  set f := tubePoly r A I hI
  have hfm : f.Monic := tubePoly_monic r A I hI
  set M := OInt r A ⧸ I
  let b := Module.Free.chooseBasis ℤ_[r] M
  have hdeg_ch : (tubeCharpoly r A I hI).natDegree =
      Fintype.card (Module.Free.ChooseBasisIndex ℤ_[r] M) := by
    unfold tubeCharpoly
    rw [LinearMap.charpoly_def, Matrix.charpoly_natDegree_eq_dim]
  -- Card of `(ZMod r)[X] ⧸ Ideal.span {f}` is `r ^ f.natDegree`
  have hcard_rhs : Nat.card ((ZMod r)[X] ⧸ Ideal.span {f}) = r ^ f.natDegree := by
    rw [Nat.card_congr (quotSpanEquivAdjoinRoot f).toEquiv]
    have hpb : Module.Basis (Fin f.natDegree) (ZMod r) (AdjoinRoot f) :=
      (AdjoinRoot.powerBasis' hfm).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hfm))
    rw [Nat.card_congr hpb.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  -- Card of `OInt r A ⧸ (I ⊔ (r))` is `r ^ Fintype.card ι`
  have hcard_lhs : Nat.card (OInt r A ⧸ (I ⊔ Ideal.span {(r : OInt r A)})) =
      r ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ_[r] M) := by
    let ι := Module.Free.ChooseBasisIndex ℤ_[r] M
    let φ : OInt r A →+ (ι → ZMod r) :=
      { toFun := fun z i => PadicInt.toZMod (b.repr (Ideal.Quotient.mk I z) i)
        map_zero' := by ext i; simp
        map_add' := fun x y => by ext i; simp }
    have hφ_surj : Function.Surjective φ := by
      intro v
      let m : M := b.repr.symm (Finsupp.equivFunOnFinite.symm fun i => ((v i).val : ℤ_[r]))
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective m
      refine ⟨z, ?_⟩
      ext i
      simp [φ, hz, m]
    have hφ_ker : φ.ker = (I ⊔ Ideal.span {(r : OInt r A)}).toAddSubgroup := by
      ext z
      change φ z = 0 ↔ z ∈ I ⊔ Ideal.span {(r : OInt r A)}
      constructor
      · intro hz
        have hdvd : ∀ i : ι, ∃ u : ℤ_[r], b.repr (Ideal.Quotient.mk I z) i = (r : ℤ_[r]) * u :=
          fun i => (padic_dvd_iff_toZMod _).mpr (congrFun hz i)
        choose u hu using hdvd
        let m' : M := b.repr.symm (Finsupp.equivFunOnFinite.symm u)
        obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective m'
        have heq : Ideal.Quotient.mk I z = (r : ℤ_[r]) • Ideal.Quotient.mk I w := by
          apply b.repr.injective
          apply Finsupp.ext
          intro i
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hw,
            LinearEquiv.apply_symm_apply]
          exact hu i
        have hmk_r : (r : ℤ_[r]) • Ideal.Quotient.mk I w =
            Ideal.Quotient.mk I ((r : OInt r A) * w) := by
          rw [Algebra.smul_def]
          change Ideal.Quotient.mk I (algebraMap ℤ_[r] (OInt r A) (r : ℤ_[r])) *
              Ideal.Quotient.mk I w = _
          rw [← map_mul, map_natCast]
        rw [hmk_r] at heq
        have hsub_mem : z - (r : OInt r A) * w ∈ I :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
        have hrw_mem : (r : OInt r A) * w ∈ Ideal.span {(r : OInt r A)} :=
          Ideal.mem_span_singleton.mpr ⟨w, rfl⟩
        simpa using Ideal.add_mem _ (Ideal.mem_sup_left hsub_mem) (Ideal.mem_sup_right hrw_mem)
      · intro hz
        obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hc
        ext i
        have ha0 : Ideal.Quotient.mk I a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
        have hmk_r : Ideal.Quotient.mk I ((r : OInt r A) * w) =
            (r : ℤ_[r]) • Ideal.Quotient.mk I w := by
          rw [Algebra.smul_def]
          change _ = Ideal.Quotient.mk I (algebraMap ℤ_[r] (OInt r A) (r : ℤ_[r])) *
              Ideal.Quotient.mk I w
          rw [← map_mul, map_natCast]
        change PadicInt.toZMod (b.repr (Ideal.Quotient.mk I (a + (r : OInt r A) * w)) i) = 0
        rw [map_add (Ideal.Quotient.mk I), ha0, zero_add, hmk_r, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
    have hcard_eq : Nat.card (OInt r A ⧸ (I ⊔ Ideal.span {(r : OInt r A)})) =
        Nat.card (ι → ZMod r) := by
      let e1 := QuotientAddGroup.quotientAddEquivOfEq hφ_ker.symm
      let e2 := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
      exact Nat.card_congr (e1.trans e2).toEquiv
    rw [hcard_eq, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hpow : r ^ f.natDegree = r ^ (tubeCharpoly r A I hI).natDegree := by
    rw [← hcard_rhs, ← Nat.card_congr (quotModREquiv r A I hI).toEquiv, hcard_lhs, hdeg_ch]
  exact Nat.pow_right_injective hr.out.two_le hpow

/-- Charpoly of multiplication by `X ^ 2 - C a` on `AdjoinRoot f` (via its power basis) satisfies
`χ.comp (X ^ 2 - C a) = C ((-1) ^ f.natDegree) * f * f.comp (-X)` over any field `K`. -/
theorem charpoly_sq_sub_C_comp_eq {K : Type*} [Field K] (a : K) {f : K[X]} (hfm : f.Monic)
    (χ : K[X])
    (hχ : χ = (LinearMap.toMatrix (AdjoinRoot.powerBasis' hfm).basis
      (AdjoinRoot.powerBasis' hfm).basis
      (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f (X ^ 2 - C a)))).charpoly) :
    χ.comp (X ^ 2 - C a) = C ((-1 : K) ^ f.natDegree) * f * f.comp (-X) := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  have hι_inj : Function.Injective ι := ι.injective
  apply Polynomial.map_injective ι hι_inj
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_neg, Polynomial.map_X, map_pow, map_neg, map_one]
  set fL : L[X] := f.map ι
  have hfLm : fL.Monic := hfm.map ι
  have hdegL : fL.natDegree = f.natDegree := hfm.natDegree_map ι
  have hχL : χ.map ι = (LinearMap.toMatrix (AdjoinRoot.powerBasis' hfLm).basis
      (AdjoinRoot.powerBasis' hfLm).basis
      (Algebra.lmul L (AdjoinRoot fL) (AdjoinRoot.mk fL (X ^ 2 - C (ι a))))).charpoly := by
    rw [hχ]
    let bK := (AdjoinRoot.powerBasis' hfm).basis
    let bL := (AdjoinRoot.powerBasis' hfLm).basis
    have hdimK : (AdjoinRoot.powerBasis' hfm).dim = f.natDegree := AdjoinRoot.powerBasis'_dim hfm
    have hdimL : (AdjoinRoot.powerBasis' hfLm).dim = f.natDegree := by
      rw [AdjoinRoot.powerBasis'_dim hfLm, hdegL]
    let bK' : Module.Basis (Fin f.natDegree) K (AdjoinRoot f) := bK.reindex (finCongr hdimK)
    let bL' : Module.Basis (Fin f.natDegree) L (AdjoinRoot fL) := bL.reindex (finCongr hdimL)
    have hreK : (LinearMap.toMatrix bK bK
        (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f (X ^ 2 - C a)))).charpoly =
        (LinearMap.toMatrix bK' bK'
          (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f (X ^ 2 - C a)))).charpoly := by
      have := Module.Finite.of_basis bK
      have := Module.Free.of_basis bK
      rw [LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
    have hreL : (LinearMap.toMatrix bL bL
        (Algebra.lmul L (AdjoinRoot fL) (AdjoinRoot.mk fL (X ^ 2 - C (ι a))))).charpoly =
        (LinearMap.toMatrix bL' bL'
          (Algebra.lmul L (AdjoinRoot fL) (AdjoinRoot.mk fL (X ^ 2 - C (ι a))))).charpoly := by
      have := Module.Finite.of_basis bL
      have := Module.Free.of_basis bL
      rw [LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
    rw [hreK, hreL, ← Matrix.charpoly_map]
    congr 1
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
    have hK_eq : bK'.repr (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f (X ^ 2 - C a)) (bK' j)) i =
        (((X ^ 2 - C a) * X ^ (j : ℕ)) %ₘ f).coeff (i : ℕ) := by
      have hbj : bK' j = AdjoinRoot.mk f (X ^ (j : ℕ)) := by
        have h1 : bK' j = bK ((finCongr hdimK).symm j) := Module.Basis.reindex_apply _ _ j
        rw [h1, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen hfm, map_pow, AdjoinRoot.mk_X]
        rfl
      change bK'.repr (AdjoinRoot.mk f (X ^ 2 - C a) * bK' j) i = _
      rw [hbj, ← map_mul]
      have hdiv := (Polynomial.modByMonic_add_div ((X ^ 2 - C a) * X ^ (j : ℕ)) f).symm
      have hmk : AdjoinRoot.mk f ((X ^ 2 - C a) * X ^ (j : ℕ)) =
          AdjoinRoot.mk f (((X ^ 2 - C a) * X ^ (j : ℕ)) %ₘ f) := by
        conv_lhs => rw [hdiv]
        rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
      rw [hmk]
      set rem := ((X ^ 2 - C a) * X ^ (j : ℕ)) %ₘ f
      have hlt : rem.natDegree < f.natDegree ∨ rem = 0 := by
        by_cases h0 : rem = 0
        · exact Or.inr h0
        · left
          have hf1 : f ≠ 1 := by
            intro hf1; have hj : 0 < f.natDegree := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
            rw [hf1, natDegree_one] at hj; omega
          exact natDegree_modByMonic_lt _ hfm hf1
      have hsum : AdjoinRoot.mk f rem = ∑ k : Fin f.natDegree, rem.coeff (k : ℕ) • bK' k := by
        rcases hlt with hdeg | hr0
        · conv_lhs => rw [rem.as_sum_range' f.natDegree hdeg]
          rw [map_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
          have hbk : bK' k = AdjoinRoot.root f ^ (k : ℕ) := by
            have h1 : bK' k = bK ((finCongr hdimK).symm k) := Module.Basis.reindex_apply _ _ k
            rw [h1, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen hfm]; rfl
          rw [hbk, Algebra.smul_def]
          rfl
        · rw [hr0, map_zero]; symm; exact Finset.sum_eq_zero fun k _ => by simp
      rw [hsum, map_sum, finsupp_sum_apply]
      simp [bK'.repr_self, Finsupp.single_apply]
    have hL_eq : bL'.repr (Algebra.lmul L (AdjoinRoot fL) (AdjoinRoot.mk fL (X ^ 2 - C (ι a))) (bL' j)) i =
        (((X ^ 2 - C (ι a)) * X ^ (j : ℕ)) %ₘ fL).coeff (i : ℕ) := by
      have hbj : bL' j = AdjoinRoot.mk fL (X ^ (j : ℕ)) := by
        have h1 : bL' j = bL ((finCongr hdimL).symm j) := Module.Basis.reindex_apply _ _ j
        rw [h1, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen hfLm, map_pow, AdjoinRoot.mk_X]
        rfl
      change bL'.repr (AdjoinRoot.mk fL (X ^ 2 - C (ι a)) * bL' j) i = _
      rw [hbj, ← map_mul]
      have hdiv := (Polynomial.modByMonic_add_div ((X ^ 2 - C (ι a)) * X ^ (j : ℕ)) fL).symm
      have hmk : AdjoinRoot.mk fL ((X ^ 2 - C (ι a)) * X ^ (j : ℕ)) =
          AdjoinRoot.mk fL (((X ^ 2 - C (ι a)) * X ^ (j : ℕ)) %ₘ fL) := by
        conv_lhs => rw [hdiv]
        rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
      rw [hmk]
      set rem := ((X ^ 2 - C (ι a)) * X ^ (j : ℕ)) %ₘ fL
      have hlt : rem.natDegree < f.natDegree ∨ rem = 0 := by
        by_cases h0 : rem = 0
        · exact Or.inr h0
        · left
          have hf1 : fL ≠ 1 := by
            intro hf1; have hj : 0 < fL.natDegree := by
              rw [hdegL]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
            rw [hf1, natDegree_one] at hj; omega
          rw [← hdegL]; exact natDegree_modByMonic_lt _ hfLm hf1
      have hsum : AdjoinRoot.mk fL rem = ∑ k : Fin f.natDegree, rem.coeff (k : ℕ) • bL' k := by
        rcases hlt with hdeg | hr0
        · conv_lhs => rw [rem.as_sum_range' f.natDegree hdeg]
          rw [map_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
          have hbk : bL' k = AdjoinRoot.root fL ^ (k : ℕ) := by
            have h1 : bL' k = bL ((finCongr hdimL).symm k) := Module.Basis.reindex_apply _ _ k
            rw [h1, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen hfLm]; rfl
          rw [hbk, Algebra.smul_def]
          rfl
        · rw [hr0, map_zero]; symm; exact Finset.sum_eq_zero fun k _ => by simp
      rw [hsum, map_sum, finsupp_sum_apply]
      simp [bL'.repr_self, Finsupp.single_apply]
    rw [hK_eq, hL_eq, ← Polynomial.coeff_map, Polynomial.map_modByMonic ι hfm]
    simp [fL]
  rw [hχL, ← hdegL]
  have hsplit_main : ∀ (n : ℕ) (p : L[X]) (hpm : p.Monic), p.natDegree = n →
      ((LinearMap.toMatrix (AdjoinRoot.powerBasis' hpm).basis (AdjoinRoot.powerBasis' hpm).basis
        (Algebra.lmul L (AdjoinRoot p) (AdjoinRoot.mk p (X ^ 2 - C (ι a))))).charpoly).comp
        (X ^ 2 - C (ι a)) = C ((-1 : L) ^ n) * p * p.comp (-X) := by
    intro n
    induction n with
    | zero =>
      intro p hpm hdeg
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpm hdeg
      subst hp1
      have hdim0 : (AdjoinRoot.powerBasis' hpm).dim = 0 := by
        rw [AdjoinRoot.powerBasis'_dim, natDegree_one]
      have hcp : (LinearMap.toMatrix (AdjoinRoot.powerBasis' hpm).basis (AdjoinRoot.powerBasis' hpm).basis
          (Algebra.lmul L (AdjoinRoot (1 : L[X])) (AdjoinRoot.mk 1 (X ^ 2 - C (ι a))))).charpoly = 1 := by
        have hnd := Matrix.charpoly_natDegree_eq_dim
          (LinearMap.toMatrix (AdjoinRoot.powerBasis' hpm).basis (AdjoinRoot.powerBasis' hpm).basis
            (Algebra.lmul L (AdjoinRoot (1 : L[X])) (AdjoinRoot.mk 1 (X ^ 2 - C (ι a)))))
        have hnd0 : ((LinearMap.toMatrix (AdjoinRoot.powerBasis' hpm).basis (AdjoinRoot.powerBasis' hpm).basis
            (Algebra.lmul L (AdjoinRoot (1 : L[X])) (AdjoinRoot.mk 1 (X ^ 2 - C (ι a))))).charpoly).natDegree = 0 :=
          hnd.trans ((Fintype.card_fin _).trans hdim0)
        exact Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _) hnd0
      rw [hcp]
      simp
    | succ m ih =>
      intro p hpm hdeg
      have hdeg_pos : 0 < p.degree := by
        rw [Polynomial.degree_eq_natDegree hpm.ne_zero, hdeg]
        exact WithBot.coe_lt_coe.mpr (Nat.succ_pos m)
      obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root p (ne_of_gt hdeg_pos)
      obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hβ
      have hqm : q.Monic := (monic_X_sub_C β).of_mul_monic_left (hpq ▸ hpm)
      have hqdeg : q.natDegree = m := by
        have hd := congrArg natDegree hpq
        rw [hdeg, natDegree_mul (monic_X_sub_C β).ne_zero hqm.ne_zero, natDegree_X_sub_C] at hd
        omega
      let T_p := Algebra.lmul L (AdjoinRoot p) (AdjoinRoot.mk p (X ^ 2 - C (ι a)))
      let T_q := Algebra.lmul L (AdjoinRoot q) (AdjoinRoot.mk q (X ^ 2 - C (ι a)))
      let bq := (AdjoinRoot.powerBasis' hqm).basis
      have hqdim : (AdjoinRoot.powerBasis' hqm).dim = m := by
        rw [AdjoinRoot.powerBasis'_dim, hqdeg]
      let bq' : Module.Basis (Fin m) L (AdjoinRoot q) := bq.reindex (finCongr hqdim)
      have hbq'_apply : ∀ j : Fin m, bq' j = AdjoinRoot.mk q (X ^ (j : ℕ)) := fun j => by
        simp [bq', bq, map_pow, AdjoinRoot.mk_X]
      let v : Option (Fin m) → AdjoinRoot p
        | none => AdjoinRoot.mk p 1
        | some i => AdjoinRoot.mk p ((X - C β) * X ^ (i : ℕ))
      have hv_li : LinearIndependent L v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        set g : L[X] := C (c none) + (X - C β) * ∑ i : Fin m, C (c (some i)) * X ^ (i : ℕ)
        have hg_mk : AdjoinRoot.mk p g = 0 := by
          have hsum_opt : ∑ x : Option (Fin m), c x • v x =
              c none • v none + ∑ i : Fin m, c (some i) • v (some i) := Fintype.sum_option _
          rw [hsum_opt] at hc
          have h1 : AdjoinRoot.mk p g = c none • v none + ∑ i : Fin m, c (some i) • v (some i) := by
            simp only [g, map_add, map_mul, map_sum, v, Finset.mul_sum]
            congr 1
            · rw [Algebra.smul_def, map_one, mul_one, AdjoinRoot.mk_C]; rfl
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Algebra.smul_def, AdjoinRoot.mk_C]
              change AdjoinRoot.mk p (X - C β) * (algebraMap L (AdjoinRoot p) (c (some i)) * AdjoinRoot.mk p (X ^ (i : ℕ))) =
                algebraMap L (AdjoinRoot p) (c (some i)) * (AdjoinRoot.mk p (X - C β) * AdjoinRoot.mk p (X ^ (i : ℕ)))
              ring
          rw [h1, hc]
        have hg_dvd : p ∣ g := AdjoinRoot.mk_eq_zero.mp hg_mk
        have hdeg_sum : (∑ i : Fin m, C (c (some i)) * X ^ (i : ℕ)).natDegree < m ∨
            (∑ i : Fin m, C (c (some i)) * X ^ (i : ℕ)) = 0 := by
          by_cases hs0 : (∑ i : Fin m, C (c (some i)) * X ^ (i : ℕ)) = 0
          · exact Or.inr hs0
          · left
            have hm_pos : 0 < m := by
              by_contra hm0
              have hm' : m = 0 := by omega
              subst hm'
              exact hs0 (by simp)
            have hle : (∑ i : Fin m, C (c (some i)) * X ^ (i : ℕ)).natDegree ≤ m - 1 := by
              have hsum_le : ∀ (s : Finset (Fin m)),
                  (∑ i ∈ s, C (c (some i)) * X ^ (i : ℕ)).natDegree ≤ m - 1 := by
                intro s
                classical
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ihs =>
                  rw [Finset.sum_insert ha]
                  exact (natDegree_add_le _ _).trans
                    (max_le ((natDegree_C_mul_X_pow_le (c (some a)) (a : ℕ)).trans (by omega)) ihs)
              exact hsum_le Finset.univ
            omega
        have hg_eq0 : g = 0 := by
          by_contra hg0
          have hle_p : p.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd hg0
          have hg_lt : g.natDegree < m + 1 := by
            rcases hdeg_sum with hs_lt | hs0
            · refine (natDegree_add_le _ _).trans_lt ?_
              rw [max_lt_iff]
              refine ⟨by rw [natDegree_C]; omega, ?_⟩
              refine (natDegree_mul_le).trans_lt ?_
              rw [natDegree_X_sub_C]
              omega
            · simp only [g, hs0, mul_zero, add_zero, natDegree_C]
              omega
          omega
        have hc_none : c none = 0 := by
          have := congrArg (eval β) hg_eq0
          simp [g] at this
          exact this
        have hsum_zero : ∑ i : Fin m, C (c (some i)) * X ^ (i : ℕ) = 0 := by
          have hg0' : (X - C β) * ∑ i : Fin m, C (c (some i)) * X ^ (i : ℕ) = 0 := by
            simpa [g, hc_none] using hg_eq0
          exact (mul_eq_zero.mp hg0').resolve_left (monic_X_sub_C β).ne_zero
        intro x
        cases x with
        | none => exact hc_none
        | some i =>
          have hci := congrArg (Polynomial.lcoeff L (i : ℕ)) hsum_zero
          rw [map_sum, map_zero] at hci
          simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
            mul_zero] at hci
          have hsum_i : ∑ k : Fin m, (if (i : ℕ) = (k : ℕ) then c (some k) else 0) = c (some i) := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki
              exact ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h.symm) hki)
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hsum_i] at hci
          exact hci
      have hfin_p : Module.finrank L (AdjoinRoot p) = Fintype.card (Option (Fin m)) := by
        rw [Fintype.card_option, Fintype.card_fin]
        have hpb := (AdjoinRoot.powerBasis' hpm).basis
        rw [Module.finrank_eq_card_basis hpb, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hdeg]
      haveI : Module.Finite L (AdjoinRoot p) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hpm).basis
      haveI : Module.Free L (AdjoinRoot p) := Module.Free.of_basis (AdjoinRoot.powerBasis' hpm).basis
      haveI : Module.Finite L (AdjoinRoot q) := Module.Finite.of_basis bq
      haveI : Module.Free L (AdjoinRoot q) := Module.Free.of_basis bq
      let bp : Module.Basis (Option (Fin m)) L (AdjoinRoot p) :=
        basisOfLinearIndependentOfCardEqFinrank hv_li hfin_p.symm
      have hbp_apply : ∀ x, bp x = v x := fun x => by simp [bp]
      have hcol_some : ∀ j : Fin m, T_p (bp (some j)) =
          ∑ i : Fin m, LinearMap.toMatrix bq' bq' T_q i j • bp (some i) := by
        intro j
        set rem : L[X] := ((X ^ 2 - C (ι a)) * X ^ (j : ℕ)) %ₘ q
        have hdiv := (Polynomial.modByMonic_add_div ((X ^ 2 - C (ι a)) * X ^ (j : ℕ)) q).symm
        have hq_mk : T_q (bq' j) = AdjoinRoot.mk q rem := by
          change AdjoinRoot.mk q (X ^ 2 - C (ι a)) * bq' j = _
          rw [hbq'_apply, ← map_mul, hdiv, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
        have hrem_lt : rem.natDegree < m ∨ rem = 0 := by
          by_cases h0 : rem = 0
          · exact Or.inr h0
          · left
            by_cases hq1 : q = 1
            · exfalso; dsimp only [rem] at h0; rw [hq1, modByMonic_one] at h0; exact h0 rfl
            · rw [← hqdeg]; exact natDegree_modByMonic_lt _ hqm hq1
        have hrem_sum : rem = ∑ i : Fin m, C (rem.coeff (i : ℕ)) * X ^ (i : ℕ) := by
          rcases hrem_lt with hlt | hr0
          · conv_lhs => rw [rem.as_sum_range' m hlt]
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ => (C_mul_X_pow_eq_monomial).symm
          · rw [hr0]; symm; exact Finset.sum_eq_zero fun i _ => by simp
        have hcoeff_eq : ∀ i : Fin m, LinearMap.toMatrix bq' bq' T_q i j = rem.coeff (i : ℕ) := by
          intro i
          rw [LinearMap.toMatrix_apply, hq_mk]
          have hsum_q : AdjoinRoot.mk q rem = ∑ k : Fin m, rem.coeff (k : ℕ) • bq' k := by
            conv_lhs => rw [hrem_sum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, AdjoinRoot.mk_C, hbq'_apply, Algebra.smul_def]; rfl
          rw [hsum_q, map_sum, finsupp_sum_apply]
          simp [bq'.repr_self, Finsupp.single_apply]
        calc T_p (bp (some j))
          _ = AdjoinRoot.mk p ((X - C β) * ((X ^ 2 - C (ι a)) * X ^ (j : ℕ))) := by
              rw [hbp_apply]; change AdjoinRoot.mk p (X ^ 2 - C (ι a)) *
                AdjoinRoot.mk p ((X - C β) * X ^ (j : ℕ)) = _
              rw [← map_mul]; congr 1; ring
          _ = AdjoinRoot.mk p ((X - C β) * rem) := by
              have hrem_eq : (X - C β) * ((X ^ 2 - C (ι a)) * X ^ (j : ℕ)) =
                  (X - C β) * rem + p * (((X ^ 2 - C (ι a)) * X ^ (j : ℕ)) /ₘ q) := by
                rw [hpq]; linear_combination (X - C β) * hdiv
              rw [hrem_eq, map_add, map_mul (AdjoinRoot.mk p) p, AdjoinRoot.mk_self, zero_mul, add_zero]
          _ = ∑ i : Fin m, rem.coeff (i : ℕ) • bp (some i) := by
              conv_lhs => rw [hrem_sum, Finset.mul_sum, map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hbp_apply, Algebra.smul_def]
              change _ = AdjoinRoot.of p (rem.coeff (i : ℕ)) * AdjoinRoot.mk p ((X - C β) * X ^ (i : ℕ))
              rw [← AdjoinRoot.mk_C, ← map_mul]; congr 1; ring
          _ = ∑ i : Fin m, LinearMap.toMatrix bq' bq' T_q i j • bp (some i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hcoeff_eq i]
      have hcol_none : ∃ u : Fin m → L,
          T_p (bp none) = (β ^ 2 - ι a) • bp none + ∑ i : Fin m, u i • bp (some i) := by
        set r0 : L[X] := (X + C β) %ₘ q
        have hdiv0 := (Polynomial.modByMonic_add_div (X + C β) q).symm
        have hr0_lt : r0.natDegree < m ∨ r0 = 0 := by
          by_cases h0 : r0 = 0
          · exact Or.inr h0
          · left
            by_cases hq1 : q = 1
            · exfalso; dsimp only [r0] at h0; rw [hq1, modByMonic_one] at h0; exact h0 rfl
            · rw [← hqdeg]; exact natDegree_modByMonic_lt _ hqm hq1
        have hr0_sum : r0 = ∑ i : Fin m, C (r0.coeff (i : ℕ)) * X ^ (i : ℕ) := by
          rcases hr0_lt with hlt | hr0
          · conv_lhs => rw [r0.as_sum_range' m hlt]
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ => (C_mul_X_pow_eq_monomial).symm
          · rw [hr0]; symm; exact Finset.sum_eq_zero fun i _ => by simp
        refine ⟨fun i => r0.coeff (i : ℕ), ?_⟩
        have hpoly : (X ^ 2 - C (ι a) : L[X]) = C (β ^ 2 - ι a) + (X - C β) * (X + C β) := by
          rw [map_sub, map_pow]; ring
        calc T_p (bp none)
          _ = AdjoinRoot.mk p (X ^ 2 - C (ι a)) := by
              rw [hbp_apply]; change AdjoinRoot.mk p (X ^ 2 - C (ι a)) * AdjoinRoot.mk p 1 = _
              rw [map_one, mul_one]
          _ = AdjoinRoot.mk p (C (β ^ 2 - ι a)) + AdjoinRoot.mk p ((X - C β) * r0) := by
              have hrem0 : (X - C β) * (X + C β) = (X - C β) * r0 + p * ((X + C β) /ₘ q) := by
                rw [hpq]; linear_combination (X - C β) * hdiv0
              rw [hpoly, hrem0, map_add, map_add, map_mul (AdjoinRoot.mk p) p, AdjoinRoot.mk_self,
                zero_mul, add_zero]
          _ = (β ^ 2 - ι a) • bp none + ∑ i : Fin m, r0.coeff (i : ℕ) • bp (some i) := by
              congr 1
              · rw [hbp_apply, Algebra.smul_def, AdjoinRoot.mk_C]; simp [v]
              · conv_lhs => rw [hr0_sum, Finset.mul_sum, map_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hbp_apply, Algebra.smul_def]
                change _ = AdjoinRoot.of p (r0.coeff (i : ℕ)) * AdjoinRoot.mk p ((X - C β) * X ^ (i : ℕ))
                rw [← AdjoinRoot.mk_C, ← map_mul]; congr 1; ring
      obtain ⟨u, hu⟩ := hcol_none
      let eSum : Option (Fin m) ≃ Unit ⊕ Fin m :=
        { toFun := fun x => match x with | none => Sum.inl () | some i => Sum.inr i
          invFun := fun y => match y with | Sum.inl () => none | Sum.inr i => some i
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun y => by rcases y with ⟨⟩ | i <;> rfl }
      let bp' : Module.Basis (Unit ⊕ Fin m) L (AdjoinRoot p) := bp.reindex eSum
      have hM_block : LinearMap.toMatrix bp' bp' T_p =
          Matrix.fromBlocks (Matrix.of fun _ _ => β ^ 2 - ι a) 0
            (Matrix.of fun i _ => u i) (LinearMap.toMatrix bq' bq' T_q) := by
        ext x y
        rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
        · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
          have h1 : bp' (Sum.inl ()) = bp none := by simp [bp', eSum]
          rw [h1, hu, map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply,
            finsupp_sum_apply]
          have h2 : bp'.repr (bp none) (Sum.inl ()) = 1 := by
            rw [← h1, bp'.repr_self, Finsupp.single_eq_same]
          have h3 : ∑ k : Fin m, (bp'.repr (u k • bp (some k))) (Sum.inl ()) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk : bp (some k) = bp' (Sum.inr k) := by simp [bp', eSum]
            rw [map_smul, hk, bp'.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by simp),
              smul_zero]
          rw [h2, h3, smul_eq_mul, mul_one, add_zero]
        · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          have h1 : bp' (Sum.inr j) = bp (some j) := by simp [bp', eSum]
          rw [h1, hcol_some j, map_sum, finsupp_sum_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hk : bp (some k) = bp' (Sum.inr k) := by simp [bp', eSum]
          rw [map_smul, hk, bp'.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by simp),
            smul_zero]
        · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
          have h1 : bp' (Sum.inl ()) = bp none := by simp [bp', eSum]
          rw [h1, hu, map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply,
            finsupp_sum_apply]
          have h2 : bp'.repr (bp none) (Sum.inr i) = 0 := by
            rw [← h1, bp'.repr_self, Finsupp.single_eq_of_ne (by simp)]
          have h3 : ∑ k : Fin m, (bp'.repr (u k • bp (some k))) (Sum.inr i) = u i := by
            rw [Finset.sum_eq_single i]
            · have hi : bp (some i) = bp' (Sum.inr i) := by simp [bp', eSum]
              rw [map_smul, hi, bp'.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
                smul_eq_mul, mul_one]
            · intro k _ hki
              have hk : bp (some k) = bp' (Sum.inr k) := by simp [bp', eSum]
              rw [map_smul, hk, bp'.repr_self, Finsupp.smul_apply,
                Finsupp.single_eq_of_ne (by simp [Ne.symm hki]), smul_zero]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [h2, smul_zero, zero_add, h3]
        · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂]
          have h1 : bp' (Sum.inr j) = bp (some j) := by simp [bp', eSum]
          rw [h1, hcol_some j, map_sum, finsupp_sum_apply]
          rw [Finset.sum_eq_single i]
          · have hi : bp (some i) = bp' (Sum.inr i) := by simp [bp', eSum]
            rw [map_smul, hi, bp'.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
              smul_eq_mul, mul_one, LinearMap.toMatrix_apply]
          · intro k _ hki
            have hk : bp (some k) = bp' (Sum.inr k) := by simp [bp', eSum]
            rw [map_smul, hk, bp'.repr_self, Finsupp.smul_apply,
              Finsupp.single_eq_of_ne (by simp [Ne.symm hki]), smul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
      have hcp_mul : (LinearMap.toMatrix (AdjoinRoot.powerBasis' hpm).basis
          (AdjoinRoot.powerBasis' hpm).basis T_p).charpoly =
          (X - C (β ^ 2 - ι a)) * (LinearMap.toMatrix bq bq T_q).charpoly := by
        rw [LinearMap.charpoly_toMatrix T_p, LinearMap.charpoly_toMatrix T_q,
          ← LinearMap.charpoly_toMatrix T_p bp', ← LinearMap.charpoly_toMatrix T_q bq',
          hM_block, Matrix.charpoly_fromBlocks_zero₁₂]
        congr 1
        simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique]
      rw [hcp_mul, mul_comp, ih q hqm hqdeg, sub_comp, X_comp, C_comp, hpq, mul_comp, sub_comp,
        X_comp, C_comp]
      have hlin : (X ^ 2 - C (ι a) - C (β ^ 2 - ι a) : L[X]) =
          C (-1 : L) * (X - C β) * (-X - C β) := by
        rw [map_sub, map_pow, map_neg, map_one]; ring
      rw [hlin, pow_succ', map_mul]
      ring
  exact hsplit_main fL.natDegree fL hfLm rfl

/-- For any tube ideal `I`, the characteristic polynomial `tubeCharpoly r A I hI` reduced mod `r`
satisfies `(χ.map toZMod).comp (X² - A) = C ((-1)^d) * tubePoly I * (tubePoly I).comp (-X)`. -/
theorem tubePoly_charpoly_comp (A : ℤ) (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) :
    ((tubeCharpoly r A I hI).map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) =
      C ((-1 : ZMod r) ^ (tubePoly r A I hI).natDegree) *
        tubePoly r A I hI * (tubePoly r A I hI).comp (-X) := by
  have := hI.1
  have := hI.2.1
  set f := tubePoly r A I hI
  have hfm : f.Monic := tubePoly_monic r A I hI
  by_cases hf0 : f.natDegree = 0
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hfm hf0
    have hch0 : (tubeCharpoly r A I hI).natDegree = 0 := by
      rw [← tubePoly_natDegree r A I hI, hf0]
    have hch1 : tubeCharpoly r A I hI = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (tubeCharpoly_monic r A I hI) hch0
    rw [hch1, hf0, hf1]
    simp
  refine charpoly_sq_sub_C_comp_eq (A : ZMod r) hfm _ ?_
  set M := OInt r A ⧸ I
  let b := Module.Free.chooseBasis ℤ_[r] M
  let ι := Module.Free.ChooseBasisIndex ℤ_[r] M
  let Tx : M →ₗ[ℤ_[r]] M := Algebra.lmul ℤ_[r] M (Ideal.Quotient.mk I (OInt.x r A))
  let e1 := quotModREquiv r A I hI
  let e2 := quotSpanEquivAdjoinRoot f
  let e := e1.trans e2
  let π : M →+ AdjoinRoot f :=
    (e.toAddMonoidHom).comp (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {(r : OInt r A)})).toAddMonoidHom
  have hπ_mk : ∀ z : OInt r A, π (Ideal.Quotient.mk I z) = AdjoinRoot.mk f (tubeParamHom r A z) := by
    intro z
    change e2 (e1 (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {(r : OInt r A)})
      (Ideal.Quotient.mk I z))) = _
    rw [Ideal.Quotient.factor_mk]
    dsimp only [e1, e2, quotModREquiv, quotSpanEquivAdjoinRoot]
    simp only [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    rfl
  have hπ_smul : ∀ (c : ℤ_[r]) (m : M), π (c • m) = PadicInt.toZMod c • π m := by
    intro c m
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective m
    have hcm : c • Ideal.Quotient.mk I z = Ideal.Quotient.mk I (algebraMap ℤ_[r] (OInt r A) c * z) := by
      rw [Algebra.smul_def]; rfl
    rw [hcm, hπ_mk, hπ_mk, map_mul (tubeParamHom r A), tubeParamHom_algebraMap, map_mul,
      AdjoinRoot.mk_C, Algebra.smul_def]
    rfl
  have hπ_li : LinearIndependent (ZMod r) (fun i : ι => π (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set m : M := ∑ i : ι, ((c i).val : ℤ_[r]) • b i
    have hm0 : π m = 0 := by
      simp only [m, map_sum, hπ_smul, map_natCast, ZMod.natCast_zmod_val]
      exact hc
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective m
    rw [← hz] at hm0
    have hz_mem : z ∈ I ⊔ Ideal.span {(r : OInt r A)} := by
      have h0' : e2 (e1 (Ideal.Quotient.mk (I ⊔ Ideal.span {(r : OInt r A)}) z)) = 0 := by
        have hfac : π (Ideal.Quotient.mk I z) =
            e2 (e1 (Ideal.Quotient.mk (I ⊔ Ideal.span {(r : OInt r A)}) z)) := by
          change e2 (e1 (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {(r : OInt r A)})
            (Ideal.Quotient.mk I z))) = _
          rw [Ideal.Quotient.factor_mk]
        exact hfac.symm.trans hm0
      have h1 : e1 (Ideal.Quotient.mk (I ⊔ Ideal.span {(r : OInt r A)}) z) = 0 :=
        e2.injective (h0'.trans (map_zero e2).symm)
      have h2 : Ideal.Quotient.mk (I ⊔ Ideal.span {(r : OInt r A)}) z = 0 :=
        e1.injective (h1.trans (map_zero e1).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp h2
    obtain ⟨a, ha, d, hd, rfl⟩ := Submodule.mem_sup.mp hz_mem
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hd
    have hmk_eq : m = (r : ℤ_[r]) • Ideal.Quotient.mk I w := by
      rw [← hz, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk I ((r : OInt r A) * w) =
        Ideal.Quotient.mk I (algebraMap ℤ_[r] (OInt r A) (r : ℤ_[r])) * Ideal.Quotient.mk I w
      rw [← map_mul, map_natCast]
    intro i
    have hri := congrArg (fun x => PadicInt.toZMod (b.repr x i)) hmk_eq
    simp only [m, map_sum, map_smul, finsupp_sum_apply, Finsupp.smul_apply,
      smul_eq_mul, b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_natCast, ZMod.natCast_zmod_val,
      map_mul, CharP.cast_eq_zero, zero_mul] at hri
    exact hri
  have hcard_eq : Fintype.card ι = Module.finrank (ZMod r) (AdjoinRoot f) := by
    have h1 : f.natDegree = (tubeCharpoly r A I hI).natDegree := tubePoly_natDegree r A I hI
    have h2 : (tubeCharpoly r A I hI).natDegree = Fintype.card ι := by
      unfold tubeCharpoly
      rw [LinearMap.charpoly_def, Matrix.charpoly_natDegree_eq_dim]
    have h3 : Module.finrank (ZMod r) (AdjoinRoot f) = f.natDegree := by
      rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hfm).basis, Fintype.card_fin,
        AdjoinRoot.powerBasis'_dim]
    omega
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by
    have h1 : f.natDegree = (tubeCharpoly r A I hI).natDegree := tubePoly_natDegree r A I hI
    have h2 : (tubeCharpoly r A I hI).natDegree = Fintype.card ι := by
      unfold tubeCharpoly; rw [LinearMap.charpoly_def, Matrix.charpoly_natDegree_eq_dim]
    omega)
  haveI : Module.Finite (ZMod r) (AdjoinRoot f) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hfm).basis
  haveI : Module.Free (ZMod r) (AdjoinRoot f) := Module.Free.of_basis (AdjoinRoot.powerBasis' hfm).basis
  let bbar : Module.Basis ι (ZMod r) (AdjoinRoot f) :=
    basisOfLinearIndependentOfCardEqFinrank hπ_li hcard_eq
  have hbbar_apply : ∀ i, bbar i = π (b i) := fun i => by simp [bbar]
  have hπ_Tx : ∀ m : M, π (Tx m) =
      Algebra.lmul (ZMod r) (AdjoinRoot f) (AdjoinRoot.mk f (X ^ 2 - C (A : ZMod r))) (π m) := by
    intro m
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective m
    change π (Ideal.Quotient.mk I (OInt.x r A * z)) =
      AdjoinRoot.mk f (X ^ 2 - C (A : ZMod r)) * π (Ideal.Quotient.mk I z)
    rw [hπ_mk, hπ_mk, map_mul (tubeParamHom r A), tubeParamHom_x, map_mul]
  have hmat : (LinearMap.toMatrix b b Tx).map PadicInt.toZMod =
      LinearMap.toMatrix bbar bbar
        (Algebra.lmul (ZMod r) (AdjoinRoot f) (AdjoinRoot.mk f (X ^ 2 - C (A : ZMod r)))) := by
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
    have hsum := congrArg π (b.sum_repr (Tx (b j)))
    rw [map_sum, hπ_Tx] at hsum
    have hsum' : ∑ k : ι, PadicInt.toZMod (b.repr (Tx (b j)) k) • bbar k =
        Algebra.lmul (ZMod r) (AdjoinRoot f) (AdjoinRoot.mk f (X ^ 2 - C (A : ZMod r))) (bbar j) := by
      rw [hbbar_apply, ← hsum]
      refine Finset.sum_congr rfl fun k _ => by rw [hπ_smul, hbbar_apply]
    have hrepr := congrArg (fun v => bbar.repr v i) hsum'
    simp only [map_sum, map_smul, finsupp_sum_apply, Finsupp.smul_apply,
      smul_eq_mul, bbar.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
    exact hrepr
  unfold tubeCharpoly
  rw [LinearMap.charpoly_def, ← Matrix.charpoly_map, hmat, LinearMap.charpoly_toMatrix,
    ← LinearMap.charpoly_toMatrix _ (AdjoinRoot.powerBasis' hfm).basis]

end SpecialFibre

/-! ## 2. Logarithmic derivative `logOdd`, basepoints `P_i`, and finite index of `K_tube` -/

section EvenLowAndKTube

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- For `f ∈ (ZMod r)[X]` with `f.eval 0 ≠ 0`, `f` is coprime to `X ^ (r - 1)`, so there exists
`g ∈ (ZMod r)[X]` with `X ^ (r - 1) ∣ f * g - 1`. -/
theorem exists_inv_mod_X_pow {f : (ZMod r)[X]} (hf0 : f.eval 0 ≠ 0) (n : ℕ) :
    ∃ g : (ZMod r)[X], X ^ n ∣ f * g - 1 := by
  have hnotdvd : ¬ (X : (ZMod r)[X]) ∣ f := by
    rw [Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero]
    exact hf0
  have hcop : IsCoprime f (X ^ n) :=
    ((Polynomial.prime_X.coprime_iff_not_dvd).mpr hnotdvd).symm.pow_right (n := n)
  obtain ⟨g, h, hgh⟩ := hcop
  refine ⟨g, -h, ?_⟩
  linear_combination hgh

/-- Odd-part logarithmic derivative `logOdd r f j = coeff_{2j}(f' * f⁻¹ mod X^(r-1))`
for `0 ≤ j < (r - 1) / 2` and `f.eval 0 ≠ 0`. -/
noncomputable def logOdd (f : (ZMod r)[X]) (j : Fin ((r - 1) / 2)) : ZMod r :=
  if hf0 : f.eval 0 ≠ 0 then
    (f.derivative * (exists_inv_mod_X_pow r hf0 (r - 1)).choose).coeff (2 * (j : ℕ))
  else 0

theorem logOdd_eq_of_inv {f g : (ZMod r)[X]} (hf0 : f.eval 0 ≠ 0)
    (hg : X ^ (r - 1) ∣ f * g - 1) (j : Fin ((r - 1) / 2)) :
    logOdd r f j = (f.derivative * g).coeff (2 * (j : ℕ)) := by
  unfold logOdd
  rw [dite_eq_left hf0]
  set g₀ := (exists_inv_mod_X_pow r hf0 (r - 1)).choose
  have hg₀ : X ^ (r - 1) ∣ f * g₀ - 1 := (exists_inv_mod_X_pow r hf0 (r - 1)).choose_spec
  have hdiff : X ^ (r - 1) ∣ f * (g₀ - g) := by
    obtain ⟨q₁, hq₁⟩ := hg₀
    obtain ⟨q₂, hq₂⟩ := hg
    exact ⟨q₁ - q₂, by linear_combination hq₁ - hq₂⟩
  have hnotdvd : ¬ (X : (ZMod r)[X]) ∣ f := by
    rw [Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero]; exact hf0
  have hcop : IsCoprime (X ^ (r - 1)) f :=
    ((Polynomial.prime_X.coprime_iff_not_dvd).mpr hnotdvd).pow_left (m := r - 1)
  have hgdvd : X ^ (r - 1) ∣ g₀ - g := hcop.dvd_of_dvd_mul_left hdiff
  obtain ⟨q, hq⟩ := dvd_mul_of_dvd_right hgdvd f.derivative
  have hsub : f.derivative * g₀ - f.derivative * g = X ^ (r - 1) * q := by
    linear_combination hq
  have h0 : (f.derivative * g₀ - f.derivative * g).coeff (2 * (j : ℕ)) = 0 := by
    rw [hsub, coeff_X_pow_mul']
    have hlt : 2 * (j : ℕ) < r - 1 := by
      obtain ⟨k, hk⟩ := (Fact.out : Odd r)
      have := j.isLt
      omega
    exact ite_eq_right (by omega)
  rw [coeff_sub, sub_eq_zero] at h0
  exact h0

theorem logOdd_mul {f₁ f₂ : (ZMod r)[X]} (hf₁ : f₁.eval 0 ≠ 0) (hf₂ : f₂.eval 0 ≠ 0)
    (j : Fin ((r - 1) / 2)) :
    logOdd r (f₁ * f₂) j = logOdd r f₁ j + logOdd r f₂ j := by
  obtain ⟨g₁, hg₁⟩ := exists_inv_mod_X_pow r hf₁ (r - 1)
  obtain ⟨g₂, hg₂⟩ := exists_inv_mod_X_pow r hf₂ (r - 1)
  have hf₁₂ : (f₁ * f₂).eval 0 ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hf₁ hf₂
  have hg₁₂ : X ^ (r - 1) ∣ (f₁ * f₂) * (g₁ * g₂) - 1 := by
    obtain ⟨q₁, hq₁⟩ := hg₁
    obtain ⟨q₂, hq₂⟩ := hg₂
    exact ⟨q₁ * (f₂ * g₂) + q₂, by linear_combination (f₂ * g₂) * hq₁ + hq₂⟩
  rw [logOdd_eq_of_inv r hf₁₂ hg₁₂, logOdd_eq_of_inv r hf₁ hg₁, logOdd_eq_of_inv r hf₂ hg₂]
  have hdiff : X ^ (r - 1) ∣ (f₁ * f₂).derivative * (g₁ * g₂) -
      (f₁.derivative * g₁ + f₂.derivative * g₂) := by
    rw [derivative_mul]
    obtain ⟨q₁, hq₁⟩ := hg₁
    obtain ⟨q₂, hq₂⟩ := hg₂
    exact ⟨f₁.derivative * g₁ * q₂ + f₂.derivative * g₂ * q₁, by
      linear_combination (f₁.derivative * g₁) * hq₂ + (f₂.derivative * g₂) * hq₁⟩
  obtain ⟨q, hq⟩ := hdiff
  have h0 : ((f₁ * f₂).derivative * (g₁ * g₂) -
      (f₁.derivative * g₁ + f₂.derivative * g₂)).coeff (2 * (j : ℕ)) = 0 := by
    rw [hq, coeff_X_pow_mul']
    have hlt : 2 * (j : ℕ) < r - 1 := by
      obtain ⟨k, hk⟩ := (Fact.out : Odd r)
      have := j.isLt
      omega
    exact ite_eq_right (by omega)
  rw [coeff_sub, coeff_add, sub_eq_zero] at h0
  exact h0

theorem logOdd_one (j : Fin ((r - 1) / 2)) : logOdd r 1 j = 0 := by
  rw [logOdd_eq_of_inv r (by simp) (g := 1) (by simp)]
  simp

theorem logOdd_pow {f : (ZMod r)[X]} (hf0 : f.eval 0 ≠ 0) (n : ℕ) (j : Fin ((r - 1) / 2)) :
    logOdd r (f ^ n) j = (n : ZMod r) * logOdd r f j := by
  induction n with
  | zero => simp [logOdd_one]
  | succ k ih =>
    have hfk : (f ^ k).eval 0 ≠ 0 := by rw [eval_pow]; exact pow_ne_zero k hf0
    rw [pow_succ, logOdd_mul r hfk hf0, ih, Nat.cast_succ, add_mul, one_mul]

/-- Characterization: `EvenLow r f` holds iff `logOdd r f j = 0` for all `j : Fin ((r - 1) / 2)`. -/
theorem evenLow_iff_logOdd_eq_zero {f : (ZMod r)[X]} (hf0 : f.eval 0 ≠ 0) :
    EvenLow r f ↔ ∀ j : Fin ((r - 1) / 2), logOdd r f j = 0 := by
  obtain ⟨g, hg⟩ := exists_inv_mod_X_pow r hf0 (r - 1)
  have hr_eq : 2 * ((r - 1) / 2) = r - 1 := by
    obtain ⟨m, hm⟩ := (Fact.out : Odd r); omega
  constructor
  · intro heven j
    rw [logOdd_eq_of_inv r hf0 hg j]
    -- Show `g` also has `EvenLow` below `r - 1` (same strong induction on odd `k < r - 1`)
    have hg_even : ∀ k < r - 1, Odd k → g.coeff k = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk hodd
        obtain ⟨q, hq⟩ := hg
        have h1 : (f * g - 1).coeff k = 0 := by
          rw [hq, coeff_X_pow_mul', ite_eq_right (by omega)]
        have hk0 : k ≠ 0 := by obtain ⟨t, ht⟩ := hodd; omega
        rw [coeff_sub, coeff_one, ite_eq_right hk0, sub_zero, coeff_mul] at h1
        have hsplit : ∑ ab ∈ Finset.antidiagonal k, f.coeff ab.1 * g.coeff ab.2 =
            f.coeff 0 * g.coeff k := by
          rw [Finset.sum_eq_single (0, k)]
          · intro ab hab hne
            rw [Finset.mem_antidiagonal] at hab
            rcases Nat.even_or_odd ab.1 with h1' | h1'
            · have h2' : Odd ab.2 := by
                obtain ⟨m, hm⟩ := h1'; obtain ⟨n, hn⟩ := hodd; exact ⟨n - m, by omega⟩
              have hab1_pos : 0 < ab.1 := by
                by_contra h0; exact hne (Prod.ext (by omega) (by omega))
              rw [ih ab.2 (by omega) (by omega) h2', mul_zero]
            · rw [heven ab.1 (by omega) h1', zero_mul]
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot
        rw [hsplit] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by rwa [coeff_zero_eq_eval_zero])
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    rcases Nat.even_or_odd ab.1 with h1' | h1'
    · rw [coeff_derivative, heven (ab.1 + 1) (by omega) (Even.add_odd h1' odd_one), zero_mul, zero_mul]
    · have h2' : Odd ab.2 := by
        obtain ⟨m, hm⟩ := h1'; exact ⟨(j : ℕ) - m - 1, by omega⟩
      rw [hg_even ab.2 (by omega) h2', mul_zero]
  · intro hlog k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hodd
      set jVal := k / 2
      have hj_lt : jVal < (r - 1) / 2 := by obtain ⟨t, ht⟩ := hodd; omega
      have hk_eq : k = 2 * jVal + 1 := by obtain ⟨t, ht⟩ := hodd; omega
      have hfg_eq : X ^ (r - 1) ∣ f.derivative - (f.derivative * g) * f := by
        obtain ⟨q, hq⟩ := hg
        exact ⟨-f.derivative * q, by linear_combination -f.derivative * hq⟩
      obtain ⟨q, hq⟩ := hfg_eq
      have hcoeff : (f.derivative - (f.derivative * g) * f).coeff (2 * jVal) = 0 := by
        rw [hq, coeff_X_pow_mul', ite_eq_right (by omega)]
      rw [coeff_sub, sub_eq_zero, coeff_mul] at hcoeff
      have hsum0 : ∑ ab ∈ Finset.antidiagonal (2 * jVal),
          (f.derivative * g).coeff ab.1 * f.coeff ab.2 = 0 := by
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [Finset.mem_antidiagonal] at hab
        rcases Nat.even_or_odd ab.1 with h1' | h1'
        · obtain ⟨m, hm⟩ := h1'
          have hm_lt : m < (r - 1) / 2 := by omega
          have h0 := hlog ⟨m, hm_lt⟩
          rw [logOdd_eq_of_inv r hf0 hg ⟨m, hm_lt⟩] at h0
          change (f.derivative * g).coeff (2 * m) = 0 at h0
          rw [show ab.1 = 2 * m by omega, h0, zero_mul]
        · have h2' : Odd ab.2 := by
            obtain ⟨m, hm⟩ := h1'; exact ⟨jVal - m - 1, by omega⟩
          rw [ih ab.2 (by omega) (by omega) h2', mul_zero]
      rw [hsum0, coeff_derivative, ← hk_eq] at hcoeff
      have hk_ne : ((k : ℕ) : ZMod r) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have hpos : 0 < k := by omega
        exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
      exact (mul_eq_zero.mp hcoeff).resolve_right (by simpa [hk_eq] using hk_ne)

/-- Explicit value `logOdd r (X - C k) j = -k⁻¹ ^ (2 * j + 1)` for `k ≠ 0`. -/
theorem logOdd_X_sub_C {k : ZMod r} (hk : k ≠ 0) (j : Fin ((r - 1) / 2)) :
    logOdd r (X - C k) j = -k⁻¹ ^ (2 * (j : ℕ) + 1) := by
  have hev : (X - C k).eval 0 ≠ 0 := by simp [hk]
  let g : (ZMod r)[X] := -∑ n ∈ range (r - 1), C (k⁻¹ ^ (n + 1)) * X ^ n
  have hg : X ^ (r - 1) ∣ (X - C k) * g - 1 := by
    have hmul : (X - C k) * g - 1 = -C (k⁻¹ ^ (r - 1)) * X ^ (r - 1) := by
      have htel : (X - C k) * ∑ n ∈ range (r - 1), C (k⁻¹ ^ (n + 1)) * X ^ n =
          C (k⁻¹ ^ (r - 1)) * X ^ (r - 1) - 1 := by
        have hsub : (X - C k) * ∑ n ∈ range (r - 1), C (k⁻¹ ^ (n + 1)) * X ^ n =
            ∑ n ∈ range (r - 1), (C (k⁻¹ ^ (n + 1)) * X ^ (n + 1) - C (k⁻¹ ^ n) * X ^ n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sub_mul, pow_succ, pow_succ, map_mul]
          have hkk : C k * C k⁻¹ = (1 : (ZMod r)[X]) := by rw [← map_mul, mul_inv_cancel₀ hk, C_1]
          linear_combination -(C (k⁻¹ ^ n) * X ^ n) * hkk
        rw [hsub, Finset.sum_range_sub (fun n => C (k⁻¹ ^ n) * X ^ n) (r - 1)]
        simp
      simp only [g, mul_neg, htel]
      ring
    exact ⟨-C (k⁻¹ ^ (r - 1)), by rw [hmul]; ring⟩
  rw [logOdd_eq_of_inv r hev hg j]
  have hder : (X - C k : (ZMod r)[X]).derivative = 1 := by simp
  rw [hder, one_mul]
  dsimp only [g]
  rw [coeff_neg, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hlt : 2 * (j : ℕ) < r - 1 := by
    obtain ⟨m, hm⟩ := (Fact.out : Odd r)
    have := j.isLt
    omega
  congr 1
  rw [Finset.sum_eq_single (2 * (j : ℕ))]
  · simp
  · intro n _ hne; exact ite_eq_right (Ne.symm hne)
  · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot

/-- The `g = (r - 1) / 2` base residues `k_i = (i + 1 : ZMod r)`. -/
def baseK (i : Fin ((r - 1) / 2)) : ZMod r := (((i : ℕ) + 1 : ℕ) : ZMod r)

theorem baseK_ne_zero (i : Fin ((r - 1) / 2)) : baseK r i ≠ 0 := by
  unfold baseK
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hlt : (i : ℕ) + 1 < r := by
    obtain ⟨m, hm⟩ := (Fact.out : Odd r); have := i.isLt; omega
  exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (by omega)

theorem baseK_sq_injective : Function.Injective (fun i : Fin ((r - 1) / 2) => (baseK r i) ^ 2) := by
  intro i j h
  have h' : (baseK r i - baseK r j) * (baseK r i + baseK r j) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · rw [sub_eq_zero] at h1
    unfold baseK at h1
    have hlt1 : (i : ℕ) + 1 < r := by obtain ⟨m, hm⟩ := (Fact.out : Odd r); have := i.isLt; omega
    have hlt2 : (j : ℕ) + 1 < r := by obtain ⟨m, hm⟩ := (Fact.out : Odd r); have := j.isLt; omega
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    exact Fin.ext (by omega)
  · exfalso
    have hsum : baseK r i + baseK r j = ((((i : ℕ) + 1 + ((j : ℕ) + 1)) : ℕ) : ZMod r) := by
      unfold baseK; push_cast; ring
    rw [hsum, ZMod.natCast_eq_zero_iff] at h1
    have hlt : (i : ℕ) + 1 + ((j : ℕ) + 1) < r := by
      obtain ⟨m, hm⟩ := (Fact.out : Odd r); have := i.isLt; have := j.isLt; omega
    exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)

/-- Every polynomial `f ∈ (ZMod r)[X]` with `f.eval 0 ≠ 0` becomes `EvenLow` after multiplying by
`∏ i : Fin g, (X - C (baseK r i)) ^ (m i)` for some `m : Fin g → Fin r`. -/
theorem exists_mul_prod_evenLow {f : (ZMod r)[X]} (hf0 : f.eval 0 ≠ 0) :
    ∃ m : Fin ((r - 1) / 2) → Fin r,
      EvenLow r (f * ∏ i : Fin ((r - 1) / 2), (X - C (baseK r i)) ^ (m i : ℕ)) := by
  set g := (r - 1) / 2
  set M : Matrix (Fin g) (Fin g) (ZMod r) := fun j i => logOdd r (X - C (baseK r i)) j
  have hM_eq : M = (Matrix.vandermonde (fun i : Fin g => (baseK r i)⁻¹ ^ 2)).transpose *
      Matrix.diagonal (fun i : Fin g => -(baseK r i)⁻¹) := by
    ext j i
    simp only [M, logOdd_X_sub_C r (baseK_ne_zero r i) j, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [pow_succ, ← pow_mul]
    ring
  have hinv_sq_inj : Function.Injective (fun i : Fin g => (baseK r i)⁻¹ ^ 2) := by
    intro i j h
    have h1 : (baseK r i ^ 2)⁻¹ = (baseK r j ^ 2)⁻¹ := by simpa [inv_pow] using h
    exact baseK_sq_injective r (inv_injective h1)
  have hdet : M.det ≠ 0 := by
    rw [hM_eq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    refine mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hinv_sq_inj) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (inv_ne_zero (baseK_ne_zero r i))
  have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hMu) (fun j : Fin g => -logOdd r f j)
  let m : Fin g → Fin r := fun i => ⟨(c i).val, ZMod.val_lt (c i)⟩
  refine ⟨m, ?_⟩
  have hprod_ev : (∏ i : Fin g, (X - C (baseK r i)) ^ (m i : ℕ)).eval 0 ≠ 0 := by
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      rw [eval_pow, eval_sub, eval_X, eval_C, zero_sub]
      exact pow_ne_zero _ (neg_ne_zero.mpr (baseK_ne_zero r i))
  have hmul_ev : (f * ∏ i : Fin g, (X - C (baseK r i)) ^ (m i : ℕ)).eval 0 ≠ 0 := by
    rw [eval_mul]; exact mul_ne_zero hf0 hprod_ev
  rw [evenLow_iff_logOdd_eq_zero r hmul_ev]
  intro j
  rw [logOdd_mul r hf0 hprod_ev]
  have hlog_prod : ∀ s : Finset (Fin g),
      logOdd r (∏ i ∈ s, (X - C (baseK r i)) ^ (m i : ℕ)) j =
        ∑ i ∈ s, ((m i : ℕ) : ZMod r) * logOdd r (X - C (baseK r i)) j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [logOdd_one]
    | insert a s ha ih =>
      have ha_ev : ((X - C (baseK r a)) ^ (m a : ℕ)).eval 0 ≠ 0 := by
        rw [eval_pow, eval_sub, eval_X, eval_C, zero_sub]
        exact pow_ne_zero _ (neg_ne_zero.mpr (baseK_ne_zero r a))
      have hs_ev : (∏ i ∈ s, (X - C (baseK r i)) ^ (m i : ℕ)).eval 0 ≠ 0 := by
        rw [eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by
          rw [eval_pow, eval_sub, eval_X, eval_C, zero_sub]
          exact pow_ne_zero _ (neg_ne_zero.mpr (baseK_ne_zero r i))
      rw [Finset.prod_insert ha, Finset.sum_insert ha, logOdd_mul r ha_ev hs_ev,
        logOdd_pow r (by simp [baseK_ne_zero r a]), ih]
  rw [hlog_prod Finset.univ]
  have hj := congrFun hc j
  simp only [Matrix.mulVec, dotProduct] at hj
  have hsum_eq : ∑ i : Fin g, ((m i : ℕ) : ZMod r) * logOdd r (X - C (baseK r i)) j =
      -logOdd r f j := by
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmi : ((m i : ℕ) : ZMod r) = c i := ZMod.natCast_zmod_val (c i)
    rw [hmi, mul_comm]
  rw [hsum_eq, add_neg_cancel]

/-- The `g` basepoint `x`-coordinates `baseX r A i = (i + 1)^2 - A` in `ℤ_[r]`. -/
noncomputable def baseX (A : ℤ) (i : Fin ((r - 1) / 2)) : ℤ_[r] :=
  (((((i : ℕ) + 1 : ℕ) : ℤ) ^ 2 - A : ℤ) : ℤ_[r])

theorem baseX_toZMod (A : ℤ) (i : Fin ((r - 1) / 2)) :
    PadicInt.toZMod (baseX r A i) = baseK r i ^ 2 - (A : ZMod r) := by
  unfold baseX baseK
  simp only [map_intCast]
  push_cast
  rfl

theorem exists_baseY (A : ℤ) (i : Fin ((r - 1) / 2)) :
    ∃ y : ℤ_[r], y ^ 2 = baseX r A i ^ r + (A : ℤ_[r]) ∧ PadicInt.toZMod y = baseK r i := by
  have h2 : (2 : ZMod r) ≠ 0 := by
    obtain ⟨m, hm⟩ := (Fact.out : Odd r)
    have hlt : 2 < r := by have := hr.out.two_le; omega
    exact natCast_ne_zero' (by norm_num) hlt
  apply exists_padic_sqrt h2 _ _ (baseK_ne_zero r i)
  rw [map_add, map_pow, baseX_toZMod, ZMod.pow_card, map_intCast]
  ring

/-- The `g` basepoint `y`-coordinates `baseY r A i ∈ ℤ_[r]ˣ` with `baseY^2 = baseX^r + A` and
`baseY ≡ baseK (mod r)`. -/
noncomputable def baseY (A : ℤ) (i : Fin ((r - 1) / 2)) : ℤ_[r] :=
  (exists_baseY r A i).choose

theorem baseY_sq (A : ℤ) (i : Fin ((r - 1) / 2)) :
    baseY r A i ^ 2 = baseX r A i ^ r + (A : ℤ_[r]) :=
  (exists_baseY r A i).choose_spec.1

theorem baseY_toZMod (A : ℤ) (i : Fin ((r - 1) / 2)) :
    PadicInt.toZMod (baseY r A i) = baseK r i :=
  (exists_baseY r A i).choose_spec.2

theorem isUnit_baseY (A : ℤ) (i : Fin ((r - 1) / 2)) : IsUnit (baseY r A i) :=
  (padic_isUnit_iff_toZMod _).mpr (by rw [baseY_toZMod]; exact baseK_ne_zero r i)

/-- The `g` basepoint tube ideals `ptIdeal r A (baseX i) (baseY i)`. -/
noncomputable def basePtIdeal (A : ℤ) (i : Fin ((r - 1) / 2)) : Ideal (OInt r A) :=
  ptIdeal r A (baseX r A i) (baseY r A i)

theorem isTubeIdeal_basePtIdeal (A : ℤ) (i : Fin ((r - 1) / 2)) :
    IsTubeIdeal r A (basePtIdeal r A i) :=
  isTubeIdeal_ptIdeal (baseY_sq r A i) (isUnit_baseY r A i)

theorem tubePoly_basePtIdeal (A : ℤ) (i : Fin ((r - 1) / 2)) :
    tubePoly r A (basePtIdeal r A i) (isTubeIdeal_basePtIdeal r A i) = X - C (baseK r i) :=
  tubePoly_ptIdeal r A (baseY_sq r A i) (isUnit_baseY r A i) (baseY_toZMod r A i)
    (baseX_toZMod r A i)

theorem isTubeIdeal_top (A : ℤ) : IsTubeIdeal r A (⊤ : Ideal (OInt r A)) := by
  have hsub : Subsingleton (OInt r A ⧸ (⊤ : Ideal (OInt r A))) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq.mpr trivial
  refine ⟨inferInstance, Module.Finite.of_finite, ?_⟩
  exact ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩

theorem isTubeIdeal_pow (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) {I : Ideal (OInt r A)}
    (hI : IsTubeIdeal r A I) (n : ℕ) : IsTubeIdeal r A (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact isTubeIdeal_top r A
  | succ k ih =>
    rw [pow_succ]
    exact (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) (I ^ k) I ih hI).1

theorem tubePoly_pow (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) {I : Ideal (OInt r A)}
    (hI : IsTubeIdeal r A I) (n : ℕ) :
    tubePoly r A (I ^ n) (isTubeIdeal_pow r h7 A hA hI n) = (tubePoly r A I hI) ^ n := by
  induction n with
  | zero =>
    refine tubePoly_eq_of_monic_span r A _ (by rw [pow_zero]; exact monic_one) ?_
    rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.map_top, Ideal.span_singleton_one]
  | succ k ih =>
    have hspan_k := tubePoly_span r A (I ^ k) (isTubeIdeal_pow r h7 A hA hI k)
    rw [ih] at hspan_k
    refine tubePoly_eq_of_monic_span r A _ ((tubePoly_monic r A I hI).pow (k + 1)) ?_
    rw [pow_succ I k, pow_succ (tubePoly r A I hI) k, Ideal.map_mul, hspan_k,
      tubePoly_span r A I hI, Ideal.span_singleton_mul_span_singleton]

theorem isTubeIdeal_finset_prod (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    {ι : Type*} (s : Finset ι) (f : ι → Ideal (OInt r A))
    (hf : ∀ i ∈ s, IsTubeIdeal r A (f i)) :
    IsTubeIdeal r A (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top]; exact isTubeIdeal_top r A
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) (f a) (∏ i ∈ s, f i)
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).1

theorem tubePoly_finset_prod (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    {ι : Type*} (s : Finset ι) (f : ι → Ideal (OInt r A))
    (hf : ∀ i, IsTubeIdeal r A (f i)) :
    tubePoly r A (∏ i ∈ s, f i) (isTubeIdeal_finset_prod r h7 A hA s f (fun i _ => hf i)) =
      ∏ i ∈ s, tubePoly r A (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine tubePoly_eq_of_monic_span r A _ (by rw [Finset.prod_empty]; exact monic_one) ?_
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top, Ideal.span_singleton_one]
  | insert a s ha ih =>
    have hs_t := isTubeIdeal_finset_prod r h7 A hA s f (fun i _ => hf i)
    refine tubePoly_eq_of_monic_span r A _ ?_ ?_
    · rw [Finset.prod_insert ha]
      exact (tubePoly_monic r A _ (hf a)).mul (by rw [← ih]; exact tubePoly_monic r A _ hs_t)
    · rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul,
        tubePoly_span r A _ (hf a), ← ih, tubePoly_span r A _ hs_t,
        Ideal.span_singleton_mul_span_singleton]

theorem comap_map_iotaO_of_isTubeIdeal (A : ℤ) {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I) :
    (Ideal.map (iotaO r A) I).comap (iotaO r A) = I := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro z hz
  rw [Ideal.mem_comap] at hz
  obtain ⟨k, b, hb, hkb⟩ := LogCM2.exists_pow_mul_mem_of_mem_map r A I hz
  have hkb_O : (r : OInt r A) ^ k * z = b := by
    apply iotaO_injective r A
    rw [map_mul (iotaO r A), map_pow (iotaO r A), map_natCast (iotaO r A)]
    exact hkb
  have := hI.1
  have hq0 : ((r : ℤ_[r]) ^ k) • Ideal.Quotient.mk I z = 0 := by
    have hmk : ((r : ℤ_[r]) ^ k) • Ideal.Quotient.mk I z =
        Ideal.Quotient.mk I ((r : OInt r A) ^ k * z) := by
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk I (algebraMap ℤ_[r] (OInt r A) ((r : ℤ_[r]) ^ k)) *
        Ideal.Quotient.mk I z = _
      rw [← map_mul, map_pow, map_natCast]
    rw [hmk, hkb_O]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
  have hrk : ((r : ℤ_[r]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hr.out.ne_zero)
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((smul_eq_zero.mp hq0).resolve_left hrk)

theorem mul_tubeInv_eq_span_charpoly (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I) :
    I * tubeInv r A I = Ideal.span {ofO r A (tubeCharpoly r A I hI)} := by
  have hI' : IsTubeIdeal r A (tubeInv r A I) := isTubeIdeal_tubeInv r A hI
  have hmul_t : IsTubeIdeal r A (I * tubeInv r A I) :=
    (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) I (tubeInv r A I) hI hI').1
  have hΦ_t : IsTubeIdeal r A (Ideal.span {ofO r A (tubeCharpoly r A I hI)}) :=
    isTubeIdeal_span_of_monic r A (tubeCharpoly_monic r A I hI) (isUnit_tubeCharpoly_eval r A I hI)
  rw [← comap_map_iotaO_of_isTubeIdeal r A hmul_t, ← comap_map_iotaO_of_isTubeIdeal r A hΦ_t]
  congr 1
  -- Show `Ideal.map iotaO (I * tubeInv I) = Ideal.map iotaO (Ideal.span {ofO χ})`
  -- (exact same proof as lines 880-942 of `GenFermat/FiveFiveLogCM.lean`)
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  set χ := tubeCharpoly r A I hI
  set Φ := ofO r A χ
  set J_I := Ideal.map (iotaO r A) I
  set J_Φ := Ideal.span {iotaO r A Φ}
  have hle_J : J_Φ ≤ J_I := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ (of_tubeCharpoly_mem r A I hI)
  obtain ⟨K_I, hK_I⟩ := Ideal.dvd_iff_le.mpr hle_J
  apply le_antisymm
  · rw [← Ideal.map_mul, Ideal.map_le_iff_le_comap]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ h1 h2 => Ideal.add_mem _ h1 h2)
    intro a ha b hb
    rw [tubeInv_of_isTubeIdeal r hI, Submodule.mem_colon] at hb
    have hba : b * a ∈ Ideal.span {Φ} := hb a ha
    rw [mul_comm] at hba
    rw [Ideal.mem_comap]
    have := Ideal.mem_map_of_mem (iotaO r A) hba
    rwa [Ideal.map_span, Set.image_singleton] at this
  · have hsub_K : K_I ≤ Ideal.map (iotaO r A) (tubeInv r A I) := by
      intro w hw
      obtain ⟨k, z₀, hz₀⟩ := exists_pow_mul_iotaO r A w
      have hz₀_mem : z₀ ∈ tubeInv r A I := by
        rw [tubeInv_of_isTubeIdeal r hI, Submodule.mem_colon]
        intro a ha
        have hmem_J : iotaO r A (z₀ * a) ∈ J_Φ := by
          rw [map_mul (iotaO r A), hz₀, hK_I]
          have hw_a : iotaO r A a * w ∈ J_I * K_I :=
            Ideal.mul_mem_mul (Ideal.mem_map_of_mem (iotaO r A) ha) hw
          have hcomm : (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k * w * iotaO r A a =
              (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k * (iotaO r A a * w) := by ring
          rw [hcomm]
          exact Ideal.mul_mem_left _ _ hw_a
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem_J
        obtain ⟨m, b, hb⟩ := exists_pow_mul_iotaO r A u
        have heq_O : (r : OInt r A) ^ m * (z₀ * a) = b * Φ := by
          apply iotaO_injective r A
          rw [map_mul (iotaO r A) ((r : OInt r A) ^ m) (z₀ * a), map_mul (iotaO r A) b Φ,
            map_pow (iotaO r A), map_natCast (iotaO r A), hb, hu]
          ring
        have := hΦ_t.1
        have hq0 : ((r : ℤ_[r]) ^ m) • Ideal.Quotient.mk (Ideal.span {Φ}) (z₀ * a) = 0 := by
          have hmk_sm : ((r : ℤ_[r]) ^ m) • Ideal.Quotient.mk (Ideal.span {Φ}) (z₀ * a) =
              Ideal.Quotient.mk (Ideal.span {Φ}) ((r : OInt r A) ^ m * (z₀ * a)) := by
            rw [Algebra.smul_def]
            change Ideal.Quotient.mk _ (algebraMap ℤ_[r] (OInt r A) ((r : ℤ_[r]) ^ m)) * _ = _
            rw [← map_mul, map_pow, map_natCast]
          rw [hmk_sm, heq_O]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b, by ring⟩)
        have hrm : ((r : ℤ_[r]) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hr.out.ne_zero)
        exact Ideal.Quotient.eq_zero_iff_mem.mp ((smul_eq_zero.mp hq0).resolve_left hrm)
      have hr0 : ((r : ℚ_[r]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hr.out.ne_zero)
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

theorem evenLow_tubePoly_tubeInv (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I)
    (heven : EvenLow r (tubePoly r A I hI)) :
    EvenLow r (tubePoly r A (tubeInv r A I) (isTubeIdeal_tubeInv r A hI)) := by
  have hI' := isTubeIdeal_tubeInv r A hI
  have hmul_t := (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) I (tubeInv r A I) hI hI').1
  have heq := mul_tubeInv_eq_span_charpoly r h7 A hA hI
  have hspan : Ideal.map (tubeParamHom r A) (I * tubeInv r A I) =
      Ideal.span {((tubeCharpoly r A I hI).map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r))} := by
    rw [heq, Ideal.map_span, Set.image_singleton, tubeParamHom_ofO]
  have hcm : (((tubeCharpoly r A I hI).map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r))).Monic :=
    ((tubeCharpoly_monic r A I hI).map PadicInt.toZMod).comp (monic_X_pow_sub_C _ two_ne_zero)
      (by rw [natDegree_X_pow_sub_C]; norm_num)
  have hprod : tubePoly r A I hI * tubePoly r A (tubeInv r A I) hI' =
      ((tubeCharpoly r A I hI).map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) := by
    rw [← tubePoly_mul r A hI hI' hmul_t]
    exact tubePoly_eq_of_monic_span r A hmul_t hcm hspan
  refine EvenLow.of_mul (tubePoly_eval_zero_ne r A I hI) heven ?_
  rw [hprod]
  exact EvenLow.comp_sq_sub_C _ _

/-- **The kernel-of-reduction subgroup `K_tube ≤ J(ℚ_r)`:** classes represented by tube ideals
whose `tubePoly` satisfies `EvenLow r`. -/
noncomputable def K_tube (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) [IsSmooth ℚ_[r] r (A : ℚ_[r])] :
    AddSubgroup (J ℚ_[r] r (A : ℚ_[r])) where
  carrier := {D | ∃ (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I),
    EvenLow r (tubePoly r A I hI) ∧ tubeCls r A I = D}
  zero_mem' := by
    refine ⟨⊤, isTubeIdeal_top r A, ?_, ?_⟩
    · rw [tubePoly_top]; exact EvenLow.one
    · rw [tubeCls_eq_coordCls_map, Ideal.map_top, coordCls_top]
  add_mem' := by
    rintro D₁ D₂ ⟨I₁, h₁, he₁, rfl⟩ ⟨I₂, h₂, he₂, rfl⟩
    have h₁₂ := (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) I₁ I₂ h₁ h₂).1
    refine ⟨I₁ * I₂, h₁₂, ?_, ?_⟩
    · rw [tubePoly_mul r A h₁ h₂ h₁₂]; exact he₁.mul he₂
    · exact tubeCls_mul r A (map_iotaO_ne_bot r A h₁) (map_iotaO_ne_bot r A h₂)
  neg_mem' := by
    rintro D ⟨I, hI, he, rfl⟩
    refine ⟨tubeInv r A I, isTubeIdeal_tubeInv r A hI,
      evenLow_tubePoly_tubeInv r h7 A hA hI he, ?_⟩
    exact eq_neg_of_add_eq_zero_right (tubeCls_add_tubeInv r A hI)

/-- **Finite index of `K_tube` in `J(ℚ_r)`** (index `≤ r ^ g`), directly from `LOGm_moving`
(`hm1`) and the `g` basepoints `basePtIdeal r A i`. -/
theorem K_tube_finiteIndex (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D) :
    (K_tube r h7 A hA).FiniteIndex := by
  set K := K_tube r h7 A hA
  set g := (r - 1) / 2
  -- Surjection `(Fin g → Fin r) → J(ℚ_r) ⧸ K` sending `m ↦ -∑ (m i : ℕ) • tubeCls (basePtIdeal i)`
  let φ : (Fin g → Fin r) → (J ℚ_[r] r (A : ℚ_[r]) ⧸ K) := fun m =>
    QuotientAddGroup.mk (-∑ i : Fin g, (m i : ℕ) • tubeCls r A (basePtIdeal r A i))
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨I, hI, rfl⟩ := hm1 D
    obtain ⟨m, hm_even⟩ := exists_mul_prod_evenLow r (tubePoly_eval_zero_ne r A I hI)
    refine ⟨m, ?_⟩
    show QuotientAddGroup.mk (-∑ i : Fin g, (m i : ℕ) • tubeCls r A (basePtIdeal r A i)) =
      QuotientAddGroup.mk (tubeCls r A I)
    rw [QuotientAddGroup.eq]
    -- Show `∑ (m i) • tubeCls (basePtIdeal i) + tubeCls I ∈ K`
    have hprod_t : IsTubeIdeal r A (∏ i : Fin g, (basePtIdeal r A i) ^ (m i : ℕ)) :=
      isTubeIdeal_finset_prod r h7 A hA Finset.univ _
        (fun i _ => isTubeIdeal_pow r h7 A hA (isTubeIdeal_basePtIdeal r A i) (m i : ℕ))
    have hmul_t : IsTubeIdeal r A (I * ∏ i : Fin g, (basePtIdeal r A i) ^ (m i : ℕ)) :=
      (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) I _ hI hprod_t).1
    have hcls_pow : ∀ (J : Ideal (OInt r A)) (hJ : IsTubeIdeal r A J) (n : ℕ),
        tubeCls r A (J ^ n) = n • tubeCls r A J := by
      intro J hJ n
      induction n with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top, zero_nsmul, tubeCls_eq_coordCls_map, Ideal.map_top, coordCls_top]
      | succ k ih =>
        rw [pow_succ, tubeCls_mul r A (map_iotaO_ne_bot r A (isTubeIdeal_pow r h7 A hA hJ k))
          (map_iotaO_ne_bot r A hJ), ih, succ_nsmul]
    have hcls_prod : ∀ s : Finset (Fin g),
        tubeCls r A (∏ i ∈ s, (basePtIdeal r A i) ^ (m i : ℕ)) =
          ∑ i ∈ s, (m i : ℕ) • tubeCls r A (basePtIdeal r A i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, Ideal.one_eq_top, tubeCls_eq_coordCls_map,
          Ideal.map_top, coordCls_top]
      | insert a s ha ih =>
        have ha_t := isTubeIdeal_pow r h7 A hA (isTubeIdeal_basePtIdeal r A a) (m a : ℕ)
        have hs_t := isTubeIdeal_finset_prod r h7 A hA s _
          (fun i _ => isTubeIdeal_pow r h7 A hA (isTubeIdeal_basePtIdeal r A i) (m i : ℕ))
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          tubeCls_mul r A (map_iotaO_ne_bot r A ha_t) (map_iotaO_ne_bot r A hs_t),
          hcls_pow _ (isTubeIdeal_basePtIdeal r A a) (m a : ℕ), ih]
    have hcls_eq : tubeCls r A (I * ∏ i : Fin g, (basePtIdeal r A i) ^ (m i : ℕ)) =
        -(-∑ i : Fin g, (m i : ℕ) • tubeCls r A (basePtIdeal r A i)) + tubeCls r A I := by
      rw [tubeCls_mul r A (map_iotaO_ne_bot r A hI) (map_iotaO_ne_bot r A hprod_t),
        hcls_prod Finset.univ, neg_neg, add_comm]
    refine ⟨I * ∏ i : Fin g, (basePtIdeal r A i) ^ (m i : ℕ), hmul_t, ?_, hcls_eq⟩
    rw [tubePoly_mul r A hI hprod_t hmul_t]
    have htp_prod : tubePoly r A (∏ i : Fin g, (basePtIdeal r A i) ^ (m i : ℕ)) hprod_t =
        ∏ i : Fin g, (X - C (baseK r i)) ^ (m i : ℕ) := by
      rw [tubePoly_finset_prod r h7 A hA Finset.univ _
        (fun i => isTubeIdeal_pow r h7 A hA (isTubeIdeal_basePtIdeal r A i) (m i : ℕ))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [tubePoly_pow r h7 A hA (isTubeIdeal_basePtIdeal r A i) (m i : ℕ),
        tubePoly_basePtIdeal r A i]
    rw [htp_prod]
    exact hm_even
  have hfin : Finite (J ℚ_[r] r (A : ℚ_[r]) ⧸ K) := Finite.of_surjective φ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

end EvenLowAndKTube

/-! ## 3. Ideal norm identity and Even-Polynomial Rigidity (`K_tube = discPhi(ℤ_r^g)`) -/

section EvenPolyRigidity

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

noncomputable def ofK (A : ℤ) : ℚ_[r][X] →+* CoordRing ℚ_[r] r (A : ℚ_[r]) :=
  AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r]))

private theorem ofK_eq (A : ℤ) (p : ℚ_[r][X]) :
    AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p = ofK r A p := rfl

private theorem coordRing_y_sq (A : ℤ) :
    CoordRing.y ℚ_[r] r (A : ℚ_[r]) ^ 2 = ofK r A (X ^ r + C (A : ℚ_[r])) := by
  have h := CoordRing.y_sq (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))
  rw [h, map_add, map_pow]
  rfl

private theorem iotaO_ofO (A : ℤ) (p : ℤ_[r][X]) :
    iotaO r A (ofO r A p) = ofK r A (p.map (algebraMap ℤ_[r] ℚ_[r])) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add (ofO r A), map_add (iotaO r A), Polynomial.map_add, map_add (ofK r A), ih₁, ih₂]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul (ofO r A), map_pow (ofO r A), map_mul (iotaO r A),
      map_pow (iotaO r A), ofO_C, ofO_X, iotaO_algebraMap, iotaO_x, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul (ofK r A), map_pow (ofK r A)]
    rfl

/-- Every unit of `CoordRing ℚ_[r] r (A : ℚ_[r])` lies in `ℚ_[r]ˣ`. -/
theorem coordRing_isUnit_iff (A : ℤ) (z : CoordRing ℚ_[r] r (A : ℚ_[r])) :
    IsUnit z ↔ ∃ c : ℚ_[r], c ≠ 0 ∧ z = ofK r A (C c) := by
  constructor
  · intro hu
    obtain ⟨p, q, rfl⟩ := exists_rep z
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    obtain ⟨p', q', rfl⟩ := exists_rep w
    have hconj := congrArg (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))) hw
    rw [map_mul, map_one, conj_rep, conj_rep] at hconj
    have hw' : (ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
        (ofK r A p' + ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r])) = 1 := hw
    have hconj' : (ofK r A p - ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
        (ofK r A p' - ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r])) = 1 := hconj
    have hmul : (ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
        (ofK r A p - ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
        ((ofK r A p' + ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
        (ofK r A p' - ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r]))) = 1 := by
      calc _ = ((ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
                (ofK r A p' + ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r]))) *
               ((ofK r A p - ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
                (ofK r A p' - ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r]))) := by ring
        _ = 1 * 1 := by rw [hw', hconj']
        _ = 1 := one_mul 1
    have hmc1 : (ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
        (ofK r A p - ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
        ofK r A (p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r]))) := rep_mul_conj p q
    have hmc2 : (ofK r A p' + ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
        (ofK r A p' - ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
        ofK r A (p' ^ 2 - q' ^ 2 * (X ^ r + C (A : ℚ_[r]))) := rep_mul_conj p' q'
    rw [hmc1, hmc2, ← map_mul] at hmul
    have hpoly : (p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r]))) *
        (p' ^ 2 - q' ^ 2 * (X ^ r + C (A : ℚ_[r]))) = 1 := by
      have h0 : ofK r A ((p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r]))) *
          (p' ^ 2 - q' ^ 2 * (X ^ r + C (A : ℚ_[r]))) - 1) + ofK r A 0 *
          CoordRing.y ℚ_[r] r (A : ℚ_[r]) = 0 := by
        rw [map_sub, map_one, map_zero, zero_mul, add_zero]
        exact sub_eq_zero.mpr hmul
      exact sub_eq_zero.mp (rep_eq_zero h0).1
    have hdeg_unit : (p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r]))).natDegree = 0 := by
      have h1 : (p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r]))) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hpoly; exact zero_ne_one hpoly
      have h2 : (p' ^ 2 - q' ^ 2 * (X ^ r + C (A : ℚ_[r]))) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hpoly; exact zero_ne_one hpoly
      have hd := congrArg natDegree hpoly
      rw [natDegree_mul h1 h2, natDegree_one] at hd
      omega
    have hq0 : q = 0 := by
      by_contra hq_ne
      have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
      have hf_ne : (X ^ r + C (A : ℚ_[r]) : ℚ_[r][X]) ≠ 0 :=
        (monic_X_pow_add_C (A : ℚ_[r]) hr.out.ne_zero).ne_zero
      have hdeg_rhs : (q ^ 2 * (X ^ r + C (A : ℚ_[r]))).natDegree = 2 * q.natDegree + r := by
        rw [natDegree_mul hq2_ne hf_ne, natDegree_pow, natDegree_X_pow_add_C]
      have hdeg_ne : (p ^ 2).natDegree ≠ (q ^ 2 * (X ^ r + C (A : ℚ_[r]))).natDegree := by
        rw [natDegree_pow, hdeg_rhs]
        obtain ⟨k, hk⟩ := (Fact.out : Odd r)
        omega
      have hr_pos : 0 < r := hr.out.pos
      rw [sub_eq_add_neg] at hdeg_unit
      rcases lt_or_gt_of_ne hdeg_ne with hlt | hgt
      · have hlt' : (p ^ 2).natDegree < (-(q ^ 2 * (X ^ r + C (A : ℚ_[r])))).natDegree := by
          rwa [natDegree_neg]
        rw [natDegree_add_eq_right_of_natDegree_lt hlt', natDegree_neg, hdeg_rhs] at hdeg_unit
        omega
      · have hgt' : (-(q ^ 2 * (X ^ r + C (A : ℚ_[r])))).natDegree < (p ^ 2).natDegree := by
          rwa [natDegree_neg]
        rw [natDegree_add_eq_left_of_natDegree_lt hgt'] at hdeg_unit
        omega
    rw [hq0, zero_pow two_ne_zero, zero_mul, sub_zero] at hdeg_unit
    have hp_deg0 : p.natDegree = 0 := by
      rw [natDegree_pow] at hdeg_unit; omega
    have hp_ne : p ≠ 0 := by
      intro hp0; rw [hp0, hq0, map_zero, zero_mul, add_zero] at hw
      rw [zero_mul] at hw; exact zero_ne_one hw
    have hp_C : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp_deg0
    refine ⟨p.coeff 0, fun hc0 => hp_ne (by rw [hp_C, hc0, C_0]), ?_⟩
    change ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) = ofK r A (C (p.coeff 0))
    rw [hq0, map_zero, zero_mul, add_zero, ← hp_C]
  · rintro ⟨c, hc, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨ofK r A (C c⁻¹), ?_⟩
    rw [← map_mul, ← C_mul, mul_inv_cancel₀ hc, C_1, map_one]

theorem ofK_span_eq_ofK_span (A : ℤ) {f g : ℚ_[r][X]} (hg : g ≠ 0)
    (hspan : Ideal.span {ofK r A f} = Ideal.span {ofK r A g}) :
    ∃ c : ℚ_[r], c ≠ 0 ∧ f = C c * g := by
  have hd1 : ofK r A g ∣ ofK r A f :=
    Ideal.mem_span_singleton.mp (by rw [← hspan]; exact Ideal.subset_span rfl)
  have hd2 : ofK r A f ∣ ofK r A g :=
    Ideal.mem_span_singleton.mp (by rw [hspan]; exact Ideal.subset_span rfl)
  obtain ⟨u, hu⟩ := hd1
  obtain ⟨v, hv⟩ := hd2
  have hg_ne : ofK r A g ≠ 0 := fun h0 => hg (rep_eq_zero (by
    change ofK r A g + ofK r A 0 * CoordRing.y ℚ_[r] r (A : ℚ_[r]) = 0
    rw [h0, map_zero, zero_mul, add_zero])).1
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ hg_ne
    calc ofK r A g * (u * v) = (ofK r A g * u) * v := (mul_assoc _ _ _).symm
      _ = ofK r A f * v := by rw [hu]
      _ = ofK r A g := hv.symm
      _ = ofK r A g * 1 := (mul_one _).symm
  obtain ⟨c, hc, rfl⟩ := (coordRing_isUnit_iff r A u).mp (isUnit_iff_exists_inv.mpr ⟨v, huv⟩)
  refine ⟨c, hc, ?_⟩
  rw [← map_mul] at hu
  have h0 : ofK r A (f - C c * g) + ofK r A 0 * CoordRing.y ℚ_[r] r (A : ℚ_[r]) = 0 := by
    rw [map_sub, map_zero, zero_mul, add_zero, sub_eq_zero, hu, mul_comm]
  exact sub_eq_zero.mp (rep_eq_zero h0).1

/-- For any monic polynomial `P : K[X]` over a field `K`, the charpoly of multiplication by
`AdjoinRoot.root P` on `AdjoinRoot P` equals `P`. -/
theorem charpoly_lmul_adjoinRoot {K : Type*} [Field K] {P : K[X]} (hPm : P.Monic) :
    (LinearMap.toMatrix (AdjoinRoot.powerBasis' hPm).basis (AdjoinRoot.powerBasis' hPm).basis
      (Algebra.lmul K (AdjoinRoot P) (AdjoinRoot.root P))).charpoly = P := by
  let b := (AdjoinRoot.powerBasis' hPm).basis
  haveI : Module.Finite K (AdjoinRoot P) := Module.Finite.of_basis b
  haveI : Module.Free K (AdjoinRoot P) := Module.Free.of_basis b
  let T := Algebra.lmul K (AdjoinRoot P) (AdjoinRoot.root P)
  rw [LinearMap.charpoly_toMatrix T b]
  have happ : ∀ p : K[X], ((aeval T) p) 1 = AdjoinRoot.mk P p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, map_add]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      have hpow : ∀ k : ℕ, (T ^ k) (1 : AdjoinRoot P) = AdjoinRoot.root P ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ' T k, mul_apply_eq_comp, ih, pow_succ']; rfl
      rw [mul_apply_eq_comp, hpow n, Module.algebraMap_end_apply, Algebra.smul_def]
      rfl
  have hmk0 : AdjoinRoot.mk P T.charpoly = 0 := by
    rw [← happ, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
  obtain ⟨w, hw⟩ := AdjoinRoot.mk_eq_zero.mp hmk0
  have hch_m : T.charpoly.Monic := LinearMap.charpoly_monic T
  have hwm : w.Monic := hPm.of_mul_monic_left (hw ▸ hch_m)
  have hdeg_ch : T.charpoly.natDegree = P.natDegree := by
    rw [← LinearMap.charpoly_toMatrix T b, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      AdjoinRoot.powerBasis'_dim]
  have hdeg_mul : T.charpoly.natDegree = P.natDegree + w.natDegree := by
    rw [hw, hPm.natDegree_mul hwm]
  have hw1 : w = 1 := Polynomial.eq_one_of_monic_natDegree_zero hwm (by omega)
  rw [hw, hw1, mul_one]

/-- Every nonzero ideal `J` of `CoordRing ℚ_[r] r (A : ℚ_[r])` factors as
`J = Ideal.span {ofK c} * mumfordCoordIdeal u v` with `c, u` monic and `u ∣ X^r + A - v^2`. -/
theorem exists_factor_mumford (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {J : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r]))} (hJ : J ≠ ⊥) :
    ∃ (c u v : ℚ_[r][X]), c.Monic ∧ u.Monic ∧ u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 ∧
      J = Ideal.span {ofK r A c} * mumfordCoordIdeal r A u v := by
  let L₁ : Ideal ℚ_[r][X] :=
    { carrier := {q : ℚ_[r][X] | ∃ p : ℚ_[r][X],
        ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ∈ J}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro q₁ q₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
        refine ⟨p₁ + p₂, ?_⟩
        have h := Ideal.add_mem J hp₁ hp₂
        rwa [map_add, map_add, add_mul, add_add_add_comm]
      smul_mem' := by
        rintro a q ⟨p, hp⟩
        refine ⟨a * p, ?_⟩
        have h := Ideal.mul_mem_left J (ofK r A a) hp
        rwa [mul_add, ← map_mul, ← mul_assoc, ← map_mul] at h }
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨pz, qz, rfl⟩ := exists_rep z₀
  have hL₁_ne : L₁ ≠ ⊥ := by
    intro hbot
    by_cases hqz : qz = 0
    · have hpz : pz ≠ 0 := fun h0 => hz₀_ne (by simp [h0, hqz])
      have hmul : ofK r A 0 + ofK r A pz * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ∈ J := by
        have hy := Ideal.mul_mem_left J (CoordRing.y ℚ_[r] r (A : ℚ_[r])) hz₀_mem
        rw [hqz, map_zero, zero_mul, add_zero] at hy
        have heq : ofK r A 0 + ofK r A pz * CoordRing.y ℚ_[r] r (A : ℚ_[r]) =
            CoordRing.y ℚ_[r] r (A : ℚ_[r]) * AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) pz := by
          rw [map_zero, zero_add, ofK_eq, mul_comm]
        rwa [heq]
      have hmem : pz ∈ L₁ := ⟨0, hmul⟩
      rw [hbot, Ideal.mem_bot] at hmem
      exact hpz hmem
    · have hmem : qz ∈ L₁ := ⟨pz, hz₀_mem⟩
      rw [hbot, Ideal.mem_bot] at hmem
      exact hqz hmem
  have hc₀_ne : Submodule.IsPrincipal.generator L₁ ≠ 0 := fun h0 => hL₁_ne (by
    rw [← Submodule.IsPrincipal.span_singleton_generator L₁, h0, Ideal.span_singleton_eq_bot])
  set c₀ := Submodule.IsPrincipal.generator L₁
  set c : ℚ_[r][X] := C c₀.leadingCoeff⁻¹ * c₀
  have hcm : c.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hc₀_ne)]
  have hL₁_span : L₁ = Ideal.span {c} := by
    rw [← Submodule.IsPrincipal.span_singleton_generator L₁]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨C c₀.leadingCoeff, ?_⟩
      change c₀ = C c₀.leadingCoeff⁻¹ * c₀ * C c₀.leadingCoeff
      calc c₀ = 1 * c₀ := (one_mul _).symm
        _ = (C c₀.leadingCoeff⁻¹ * C c₀.leadingCoeff) * c₀ := by
            rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hc₀_ne), C_1]
        _ = _ := by ring
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨C c₀.leadingCoeff⁻¹, by change C c₀.leadingCoeff⁻¹ * c₀ = c₀ * C c₀.leadingCoeff⁻¹; ring⟩
  have hc_mem_L₁ : c ∈ L₁ := by rw [hL₁_span]; exact Ideal.subset_span rfl
  obtain ⟨p₀, hp₀⟩ := hc_mem_L₁
  let L₀ : Ideal ℚ_[r][X] := J.comap (ofK r A)
  have hL₀_ne : L₀ ≠ ⊥ := by
    intro hbot
    have hnorm := rep_mul_conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) pz qz
    have hconj_ne : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) pz -
        AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) qz * AdjoinRoot.root (poly ℚ_[r] r (A : ℚ_[r])) ≠ 0 :=
      fun h0 => by
        rw [← conj_rep] at h0
        exact hz₀_ne ((map_eq_zero_iff conj conj.injective).mp h0)
    have hprod_ne : (pz ^ 2 - qz ^ 2 * (X ^ r + C (A : ℚ_[r]))) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hnorm
      exact mul_ne_zero hz₀_ne hconj_ne hnorm
    have hmem₀ : pz ^ 2 - qz ^ 2 * (X ^ r + C (A : ℚ_[r])) ∈ L₀ := by
      rw [Ideal.mem_comap]
      change AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (pz ^ 2 - qz ^ 2 * (X ^ r + C (A : ℚ_[r]))) ∈ J
      rw [← hnorm]
      exact Ideal.mul_mem_right _ J hz₀_mem
    rw [hbot, Ideal.mem_bot] at hmem₀
    exact hprod_ne hmem₀
  have hu₀_ne : Submodule.IsPrincipal.generator L₀ ≠ 0 := fun h0 => hL₀_ne (by
    rw [← Submodule.IsPrincipal.span_singleton_generator L₀, h0, Ideal.span_singleton_eq_bot])
  set d₀ := Submodule.IsPrincipal.generator L₀
  set d : ℚ_[r][X] := C d₀.leadingCoeff⁻¹ * d₀
  have hdm : d.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hu₀_ne)]
  have hL₀_span : L₀ = Ideal.span {d} := by
    rw [← Submodule.IsPrincipal.span_singleton_generator L₀]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨C d₀.leadingCoeff, ?_⟩
      change d₀ = C d₀.leadingCoeff⁻¹ * d₀ * C d₀.leadingCoeff
      calc d₀ = 1 * d₀ := (one_mul _).symm
        _ = (C d₀.leadingCoeff⁻¹ * C d₀.leadingCoeff) * d₀ := by
            rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hu₀_ne), C_1]
        _ = _ := by ring
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨C d₀.leadingCoeff⁻¹, by change C d₀.leadingCoeff⁻¹ * d₀ = d₀ * C d₀.leadingCoeff⁻¹; ring⟩
  have hcd : c ∣ d := by
    have hdJ : ofK r A d ∈ J := by
      have : d ∈ L₀ := by rw [hL₀_span]; exact Ideal.subset_span rfl
      exact this
    have hd_L₁ : d ∈ L₁ := ⟨0, by
      have := Ideal.mul_mem_right (CoordRing.y ℚ_[r] r (A : ℚ_[r])) J hdJ
      simpa using this⟩
    rw [hL₁_span] at hd_L₁
    exact Ideal.mem_span_singleton.mp hd_L₁
  obtain ⟨u, hdu⟩ := hcd
  have hum : u.Monic := hcm.of_mul_monic_left (hdu ▸ hdm)
  have hcp₀ : c ∣ p₀ := by
    have hmul_y : ofK r A (c * (X ^ r + C (A : ℚ_[r]))) +
        ofK r A p₀ * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ∈ J := by
      have hy := Ideal.mul_mem_right (CoordRing.y ℚ_[r] r (A : ℚ_[r])) J hp₀
      have hysq := coordRing_y_sq r A
      have heq : (ofK r A p₀ + ofK r A c * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
          CoordRing.y ℚ_[r] r (A : ℚ_[r]) =
          ofK r A (c * (X ^ r + C (A : ℚ_[r]))) +
          ofK r A p₀ * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
        rw [add_mul, mul_assoc, ← sq, hysq, map_mul (ofK r A) c]; ring
      rwa [heq] at hy
    have hp₀_L₁ : p₀ ∈ L₁ := ⟨c * (X ^ r + C (A : ℚ_[r])), hmul_y⟩
    rw [hL₁_span] at hp₀_L₁
    exact Ideal.mem_span_singleton.mp hp₀_L₁
  obtain ⟨w, hpw⟩ := hcp₀
  set v : ℚ_[r][X] := -w
  have hcyv_mem : ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) ∈ J := by
    have heq : ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) =
        ofK r A p₀ + ofK r A c * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
      simp only [v, hpw, map_neg, map_mul]; ring
    rw [heq]; exact hp₀
  have hcu_mem : ofK r A (c * u) ∈ J := by
    rw [← hdu]
    have : d ∈ L₀ := by rw [hL₀_span]; exact Ideal.subset_span rfl
    exact this
  have hudvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 := by
    have hnorm_mem : ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) *
        (CoordRing.y ℚ_[r] r (A : ℚ_[r]) + ofK r A v) ∈ J :=
      Ideal.mul_mem_right _ J hcyv_mem
    have hnorm_eq : ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) *
        (CoordRing.y ℚ_[r] r (A : ℚ_[r]) + ofK r A v) =
        ofK r A (c * (X ^ r + C (A : ℚ_[r]) - v ^ 2)) := by
      have hysq := coordRing_y_sq r A
      rw [map_mul (ofK r A) c, map_sub, map_pow, ← hysq]; ring
    rw [hnorm_eq] at hnorm_mem
    have hmem_L₀ : c * (X ^ r + C (A : ℚ_[r]) - v ^ 2) ∈ L₀ := hnorm_mem
    rw [hL₀_span, Ideal.mem_span_singleton, hdu] at hmem_L₀
    obtain ⟨q, hq⟩ := hmem_L₀
    exact ⟨q, mul_left_cancel₀ hcm.ne_zero (by linear_combination hq)⟩
  refine ⟨c, u, v, hcm, hum, hudvd, ?_⟩
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨p, q, rfl⟩ := exists_rep z
    have hq_L₁ : q ∈ L₁ := ⟨p, hz⟩
    rw [hL₁_span, Ideal.mem_span_singleton] at hq_L₁
    obtain ⟨q₁, rfl⟩ := hq_L₁
    have hp_sub : ofK r A (p + c * q₁ * v) ∈ J := by
      have h1 := Ideal.sub_mem J hz (Ideal.mul_mem_left J (ofK r A q₁) hcyv_mem)
      have heq : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p +
          AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (c * q₁) * AdjoinRoot.root (poly ℚ_[r] r (A : ℚ_[r])) -
          ofK r A q₁ * (ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v)) =
          ofK r A (p + c * q₁ * v) := by
        change ofK r A p + ofK r A (c * q₁) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) - _ = _
        simp only [map_add, map_mul]; ring
      rwa [heq] at h1
    have hp_L₀ : p + c * q₁ * v ∈ L₀ := hp_sub
    rw [hL₀_span, Ideal.mem_span_singleton, hdu] at hp_L₀
    obtain ⟨p₁, hp₁⟩ := hp_L₀
    have hz_eq : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p +
        AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (c * q₁) * AdjoinRoot.root (poly ℚ_[r] r (A : ℚ_[r])) =
        ofK r A c * (ofK r A p₁ * ofK r A u +
          ofK r A q₁ * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v)) := by
      have hp_eq : p = c * u * p₁ - c * q₁ * v := by linear_combination hp₁
      change ofK r A p + ofK r A (c * q₁) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) = _
      rw [hp_eq]
      simp only [map_sub, map_mul]; ring
    rw [hz_eq]
    refine Ideal.mul_mem_mul (Ideal.subset_span rfl) ?_
    unfold mumfordCoordIdeal
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ha
    unfold mumfordCoordIdeal at hb
    refine Submodule.span_induction (p := fun b _ => ofK r A c * s * b ∈ J) ?_ ?_ ?_ ?_ hb
    · rintro b (rfl | rfl)
      · have heq : ofK r A c * s * AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u =
            s * ofK r A (c * u) := by
          rw [map_mul (ofK r A) c u]; change ofK r A c * s * ofK r A u = s * (ofK r A c * ofK r A u); ring
        rw [heq]; exact Ideal.mul_mem_left J s hcu_mem
      · have heq : ofK r A c * s * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) =
            s * (ofK r A c * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v)) := by ring
        change ofK r A c * s * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) ∈ J
        rw [heq]; exact Ideal.mul_mem_left J s hcyv_mem
    · simp
    · intro b₁ b₂ _ _ h1 h2; rw [mul_add]; exact Ideal.add_mem J h1 h2
    · intro t b _ h1
      have heq : ofK r A c * s * (t • b) = t * (ofK r A c * s * b) := by
        rw [smul_eq_mul]; ring
      rw [heq]; exact Ideal.mul_mem_left J t h1

/-- **Ideal norm identity:** for every tube ideal `I` of `OInt r A`, letting `J = Ideal.map (iotaO r A) I`,
we have `J * J.map conj = Ideal.span {ofK ((tubeCharpoly r A I hI).map (algebraMap ℤ_[r] ℚ_[r]))}`. -/
theorem ideal_mul_conj_eq_tubeCharpoly (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I) :
    Ideal.map (iotaO r A) I *
        (Ideal.map (iotaO r A) I).map (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom =
      Ideal.span {ofK r A ((tubeCharpoly r A I hI).map (algebraMap ℤ_[r] ℚ_[r]))} := by
  set J := Ideal.map (iotaO r A) I
  have hJ_ne : J ≠ ⊥ := map_iotaO_ne_bot r A hI
  obtain ⟨c, u, v, hcm, hum, hudvd, hJ_eq⟩ := exists_factor_mumford r A hJ_ne
  -- Step 1: `J * J.map conj = Ideal.span {ofK (c^2 * u)}`
  have hmul_conj : J * J.map (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom =
      Ideal.span {ofK r A (c ^ 2 * u)} := by
    have hconj_c : Ideal.map (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom
        (Ideal.span {ofK r A c}) = Ideal.span {ofK r A c} := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x => Ideal.span {x}) (conj_of c)
    have hJ_conj : J.map (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom =
        Ideal.span {ofK r A c} * mumfordCoordIdeal r A u (-v) := by
      rw [hJ_eq, Ideal.map_mul, hconj_c, LogCM3.mumfordCoordIdeal_map_conj]
    obtain ⟨h, hh⟩ := hudvd
    have hmc : mumfordCoordIdeal r A u v * mumfordCoordIdeal r A u (-v) =
        Ideal.span {ofK r A u} := by
      have hh' : X ^ r + C (A : ℚ_[r]) - v ^ 2 = h * u := by rw [mul_comm]; exact hh
      exact mumfordCoordIdeal_mul_conj r A hh'
    rw [hJ_conj, hJ_eq]
    calc (Ideal.span {ofK r A c} * mumfordCoordIdeal r A u v) *
          (Ideal.span {ofK r A c} * mumfordCoordIdeal r A u (-v))
      _ = (Ideal.span {ofK r A c} * Ideal.span {ofK r A c}) *
          (mumfordCoordIdeal r A u v * mumfordCoordIdeal r A u (-v)) := by ring
      _ = Ideal.span {ofK r A c * ofK r A c} * Ideal.span {ofK r A u} := by
          rw [Ideal.span_singleton_mul_span_singleton, hmc]
      _ = Ideal.span {ofK r A (c ^ 2 * u)} := by
          rw [Ideal.span_singleton_mul_span_singleton, sq, map_mul, map_mul]
  -- Step 2: Compute charpoly of multiplication by `x` on `Q := CoordRing ℚ_[r] ⧸ J` in two ways:
  -- Way A: via the `ℤ_[r]`-basis `b` of `OInt r A ⧸ I` → charpoly = `(tubeCharpoly I).map algebraMap`
  -- Way B: via `Q ≃ₗ[ℚ_[r]] AdjoinRoot (c * u) × AdjoinRoot c` → charpoly = `(c * u) * c = c^2 * u`
  set Q := CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ J
  let TxQ : Q →ₗ[ℚ_[r]] Q := Algebra.lmul ℚ_[r] Q (Ideal.Quotient.mk J (CoordRing.x ℚ_[r] r (A : ℚ_[r])))
  -- Way B: explicit `ℚ_[r]`-linear equivalence `Q ≃ₗ[ℚ_[r]] AdjoinRoot (c * u) × AdjoinRoot c`
  have hcum : (c * u).Monic := hcm.mul hum
  have hQ_to_prod : ∃ eB : Q ≃ₗ[ℚ_[r]] (AdjoinRoot (c * u) × AdjoinRoot c),
      ∀ q : Q, eB (TxQ q) = (AdjoinRoot.root (c * u) * (eB q).1, AdjoinRoot.root c * (eB q).2) := by
    -- Map `z = ofK p + ofK q * y ↦ (mk (c*u) (p + q*v), mk c q)`!
    -- Well-defined on `Q = CoordRing ⧸ J` because `J = (ofK c) * (ofK u, y - ofK v)`!
    have hmap_def : ∀ z : CoordRing ℚ_[r] r (A : ℚ_[r]),
        ∃! pair : AdjoinRoot (c * u) × AdjoinRoot c,
          ∀ p q : ℚ_[r][X], z = ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) →
            pair = (AdjoinRoot.mk (c * u) (p + q * v), AdjoinRoot.mk c q) := by
      intro z
      obtain ⟨p₀, q₀, hz₀⟩ := exists_rep z
      change z = ofK r A p₀ + ofK r A q₀ * CoordRing.y ℚ_[r] r (A : ℚ_[r]) at hz₀
      refine ⟨(AdjoinRoot.mk (c * u) (p₀ + q₀ * v), AdjoinRoot.mk c q₀), ?_, ?_⟩
      · intro p q hpq
        have hsub : ofK r A (p - p₀) + ofK r A (q - q₀) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) = 0 := by
          rw [map_sub, map_sub]; linear_combination hpq.symm.trans hz₀
        have ⟨hp_eq, hq_eq⟩ := rep_eq_zero hsub
        rw [sub_eq_zero.mp hp_eq, sub_eq_zero.mp hq_eq]
      · intro pair hpair
        exact hpair p₀ q₀ hz₀
    let fRing : CoordRing ℚ_[r] r (A : ℚ_[r]) →ₗ[ℚ_[r]] (AdjoinRoot (c * u) × AdjoinRoot c) :=
      { toFun := fun z => (hmap_def z).choose
        map_add' := fun z₁ z₂ => by
          obtain ⟨p₁, q₁, hz₁⟩ := exists_rep z₁
          obtain ⟨p₂, q₂, hz₂⟩ := exists_rep z₂
          change z₁ = ofK r A p₁ + ofK r A q₁ * CoordRing.y ℚ_[r] r (A : ℚ_[r]) at hz₁
          change z₂ = ofK r A p₂ + ofK r A q₂ * CoordRing.y ℚ_[r] r (A : ℚ_[r]) at hz₂
          have h1 := (hmap_def z₁).choose_spec.1 p₁ q₁ hz₁
          have h2 := (hmap_def z₂).choose_spec.1 p₂ q₂ hz₂
          have hsum_rep : z₁ + z₂ =
              ofK r A (p₁ + p₂) + ofK r A (q₁ + q₂) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
            rw [hz₁, hz₂, map_add, map_add]; ring
          have h12 := (hmap_def (z₁ + z₂)).choose_spec.1 (p₁ + p₂) (q₁ + q₂) hsum_rep
          rw [h12, h1, h2]
          ext <;> simp [add_mul, add_add_add_comm]
        map_smul' := fun a z => by
          obtain ⟨p, q, hz⟩ := exists_rep z
          change z = ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) at hz
          have h1 := (hmap_def z).choose_spec.1 p q hz
          have hsmul_rep : a • z =
              ofK r A (C a * p) + ofK r A (C a * q) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
            rw [hz, Algebra.smul_def, map_mul, map_mul]
            change ofK r A (C a) * _ = _
            ring
          have h2 := (hmap_def (a • z)).choose_spec.1 (C a * p) (C a * q) hsmul_rep
          rw [h2, h1]
          ext
          · change AdjoinRoot.mk (c * u) (C a * p + C a * q * v) =
              a • AdjoinRoot.mk (c * u) (p + q * v)
            rw [show C a * p + C a * q * v = C a * (p + q * v) by ring, map_mul,
              AdjoinRoot.mk_C, Algebra.smul_def]
            rfl
          · change AdjoinRoot.mk c (C a * q) = a • AdjoinRoot.mk c q
            rw [map_mul, AdjoinRoot.mk_C, Algebra.smul_def]
            rfl }
    have hf_rep : ∀ p q : ℚ_[r][X],
        fRing (ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
          (AdjoinRoot.mk (c * u) (p + q * v), AdjoinRoot.mk c q) := fun p q =>
      (hmap_def _).choose_spec.1 p q rfl
    have hker_f : LinearMap.ker fRing = J.restrictScalars ℚ_[r] := by
      ext z
      rw [LinearMap.mem_ker]
      change fRing z = 0 ↔ z ∈ J
      obtain ⟨p, q, rfl⟩ := exists_rep z
      change fRing (ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) = 0 ↔
        ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ∈ J
      rw [hf_rep, Prod.ext_iff]
      simp only [Prod.fst_zero, Prod.snd_zero, AdjoinRoot.mk_eq_zero]
      constructor
      · rintro ⟨⟨p₁, hp₁⟩, ⟨q₁, rfl⟩⟩
        have hz_eq : ofK r A p + ofK r A (c * q₁) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) =
            ofK r A c * (ofK r A p₁ * ofK r A u +
              ofK r A q₁ * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v)) := by
          have hp_eq : p = c * u * p₁ - c * q₁ * v := by linear_combination hp₁
          rw [hp_eq]; simp only [map_sub, map_mul]; ring
        rw [hz_eq, hJ_eq]
        refine Ideal.mul_mem_mul (Ideal.subset_span rfl) ?_
        unfold mumfordCoordIdeal
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · intro hzJ
        rw [hJ_eq] at hzJ
        -- Show `fRing` vanishes on `Ideal.span {ofK c} * mumfordCoordIdeal u v`
        have hvan : ∀ x ∈ Ideal.span {ofK r A c} * mumfordCoordIdeal r A u v, fRing x = 0 := by
          intro x hx
          refine Submodule.mul_induction_on hx ?_ (fun _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
          intro a ha b hb
          obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ha
          unfold mumfordCoordIdeal at hb
          refine Submodule.span_induction (p := fun b _ => fRing (ofK r A c * s * b) = 0) ?_ ?_ ?_ ?_ hb
          · rintro b (rfl | rfl)
            · obtain ⟨ps, qs, hs⟩ := exists_rep s
              change s = ofK r A ps + ofK r A qs * CoordRing.y ℚ_[r] r (A : ℚ_[r]) at hs
              have heq : ofK r A c * s * AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u =
                  ofK r A (c * u * ps) + ofK r A (c * u * qs) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
                rw [hs]; change ofK r A c * _ * ofK r A u = _
                simp only [map_mul]; ring
              rw [heq, hf_rep, Prod.ext_iff]
              simp only [Prod.fst_zero, Prod.snd_zero, AdjoinRoot.mk_eq_zero]
              exact ⟨⟨ps + qs * v, by ring⟩, ⟨u * qs, by ring⟩⟩
            · obtain ⟨ps, qs, hs⟩ := exists_rep s
              change s = ofK r A ps + ofK r A qs * CoordRing.y ℚ_[r] r (A : ℚ_[r]) at hs
              have hysq := coordRing_y_sq r A
              have heq : ofK r A c * s *
                  (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v) =
                  ofK r A (c * (qs * (X ^ r + C (A : ℚ_[r])) - ps * v)) +
                  ofK r A (c * (ps - qs * v)) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
                rw [hs]
                change ofK r A c * _ * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) = _
                have h1 : (ofK r A ps + ofK r A qs * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
                    (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) =
                    ofK r A qs * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ^ 2 - ofK r A ps * ofK r A v +
                    (ofK r A ps - ofK r A qs * ofK r A v) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by ring
                rw [mul_assoc, h1, hysq]
                simp only [map_mul, map_sub]; ring
              rw [heq, hf_rep, Prod.ext_iff]
              simp only [Prod.fst_zero, Prod.snd_zero, AdjoinRoot.mk_eq_zero]
              obtain ⟨h, hh⟩ := hudvd
              refine ⟨⟨qs * h, ?_⟩, ⟨ps - qs * v, by ring⟩⟩
              linear_combination (c * qs) * hh
          · simp
          · intro b₁ b₂ _ _ h1 h2; rw [mul_add, map_add, h1, h2, add_zero]
          · intro t b _ h1
            -- Show `t * (ofK c * s * b)` also has `fRing = 0` via `fRing (a * x) = 0` when `fRing x = 0`!
            obtain ⟨px, qx, hxeq⟩ := exists_rep (ofK r A c * s * b)
            change ofK r A c * s * b = ofK r A px + ofK r A qx * CoordRing.y ℚ_[r] r (A : ℚ_[r]) at hxeq
            rw [hxeq, hf_rep, Prod.ext_iff] at h1
            simp only [Prod.fst_zero, Prod.snd_zero, AdjoinRoot.mk_eq_zero] at h1
            obtain ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ := h1
            obtain ⟨pt, qt, ht⟩ := exists_rep t
            change t = ofK r A pt + ofK r A qt * CoordRing.y ℚ_[r] r (A : ℚ_[r]) at ht
            have hysq := coordRing_y_sq r A
            have heq : ofK r A c * s * (t • b) =
                ofK r A (pt * px + qt * qx * (X ^ r + C (A : ℚ_[r]))) +
                ofK r A (pt * qx + qt * px) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
              rw [smul_eq_mul]
              have hcomm : ofK r A c * s * (t * b) = t * (ofK r A c * s * b) := by ring
              rw [hcomm, ht, hxeq]
              have hmul : (ofK r A pt + ofK r A qt * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
                  (ofK r A px + ofK r A qx * CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
                  ofK r A pt * ofK r A px + ofK r A qt * ofK r A qx * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ^ 2 +
                  (ofK r A pt * ofK r A qx + ofK r A qt * ofK r A px) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by ring
              rw [hmul, hysq]; simp only [map_add, map_mul]
            rw [heq, hf_rep, Prod.ext_iff]
            simp only [Prod.fst_zero, Prod.snd_zero, AdjoinRoot.mk_eq_zero]
            obtain ⟨h, hh⟩ := hudvd
            refine ⟨⟨pt * p₁ + qt * (v * p₁ + q₁ * h), ?_⟩, ⟨pt * q₁ + qt * (u * p₁ - q₁ * v), ?_⟩⟩
            · linear_combination (pt + qt * v) * hp₁ +
                (qt * c * q₁) * hh + (qt * (X ^ r + C (A : ℚ_[r]) - v ^ 2)) * hq₁
            · linear_combination qt * hp₁ + (pt - qt * v) * hq₁
        have h0 := hvan _ hzJ
        rw [hf_rep, Prod.ext_iff] at h0
        simp only [Prod.fst_zero, Prod.snd_zero, AdjoinRoot.mk_eq_zero] at h0
        exact h0
    have hsurj_f : Function.Surjective fRing := by
      rintro ⟨x, y⟩
      obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective x
      obtain ⟨q₁, rfl⟩ := AdjoinRoot.mk_surjective y
      refine ⟨ofK r A (p₁ - q₁ * v) + ofK r A q₁ * CoordRing.y ℚ_[r] r (A : ℚ_[r]), ?_⟩
      rw [hf_rep]; simp
    let eB : Q ≃ₗ[ℚ_[r]] (AdjoinRoot (c * u) × AdjoinRoot c) :=
      (Submodule.quotEquivOfEq _ _ hker_f.symm).trans
        (fRing.quotKerEquivOfSurjective hsurj_f)
    refine ⟨eB, fun q => ?_⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨p, q', rfl⟩ := exists_rep z
    have hx_mul : CoordRing.x ℚ_[r] r (A : ℚ_[r]) *
        (ofK r A p + ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
        ofK r A (X * p) + ofK r A (X * q') * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
      change ofK r A X * _ = _; simp only [map_mul]; ring
    have heB_mk : ∀ w : CoordRing ℚ_[r] r (A : ℚ_[r]), eB (Ideal.Quotient.mk J w) = fRing w := fun w => by
      change (fRing.quotKerEquivOfSurjective hsurj_f)
        ((Submodule.quotEquivOfEq _ _ hker_f.symm) (Submodule.Quotient.mk w)) = fRing w
      rw [Submodule.quotEquivOfEq_mk]
      rfl
    change eB (Ideal.Quotient.mk J (CoordRing.x ℚ_[r] r (A : ℚ_[r]) *
      (ofK r A p + ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r])))) =
      (AdjoinRoot.root (c * u) * (eB (Ideal.Quotient.mk J
        (ofK r A p + ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r])))).1,
       AdjoinRoot.root c * (eB (Ideal.Quotient.mk J
        (ofK r A p + ofK r A q' * CoordRing.y ℚ_[r] r (A : ℚ_[r])))).2)
    rw [heB_mk, heB_mk, hx_mul, hf_rep, hf_rep]
    ext
    · simp only [← AdjoinRoot.mk_X, ← map_mul]; congr 1; ring
    · simp only [← AdjoinRoot.mk_X, ← map_mul]
  obtain ⟨eB, heB_x⟩ := hQ_to_prod
  -- Now compute `TxQ.charpoly` via `eB` = `c ^ 2 * u`!
  let b1 := (AdjoinRoot.powerBasis' hcum).basis
  let b2 := (AdjoinRoot.powerBasis' hcm).basis
  haveI : Module.Finite ℚ_[r] (AdjoinRoot (c * u)) := Module.Finite.of_basis b1
  haveI : Module.Free ℚ_[r] (AdjoinRoot (c * u)) := Module.Free.of_basis b1
  haveI : Module.Finite ℚ_[r] (AdjoinRoot c) := Module.Finite.of_basis b2
  haveI : Module.Free ℚ_[r] (AdjoinRoot c) := Module.Free.of_basis b2
  let bProd : Module.Basis (Fin (AdjoinRoot.powerBasis' hcum).dim ⊕ Fin (AdjoinRoot.powerBasis' hcm).dim)
      ℚ_[r] (AdjoinRoot (c * u) × AdjoinRoot c) := b1.prod b2
  let bQ_B := bProd.map eB.symm
  haveI : Module.Finite ℚ_[r] Q := Module.Finite.of_basis bQ_B
  haveI : Module.Free ℚ_[r] Q := Module.Free.of_basis bQ_B
  have hchar_B : TxQ.charpoly = c ^ 2 * u := by
    rw [← LinearMap.charpoly_toMatrix TxQ bQ_B]
    let T1 := Algebra.lmul ℚ_[r] (AdjoinRoot (c * u)) (AdjoinRoot.root (c * u))
    let T2 := Algebra.lmul ℚ_[r] (AdjoinRoot c) (AdjoinRoot.root c)
    have hmat_B : LinearMap.toMatrix bQ_B bQ_B TxQ =
        Matrix.fromBlocks (LinearMap.toMatrix b1 b1 T1) 0 0 (LinearMap.toMatrix b2 b2 T2) := by
      ext x y
      rcases x with i | i <;> rcases y with j | j
      · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, bQ_B, Module.Basis.map_apply,
          Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, heB_x,
          LinearEquiv.apply_symm_apply, bProd, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
        rfl
      · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, bQ_B,
          Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_symm, heB_x, LinearEquiv.apply_symm_apply, bProd,
          Module.Basis.prod_apply, Module.Basis.prod_repr_inl, Sum.elim_inr, Function.comp_apply,
          LinearMap.inr_apply, mul_zero, map_zero, Finsupp.zero_apply]
      · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, bQ_B,
          Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_symm, heB_x, LinearEquiv.apply_symm_apply, bProd,
          Module.Basis.prod_apply, Module.Basis.prod_repr_inr, Sum.elim_inl, Function.comp_apply,
          LinearMap.inl_apply, mul_zero, map_zero, Finsupp.zero_apply]
      · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, bQ_B, Module.Basis.map_apply,
          Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, heB_x,
          LinearEquiv.apply_symm_apply, bProd, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
        rfl
    rw [hmat_B, Matrix.charpoly_fromBlocks_zero₁₂, charpoly_lmul_adjoinRoot hcum,
      charpoly_lmul_adjoinRoot hcm]
    ring
  -- Way A: map `ℤ_[r]`-basis `b` of `OInt r A ⧸ I` into `Q` to get `TxQ.charpoly = (tubeCharpoly I).map algebraMap`
  have := hI.1
  have := hI.2.1
  set M := OInt r A ⧸ I
  let b := Module.Free.chooseBasis ℤ_[r] M
  let ι := Module.Free.ChooseBasisIndex ℤ_[r] M
  let TxM : M →ₗ[ℤ_[r]] M := Algebra.lmul ℤ_[r] M (Ideal.Quotient.mk I (OInt.x r A))
  let φ : M →+ Q :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp (iotaO r A)) (fun z hz =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (iotaO r A) hz))
  have hφ_smul : ∀ (a : ℤ_[r]) (m : M), φ (a • m) = (a : ℚ_[r]) • φ m := by
    intro a m
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective m
    have ham : a • Ideal.Quotient.mk I z = Ideal.Quotient.mk I (algebraMap ℤ_[r] (OInt r A) a * z) := by
      rw [Algebra.smul_def]; rfl
    rw [ham]
    change Ideal.Quotient.mk J (iotaO r A (algebraMap ℤ_[r] (OInt r A) a * z)) =
      (a : ℚ_[r]) • Ideal.Quotient.mk J (iotaO r A z)
    rw [map_mul (iotaO r A), iotaO_algebraMap, map_mul, Algebra.smul_def]
    rfl
  have hφ_li : LinearIndependent ℚ_[r] (fun i : ι => φ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨N, c, hc⟩ := LogCM3.exists_pow_mul_family_padicInt r Finset.univ g
    set m : M := ∑ i : ι, c i • b i
    have hm0 : φ m = 0 := by
      have hscale : ((r : ℚ_[r]) ^ N) • (∑ i : ι, g i • φ (b i)) = 0 := by rw [hg, smul_zero]
      rw [Finset.smul_sum] at hscale
      have heq : φ m = ∑ i : ι, ((r : ℚ_[r]) ^ N) • (g i • φ (b i)) := by
        simp only [m, map_sum, hφ_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, hc i (Finset.mem_univ i)]
      rw [heq, hscale]
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective m
    have hzJ : iotaO r A z ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hz] at hm0; exact hm0)
    have hzI : z ∈ I := by
      rw [← comap_map_iotaO_of_isTubeIdeal r A hI]; exact hzJ
    have hm_zero : m = 0 := by rw [← hz]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hzI
    intro i
    have hci : c i = 0 := by
      have hri := congrArg (fun x => b.repr x i) hm_zero
      simp only [m, map_sum, map_smul, finsupp_sum_apply, Finsupp.smul_apply, smul_eq_mul,
        b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, map_zero, Finsupp.zero_apply] at hri
      exact hri
    have hgi := hc i (Finset.mem_univ i)
    rw [hci, PadicInt.coe_zero] at hgi
    exact (mul_eq_zero.mp hgi.symm).resolve_left
      (pow_ne_zero N (Nat.cast_ne_zero.mpr hr.out.ne_zero))
  have hφ_span : Submodule.span ℚ_[r] (Set.range (fun i : ι => φ (b i))) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨k, z, hz⟩ := exists_pow_mul_iotaO r A w
    have hrk : ((r : ℚ_[r]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hr.out.ne_zero)
    have hw_eq : Ideal.Quotient.mk J w = ((r : ℚ_[r]) ^ k)⁻¹ • φ (Ideal.Quotient.mk I z) := by
      change _ = ((r : ℚ_[r]) ^ k)⁻¹ • Ideal.Quotient.mk J (iotaO r A z)
      rw [hz, Algebra.smul_def]
      have hr_alg : algebraMap ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r])) ((r : ℚ_[r]) ^ k) =
          (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k := by simp
      have h1 : Ideal.Quotient.mk J ((r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k * w) =
          ((r : ℚ_[r]) ^ k) • Ideal.Quotient.mk J w := by
        rw [Algebra.smul_def]
        change Ideal.Quotient.mk J ((r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k * w) =
          Ideal.Quotient.mk J (algebraMap ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r])) ((r : ℚ_[r]) ^ k)) *
            Ideal.Quotient.mk J w
        rw [hr_alg, map_mul]
      rw [h1, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hrk, one_smul]
    rw [hw_eq]
    refine Submodule.smul_mem _ _ ?_
    rw [← b.sum_repr (Ideal.Quotient.mk I z), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hφ_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bQ_A : Module.Basis ι ℚ_[r] Q := Module.Basis.mk hφ_li (by rw [hφ_span])
  have hbQ_A_apply : ∀ i, bQ_A i = φ (b i) := fun i => by simp [bQ_A]
  have hφ_Tx : ∀ m : M, φ (TxM m) = TxQ (φ m) := by
    intro m
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective m
    change Ideal.Quotient.mk J (iotaO r A (OInt.x r A * z)) =
      Ideal.Quotient.mk J (CoordRing.x ℚ_[r] r (A : ℚ_[r])) * Ideal.Quotient.mk J (iotaO r A z)
    rw [map_mul (iotaO r A), iotaO_x, map_mul]
  have hchar_A : TxQ.charpoly = (tubeCharpoly r A I hI).map (algebraMap ℤ_[r] ℚ_[r]) := by
    rw [← LinearMap.charpoly_toMatrix TxQ bQ_A]
    unfold tubeCharpoly
    rw [LinearMap.charpoly_def, ← Matrix.charpoly_map]
    congr 1
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
    have hsum := congrArg φ (b.sum_repr (TxM (b j)))
    rw [map_sum, hφ_Tx] at hsum
    have hsum' : ∑ k : ι, (b.repr (TxM (b j)) k : ℚ_[r]) • bQ_A k = TxQ (bQ_A j) := by
      rw [hbQ_A_apply, ← hsum]
      refine Finset.sum_congr rfl fun k _ => by rw [hφ_smul, hbQ_A_apply]
    have hrepr := congrArg (fun v => bQ_A.repr v i) hsum'
    simp only [map_sum, map_smul, finsupp_sum_apply, Finsupp.smul_apply, smul_eq_mul,
      bQ_A.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hrepr
    exact hrepr.symm
  have hpoly_eq : (tubeCharpoly r A I hI).map (algebraMap ℤ_[r] ℚ_[r]) = c ^ 2 * u :=
    hchar_A.symm.trans hchar_B
  rw [hpoly_eq, hmul_conj]

/-- Gauss's lemma for monic divisors over `ℤ_[r]`: if `N ∈ ℤ_[r][X]` has unit leading coefficient
and `u ∈ ℚ_[r][X]` is monic dividing `N.map (algebraMap ℤ_[r] ℚ_[r])`, then `u` lifts to a monic
polynomial in `ℤ_[r][X]`. -/
theorem exists_monic_lift_of_dvd_unit_leadingCoeff {N : ℤ_[r][X]} (huN : IsUnit N.leadingCoeff)
    {u : ℚ_[r][X]} (hum : u.Monic) (hdvd : u ∣ N.map (algebraMap ℤ_[r] ℚ_[r])) :
    ∃ uZ : ℤ_[r][X], uZ.Monic ∧ uZ.map (algebraMap ℤ_[r] ℚ_[r]) = u := by
  let a : ℤ_[r] := (huN.unit⁻¹ : ℤ_[r]ˣ)
  set N₁ : ℤ_[r][X] := C a * N
  have hN₁m : N₁.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C]
    exact Units.inv_mul huN.unit
  have hdvd₁ : u ∣ N₁.map (algebraMap ℤ_[r] ℚ_[r]) := by
    simp only [N₁, Polynomial.map_mul, Polynomial.map_C]
    exact dvd_mul_of_dvd_right hdvd _
  obtain ⟨uZ, huZ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[r] hN₁m hdvd₁
  rw [hum.leadingCoeff, C_1, mul_one] at huZ
  have huZm : uZ.Monic := by
    rw [Polynomial.Monic]
    apply PadicInt.coe_inj.mp
    change (algebraMap ℤ_[r] ℚ_[r]) uZ.leadingCoeff = 1
    rw [← Polynomial.leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ_[r] ℚ_[r]),
      huZ, hum.leadingCoeff]
  exact ⟨uZ, huZm, huZ⟩

/-- The `g` Hensel lifts `liftY r A i t` on the residue discs `baseX r A i + r * t`. -/
theorem exists_liftY (A : ℤ) (i : Fin ((r - 1) / 2)) (t : ℤ_[r]) :
    ∃ y : ℤ_[r], y ^ 2 = (baseX r A i + (r : ℤ_[r]) * t) ^ r + (A : ℤ_[r]) ∧
      PadicInt.toZMod y = baseK r i := by
  have h2 : (2 : ZMod r) ≠ 0 := by
    obtain ⟨m, hm⟩ := (Fact.out : Odd r)
    have hlt : 2 < r := by have := hr.out.two_le; omega
    exact natCast_ne_zero' (by norm_num) hlt
  apply exists_padic_sqrt h2 _ _ (baseK_ne_zero r i)
  rw [map_add, map_pow, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
    baseX_toZMod, ZMod.pow_card, map_intCast]
  ring

noncomputable def liftY (A : ℤ) (i : Fin ((r - 1) / 2)) (t : ℤ_[r]) : ℤ_[r] :=
  (exists_liftY r A i t).choose

theorem liftY_sq (A : ℤ) (i : Fin ((r - 1) / 2)) (t : ℤ_[r]) :
    liftY r A i t ^ 2 = (baseX r A i + (r : ℤ_[r]) * t) ^ r + (A : ℤ_[r]) :=
  (exists_liftY r A i t).choose_spec.1

theorem liftY_toZMod (A : ℤ) (i : Fin ((r - 1) / 2)) (t : ℤ_[r]) :
    PadicInt.toZMod (liftY r A i t) = baseK r i :=
  (exists_liftY r A i t).choose_spec.2

theorem isUnit_liftY (A : ℤ) (i : Fin ((r - 1) / 2)) (t : ℤ_[r]) :
    IsUnit (liftY r A i t) :=
  (padic_isUnit_iff_toZMod _).mpr (by rw [liftY_toZMod]; exact baseK_ne_zero r i)

theorem liftY_unique (A : ℤ) (i : Fin ((r - 1) / 2)) (t y : ℤ_[r])
    (hsq : y ^ 2 = (baseX r A i + (r : ℤ_[r]) * t) ^ r + (A : ℤ_[r]))
    (hmod : PadicInt.toZMod y = baseK r i) :
    y = liftY r A i t := by
  have hdiff : (y - liftY r A i t) * (y + liftY r A i t) = 0 := by
    linear_combination hsq - liftY_sq r A i t
  have h2 : (2 : ZMod r) ≠ 0 := by
    obtain ⟨m, hm⟩ := (Fact.out : Odd r)
    have hlt : 2 < r := by have := hr.out.two_le; omega
    exact natCast_ne_zero' (by norm_num) hlt
  have hadd_ne : y + liftY r A i t ≠ 0 := by
    intro h0
    have hm := congrArg PadicInt.toZMod h0
    rw [map_add, hmod, liftY_toZMod, map_zero, ← two_mul] at hm
    exact mul_ne_zero h2 (baseK_ne_zero r i) hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hadd_ne)

theorem liftY_zero (A : ℤ) (i : Fin ((r - 1) / 2)) :
    liftY r A i 0 = baseY r A i :=
  (liftY_unique r A i 0 (baseY r A i) (by simpa using baseY_sq r A i) (baseY_toZMod r A i)).symm

/-- The `g`-parameter Hensel disc map `discPhi : (Fin g → ℤ_[r]) → J(ℚ_r)`. -/
noncomputable def discPhi (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (t : Fin ((r - 1) / 2) → ℤ_[r]) : J ℚ_[r] r (A : ℚ_[r]) :=
  ∑ i : Fin ((r - 1) / 2),
    (ofPoint (ℓ := r) (A := (A : ℚ_[r]))
        ((baseX r A i + (r : ℤ_[r]) * t i : ℤ_[r]) : ℚ_[r]) ((liftY r A i (t i) : ℤ_[r]) : ℚ_[r]) -
      ofPoint (ℓ := r) (A := (A : ℚ_[r]))
        ((baseX r A i : ℤ_[r]) : ℚ_[r]) ((baseY r A i : ℤ_[r]) : ℚ_[r]))

theorem discPhi_zero (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])] :
    discPhi r A 0 = 0 := by
  unfold discPhi
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [liftY_zero]

theorem discPhi_mem_K_tube (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (t : Fin ((r - 1) / 2) → ℤ_[r]) :
    discPhi r A t ∈ K_tube r h7 A hA := by
  unfold discPhi
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  set P := ptIdeal r A (baseX r A i + (r : ℤ_[r]) * t i) (liftY r A i (t i))
  set Q := basePtIdeal r A i
  have hP : IsTubeIdeal r A P := isTubeIdeal_ptIdeal (liftY_sq r A i (t i)) (isUnit_liftY r A i (t i))
  have hQ : IsTubeIdeal r A Q := isTubeIdeal_basePtIdeal r A i
  have hQi : IsTubeIdeal r A (tubeInv r A Q) := isTubeIdeal_tubeInv r A hQ
  have hmul : IsTubeIdeal r A (P * tubeInv r A Q) :=
    (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) P (tubeInv r A Q) hP hQi).1
  have htpP : tubePoly r A P hP = X - C (baseK r i) :=
    tubePoly_ptIdeal r A (liftY_sq r A i (t i)) (isUnit_liftY r A i (t i))
      (liftY_toZMod r A i (t i)) (by simp [baseX_toZMod])
  have htpQ : tubePoly r A Q hQ = X - C (baseK r i) := tubePoly_basePtIdeal r A i
  have hcls : tubeCls r A (P * tubeInv r A Q) =
      ofPoint (ℓ := r) (A := (A : ℚ_[r]))
        ((baseX r A i + (r : ℤ_[r]) * t i : ℤ_[r]) : ℚ_[r]) ((liftY r A i (t i) : ℤ_[r]) : ℚ_[r]) -
      ofPoint (ℓ := r) (A := (A : ℚ_[r]))
        ((baseX r A i : ℤ_[r]) : ℚ_[r]) ((baseY r A i : ℤ_[r]) : ℚ_[r]) := by
    rw [tubeCls_mul r A (map_iotaO_ne_bot r A hP) (map_iotaO_ne_bot r A hQi),
      eq_neg_of_add_eq_zero_right (tubeCls_add_tubeInv r A hQ), sub_eq_add_neg,
      tubeCls_ptIdeal]
    dsimp only [Q, basePtIdeal]
    rw [tubeCls_ptIdeal]
  refine ⟨P * tubeInv r A Q, hmul, ?_, hcls⟩
  rw [tubePoly_mul r A hP hQi hmul, htpP]
  -- `Q * tubeInv Q = (ofO χ_Q)` has `EvenLow`, and `tubePoly Q = X - C k_i`,
  -- so `tubePoly (P * tubeInv Q) = (X - C k_i) * tubePoly (tubeInv Q) = tubePoly (Q * tubeInv Q)`!
  have hmulQ : IsTubeIdeal r A (Q * tubeInv r A Q) :=
    (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) Q (tubeInv r A Q) hQ hQi).1
  have hsame : (X - C (baseK r i)) * tubePoly r A (tubeInv r A Q) hQi =
      tubePoly r A (Q * tubeInv r A Q) hmulQ := by
    rw [tubePoly_mul r A hQ hQi hmulQ, htpQ]
  rw [hsame]
  have heq := mul_tubeInv_eq_span_charpoly r h7 A hA hQ
  have hspan : Ideal.map (tubeParamHom r A) (Q * tubeInv r A Q) =
      Ideal.span {((tubeCharpoly r A Q hQ).map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r))} := by
    rw [heq, Ideal.map_span, Set.image_singleton, tubeParamHom_ofO]
  have hcm : (((tubeCharpoly r A Q hQ).map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r))).Monic :=
    ((tubeCharpoly_monic r A Q hQ).map PadicInt.toZMod).comp (monic_X_pow_sub_C _ two_ne_zero)
      (by rw [natDegree_X_pow_sub_C]; norm_num)
  rw [tubePoly_eq_of_monic_span r A hmulQ hcm hspan]
  exact EvenLow.comp_sq_sub_C _ _

/-- Product of `ptIdeal (x_i, y_i)` over pairwise distinct `x_i` maps under `iotaO` to the
Mumford ideal `(∏ (X - x_i), y - v)` whenever `v(x_i) = y_i` and `∏ (X - x_i) ∣ X^r + A - v^2`. -/
theorem map_prod_ptIdeal_eq_mumford (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (xs ys : ι → ℤ_[r])
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → xs i ≠ xs j)
    (v : ℚ_[r][X]) (hv : ∀ i ∈ s, v.eval (xs i : ℚ_[r]) = (ys i : ℚ_[r])) :
    Ideal.map (iotaO r A) (∏ i ∈ s, ptIdeal r A (xs i) (ys i)) =
      mumfordCoordIdeal r A (∏ i ∈ s, (X - C (xs i : ℚ_[r]))) v := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top]
    unfold mumfordCoordIdeal
    symm
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) (by simp)
  | insert a s ha ih =>
    have hdist_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → xs i ≠ xs j :=
      fun i hi j hj => hdist i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hv_s : ∀ i ∈ s, v.eval (xs i : ℚ_[r]) = (ys i : ℚ_[r]) :=
      fun i hi => hv i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih hdist_s hv_s, map_ptIdeal]
    -- `pointIdeal (xs a) (ys a) = mumfordCoordIdeal (X - C (xs a)) v` since `v(xs a) = ys a`
    have hpt_eq : pointIdeal (ℓ := r) (A := (A : ℚ_[r])) (xs a : ℚ_[r]) (ys a : ℚ_[r]) =
        mumfordCoordIdeal r A (X - C (xs a : ℚ_[r])) v := by
      have hdvd : (X - C (xs a : ℚ_[r])) ∣ (C (ys a : ℚ_[r]) - v) := by
        rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, hv a (Finset.mem_insert_self a s), sub_self]
      exact mumfordCoordIdeal_eq_of_dvd_sub r A hdvd
    rw [hpt_eq]
    -- Product of coprime Mumford ideals `(u₁, y - v) * (u₂, y - v) = (u₁ * u₂, y - v)`
    set u₁ : ℚ_[r][X] := X - C (xs a : ℚ_[r])
    set u₂ : ℚ_[r][X] := ∏ i ∈ s, (X - C (xs i : ℚ_[r]))
    have hcop : IsCoprime u₁ u₂ := by
      refine IsCoprime.prod_right fun i hi => ?_
      have hne : (xs a : ℚ_[r]) ≠ (xs i : ℚ_[r]) := fun h =>
        hdist a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun he => ha (he ▸ hi)) (PadicInt.coe_inj.mp h)
      refine ⟨C (((xs i : ℚ_[r]) - (xs a : ℚ_[r]))⁻¹),
        -C (((xs i : ℚ_[r]) - (xs a : ℚ_[r]))⁻¹), ?_⟩
      have hsub_ne : (xs i : ℚ_[r]) - (xs a : ℚ_[r]) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have h1 : C (((xs i : ℚ_[r]) - (xs a : ℚ_[r]))⁻¹) * (X - C (xs a : ℚ_[r])) +
          -C (((xs i : ℚ_[r]) - (xs a : ℚ_[r]))⁻¹) * (X - C (xs i : ℚ_[r])) =
          C ((((xs i : ℚ_[r]) - (xs a : ℚ_[r]))⁻¹) * ((xs i : ℚ_[r]) - (xs a : ℚ_[r]))) := by
        rw [map_mul, map_sub]; ring
      rw [h1, inv_mul_cancel₀ hsub_ne, C_1]
    obtain ⟨p₁, p₂, hp12⟩ := hcop
    refine le_antisymm ?_ ?_
    · rw [Ideal.mul_le]
      intro w₁ hw₁ w₂ hw₂
      unfold mumfordCoordIdeal at hw₁ hw₂ ⊢
      -- Both `u₁ * u₂` and `y - v` generate the RHS; every generator product lands in RHS
      have hle1 : mumfordCoordIdeal r A (u₁ * u₂) v ≤ mumfordCoordIdeal r A u₁ v := by
        unfold mumfordCoordIdeal
        rw [Ideal.span_le]
        rintro _ (rfl | rfl)
        · rw [SetLike.mem_coe, map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      -- Direct inclusion via `span_induction`
      refine Submodule.span_induction (p := fun w₁ _ => w₁ * w₂ ∈ Ideal.span
          {AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (u₁ * u₂),
            CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of _ v}) ?_ ?_ ?_ ?_ hw₁
      · rintro _ (rfl | rfl)
        · refine Submodule.span_induction (p := fun w₂ _ =>
              AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u₁ * w₂ ∈ _) ?_ ?_ ?_ ?_ hw₂
          · rintro _ (rfl | rfl)
            · rw [← map_mul]; exact Ideal.subset_span (Set.mem_insert _ _)
            · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          · simp
          · intro x y _ _ hx hy; rw [mul_add]; exact Ideal.add_mem _ hx hy
          · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · simp
      · intro x y _ _ hx hy; rw [add_mul]; exact Ideal.add_mem _ hx hy
      · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    · unfold mumfordCoordIdeal
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · rw [SetLike.mem_coe, map_mul]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _))
      · rw [SetLike.mem_coe]
        set yv := CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v
        have h1 : ofK r A p₁ * ofK r A u₁ * yv + ofK r A p₂ * ofK r A u₂ * yv = yv := by
          have : ofK r A p₁ * ofK r A u₁ + ofK r A p₂ * ofK r A u₂ = 1 := by
            rw [← map_mul, ← map_mul, ← map_add, hp12, map_one]
          calc _ = (ofK r A p₁ * ofK r A u₁ + ofK r A p₂ * ofK r A u₂) * yv := by ring
            _ = yv := by rw [this, one_mul]
        change yv ∈ _
        rw [← h1]
        refine Ideal.add_mem _ ?_ ?_
        · have heq : ofK r A p₁ * ofK r A u₁ * yv = (ofK r A p₁ * ofK r A u₁) * yv := rfl
          rw [heq]
          exact Ideal.mul_mem_mul
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        · have heq : ofK r A p₂ * ofK r A u₂ * yv = yv * (ofK r A p₂ * ofK r A u₂) := by ring
          rw [heq]
          exact Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))

/-- **Even-Polynomial Rigidity Theorem (`K_tube ⊆ discPhi(ℤ_r^g)`):**
For every `D ∈ K_tube r h7 A hA`, there exists `t : Fin g → ℤ_[r]` such that `D = discPhi r A t`. -/
theorem exists_discPhi_of_mem_K_tube (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] {D : J ℚ_[r] r (A : ℚ_[r])}
    (hD : D ∈ K_tube r h7 A hA) :
    ∃ t : Fin ((r - 1) / 2) → ℤ_[r], D = discPhi r A t := by
  set g := (r - 1) / 2
  have hrg : 2 * g + 1 = r := by obtain ⟨k, hk⟩ := (Fact.out : Odd r); omega
  obtain ⟨I, hI, hI_even, rfl⟩ := hD
  -- Step 1: Basepoint product ideal `I₀ = ∏ i, basePtIdeal r A i` and its Mumford polynomial `u₀`
  set I₀ : Ideal (OInt r A) := ∏ i : Fin g, basePtIdeal r A i
  have hI₀ : IsTubeIdeal r A I₀ :=
    isTubeIdeal_finset_prod r h7 A hA Finset.univ _ (fun i _ => isTubeIdeal_basePtIdeal r A i)
  have hII₀ : IsTubeIdeal r A (I * I₀) :=
    (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) I I₀ hI hI₀).1
  have htp_I₀ : tubePoly r A I₀ hI₀ = ∏ i : Fin g, (X - C (baseK r i)) := by
    rw [tubePoly_finset_prod r h7 A hA Finset.univ _ (fun i => isTubeIdeal_basePtIdeal r A i)]
    refine Finset.prod_congr rfl fun i _ => tubePoly_basePtIdeal r A i
  -- Step 2: Reduced Mumford ideal `(u, y - v)` for `tubeCls (I * I₀)`
  obtain ⟨u, v, hum, hu_deg, hudvd, hcls_M⟩ := exists_reduced_mumford r A (tubeCls r A (I * I₀))
  set JM := mumfordCoordIdeal r A u v
  set JM_conj := mumfordCoordIdeal r A u (-v)
  have hJM_ne : JM ≠ ⊥ := mumfordCoordIdeal_ne_bot r A u v
  have hJMc_ne : JM_conj ≠ ⊥ := mumfordCoordIdeal_ne_bot r A u (-v)
  have hJM_mul : JM * JM_conj = Ideal.span {ofK r A u} := by
    obtain ⟨h, hh⟩ := hudvd
    exact mumfordCoordIdeal_mul_conj r A (by rw [mul_comm]; exact hh)
  -- `Ideal.map iotaO (I * I₀) * JM_conj` is principal in `CoordRing ℚ_[r]`!
  have hprod_cls : coordCls r A (Ideal.map (iotaO r A) (I * I₀) * JM_conj) = 0 := by
    rw [coordCls_mul r A (map_iotaO_ne_bot r A hII₀) hJMc_ne, ← tubeCls_eq_coordCls_map, hcls_M,
      ← coordCls_mul r A hJM_ne hJMc_ne, hJM_mul, coordCls_span_singleton]
  have hprod_ne : Ideal.map (iotaO r A) (I * I₀) * JM_conj ≠ ⊥ :=
    mul_ne_zero (map_iotaO_ne_bot r A hII₀) hJMc_ne
  have hprinc : Submodule.IsPrincipal (Ideal.map (iotaO r A) (I * I₀) * JM_conj) := by
    have hmk1 : ClassGroup.mk0 ⟨Ideal.map (iotaO r A) (I * I₀) * JM_conj,
        mem_nonZeroDivisors_of_ne_zero hprod_ne⟩ = 1 := by
      unfold coordCls at hprod_cls
      rw [dite_eq_left hprod_ne] at hprod_cls
      exact Additive.ofMul.injective hprod_cls
    exact (ClassGroup.mk0_eq_one_iff _).mp hmk1
  obtain ⟨α₀, hα₀⟩ := hprinc
  have hα₀_ne : α₀ ≠ 0 := fun h0 => hprod_ne (by rw [hα₀, h0, Ideal.span_singleton_eq_bot])
  -- Scale `α₀` by a power of `r` to get `α ∈ OInt r A` with `¬ (r : OInt r A) ∣ α`
  obtain ⟨k₀, α₁, hα₁_eq⟩ := exists_pow_mul_iotaO r A α₀
  have hα₁_ne : α₁ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hα₁_eq
    have hrk : ((r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₀) ≠ 0 := by
      have : (r : CoordRing ℚ_[r] r (A : ℚ_[r])) = algebraMap ℚ_[r] _ (r : ℚ_[r]) := by simp
      rw [this, ← map_pow]
      exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
        (pow_ne_zero k₀ (Nat.cast_ne_zero.mpr hr.out.ne_zero))
    exact hα₀_ne ((mul_eq_zero.mp hα₁_eq.symm).resolve_left hrk)
  obtain ⟨k₁, α, hα_eq, hα_notdvd⟩ := LogCM2.exists_pow_mul_not_dvd r A hα₁_ne
  have hα_span : Ideal.span {iotaO r A α} = Ideal.map (iotaO r A) (I * I₀) * JM_conj := by
    have hspan_eq : Ideal.span {iotaO r A α} = Ideal.span {α₀} := by
      have h1 : iotaO r A α₁ = (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₁ * iotaO r A α := by
        rw [hα_eq, map_mul (iotaO r A), map_pow (iotaO r A), map_natCast (iotaO r A)]
      have h2 : (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₀ * α₀ =
          (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₁ * iotaO r A α := hα₁_eq.symm.trans h1
      have hu0 : IsUnit ((r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₀) :=
        (LogCM2.isUnit_natCast_coordRing r A).pow k₀
      have hu1 : IsUnit ((r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₁) :=
        (LogCM2.isUnit_natCast_coordRing r A).pow k₁
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        obtain ⟨inv1, hinv1⟩ := hu1.exists_left_inv
        refine ⟨inv1 * (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₀, ?_⟩
        calc iotaO r A α = inv1 * ((r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₁ * iotaO r A α) := by
              rw [← mul_assoc, hinv1, one_mul]
          _ = inv1 * ((r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₀ * α₀) := by rw [← h2]
          _ = α₀ * (inv1 * (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₀) := by ring
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        obtain ⟨inv0, hinv0⟩ := hu0.exists_left_inv
        refine ⟨inv0 * (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₁, ?_⟩
        calc α₀ = inv0 * ((r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₀ * α₀) := by
              rw [← mul_assoc, hinv0, one_mul]
          _ = inv0 * ((r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₁ * iotaO r A α) := by rw [h2]
          _ = iotaO r A α * (inv0 * (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ k₁) := by ring
    exact hspan_eq.trans hα₀.symm
  -- Step 3: Norm of `α`: `α = ofO pα + ofO qα * y`, `Nα = pα^2 - qα^2 * (X^r + A) ∈ ℤ_[r][X]`
  obtain ⟨pα, qα, hα_rep⟩ := OInt.exists_rep r A α
  set Nα : ℤ_[r][X] := pα ^ 2 - qα ^ 2 * (X ^ r + C (A : ℤ_[r]))
  have hNα_span : Ideal.span {ofK r A (Nα.map (algebraMap ℤ_[r] ℚ_[r]))} =
      Ideal.span {ofK r A ((tubeCharpoly r A (I * I₀) hII₀).map (algebraMap ℤ_[r] ℚ_[r]) * u)} := by
    have hnorm_iota : iotaO r A α * conj (iotaO r A α) =
        ofK r A (Nα.map (algebraMap ℤ_[r] ℚ_[r])) := by
      rw [hα_rep, map_add (iotaO r A), map_mul (iotaO r A)]
      change (iotaO r A (ofO r A pα) + iotaO r A (ofO r A qα) * iotaO r A (OInt.y r A)) *
        conj (iotaO r A (ofO r A pα) + iotaO r A (ofO r A qα) * iotaO r A (OInt.y r A)) = _
      rw [iotaO_ofO, iotaO_ofO, iotaO_y]
      have hc : conj (ofK r A (pα.map (algebraMap ℤ_[r] ℚ_[r])) +
          ofK r A (qα.map (algebraMap ℤ_[r] ℚ_[r])) * CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
          ofK r A (pα.map (algebraMap ℤ_[r] ℚ_[r])) -
          ofK r A (qα.map (algebraMap ℤ_[r] ℚ_[r])) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) :=
        conj_rep _ _
      rw [hc]
      have hm : (ofK r A (pα.map (algebraMap ℤ_[r] ℚ_[r])) +
          ofK r A (qα.map (algebraMap ℤ_[r] ℚ_[r])) * CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
          (ofK r A (pα.map (algebraMap ℤ_[r] ℚ_[r])) -
          ofK r A (qα.map (algebraMap ℤ_[r] ℚ_[r])) * CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
          ofK r A ((pα.map (algebraMap ℤ_[r] ℚ_[r])) ^ 2 -
            (qα.map (algebraMap ℤ_[r] ℚ_[r])) ^ 2 * (X ^ r + C (A : ℚ_[r]))) :=
        rep_mul_conj _ _
      rw [hm]
      congr 1
      simp only [Nα, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_intCast, map_intCast]
    have hmul_c : Ideal.span {iotaO r A α} *
        (Ideal.span {iotaO r A α}).map (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom =
        Ideal.span {ofK r A (Nα.map (algebraMap ℤ_[r] ℚ_[r]))} := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
      exact congrArg (fun x => Ideal.span {x}) hnorm_iota
    have hJM_c : JM_conj.map (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom = JM := by
      dsimp only [JM_conj, JM]
      rw [LogCM3.mumfordCoordIdeal_map_conj, neg_neg]
    rw [← hmul_c, hα_span,
      Ideal.map_mul (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom
        (Ideal.map (iotaO r A) (I * I₀)) JM_conj, hJM_c]
    calc (Ideal.map (iotaO r A) (I * I₀) * JM_conj) *
          ((Ideal.map (iotaO r A) (I * I₀)).map (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom * JM)
      _ = (Ideal.map (iotaO r A) (I * I₀) *
            (Ideal.map (iotaO r A) (I * I₀)).map (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom) *
          (JM * JM_conj) := by ring
      _ = Ideal.span {ofK r A ((tubeCharpoly r A (I * I₀) hII₀).map (algebraMap ℤ_[r] ℚ_[r]))} *
          Ideal.span {ofK r A u} := by rw [ideal_mul_conj_eq_tubeCharpoly r A hII₀, hJM_mul]
      _ = _ := by rw [Ideal.span_singleton_mul_span_singleton, map_mul]
  have hχ_m : ((tubeCharpoly r A (I * I₀) hII₀).map (algebraMap ℤ_[r] ℚ_[r]) * u).Monic :=
    ((tubeCharpoly_monic r A (I * I₀) hII₀).map _).mul hum
  obtain ⟨cN, hcN_ne, hNα_eq⟩ := ofK_span_eq_ofK_span r A hχ_m.ne_zero hNα_span
  have hNα_deg : Nα.natDegree = (tubeCharpoly r A (I * I₀) hII₀).natDegree + u.natDegree := by
    have h1 : (Nα.map (algebraMap ℤ_[r] ℚ_[r])).natDegree = Nα.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ_[r] ℚ_[r]) Nα
    rw [← h1, hNα_eq, natDegree_C_mul hcN_ne,
      ((tubeCharpoly_monic r A (I * I₀) hII₀).map _).natDegree_mul hum,
      (tubeCharpoly_monic r A (I * I₀) hII₀).natDegree_map]
  -- Step 4: `α ∈ I * I₀` in `OInt r A` ⇒ `tubePoly I * tubePoly I₀ ∣ tubeParamHom α`
  have hα_mem_II₀ : α ∈ I * I₀ := by
    rw [← comap_map_iotaO_of_isTubeIdeal r A hII₀, Ideal.mem_comap]
    have hmem : iotaO r A α ∈ Ideal.map (iotaO r A) (I * I₀) * JM_conj := by
      rw [← hα_span]; exact Ideal.subset_span rfl
    exact Ideal.mul_le_right hmem |> fun _ => Ideal.mul_le_left hmem
  have hα_bar_ne : tubeParamHom r A α ≠ 0 := by
    intro h0
    have hker : α ∈ RingHom.ker (tubeParamHom r A) := h0
    rw [ker_tubeParamHom r A, Ideal.mem_span_singleton] at hker
    exact hα_notdvd hker
  have hdvd_bar : tubePoly r A I hI * tubePoly r A I₀ hI₀ ∣ tubeParamHom r A α := by
    rw [← tubePoly_mul r A hI hI₀ hII₀]
    exact tubePoly_dvd_of_mem r A hII₀ hα_mem_II₀
  obtain ⟨qbar, hqbar⟩ := hdvd_bar
  have hqbar_ne : qbar ≠ 0 := fun h0 => hα_bar_ne (by rw [hqbar, h0, mul_zero])
  -- Relate `Nα.map toZMod` to `tubeParamHom α * (tubeParamHom α).comp (-X)`!
  have hNα_bar_comp : (Nα.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) =
      tubeParamHom r A α * (tubeParamHom r A α).comp (-X) := by
    have hα_bar : tubeParamHom r A α =
        (pα.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) +
        (qα.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) * X ^ r := by
      rw [hα_rep, map_add (tubeParamHom r A), map_mul (tubeParamHom r A)]
      change tubeParamHom r A (ofO r A pα) + tubeParamHom r A (ofO r A qα) * tubeParamHom r A (OInt.y r A) = _
      rw [tubeParamHom_ofO, tubeParamHom_ofO, tubeParamHom_y]
    have hα_bar_neg : (tubeParamHom r A α).comp (-X) =
        (pα.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) -
        (qα.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) * X ^ r := by
      rw [hα_bar, add_comp, mul_comp, comp_assoc, comp_assoc, sub_comp, pow_comp, X_comp, C_comp,
        neg_sq, pow_comp, X_comp, Odd.neg_pow (Fact.out : Odd r)]
      ring
    rw [hα_bar_neg, hα_bar]
    have hXr : ((X ^ 2 - C (A : ZMod r)) ^ r + C (A : ZMod r) : (ZMod r)[X]) = (X ^ r) ^ 2 := by
      have h1 := add_pow_char (X ^ 2 : (ZMod r)[X]) (-C (A : ZMod r)) r
      rw [Odd.neg_pow (Fact.out : Odd r), ← C_pow, ZMod.pow_card] at h1
      have h2 : (X ^ 2 - C (A : ZMod r) : (ZMod r)[X]) ^ r = (X ^ 2) ^ r - C (A : ZMod r) := by
        simpa [sub_eq_add_neg] using h1
      rw [h2, ← pow_mul, mul_comm 2 r, pow_mul]
      ring
    have hNα_map : Nα.map PadicInt.toZMod =
        (pα.map PadicInt.toZMod) ^ 2 -
        (qα.map PadicInt.toZMod) ^ 2 * (X ^ r + C (A : ZMod r)) := by
      dsimp only [Nα]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        map_intCast]
    rw [hNα_map, sub_comp, pow_comp, mul_comp, pow_comp, add_comp, pow_comp, X_comp, C_comp, hXr]
    ring
  have hα_bar_neg_ne : (tubeParamHom r A α).comp (-X) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : (ZMod r)[X] => p.comp (-X)) h0
    rw [zero_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X] at h1
    exact hα_bar_ne h1
  have hdeg_comp_neg : ((tubeParamHom r A α).comp (-X)).natDegree = (tubeParamHom r A α).natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have hNα_bar_ne : Nα.map PadicInt.toZMod ≠ 0 := fun h0 => by
    rw [h0, zero_comp] at hNα_bar_comp
    exact mul_ne_zero hα_bar_ne hα_bar_neg_ne hNα_bar_comp.symm
  have hdeg_α_bar_eq : (tubeParamHom r A α).natDegree = (Nα.map PadicInt.toZMod).natDegree := by
    have hd := congrArg natDegree hNα_bar_comp
    rw [natDegree_comp, natDegree_X_pow_sub_C, natDegree_mul hα_bar_ne hα_bar_neg_ne,
      hdeg_comp_neg] at hd
    omega
  -- Degree bound: `deg(tubeParamHom α) ≤ d_{I*I₀} + deg u = deg(tubePoly I) + g + deg u`
  have hd_II₀ : (tubeCharpoly r A (I * I₀) hII₀).natDegree =
      (tubePoly r A I hI).natDegree + g := by
    rw [← tubePoly_natDegree r A (I * I₀) hII₀, tubePoly_mul r A hI hI₀ hII₀,
      (tubePoly_monic r A I hI).natDegree_mul (tubePoly_monic r A I₀ hI₀), htp_I₀]
    congr 1
    have hprod_m : ∀ s : Finset (Fin g),
        (∏ i ∈ s, (X - C (baseK r i))).Monic ∧ (∏ i ∈ s, (X - C (baseK r i))).natDegree = s.card := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        exact ⟨(monic_X_sub_C _).mul ih.1, by
          rw [(monic_X_sub_C _).natDegree_mul ih.1, natDegree_X_sub_C, ih.2]; omega⟩
    exact (hprod_m Finset.univ).2.trans (by simp [g])
  have hdeg_α_le : (tubeParamHom r A α).natDegree ≤
      (tubePoly r A I hI).natDegree + g + u.natDegree := by
    rw [hdeg_α_bar_eq]
    calc (Nα.map PadicInt.toZMod).natDegree ≤ Nα.natDegree := natDegree_map_le
      _ = (tubeCharpoly r A (I * I₀) hII₀).natDegree + u.natDegree := hNα_deg
      _ = (tubePoly r A I hI).natDegree + g + u.natDegree := by rw [hd_II₀]
  -- Step 5: `P := tubePoly I₀ * qbar` has `deg P ≤ 2g < r` and `EvenLow r P`, hence `P(-X) = P`!
  set P : (ZMod r)[X] := tubePoly r A I₀ hI₀ * qbar
  have hP_ne : P ≠ 0 := mul_ne_zero (tubePoly_monic r A I₀ hI₀).ne_zero hqbar_ne
  have hP_eq : tubeParamHom r A α = tubePoly r A I hI * P := by
    dsimp only [P]; rw [hqbar, mul_assoc]
  have hP_deg : P.natDegree ≤ g + u.natDegree := by
    have hd := congrArg natDegree hP_eq
    rw [natDegree_mul (tubePoly_monic r A I hI).ne_zero hP_ne] at hd
    omega
  have hP_evenLow : EvenLow r P :=
    EvenLow.of_mul (tubePoly_eval_zero_ne r A I hI) hI_even (hP_eq ▸ evenLow_tubeParamHom r A α)
  -- Since `P.natDegree ≤ 2g < r`, `EvenLow r P` implies `P.comp (-X) = P`!
  have hP_even : P.comp (-X) = P := by
    ext k
    have hck : ∀ f : (ZMod r)[X], (f.comp (-X)).coeff k = (-1 : ZMod r) ^ k * f.coeff k := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ => rw [add_comp, coeff_add, coeff_add, ih₁, ih₂, mul_add]
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
          show (-X : (ZMod r)[X]) ^ n = C ((-1 : ZMod r) ^ n) * X ^ n by
            rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow],
          ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
        split_ifs with h
        · subst h; ring
        · ring
    rw [hck P]
    rcases Nat.even_or_odd k with hk | hk
    · rw [Even.neg_one_pow hk, one_mul]
    · by_cases hlt : k < r
      · rw [hP_evenLow k hlt hk, mul_zero]
      · have hgt : P.natDegree < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  -- Every `baseK r i` and `-baseK r i` is a root of `P`, so `∏ (X^2 - (baseK r i)^2) ∣ P`!
  set u₀bar : (ZMod r)[X] := ∏ i : Fin g, (X - C (baseK r i ^ 2 - (A : ZMod r)))
  have hu₀bar_comp : u₀bar.comp (X ^ 2 - C (A : ZMod r)) =
      (∏ i : Fin g, (X - C (baseK r i))) * (∏ i : Fin g, (X + C (baseK r i))) := by
    simp only [u₀bar, Polynomial.prod_comp, sub_comp, X_comp, C_comp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_pow]; ring
  have hpos_dvd_qbar : (∏ i : Fin g, (X + C (baseK r i))) ∣ qbar := by
    -- Show each `X + C (baseK r i)` divides `qbar`, and they are pairwise coprime!
    have hcop_all : ∀ s : Finset (Fin g), (∏ i ∈ s, (X + C (baseK r i))) ∣ qbar := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hroot_P : P.eval (-baseK r a) = 0 := by
          have h1 : P.eval (baseK r a) = 0 := by
            dsimp only [P]; rw [htp_I₀, eval_mul, eval_prod]
            have : ∏ i : Fin g, (X - C (baseK r i)).eval (baseK r a) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
            rw [this, zero_mul]
          have h2 := congrArg (eval (baseK r a)) hP_even
          rw [eval_comp, eval_neg, eval_X] at h2
          exact h2.trans h1
        have hroot_qbar : qbar.eval (-baseK r a) = 0 := by
          dsimp only [P] at hroot_P
          rw [htp_I₀, eval_mul, eval_prod] at hroot_P
          have hne : ∏ i : Fin g, (X - C (baseK r i)).eval (-baseK r a) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
            simp only [eval_sub, eval_X, eval_C]
            intro h0
            have hsum : baseK r a + baseK r i = 0 := by linear_combination -h0
            have hcast : baseK r a + baseK r i =
                ((((a : ℕ) + 1 + ((i : ℕ) + 1)) : ℕ) : ZMod r) := by unfold baseK; push_cast; ring
            rw [hcast, ZMod.natCast_eq_zero_iff] at hsum
            have hlt : (a : ℕ) + 1 + ((i : ℕ) + 1) < r := by
              have := a.isLt; have := i.isLt; omega
            exact absurd (Nat.le_of_dvd (by omega) hsum) (by omega)
          exact (mul_eq_zero.mp hroot_P).resolve_left hne
        have ha_dvd : (X + C (baseK r a)) ∣ qbar := by
          rw [show (X + C (baseK r a) : (ZMod r)[X]) = X - C (-baseK r a) by rw [map_neg]; ring,
            dvd_iff_isRoot]
          exact hroot_qbar
        have hcop_s : IsCoprime (X + C (baseK r a)) (∏ i ∈ s, (X + C (baseK r i))) := by
          refine IsCoprime.prod_right fun i hi => ?_
          have hne : baseK r a ≠ baseK r i := fun h => by
            have := baseK_sq_injective r (show baseK r a ^ 2 = baseK r i ^ 2 by rw [h])
            exact ha (this ▸ hi)
          refine ⟨C ((baseK r a - baseK r i)⁻¹), -C ((baseK r a - baseK r i)⁻¹), ?_⟩
          have hsub_ne : baseK r a - baseK r i ≠ 0 := sub_ne_zero.mpr hne
          have h1 : C ((baseK r a - baseK r i)⁻¹) * (X + C (baseK r a)) +
              -C ((baseK r a - baseK r i)⁻¹) * (X + C (baseK r i)) =
              C ((baseK r a - baseK r i)⁻¹ * (baseK r a - baseK r i)) := by
            rw [map_mul, map_sub]; ring
          rw [h1, inv_mul_cancel₀ hsub_ne, C_1]
        exact hcop_s.mul_dvd ha_dvd ih
    exact hcop_all Finset.univ
  obtain ⟨c₀poly, hc₀poly⟩ := hpos_dvd_qbar
  have hc₀_ne : c₀poly ≠ 0 := fun h0 => hqbar_ne (by rw [hc₀poly, h0, mul_zero])
  have hprod_pos_prop : (∏ i : Fin g, (X + C (baseK r i))).Monic ∧
      (∏ i : Fin g, (X + C (baseK r i))).natDegree = g := by
    have haux : ∀ s : Finset (Fin g),
        (∏ i ∈ s, (X + C (baseK r i))).Monic ∧ (∏ i ∈ s, (X + C (baseK r i))).natDegree = s.card := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have hm1 : (X + C (baseK r a)).Monic := monic_X_add_C _
        exact ⟨hm1.mul ih.1, by rw [hm1.natDegree_mul ih.1, natDegree_X_add_C, ih.2]; omega⟩
    simpa using haux Finset.univ
  have hprod_neg_prop : (∏ i : Fin g, (X - C (baseK r i))).Monic ∧
      (∏ i : Fin g, (X - C (baseK r i))).natDegree = g := by
    have haux : ∀ s : Finset (Fin g),
        (∏ i ∈ s, (X - C (baseK r i))).Monic ∧ (∏ i ∈ s, (X - C (baseK r i))).natDegree = s.card := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        exact ⟨(monic_X_sub_C _).mul ih.1, by
          rw [(monic_X_sub_C _).natDegree_mul ih.1, natDegree_X_sub_C, ih.2]; omega⟩
    simpa using haux Finset.univ
  -- Compare degrees: `g + c₀poly.natDegree = qbar.natDegree ≤ u.natDegree ≤ g`!
  have hqbar_deg : qbar.natDegree = g + c₀poly.natDegree := by
    rw [hc₀poly, natDegree_mul hprod_pos_prop.1.ne_zero hc₀_ne, hprod_pos_prop.2]
  have hP_deg_eq : P.natDegree = g + qbar.natDegree := by
    dsimp only [P]
    rw [htp_I₀, natDegree_mul hprod_neg_prop.1.ne_zero hqbar_ne, hprod_neg_prop.2]
  have hu_deg_eq : u.natDegree = g := by omega
  have hc₀_deg0 : c₀poly.natDegree = 0 := by omega
  set c₀ : ZMod r := c₀poly.coeff 0
  have hc₀_eq_C : c₀poly = C c₀ := eq_C_of_natDegree_eq_zero hc₀_deg0
  have hc₀_val_ne : c₀ ≠ 0 := fun h0 => hc₀_ne (by rw [hc₀_eq_C, h0, C_0])
  -- Step 6: `deg(Nα.map toZMod) = deg Nα` ⇒ `IsUnit Nα.leadingCoeff` ⇒ `u` lifts to monic `uZ ∈ ℤ_[r][X]`!
  have hNα_bar_deg_eq : (Nα.map PadicInt.toZMod).natDegree = Nα.natDegree := by
    have h1 : (tubeParamHom r A α).natDegree = (tubePoly r A I hI).natDegree + 2 * g := by
      rw [hP_eq, natDegree_mul (tubePoly_monic r A I hI).ne_zero hP_ne, hP_deg_eq, hqbar_deg,
        hc₀_deg0]
      omega
    rw [← hdeg_α_bar_eq, h1, hNα_deg, hd_II₀, hu_deg_eq]
    omega
  have hNα_unit_lc : IsUnit Nα.leadingCoeff := by
    rw [padic_isUnit_iff_toZMod]
    intro h0
    have hlt : (Nα.map PadicInt.toZMod).natDegree < Nα.natDegree := by
      refine lt_of_le_of_ne natDegree_map_le fun heq => ?_
      have hlc_zero : (Nα.map PadicInt.toZMod).leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_map, ← Polynomial.leadingCoeff, h0]
      exact leadingCoeff_ne_zero.mpr hNα_bar_ne hlc_zero
    omega
  have hu_dvd_Nα : u ∣ Nα.map (algebraMap ℤ_[r] ℚ_[r]) :=
    ⟨C cN * (tubeCharpoly r A (I * I₀) hII₀).map (algebraMap ℤ_[r] ℚ_[r]), by
      rw [hNα_eq]; ring⟩
  obtain ⟨uZ, huZm, huZ_map⟩ := exists_monic_lift_of_dvd_unit_leadingCoeff r hNα_unit_lc hum hu_dvd_Nα
  -- Also `cN` is the leading coeff of `Nα` (in `ℤ_[r]ˣ`!)
  have hcN_eq : cN = (Nα.leadingCoeff : ℚ_[r]) := by
    have hlc := congrArg Polynomial.leadingCoeff hNα_eq
    rw [Polynomial.leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ_[r] ℚ_[r]),
      leadingCoeff_mul, leadingCoeff_C, hχ_m.leadingCoeff, mul_one] at hlc
    exact hlc.symm
  -- Step 7: Show `uZ.map toZMod = u₀bar` by reducing `Nα = C Nα.leadingCoeff * χ_{I*I₀} * uZ` mod `r`!
  have hNα_Z : Nα = C Nα.leadingCoeff * (tubeCharpoly r A (I * I₀) hII₀ * uZ) := by
    apply Polynomial.map_injective (algebraMap ℤ_[r] ℚ_[r]) (FaithfulSMul.algebraMap_injective ℤ_[r] ℚ_[r])
    rw [hNα_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, huZ_map, hcN_eq]
    rfl
  have huZ_bar_eq : uZ.map PadicInt.toZMod = u₀bar := by
    have hcomp_eq := congrArg (fun f : (ZMod r)[X] => f.comp (X ^ 2 - C (A : ZMod r)))
      (congrArg (Polynomial.map PadicInt.toZMod) hNα_Z)
    simp only [Polynomial.map_mul, Polynomial.map_C, mul_comp, C_comp] at hcomp_eq
    rw [hNα_bar_comp, tubePoly_charpoly_comp r A (I * I₀) hII₀] at hcomp_eq
    -- Compare both sides:
    -- LHS = `tubeParamHom α * (tubeParamHom α).comp (-X)`
    --     = `(tubePoly I * (∏ (X - k_i)) * (∏ (X + k_i)) * C c₀) * ((tubePoly I).comp (-X) * ...)`
    have hprod_symm : (u₀bar.comp (X ^ 2 - C (A : ZMod r))).comp (-X) =
        u₀bar.comp (X ^ 2 - C (A : ZMod r)) := by
      rw [comp_assoc, sub_comp, pow_comp, X_comp, C_comp, neg_sq]
    have hα_form : tubeParamHom r A α =
        C c₀ * tubePoly r A I hI * u₀bar.comp (X ^ 2 - C (A : ZMod r)) := by
      rw [hP_eq, hu₀bar_comp]
      dsimp only [P]
      rw [htp_I₀, hc₀poly, hc₀_eq_C]
      ring
    have hα_neg_form : (tubeParamHom r A α).comp (-X) =
        C c₀ * (tubePoly r A I hI).comp (-X) * u₀bar.comp (X ^ 2 - C (A : ZMod r)) := by
      rw [hα_form, mul_comp, mul_comp, C_comp, hprod_symm]
    have hII₀_neg : (tubePoly r A (I * I₀) hII₀).comp (-X) =
        C ((-1 : ZMod r) ^ g) * (tubePoly r A I hI).comp (-X) * ∏ i : Fin g, (X + C (baseK r i)) := by
      rw [tubePoly_mul r A hI hI₀ hII₀, mul_comp, htp_I₀, Polynomial.prod_comp]
      have hneg_prod : ∏ i : Fin g, (X - C (baseK r i)).comp (-X) =
          C ((-1 : ZMod r) ^ g) * ∏ i : Fin g, (X + C (baseK r i)) := by
        have haux : ∀ s : Finset (Fin g),
            ∏ i ∈ s, (X - C (baseK r i)).comp (-X) =
              C ((-1 : ZMod r) ^ s.card) * ∏ i ∈ s, (X + C (baseK r i)) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
              ih, sub_comp, X_comp, C_comp, pow_succ, map_mul]
            have h1 : (-X - C (baseK r a) : (ZMod r)[X]) = C (-1 : ZMod r) * (X + C (baseK r a)) := by
              rw [map_neg, map_one]; ring
            rw [h1]; ring
        simpa using haux Finset.univ
      rw [hneg_prod]; ring
    have hII₀_form : tubePoly r A (I * I₀) hII₀ * (tubePoly r A (I * I₀) hII₀).comp (-X) =
        C ((-1 : ZMod r) ^ g) * tubePoly r A I hI * (tubePoly r A I hI).comp (-X) *
          u₀bar.comp (X ^ 2 - C (A : ZMod r)) := by
      rw [hII₀_neg, tubePoly_mul r A hI hI₀ hII₀, htp_I₀, hu₀bar_comp]
      ring
    -- Cancel common nonzero factor `tubePoly I * (tubePoly I).comp (-X) * u₀bar.comp (X^2 - C A)`!
    set common : (ZMod r)[X] :=
      tubePoly r A I hI * (tubePoly r A I hI).comp (-X) * u₀bar.comp (X ^ 2 - C (A : ZMod r))
    have hI_neg_ne : (tubePoly r A I hI).comp (-X) ≠ 0 := fun h0 => by
      have h1 := congrArg (fun f : (ZMod r)[X] => f.comp (-X)) h0
      rw [zero_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X] at h1
      exact (tubePoly_monic r A I hI).ne_zero h1
    have hu₀bar_comp_m : (u₀bar.comp (X ^ 2 - C (A : ZMod r))).Monic := by
      rw [hu₀bar_comp]; exact hprod_neg_prop.1.mul hprod_pos_prop.1
    have hcommon_ne : common ≠ 0 :=
      mul_ne_zero (mul_ne_zero (tubePoly_monic r A I hI).ne_zero hI_neg_ne) hu₀bar_comp_m.ne_zero
    have hlhs : tubeParamHom r A α * (tubeParamHom r A α).comp (-X) =
        common * (C (c₀ ^ 2) * u₀bar.comp (X ^ 2 - C (A : ZMod r))) := by
      rw [hα_neg_form, hα_form, map_pow]; dsimp only [common]; ring
    set sgn : ZMod r :=
      PadicInt.toZMod Nα.leadingCoeff * (-1 : ZMod r) ^ (tubePoly r A (I * I₀) hII₀).natDegree *
        (-1 : ZMod r) ^ g
    have hrhs : C (PadicInt.toZMod Nα.leadingCoeff) *
        (C ((-1 : ZMod r) ^ (tubePoly r A (I * I₀) hII₀).natDegree) *
          tubePoly r A (I * I₀) hII₀ * (tubePoly r A (I * I₀) hII₀).comp (-X) *
          (uZ.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r))) =
        common * (C sgn * (uZ.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r))) := by
      have hassoc : C ((-1 : ZMod r) ^ (tubePoly r A (I * I₀) hII₀).natDegree) *
          tubePoly r A (I * I₀) hII₀ * (tubePoly r A (I * I₀) hII₀).comp (-X) =
          C ((-1 : ZMod r) ^ (tubePoly r A (I * I₀) hII₀).natDegree) *
          (tubePoly r A (I * I₀) hII₀ * (tubePoly r A (I * I₀) hII₀).comp (-X)) := by ring
      rw [hassoc, hII₀_form]
      dsimp only [common, sgn]
      simp only [map_mul]; ring
    rw [hlhs, hrhs] at hcomp_eq
    have hcancel := mul_left_cancel₀ hcommon_ne hcomp_eq
    -- Compare leading coefficients to get `c₀^2 = sgn` (both `u₀bar.comp` and `(uZ.map).comp` are monic!)
    have huZ_comp_m : ((uZ.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r))).Monic :=
      (huZm.map PadicInt.toZMod).comp (monic_X_pow_sub_C _ two_ne_zero)
        (by rw [natDegree_X_pow_sub_C]; norm_num)
    have hlc_eq := congrArg Polynomial.leadingCoeff hcancel
    rw [leadingCoeff_mul, leadingCoeff_C, hu₀bar_comp_m.leadingCoeff, mul_one,
      leadingCoeff_mul, leadingCoeff_C, huZ_comp_m.leadingCoeff, mul_one] at hlc_eq
    rw [hlc_eq] at hcancel
    have hsgn_ne : sgn ≠ 0 := by rw [← hlc_eq]; exact pow_ne_zero 2 hc₀_val_ne
    have hcomp_same : u₀bar.comp (X ^ 2 - C (A : ZMod r)) =
        (uZ.map PadicInt.toZMod).comp (X ^ 2 - C (A : ZMod r)) :=
      mul_left_cancel₀ (C_ne_zero.mpr hsgn_ne) hcancel
    -- Injectivity of `f ↦ f.comp (X^2 - C A)`: if `(f - g).comp (X^2 - C A) = 0`, then `f = g`!
    have hsub0 : (uZ.map PadicInt.toZMod - u₀bar).comp (X ^ 2 - C (A : ZMod r)) = 0 := by
      rw [sub_comp, hcomp_same, sub_self]
    rcases comp_eq_zero_iff.mp hsub0 with h0 | ⟨_, hC⟩
    · exact sub_eq_zero.mp h0
    · exfalso
      have hd := congrArg natDegree hC
      rw [natDegree_X_pow_sub_C, natDegree_C] at hd
      norm_num at hd
  -- Step 8: Hensel lift the `g` simple roots of `uZ` at `baseX r A i`!
  have hroots : ∀ i : Fin g, ∃ t : ℤ_[r],
      uZ.eval (baseX r A i + (r : ℤ_[r]) * t) = 0 := by
    intro i
    let a : ℤ_[r] := baseX r A i
    have ha_mod : PadicInt.toZMod (uZ.aeval a) = 0 := by
      have h1 : PadicInt.toZMod (uZ.eval a) = (uZ.map PadicInt.toZMod).eval (PadicInt.toZMod a) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_hom]
      change PadicInt.toZMod (uZ.eval a) = 0
      rw [h1, huZ_bar_eq, baseX_toZMod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hder_mod : PadicInt.toZMod (uZ.derivative.aeval a) ≠ 0 := by
      have h1 : PadicInt.toZMod (uZ.derivative.eval a) =
          (uZ.map PadicInt.toZMod).derivative.eval (PadicInt.toZMod a) := by
        rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
      change PadicInt.toZMod (uZ.derivative.eval a) ≠ 0
      rw [h1, huZ_bar_eq, baseX_toZMod]
      -- Derivative of `∏ j, (X - C (xb j))` at `xb i` is `∏_{j ≠ i} (xb i - xb j) ≠ 0`!
      set xb : Fin g → ZMod r := fun j => baseK r j ^ 2 - (A : ZMod r)
      have hder_prod : ∀ s : Finset (Fin g), i ∈ s →
          (∏ j ∈ s, (X - C (xb j))).derivative.eval (xb i) =
            ∏ j ∈ s.erase i, (xb i - xb j) := by
        intro s his
        have hsplit : ∏ j ∈ s, (X - C (xb j)) =
            (X - C (xb i)) * ∏ j ∈ s.erase i, (X - C (xb j)) := (Finset.mul_prod_erase s _ his).symm
        rw [hsplit, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
          eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
        refine Finset.prod_congr rfl fun j _ => by simp
      rw [hder_prod Finset.univ (Finset.mem_univ i)]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      exact sub_ne_zero.mpr fun he => hji (baseK_sq_injective r (by linear_combination he)).symm
    have hnorm_lt_iff : ∀ x : ℤ_[r], ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := fun x => by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, PadicInt.isUnit_iff]
      exact ⟨fun h => ne_of_lt h, fun h => lt_of_le_of_ne (PadicInt.norm_le_one x) h⟩
    have hnorm_Fa : ‖uZ.aeval a‖ < 1 := (hnorm_lt_iff _).mpr ha_mod
    have hnorm_F'a : ‖uZ.derivative.aeval a‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (mt (hnorm_lt_iff _).mp hder_mod))
    have hnorm : ‖uZ.aeval a‖ < ‖uZ.derivative.aeval a‖ ^ 2 := by
      rw [hnorm_F'a, one_pow]; exact hnorm_Fa
    obtain ⟨z, hz_root, hz_dist, _, _⟩ := hensels_lemma (F := uZ) (a := a) hnorm
    rw [hnorm_F'a] at hz_dist
    have hsub_dvd : (r : ℤ_[r]) ∣ z - a :=
      (padic_dvd_iff_toZMod _).mpr ((hnorm_lt_iff _).mp hz_dist)
    obtain ⟨t, ht⟩ := hsub_dvd
    refine ⟨t, ?_⟩
    have hz_eq : baseX r A i + (r : ℤ_[r]) * t = z := by linear_combination -ht
    rw [hz_eq]
    exact hz_root
  choose t ht_root using hroots
  set xs' : Fin g → ℤ_[r] := fun i => baseX r A i + (r : ℤ_[r]) * t i
  have hxs'_mod : ∀ i, PadicInt.toZMod (xs' i) = baseK r i ^ 2 - (A : ZMod r) := fun i => by
    simp [xs', baseX_toZMod]
  have hxs'_dist : ∀ i j : Fin g, i ≠ j → xs' i ≠ xs' j := fun i j hij h => by
    have hm := congrArg PadicInt.toZMod h
    rw [hxs'_mod, hxs'_mod] at hm
    exact hij (baseK_sq_injective r (by linear_combination hm))
  -- Factor `u = ∏ i, (X - C (xs' i : ℚ_[r]))`!
  have hu_factor : u = ∏ i : Fin g, (X - C (xs' i : ℚ_[r])) := by
    have hdvd_u : ∀ s : Finset (Fin g), (∏ i ∈ s, (X - C (xs' i : ℚ_[r]))) ∣ u := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_dvd : (X - C (xs' a : ℚ_[r])) ∣ u := by
          rw [dvd_iff_isRoot, IsRoot, ← huZ_map, Polynomial.eval_map]
          change Polynomial.eval₂ (algebraMap ℤ_[r] ℚ_[r]) (algebraMap ℤ_[r] ℚ_[r] (xs' a)) uZ = 0
          rw [Polynomial.eval₂_hom, ht_root a, map_zero]
        have hcop_s : IsCoprime (X - C (xs' a : ℚ_[r])) (∏ i ∈ s, (X - C (xs' i : ℚ_[r]))) := by
          refine IsCoprime.prod_right fun i hi => ?_
          have hne : (xs' a : ℚ_[r]) ≠ (xs' i : ℚ_[r]) := fun h =>
            hxs'_dist a i (fun he => ha (he ▸ hi)) (PadicInt.coe_inj.mp h)
          refine ⟨C (((xs' i : ℚ_[r]) - (xs' a : ℚ_[r]))⁻¹),
            -C (((xs' i : ℚ_[r]) - (xs' a : ℚ_[r]))⁻¹), ?_⟩
          have hsub_ne : (xs' i : ℚ_[r]) - (xs' a : ℚ_[r]) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          have h1 : C (((xs' i : ℚ_[r]) - (xs' a : ℚ_[r]))⁻¹) * (X - C (xs' a : ℚ_[r])) +
              -C (((xs' i : ℚ_[r]) - (xs' a : ℚ_[r]))⁻¹) * (X - C (xs' i : ℚ_[r])) =
              C ((((xs' i : ℚ_[r]) - (xs' a : ℚ_[r]))⁻¹) * ((xs' i : ℚ_[r]) - (xs' a : ℚ_[r]))) := by
            rw [map_mul, map_sub]; ring
          rw [h1, inv_mul_cancel₀ hsub_ne, C_1]
        exact hcop_s.mul_dvd ha_dvd ih
    obtain ⟨w, hw⟩ := hdvd_u Finset.univ
    have hpm : (∏ i : Fin g, (X - C (xs' i : ℚ_[r]))).Monic ∧
        (∏ i : Fin g, (X - C (xs' i : ℚ_[r]))).natDegree = g := by
      have haux : ∀ s : Finset (Fin g),
          (∏ i ∈ s, (X - C (xs' i : ℚ_[r]))).Monic ∧
          (∏ i ∈ s, (X - C (xs' i : ℚ_[r]))).natDegree = s.card := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          exact ⟨(monic_X_sub_C _).mul ih.1, by
            rw [(monic_X_sub_C _).natDegree_mul ih.1, natDegree_X_sub_C, ih.2]; omega⟩
      simpa using haux Finset.univ
    have hwm : w.Monic := hpm.1.of_mul_monic_left (hw ▸ hum)
    have hdeg := congrArg natDegree hw
    rw [hu_deg_eq, hpm.1.natDegree_mul hwm, hpm.2] at hdeg
    have hw1 : w = 1 := Polynomial.eq_one_of_monic_natDegree_zero hwm (by omega)
    rw [hw, hw1, mul_one]
  -- Step 9: At each `xs' i`, `v.eval (xs' i) = ± liftY r A i (t i)`; prove the sign is `+1`!
  have hv_sign : ∀ i : Fin g,
      v.eval (xs' i : ℚ_[r]) = (liftY r A i (t i) : ℚ_[r]) ∨
      v.eval (xs' i : ℚ_[r]) = -(liftY r A i (t i) : ℚ_[r]) := by
    intro i
    obtain ⟨h, hh⟩ := hudvd
    have hev := congrArg (eval (xs' i : ℚ_[r])) hh
    have hu0 : u.eval (xs' i : ℚ_[r]) = 0 := by
      rw [hu_factor, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_pow, eval_mul, hu0, zero_mul, sub_eq_zero] at hev
    have hsq : (v.eval (xs' i : ℚ_[r])) ^ 2 = ((liftY r A i (t i) : ℤ_[r]) : ℚ_[r]) ^ 2 := by
      calc (v.eval (xs' i : ℚ_[r])) ^ 2 = (xs' i : ℚ_[r]) ^ r + (A : ℚ_[r]) := hev.symm
        _ = ((xs' i ^ r + (A : ℤ_[r]) : ℤ_[r]) : ℚ_[r]) := by push_cast; rfl
        _ = ((liftY r A i (t i) ^ 2 : ℤ_[r]) : ℚ_[r]) := by rw [liftY_sq]
        _ = ((liftY r A i (t i) : ℤ_[r]) : ℚ_[r]) ^ 2 := by push_cast; rfl
    have hdiff : (v.eval (xs' i : ℚ_[r]) - (liftY r A i (t i) : ℚ_[r])) *
        (v.eval (xs' i : ℚ_[r]) + (liftY r A i (t i) : ℚ_[r])) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  -- Build the `ℤ_[r]`-valued negated `y`-coordinates `ysNeg i = -(v.eval (xs' i))`
  classical
  let ysPos : Fin g → ℤ_[r] := fun i =>
    if v.eval (xs' i : ℚ_[r]) = (liftY r A i (t i) : ℚ_[r]) then liftY r A i (t i)
    else -liftY r A i (t i)
  have hysPos_val : ∀ i : Fin g, (ysPos i : ℚ_[r]) = v.eval (xs' i : ℚ_[r]) := fun i => by
    dsimp only [ysPos]
    split_ifs with h
    · exact h.symm
    · rw [PadicInt.coe_neg]; exact ((hv_sign i).resolve_left h).symm
  have hysPos_sq : ∀ i : Fin g, (ysPos i) ^ 2 = (xs' i) ^ r + (A : ℤ_[r]) := fun i => by
    dsimp only [ysPos, xs']; split_ifs <;> simp [liftY_sq]
  have hysPos_unit : ∀ i : Fin g, IsUnit (ysPos i) := fun i => by
    dsimp only [ysPos]; split_ifs
    · exact isUnit_liftY r A i (t i)
    · exact (isUnit_liftY r A i (t i)).neg
  -- `J_M_neg := ∏ i, ptIdeal (xs' i) (-ysPos i)` maps to `JM_conj = mumfordCoordIdeal u (-v)`!
  set JM_O : Ideal (OInt r A) := ∏ i : Fin g, ptIdeal r A (xs' i) (-ysPos i)
  have hJM_O : IsTubeIdeal r A JM_O :=
    isTubeIdeal_finset_prod r h7 A hA Finset.univ _ fun i _ =>
      isTubeIdeal_ptIdeal (by rw [neg_sq]; exact hysPos_sq i) (hysPos_unit i).neg
  have hJM_O_map : Ideal.map (iotaO r A) JM_O = JM_conj := by
    dsimp only [JM_O, JM_conj]
    rw [hu_factor]
    refine map_prod_ptIdeal_eq_mumford r A Finset.univ xs' (fun i => -ysPos i)
      (fun i _ j _ => hxs'_dist i j) (-v) (fun i _ => ?_)
    rw [eval_neg, PadicInt.coe_neg, hysPos_val i]
  have hII₀JM : IsTubeIdeal r A ((I * I₀) * JM_O) :=
    (LOGj_mul_proved h7 A hA (0 : PowerSeries ℤ_[r]) (I * I₀) JM_O hII₀ hJM_O).1
  have hα_mem_all : α ∈ (I * I₀) * JM_O := by
    rw [← comap_map_iotaO_of_isTubeIdeal r A hII₀JM, Ideal.mem_comap, Ideal.map_mul, hJM_O_map,
      ← hα_span]
    exact Ideal.subset_span rfl
  have hdvd_all : tubePoly r A ((I * I₀) * JM_O) hII₀JM ∣ tubeParamHom r A α :=
    tubePoly_dvd_of_mem r A hII₀JM hα_mem_all
  -- Rewrite `tubePoly ((I * I₀) * JM_O) = tubePoly I * (∏ (X - k_i)) * (∏ (X - toZMod (-ysPos i)))`
  have htp_JM_O : tubePoly r A JM_O hJM_O =
      ∏ i : Fin g, (X - C (PadicInt.toZMod (-ysPos i))) := by
    rw [tubePoly_finset_prod r h7 A hA Finset.univ _ (fun i =>
      isTubeIdeal_ptIdeal (by rw [neg_sq]; exact hysPos_sq i) (hysPos_unit i).neg)]
    refine Finset.prod_congr rfl fun i _ =>
      tubePoly_ptIdeal r A (by rw [neg_sq]; exact hysPos_sq i) (hysPos_unit i).neg rfl
        (by
          rw [hxs'_mod i, map_neg]
          dsimp only [ysPos]
          split_ifs <;> simp [liftY_toZMod])
  rw [tubePoly_mul r A hII₀ hJM_O hII₀JM, tubePoly_mul r A hI hI₀ hII₀, htp_I₀, htp_JM_O] at hdvd_all
  have hα_bar_exact : tubeParamHom r A α =
      tubePoly r A I hI * (∏ i : Fin g, (X - C (baseK r i))) *
        (C c₀ * ∏ i : Fin g, (X + C (baseK r i))) := by
    rw [hqbar, htp_I₀, hc₀poly, hc₀_eq_C]; ring
  rw [hα_bar_exact] at hdvd_all
  have hdvd_signs : (∏ i : Fin g, (X - C (PadicInt.toZMod (-ysPos i)))) ∣
      C c₀ * ∏ i : Fin g, (X + C (baseK r i)) := by
    obtain ⟨w, hw⟩ := hdvd_all
    refine ⟨w, ?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (tubePoly_monic r A I hI).ne_zero hprod_neg_prop.1.ne_zero)
    linear_combination hw
  -- Deduce `ysPos i = liftY r A i (t i)` for every `i : Fin g`!
  have hall_plus : ∀ i : Fin g, ysPos i = liftY r A i (t i) := by
    intro i
    by_contra hne
    have hneg_eq : ysPos i = -liftY r A i (t i) := by
      dsimp only [ysPos] at hne ⊢
      split_ifs at hne ⊢ with h
      · exact absurd rfl hne
      · rfl
    have hmod_neg : PadicInt.toZMod (-ysPos i) = baseK r i := by
      rw [hneg_eq, neg_neg, liftY_toZMod]
    obtain ⟨w, hw⟩ := hdvd_signs
    have hev := congrArg (eval (baseK r i)) hw
    have hlhs0 : (∏ j : Fin g, (X - C (PadicInt.toZMod (-ysPos j)))).eval (baseK r i) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hmod_neg])
    rw [eval_mul, eval_C, eval_prod, eval_mul, hlhs0, zero_mul] at hev
    have hprod_ne : ∏ j : Fin g, (X + C (baseK r j)).eval (baseK r i) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      simp only [eval_add, eval_X, eval_C]
      have hcast : baseK r i + baseK r j = ((((i : ℕ) + 1 + ((j : ℕ) + 1)) : ℕ) : ZMod r) := by
        unfold baseK; push_cast; ring
      rw [hcast, Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hlt : (i : ℕ) + 1 + ((j : ℕ) + 1) < r := by have := i.isLt; have := j.isLt; omega
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    exact mul_ne_zero hc₀_val_ne hprod_ne hev
  -- Step 10: Conclude `tubeCls I = discPhi r A t`!
  refine ⟨t, ?_⟩
  have hJM_eq_prod : JM = Ideal.map (iotaO r A) (∏ i : Fin g, ptIdeal r A (xs' i) (liftY r A i (t i))) := by
    symm
    dsimp only [JM]
    rw [hu_factor]
    refine map_prod_ptIdeal_eq_mumford r A Finset.univ xs' (fun i => liftY r A i (t i))
      (fun i _ j _ => hxs'_dist i j) v (fun i _ => ?_)
    rw [← hall_plus i, hysPos_val i]
  have hcls_prod : ∀ (xs ys : Fin g → ℤ_[r])
      (hsq : ∀ i, (ys i) ^ 2 = (xs i) ^ r + (A : ℤ_[r])) (hu : ∀ i, IsUnit (ys i))
      (s : Finset (Fin g)),
      tubeCls r A (∏ i ∈ s, ptIdeal r A (xs i) (ys i)) =
        ∑ i ∈ s, ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs i : ℚ_[r]) (ys i : ℚ_[r]) := by
    intro xs ys hsq hu s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Ideal.one_eq_top, tubeCls_eq_coordCls_map,
        Ideal.map_top, coordCls_top]
    | insert a s ha ih =>
      have ha_t := isTubeIdeal_ptIdeal (hsq a) (hu a)
      have hs_t := isTubeIdeal_finset_prod r h7 A hA s _ (fun i _ => isTubeIdeal_ptIdeal (hsq i) (hu i))
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        tubeCls_mul r A (map_iotaO_ne_bot r A ha_t) (map_iotaO_ne_bot r A hs_t),
        tubeCls_ptIdeal, ih]
  have hsum_eq : tubeCls r A I + ∑ i : Fin g,
        ofPoint (ℓ := r) (A := (A : ℚ_[r])) (baseX r A i : ℚ_[r]) (baseY r A i : ℚ_[r]) =
      ∑ i : Fin g,
        ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs' i : ℚ_[r]) (liftY r A i (t i) : ℚ_[r]) := by
    calc tubeCls r A I + ∑ i : Fin g,
            ofPoint (ℓ := r) (A := (A : ℚ_[r])) (baseX r A i : ℚ_[r]) (baseY r A i : ℚ_[r])
      _ = tubeCls r A I + tubeCls r A I₀ := by
          rw [← hcls_prod (baseX r A) (baseY r A) (baseY_sq r A) (isUnit_baseY r A) Finset.univ]; rfl
      _ = tubeCls r A (I * I₀) :=
          (tubeCls_mul r A (map_iotaO_ne_bot r A hI) (map_iotaO_ne_bot r A hI₀)).symm
      _ = coordCls r A JM := hcls_M
      _ = tubeCls r A (∏ i : Fin g, ptIdeal r A (xs' i) (liftY r A i (t i))) := by
          rw [hJM_eq_prod, tubeCls_eq_coordCls_map]
      _ = ∑ i : Fin g,
            ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs' i : ℚ_[r]) (liftY r A i (t i) : ℚ_[r]) :=
          hcls_prod xs' (fun i => liftY r A i (t i)) (fun i => liftY_sq r A i (t i))
            (fun i => isUnit_liftY r A i (t i)) Finset.univ
  unfold discPhi
  rw [Finset.sum_sub_distrib]
  exact eq_sub_of_add_eq hsum_eq

end EvenPolyRigidity

/-! ## 4. Group isomorphism `K_tube ≃+ (Fin g → ℤ_[r])` via `L₀`, Vandermonde, and contraction -/

section KTubeEquivPadic

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- The `g × g` Vandermonde-scaled matrix `V j i = (baseX r A i)^j / (baseY r A i)` over `ℤ_[r]`. -/
noncomputable def vandMat (A : ℤ) :
    Matrix (Fin ((r - 1) / 2)) (Fin ((r - 1) / 2)) ℤ_[r] :=
  fun j i => (baseX r A i) ^ (j : ℕ) * ((isUnit_baseY r A i).unit⁻¹).val

/-- The `p`-adic integer inverse of `baseY r A i` reduces modulo `r` to `(baseK r i)⁻¹`. -/
theorem baseY_inv_toZMod (A : ℤ) (i : Fin ((r - 1) / 2)) :
    PadicInt.toZMod ((isUnit_baseY r A i).unit⁻¹).val = (baseK r i)⁻¹ := by
  have hmul : baseY r A i * ((isUnit_baseY r A i).unit⁻¹).val = 1 :=
    (isUnit_baseY r A i).mul_val_inv
  have hbar := congrArg PadicInt.toZMod hmul
  rw [map_mul, map_one, baseY_toZMod] at hbar
  apply mul_left_cancel₀ (baseK_ne_zero r i)
  rw [hbar, mul_inv_cancel₀ (baseK_ne_zero r i)]

/-- The `p`-adic integer inverse of `liftY r A i t` reduces modulo `r` to `(baseK r i)⁻¹`. -/
theorem liftY_inv_toZMod (A : ℤ) (i : Fin ((r - 1) / 2)) (t : ℤ_[r]) :
    PadicInt.toZMod ((isUnit_liftY r A i t).unit⁻¹).val = (baseK r i)⁻¹ := by
  have hmul : liftY r A i t * ((isUnit_liftY r A i t).unit⁻¹).val = 1 :=
    (isUnit_liftY r A i t).mul_val_inv
  have hbar := congrArg PadicInt.toZMod hmul
  rw [map_mul, map_one, liftY_toZMod] at hbar
  apply mul_left_cancel₀ (baseK_ne_zero r i)
  rw [hbar, mul_inv_cancel₀ (baseK_ne_zero r i)]

/-- `vandMat r A` is invertible over `ℤ_[r]` for every integer `A` (since `baseX r A i` are
pairwise distinct modulo `r` and `baseY r A i` are units). -/
theorem isUnit_vandMat (A : ℤ) : IsUnit (vandMat r A) := by
  rw [Matrix.isUnit_iff_isUnit_det, padic_isUnit_iff_toZMod, RingHom.map_det]
  change ((vandMat r A).map PadicInt.toZMod).det ≠ 0
  let g := (r - 1) / 2
  set xb : Fin g → ZMod r := fun i => baseK r i ^ 2 - (A : ZMod r)
  set d : Fin g → ZMod r := fun i => (baseK r i)⁻¹
  have hmat_eq : (vandMat r A).map PadicInt.toZMod =
      (Matrix.vandermonde xb).transpose * Matrix.diagonal d := by
    ext j i
    simp only [Matrix.map_apply, vandMat, map_mul, map_pow, baseX_toZMod, baseY_inv_toZMod,
      Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply, xb, d]
  rw [hmat_eq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hxb_inj : Function.Injective xb := fun i j hij =>
    baseK_sq_injective r (by dsimp only [xb] at hij; linear_combination hij)
  refine mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hxb_inj) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (baseK_ne_zero r i)

/-- Ultrametric finite sum bound in `ℤ_[r]`. -/
theorem padicInt_norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ_[r]) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

/-- Matrix-vector multiplication by any `ℤ_[r]`-matrix is non-expansive on `Fin g → ℤ_[r]`. -/
theorem norm_mulVec_le {g : ℕ} (M : Matrix (Fin g) (Fin g) ℤ_[r]) (v : Fin g → ℤ_[r]) :
    ‖M.mulVec v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro j
  change ‖∑ i : Fin g, M j i * v i‖ ≤ ‖v‖
  refine padicInt_norm_sum_le r Finset.univ _ (norm_nonneg v) fun i _ => ?_
  calc ‖M j i * v i‖ = ‖M j i‖ * ‖v i‖ := norm_mul _ _
    _ ≤ 1 * ‖v‖ := mul_le_mul (PadicInt.norm_le_one _) (norm_le_pi_norm v i) (norm_nonneg _) zero_le_one
    _ = ‖v‖ := one_mul _

/-- First-order expansion of `L₀ (discPhi t - discPhi s)` from `LogTie`. -/
theorem log_discPhi_diff (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (t s : Fin ((r - 1) / 2) → ℤ_[r]) (j : Fin ((r - 1) / 2)) :
    ∃ e : Fin ((r - 1) / 2) → ℤ_[r],
      L₀ (discPhi r A t - discPhi r A s) ((j : ℕ) + 1) =
        (r : ℤ_[r]) * ((vandMat r A).mulVec (t - s) j +
          (r : ℤ_[r]) * ∑ i : Fin ((r - 1) / 2), e i * (t i - s i)) := by
  let g := (r - 1) / 2
  let xs_t : Fin g → ℤ_[r] := fun i => baseX r A i + (r : ℤ_[r]) * t i
  let xs_s : Fin g → ℤ_[r] := fun i => baseX r A i + (r : ℤ_[r]) * s i
  let ys_t : Fin g → ℤ_[r] := fun i => liftY r A i (t i)
  let ys_s : Fin g → ℤ_[r] := fun i => liftY r A i (s i)
  have hdiff_sum : discPhi r A t - discPhi r A s =
      ∑ i : Fin g, (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_t i : ℚ_[r]) (ys_t i : ℚ_[r]) -
        ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_s i : ℚ_[r]) (ys_s i : ℚ_[r])) := by
    unfold discPhi
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [xs_t, xs_s, ys_t, ys_s]
    abel
  have hterm : ∀ i : Fin g, ∃ ei : ℤ_[r],
      L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_t i : ℚ_[r]) (ys_t i : ℚ_[r]) -
        ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_s i : ℚ_[r]) (ys_s i : ℚ_[r])) ((j : ℕ) + 1) =
        (r : ℤ_[r]) * (vandMat r A j i * (t i - s i) + (r : ℤ_[r]) * (ei * (t i - s i))) := by
    intro i
    have hdx : xs_t i - xs_s i = (r : ℤ_[r]) * (t i - s i) := by dsimp only [xs_t, xs_s]; ring
    have hdx_dvd : (r : ℤ_[r]) ∣ xs_t i - xs_s i := ⟨t i - s i, hdx⟩
    have hdy_dvd : (r : ℤ_[r]) ∣ ys_t i - ys_s i := by
      rw [padic_dvd_iff_toZMod, map_sub]
      dsimp only [ys_t, ys_s]
      rw [liftY_toZMod, liftY_toZMod, sub_self]
    have hj_mem : (j : ℕ) + 1 ∈ Icc 1 g := Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
    obtain ⟨c, hc⟩ := htie (xs_s i) (ys_s i) (xs_t i) (ys_t i)
      (liftY_sq r A i (s i)) (liftY_sq r A i (t i)) (isUnit_liftY r A i (s i))
      hdx_dvd hdy_dvd ((j : ℕ) + 1) hj_mem
    let uinv : ℤ_[r] := ((isUnit_liftY r A i (s i)).unit⁻¹).val
    have hu_inv : ys_s i * uinv = 1 := (isUnit_liftY r A i (s i)).mul_val_inv
    have hL_eq : L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_t i : ℚ_[r]) (ys_t i : ℚ_[r]) -
          ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_s i : ℚ_[r]) (ys_s i : ℚ_[r])) ((j : ℕ) + 1) =
        (r : ℤ_[r]) * (t i - s i) *
          ((xs_s i ^ (j : ℕ) + (r : ℤ_[r]) * (t i - s i) * c) * uinv) := by
      have h1 := congrArg (· * uinv) hc
      simp only [Nat.add_sub_cancel, hdx] at h1
      calc L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_t i : ℚ_[r]) (ys_t i : ℚ_[r]) -
            ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_s i : ℚ_[r]) (ys_s i : ℚ_[r])) ((j : ℕ) + 1)
        _ = L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_t i : ℚ_[r]) (ys_t i : ℚ_[r]) -
            ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_s i : ℚ_[r]) (ys_s i : ℚ_[r])) ((j : ℕ) + 1) *
            (ys_s i * uinv) := by rw [hu_inv, mul_one]
        _ = (L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_t i : ℚ_[r]) (ys_t i : ℚ_[r]) -
            ofPoint (ℓ := r) (A := (A : ℚ_[r])) (xs_s i : ℚ_[r]) (ys_s i : ℚ_[r])) ((j : ℕ) + 1) *
            ys_s i) * uinv := (mul_assoc _ _ _).symm
        _ = _ := by rw [h1]; ring
    have hmod_diff : PadicInt.toZMod
        ((xs_s i ^ (j : ℕ) + (r : ℤ_[r]) * (t i - s i) * c) * uinv - vandMat r A j i) = 0 := by
      simp only [map_sub, map_mul, map_add, map_pow, map_natCast, CharP.cast_eq_zero, zero_mul,
        add_zero, vandMat, xs_s, baseX_toZMod, baseY_inv_toZMod]
      rw [show PadicInt.toZMod uinv = (baseK r i)⁻¹ from liftY_inv_toZMod r A i (s i), sub_self]
    obtain ⟨ei, hei⟩ := (padic_dvd_iff_toZMod _).mpr hmod_diff
    refine ⟨ei, ?_⟩
    have hfac : (xs_s i ^ (j : ℕ) + (r : ℤ_[r]) * (t i - s i) * c) * uinv =
        vandMat r A j i + (r : ℤ_[r]) * ei := by linear_combination hei
    rw [hL_eq, hfac]
    ring
  choose e he using hterm
  refine ⟨e, ?_⟩
  rw [hdiff_sum, map_sum, Finset.sum_apply]
  simp_rw [he, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-- Every element of `K_tube` has `L₀ D (j + 1)` divisible by `r` for all `j : Fin g`. -/
theorem r_dvd_log_of_mem_K_tube (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D)
    (D : K_tube r h7 A hA) (j : Fin ((r - 1) / 2)) :
    (r : ℤ_[r]) ∣ L₀ D.1 ((j : ℕ) + 1) := by
  obtain ⟨t, ht⟩ := exists_discPhi_of_mem_K_tube r h7 A hA D.2
  obtain ⟨e, he⟩ := log_discPhi_diff r h7 A hA L₀ htie t 0 j
  rw [discPhi_zero, sub_zero, ← ht] at he
  exact ⟨_, he⟩

/-- The `r`-divided tube logarithm `K_tube →+ (Fin g → ℤ_[r])`, satisfying
`r * logDivR D j = L₀ D (j + 1)`. -/
noncomputable def logDivR (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D) :
    K_tube r h7 A hA →+ (Fin ((r - 1) / 2) → ℤ_[r]) where
  toFun D j := (r_dvd_log_of_mem_K_tube r h7 A hA L₀ htie hm1 D j).choose
  map_zero' := by
    have hr0 : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
    funext j
    apply mul_left_cancel₀ hr0
    rw [(r_dvd_log_of_mem_K_tube r h7 A hA L₀ htie hm1 0 j).choose_spec.symm]
    simp
  map_add' D₁ D₂ := by
    have hr0 : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
    funext j
    apply mul_left_cancel₀ hr0
    rw [Pi.add_apply, mul_add,
      (r_dvd_log_of_mem_K_tube r h7 A hA L₀ htie hm1 (D₁ + D₂) j).choose_spec.symm,
      (r_dvd_log_of_mem_K_tube r h7 A hA L₀ htie hm1 D₁ j).choose_spec.symm,
      (r_dvd_log_of_mem_K_tube r h7 A hA L₀ htie hm1 D₂ j).choose_spec.symm]
    change L₀ (D₁.1 + D₂.1) ((j : ℕ) + 1) = L₀ D₁.1 ((j : ℕ) + 1) + L₀ D₂.1 ((j : ℕ) + 1)
    rw [map_add, Pi.add_apply]

/-- Defining property of `logDivR`: `r * logDivR D j = L₀ D (j + 1)`. -/
theorem mul_logDivR (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D)
    (D : K_tube r h7 A hA) (j : Fin ((r - 1) / 2)) :
    (r : ℤ_[r]) * logDivR r h7 A hA L₀ htie hm1 D j = L₀ D.1 ((j : ℕ) + 1) :=
  (r_dvd_log_of_mem_K_tube r h7 A hA L₀ htie hm1 D j).choose_spec.symm

/-- First-order contraction estimate for `logDivR ∘ discPhi` against `vandMat r A`. -/
theorem logDivR_approx (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D)
    (t s : Fin ((r - 1) / 2) → ℤ_[r]) :
    ‖(logDivR r h7 A hA L₀ htie hm1 ⟨discPhi r A t, discPhi_mem_K_tube r h7 A hA t⟩ -
        logDivR r h7 A hA L₀ htie hm1 ⟨discPhi r A s, discPhi_mem_K_tube r h7 A hA s⟩) -
        (vandMat r A).mulVec (t - s)‖ ≤ (r : ℝ)⁻¹ * ‖t - s‖ := by
  have hr0 : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  have hr_norm : ‖(r : ℤ_[r])‖ = (r : ℝ)⁻¹ := PadicInt.norm_p
  have hr_nn : 0 ≤ (r : ℝ)⁻¹ * ‖t - s‖ := by positivity
  rw [pi_norm_le_iff_of_nonneg hr_nn]
  intro j
  obtain ⟨e, he⟩ := log_discPhi_diff r h7 A hA L₀ htie t s j
  have hmul_eq : (r : ℤ_[r]) *
      (logDivR r h7 A hA L₀ htie hm1 ⟨discPhi r A t, discPhi_mem_K_tube r h7 A hA t⟩ j -
        logDivR r h7 A hA L₀ htie hm1 ⟨discPhi r A s, discPhi_mem_K_tube r h7 A hA s⟩ j) =
      L₀ (discPhi r A t - discPhi r A s) ((j : ℕ) + 1) := by
    rw [mul_sub, mul_logDivR, mul_logDivR, map_sub, Pi.sub_apply]
  have hdiv : logDivR r h7 A hA L₀ htie hm1 ⟨discPhi r A t, discPhi_mem_K_tube r h7 A hA t⟩ j -
      logDivR r h7 A hA L₀ htie hm1 ⟨discPhi r A s, discPhi_mem_K_tube r h7 A hA s⟩ j =
      (vandMat r A).mulVec (t - s) j + (r : ℤ_[r]) * ∑ i : Fin ((r - 1) / 2), e i * (t i - s i) :=
    mul_left_cancel₀ hr0 (hmul_eq.trans he)
  have hsub : ((logDivR r h7 A hA L₀ htie hm1 ⟨discPhi r A t, discPhi_mem_K_tube r h7 A hA t⟩ -
      logDivR r h7 A hA L₀ htie hm1 ⟨discPhi r A s, discPhi_mem_K_tube r h7 A hA s⟩) -
      (vandMat r A).mulVec (t - s)) j =
      (r : ℤ_[r]) * ∑ i : Fin ((r - 1) / 2), e i * (t i - s i) := by
    simp only [Pi.sub_apply, hdiv, add_sub_cancel_left]
  rw [hsub, norm_mul, hr_norm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine padicInt_norm_sum_le r Finset.univ _ (norm_nonneg (t - s)) fun i _ => ?_
  calc ‖e i * (t i - s i)‖ = ‖e i‖ * ‖(t - s) i‖ := norm_mul _ _
    _ ≤ 1 * ‖t - s‖ := mul_le_mul (PadicInt.norm_le_one _) (norm_le_pi_norm (t - s) i)
        (norm_nonneg _) zero_le_one
    _ = ‖t - s‖ := one_mul _

/-- Any map `f : (Fin g → ℤ_[r]) → (Fin g → ℤ_[r])` with `f 0 = 0` approximated up to `r⁻¹` by
an invertible `ℤ_[r]`-matrix `V` satisfies `f t = 0 → t = 0`. -/
theorem eq_zero_of_approx_unit_matrix {g : ℕ} (h7 : 7 ≤ r)
    {V : Matrix (Fin g) (Fin g) ℤ_[r]} (hV : IsUnit V)
    {f : (Fin g → ℤ_[r]) → (Fin g → ℤ_[r])} (hf0 : f 0 = 0)
    (hest : ∀ t s : Fin g → ℤ_[r], ‖(f t - f s) - V.mulVec (t - s)‖ ≤ (r : ℝ)⁻¹ * ‖t - s‖)
    {t : Fin g → ℤ_[r]} (ht : f t = 0) : t = 0 := by
  obtain ⟨uV, rfl⟩ := hV
  let Vinv : Matrix (Fin g) (Fin g) ℤ_[r] := (uV⁻¹).val
  have hVinv_mul : Vinv * (uV : Matrix (Fin g) (Fin g) ℤ_[r]) = 1 := uV.inv_mul
  have hr_inv_lt : (r : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < r by omega))
  have ht_eq : t = Vinv.mulVec (-((f t - f 0) - (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - 0))) := by
    rw [ht, hf0, sub_zero, sub_zero, zero_sub, neg_neg, Matrix.mulVec_mulVec, hVinv_mul,
      Matrix.one_mulVec]
  have hnorm_le : ‖t‖ ≤ (r : ℝ)⁻¹ * ‖t‖ := by
    calc ‖t‖ = ‖Vinv.mulVec (-((f t - f 0) - (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - 0)))‖ :=
          congrArg norm ht_eq
      _ ≤ ‖-((f t - f 0) - (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - 0))‖ :=
          norm_mulVec_le r Vinv _
      _ = ‖(f t - f 0) - (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - 0)‖ := norm_neg _
      _ ≤ (r : ℝ)⁻¹ * ‖t - 0‖ := hest t 0
      _ = (r : ℝ)⁻¹ * ‖t‖ := by rw [sub_zero]
  have ht_norm0 : ‖t‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖t‖ := lt_of_le_of_ne (norm_nonneg t) (Ne.symm hne)
    have hlt : (r : ℝ)⁻¹ * ‖t‖ < 1 * ‖t‖ := mul_lt_mul_of_pos_right hr_inv_lt hpos
    linarith
  exact norm_eq_zero.mp ht_norm0

/-- Any map `f : (Fin g → ℤ_[r]) → (Fin g → ℤ_[r])` approximated up to `r⁻¹` by an invertible
`ℤ_[r]`-matrix `V` is surjective (Banach fixed-point theorem on the complete space `Fin g → ℤ_[r]`). -/
theorem surjective_of_approx_unit_matrix {g : ℕ} (h7 : 7 ≤ r)
    {V : Matrix (Fin g) (Fin g) ℤ_[r]} (hV : IsUnit V)
    {f : (Fin g → ℤ_[r]) → (Fin g → ℤ_[r])}
    (hest : ∀ t s : Fin g → ℤ_[r], ‖(f t - f s) - V.mulVec (t - s)‖ ≤ (r : ℝ)⁻¹ * ‖t - s‖) :
    Function.Surjective f := by
  obtain ⟨uV, rfl⟩ := hV
  let Vinv : Matrix (Fin g) (Fin g) ℤ_[r] := (uV⁻¹).val
  have hVinv_mul : Vinv * (uV : Matrix (Fin g) (Fin g) ℤ_[r]) = 1 := uV.inv_mul
  have hV_mul_inv : (uV : Matrix (Fin g) (Fin g) ℤ_[r]) * Vinv = 1 := uV.mul_inv
  have hr_inv_lt : (r : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < r by omega))
  intro w
  let T : (Fin g → ℤ_[r]) → (Fin g → ℤ_[r]) := fun t => t + Vinv.mulVec (w - f t)
  let K : NNReal := ⟨(r : ℝ)⁻¹, by positivity⟩
  have hK_lt : K < 1 := by exact_mod_cast hr_inv_lt
  have hLip : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun t s => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T t - T s =
        Vinv.mulVec (-((f t - f s) - (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - s))) := by
      dsimp only [T]
      have hts : t - s = Vinv.mulVec ((uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - s)) := by
        rw [Matrix.mulVec_mulVec, hVinv_mul, Matrix.one_mulVec]
      calc (t + Vinv.mulVec (w - f t)) - (s + Vinv.mulVec (w - f s))
        _ = (t - s) + (Vinv.mulVec (w - f t) - Vinv.mulVec (w - f s)) := by abel
        _ = Vinv.mulVec ((uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - s)) +
              Vinv.mulVec ((w - f t) - (w - f s)) :=
            congrArg₂ (· + ·) hts (Matrix.mulVec_sub Vinv (w - f t) (w - f s)).symm
        _ = Vinv.mulVec ((uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - s) +
              ((w - f t) - (w - f s))) := (Matrix.mulVec_add _ _ _).symm
        _ = Vinv.mulVec (-((f t - f s) - (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - s))) := by
            congr 1; funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
    calc ‖T t - T s‖
      _ = ‖Vinv.mulVec (-((f t - f s) - (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - s)))‖ :=
            congrArg norm hdiff
      _ ≤ ‖-((f t - f s) - (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - s))‖ :=
            norm_mulVec_le r Vinv _
      _ = ‖(f t - f s) - (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (t - s)‖ := norm_neg _
      _ ≤ (r : ℝ)⁻¹ * ‖t - s‖ := hest t s
  have hC : ContractingWith K T := ⟨hK_lt, hLip⟩
  obtain ⟨t, ht_fix, _, _⟩ := hC.exists_fixedPoint 0 (edist_ne_top 0 (T 0))
  refine ⟨t, ?_⟩
  have hVinv0 : Vinv.mulVec (w - f t) = 0 := by
    have h1 : t + Vinv.mulVec (w - f t) = t := ht_fix
    exact add_left_cancel (h1.trans (add_zero t).symm)
  have hw0 : w - f t = 0 := by
    calc w - f t = ((uV : Matrix (Fin g) (Fin g) ℤ_[r]) * Vinv).mulVec (w - f t) := by
          rw [hV_mul_inv, Matrix.one_mulVec]
      _ = (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec (Vinv.mulVec (w - f t)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (uV : Matrix (Fin g) (Fin g) ℤ_[r]).mulVec 0 := by rw [hVinv0]
      _ = 0 := Matrix.mulVec_zero _
  exact (sub_eq_zero.mp hw0).symm

/-- `logDivR` is bijective onto `Fin ((r - 1) / 2) → ℤ_[r]` (injectivity + Banach contraction). -/
theorem logDivR_bijective (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D) :
    Function.Bijective (logDivR r h7 A hA L₀ htie hm1) := by
  let ψ := logDivR r h7 A hA L₀ htie hm1
  let Φ : (Fin ((r - 1) / 2) → ℤ_[r]) → K_tube r h7 A hA := fun t =>
    ⟨discPhi r A t, discPhi_mem_K_tube r h7 A hA t⟩
  have hΦ0 : Φ 0 = 0 := Subtype.ext (discPhi_zero r A)
  have hf0 : ψ (Φ 0) = 0 := by rw [hΦ0, map_zero]
  have hest := logDivR_approx r h7 A hA L₀ htie hm1
  constructor
  · rw [injective_iff_map_eq_zero]
    intro D hD
    obtain ⟨t, ht⟩ := exists_discPhi_of_mem_K_tube r h7 A hA D.2
    have hD_eq : D = Φ t := Subtype.ext ht
    have ht0 : t = 0 := eq_zero_of_approx_unit_matrix r h7 (isUnit_vandMat r A) hf0 hest
      (by change ψ (Φ t) = 0; rw [← hD_eq]; exact hD)
    rw [hD_eq, ht0, hΦ0]
  · intro w
    obtain ⟨t, ht⟩ := surjective_of_approx_unit_matrix r h7 (isUnit_vandMat r A) hest w
    exact ⟨Φ t, ht⟩

/-- Auxiliary declaration. -/
noncomputable def K_tube_equiv_padic (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D) :
    K_tube r h7 A hA ≃+ (Fin ((r - 1) / 2) → ℤ_[r]) :=
  AddEquiv.ofBijective _ (logDivR_bijective r h7 A hA L₀ htie hm1)

end KTubeEquivPadic

end LogMattuck

/-! ## 5. Headline theorems: Mattuck's subgroup, `FixedGen`, and unconditional `D01L_logData` -/

section Headline

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **Direct Mattuck theorem from the tube logarithm and moving lemma (no `Known`).**
For every prime `r ≥ 7` and `A : ℤ` with `r ∤ A`, any tube logarithm `L₀` satisfying the disc tie
together with the tube moving lemma gives a finite-index subgroup of `J(ℚ_r)` isomorphic to
`ℤ_r ^ ((r - 1) / 2)`. -/
theorem mattuck_of_tubeLog_moving (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D) :
    ∃ H : AddSubgroup (J ℚ_[r] r (A : ℚ_[r])),
      H.FiniteIndex ∧ Nonempty (H ≃+ (Fin ((r - 1) / 2) → ℤ_[r])) :=
  ⟨LogMattuck.K_tube r h7 A hA,
    LogMattuck.K_tube_finiteIndex r h7 A hA hm1,
    ⟨LogMattuck.K_tube_equiv_padic r h7 A hA L₀ htie hm1⟩⟩

/-- **Unconditional Mattuck theorem for `y² = x^r + A` over `ℚ_r` (`r ∤ A`, `q_r(A) ≢ 0 mod r`).**
Combines `mattuck_of_tubeLog_moving` with the audited `LOGt_tubeLog_of_four_open`,
`LOGh_weierstrass_proved`, `LOGh_lb_proved`, `LOGm_inf_proved`, and `LOGm_cusp_proved`. -/
theorem mattuck_unconditional (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) [IsSmooth ℚ_[r] r (A : ℚ_[r])] :
    ∃ H : AddSubgroup (J ℚ_[r] r (A : ℚ_[r])),
      H.FiniteIndex ∧ Nonempty (H ≃+ (Fin ((r - 1) / 2) → ℤ_[r])) := by
  obtain ⟨L₀, htie, _⟩ := LOGt_tubeLog_of_four_open h7 A hA hq
    (LOGh_weierstrass_proved h7 A hA) (LOGh_lb_proved h7)
    (LOGm_inf_proved h7 A hA) (LOGm_cusp_proved h7 A hA)
  exact mattuck_of_tubeLog_moving h7 A hA L₀ htie
    (fun D => LOGm_moving_of_moveIrred h7 A hA hq
      (LOGm_inf_proved h7 A hA) (LOGm_cusp_proved h7 A hA) D)

/-- **`FixedGen r A` directly from `L₀` and `hm1` (without `MattuckQp`).** -/
theorem FixedGen_of_tubeLog_moving (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D) :
    FixedGen r A := by
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  have hAr : ¬(r : ℤ) ∣ A := not_dvd_of_legendre r hA
  have hp1 := LOGp1_inj r h7 A hA0
  have hp2 := LOGp2_surj r h7 A hA0
  have htor := LOGs0_torsion_proved h7 A hA0 hp1
    (fun ζ hζ hζ1 D hD => C04_torsionFree_local r h7 A hA ζ hζ hζ1 D hD)
  obtain ⟨H, hHfin, ⟨e⟩⟩ := mattuck_of_tubeLog_moving h7 A hAr L₀ htie hm1
  obtain ⟨d, hd⟩ := exists_mod_r_gen ((r - 1) / 2) htor H hHfin e
  let β : J ℚ_[r] r (A : ℚ_[r]) →+ JLs r A := (Compl.of r _).comp (bcQ r A)
  refine ⟨fun i => β (d i), fun i => fixedL_bcQ r A (d i), fun x hx => ?_⟩
  obtain ⟨D, z₀, hz₀, rfl⟩ := by simpa using LOGq1_dense_proved h7 A hA0 hp2 x hx 1
  obtain ⟨n, D', rfl⟩ := hd D
  refine ⟨n, β D' + z₀, (fixedL_bcQ r A D').add hz₀, ?_⟩
  show β (∑ i, n i • d i + (r : ℤ) • D') + (r : ℤ) • z₀
    = ∑ i, n i • β (d i) + (r : ℤ) • (β D' + z₀)
  rw [map_add, map_sum, map_zsmul, smul_add, add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => map_zsmul β (n i) (d i)

/-- **Unconditional `FixedGen r A`** for `7 ≤ r`, `(A / r) = -1`, `q_r(A) ≢ 0 (mod r)`. -/
theorem FixedGen_unconditional (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) : FixedGen r A := by
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  have hAr : ¬(r : ℤ) ∣ A := not_dvd_of_legendre r hA
  haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) hA0
  obtain ⟨L₀, htie, _⟩ := LOGt_tubeLog_of_four_open h7 A hAr hq
    (LOGh_weierstrass_proved h7 A hAr) (LOGh_lb_proved h7)
    (LOGm_inf_proved h7 A hAr) (LOGm_cusp_proved h7 A hAr)
  exact FixedGen_of_tubeLog_moving h7 A hA L₀ htie
    (fun D => LOGm_moving_of_moveIrred h7 A hAr hq
      (LOGm_inf_proved h7 A hAr) (LOGm_cusp_proved h7 A hAr) D)

/-- **`D01L_logData` from the four tube/moving leaves alone (without `MattuckQp`).** -/
theorem D01L_logData_of_four_open (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0)
    (hW : ¬(r : ℤ) ∣ A → TubeWeierstrassMod r A)
    (hLB : LagrangeBurmannMod r)
    (hInf : ¬(r : ℤ) ∣ A → ∀ [IsSmooth ℚ_[r] r (A : ℚ_[r])], MoveInfIrred r A)
    (hCusp : ¬(r : ℤ) ∣ A → ∀ [IsSmooth ℚ_[r] r (A : ℚ_[r])], MoveCuspIrred r A) :
    Nonempty (LogData r A) := by
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  have hAr : ¬(r : ℤ) ∣ A := not_dvd_of_legendre r hA
  haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) hA0
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  obtain ⟨L₀, htie, hpts⟩ := LOGt_tubeLog_of_four_open h7 A hAr hq (hW hAr) hLB (hInf hAr) (hCusp hAr)
  obtain ⟨L, hadd, hL⟩ := LOGx_extend_proved h7 A hA0 L₀
  have hgen : FixedGen r A := FixedGen_of_tubeLog_moving h7 A hA L₀ htie
    (fun D => LOGm_moving_of_moveIrred h7 A hAr hq (hInf hAr) (hCusp hAr) D)
  exact ⟨⟨L, isLog_of_pieces r h7 A hA L₀ htie hpts L hadd hL hgen⟩⟩

/-- **D01L (unconditional, zero `Known`):** a logarithm `LogData r A` exists for every prime
`r ≥ 7` and every integer `A` with `(A / r) = -1` and `q_r(A) ≢ 0 (mod r)`. Matches `D01L_logData`
in the bridge specification word for word, completely eliminating `LOGM_mattuck`. -/
theorem D01L_logData_proved (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) : Nonempty (LogData r A) :=
  D01L_logData_of_four_open h7 A hA hq
    (fun hAr => LOGh_weierstrass_proved h7 A hAr)
    (LOGh_lb_proved h7)
    (fun hAr _ => LOGm_inf_proved h7 A hAr)
    (fun hAr _ => LOGm_cusp_proved h7 A hAr)

end Headline

end GenFermat.Bridge

end