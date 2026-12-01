/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogCM
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.Tactic

/-!
# Closing `MoveInfIrred`, `MoveCuspIrred`, and `LOGm_moving`

Skeleton the logarithm specification, statement `LOGm_moving` (LOG-m); reduction module
`GenFermat/FiveFiveLogCM.lean`;

Every proof in this file is complete. Statements have not been independently
reviewed.

## Proof architecture

1. **Norm-factorization master lemma (`NormFactor`).** If `Φ = p(x) + q(x) y` lies in the Mumford
   ideal `P = (u(x), y - v(x))` and its hyperelliptic norm `p(X)^2 - q(X)^2 (X^r + A)` equals
   `c · u(X) · h₀(X)` with `c ≠ 0` and `h₀ ∈ ℤ_[r][X]` monic with `h₀(-A)` a unit, then
   `(Φ) = P · J'` in the Dedekind domain `CoordRing ℚ_[r]` where `J' · conj(J') = (h₀(x))`, so
   `J'` has tube support and `[P] = [⊤] - [J']`.
2. **Residue field and integral lattice (`ResidueField`).** For monic irreducible `u`, the
   evaluation map `CoordRing ℚ_[r] →+* AdjoinRoot u` has kernel `P = (u, y - v)`. When `u` lifts
   to monic `u₀ ∈ ℤ_[r][X]`, lifting any `ℤ_[r]`-basis of `OInt r A ⧸ (P ∩ OInt r A)` along this
   map gives a `ℚ_[r]`-basis of `AdjoinRoot u`, identifying the characteristic polynomial of
   multiplication by `x` on `OInt r A ⧸ (P ∩ OInt r A)` with `u₀`.
3. **Cokernel cardinality over `ℤ_[r]` (`PadicIndex`).** Using `Submodule.quotientEquivPiSpan` and
   Smith normal form over the PID `ℤ_[r]`, any endomorphism `F` of a finite free `ℤ_[r]`-module `V`
   with `det F ≠ 0` has `Nat.card (V ⧸ LinearMap.range F) = r ^ (det F).valuation`.
4. **Moving higher-degree cusp primes (`CuspMoving`, `moveCuspIrred_proved`).** Under
   `CuspRegular r A`, `π_A = (-A)^r + A` has `r`-adic valuation `1`, making
   `R_cusp = OInt r A / (x + A) ≅ ℤ_[r][√π_A]` a discrete valuation ring with uniformizer `ϖ`.
   Comparing `Nat.card` on `(OInt r A ⧸ I_P) ⧸ (x + A)` and `R_cusp ⧸ (ϖ ^ λ)` proves that `I_P`
   contains an element `g₀` whose image in `R_cusp` has norm valuation `λ = v_r(u₀(-A))`. Shifting
   `g₀` by `(x + A)^N u₀(x)` produces `Φ ∈ I_P` with monic norm `u₀ · h₀` and unit `h₀(-A)`.
5. **Moving higher-degree primes at infinity (`InfMoving`, `moveInfIrred_proved`,
   `LOGm_moving_proved`).** Using the multiplicative nonarchimedean `spectralNorm` on
   `AdjoinRoot u / ℚ_[r]`, `η̃ = (y - 1) / x^((r + 1) / 2)` satisfies `spectralNorm η̃ < 1` and
   `spectralNorm (η̃^2 · x) = 1`. Raising `minpoly ℚ_[r] η̃` to the relative degree power `Q` and
   clearing `x` gives an integral element `Φ₀ ∈ OInt r A` vanishing at `P` whose norm factors as
   `(c₀^2 u(X)) · ht(X)` with `ht` monic in `ℤ_[r][X]` and `ht(-A)` a unit. Combining both leaves
   with `LOGm_moving_of_moveIrred` proves `LOGm_moving_proved`.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag
open scoped nonZeroDivisors

namespace LogCM3

/-! ## 1. Master norm-factorization lemma -/

section NormFactor

variable (r : ℕ) [Fact r.Prime] [Fact (Odd r)]

private noncomputable def ofK (A : ℤ) : ℚ_[r][X] →+* CoordRing ℚ_[r] r (A : ℚ_[r]) :=
  AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r]))

private noncomputable def ofO (A : ℤ) : ℤ_[r][X] →+* OInt r A :=
  AdjoinRoot.of (X ^ 2 - C (X ^ r + C (A : ℤ_[r])) : (ℤ_[r][X])[X])

private theorem ofO_C (A : ℤ) (c : ℤ_[r]) :
    ofO r A (C c) = algebraMap ℤ_[r] (OInt r A) c := by
  unfold ofO
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]

private theorem ofO_X (A : ℤ) : ofO r A X = OInt.x r A := rfl

private theorem ofO_X_add_C (A : ℤ) :
    ofO r A (X + C (A : ℤ_[r])) = OInt.x r A + (A : OInt r A) := by
  rw [map_add (ofO r A), ofO_X r A, ofO_C r A, map_intCast (algebraMap ℤ_[r] (OInt r A)) A]

private theorem iotaO_ofO (A : ℤ) (p : ℤ_[r][X]) :
    iotaO r A (ofO r A p) = ofK r A (p.map PadicInt.Coe.ringHom) := by
  simp [ofO, ofK, iotaO]

/-- The hyperelliptic involution `conj` maps `(u(x), y - v(x))` to `(u(x), y + v(x))`. -/
theorem mumfordCoordIdeal_map_conj (A : ℤ) (u v : ℚ_[r][X]) :
    Ideal.map (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom
      (mumfordCoordIdeal r A u v) = mumfordCoordIdeal r A u (-v) := by
  set σ := (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom
  have hσ_of : ∀ p : ℚ_[r][X], σ (ofK r A p) = ofK r A p := by
    intro p
    simp [σ, ofK]
  have hσ_y : σ (CoordRing.y ℚ_[r] r (A : ℚ_[r])) = -CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
    simp [σ, CoordRing.y]
  set S_uv : Set (CoordRing ℚ_[r] r (A : ℚ_[r])) :=
    {AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u,
      CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v}
  change Ideal.map σ (Ideal.span S_uv) = mumfordCoordIdeal r A u (-v)
  rw [Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨w, hw, rfl⟩
    simp only [S_uv, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · change σ (ofK r A u) ∈ mumfordCoordIdeal r A u (-v)
      rw [hσ_of]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · change σ (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) ∈ mumfordCoordIdeal r A u (-v)
      rw [map_sub, hσ_y, hσ_of]
      have hmem : CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A (-v) ∈ mumfordCoordIdeal r A u (-v) :=
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have heq : -CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v =
          -(CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A (-v)) := by
        rw [map_neg]
        ring
      rw [heq]
      exact Submodule.neg_mem _ hmem
  · rw [mumfordCoordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · refine Ideal.subset_span ⟨ofK r A u, Set.mem_insert _ _, ?_⟩
      exact hσ_of u
    · have hmem : σ (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) ∈
          Ideal.span (σ '' S_uv) :=
        Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
      have heq : CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A (-v) =
          -σ (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) := by
        rw [map_sub, hσ_y, hσ_of, map_neg]
        ring
      change CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A (-v) ∈ _
      rw [heq]
      exact Submodule.neg_mem _ hmem

/-- If `u ∣ p + q * v`, then `p(x) + q(x) y ∈ mumfordCoordIdeal r A u v`. -/
private theorem mem_mumfordCoordIdeal_of_dvd (A : ℤ) {u v p q : ℚ_[r][X]} (hdvd : u ∣ p + q * v) :
    ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ∈ mumfordCoordIdeal r A u v := by
  obtain ⟨a, ha⟩ := hdvd
  have hu_mem : ofK r A u ∈ mumfordCoordIdeal r A u v :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hy_mem : CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v ∈ mumfordCoordIdeal r A u v :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have heq : ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) =
      ofK r A a * ofK r A u + ofK r A q * (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) := by
    have hmap := congrArg (ofK r A) ha
    rw [map_add, map_mul, map_mul] at hmap
    linear_combination hmap
  rw [heq]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu_mem) (Ideal.mul_mem_left _ _ hy_mem)

/-- Every element of `Ideal.span {s} * M` in a commutative ring is `s * m` for some `m ∈ M`. -/
theorem exists_mul_of_mem_span_singleton_mul {R : Type*} [CommRing R] (s : R) (M : Ideal R)
    {x : R} (hx : x ∈ Ideal.span {s} * M) : ∃ m ∈ M, x = s * m := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    exact ⟨c * b, Ideal.mul_mem_left M c hb, by ring⟩
  · rintro x₁ x₂ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
    exact ⟨m₁ + m₂, Ideal.add_mem M hm₁ hm₂, by ring⟩

/-- **Norm-factorization master lemma.** If `Φ = p(x) + q(x) y ∈ (u(x), y - v(x))` has norm
`p^2 - q^2 (X^r + A) = C c * u * h₀` with `c ≠ 0` and `h₀ ∈ ℤ_[r][X]` monic with `h₀(-A)` a unit,
then the class of `(u(x), y - v(x))` is a difference of classes of two tube-supported ideals. -/
theorem exists_tube_diff_of_norm_factor (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    {u v p q : ℚ_[r][X]} (hum : u.Monic) (hudvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2)
    (hpq : u ∣ p + q * v) {c : ℚ_[r]} (hc : c ≠ 0) {h₀ : ℤ_[r][X]} (hhm : h₀.Monic)
    (hhu : IsUnit (h₀.eval (-(A : ℤ_[r]))))
    (hnorm : p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r])) =
      C c * u * h₀.map PadicInt.Coe.ringHom) :
    ∃ J₁ J₂ : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r])),
      HasTubeSupport r A J₁ ∧ HasTubeSupport r A J₂ ∧
      coordCls r A (mumfordCoordIdeal r A u v) = coordCls r A J₁ - coordCls r A J₂ := by
  set P := mumfordCoordIdeal r A u v
  set Φ : CoordRing ℚ_[r] r (A : ℚ_[r]) :=
    ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])
  set ht := h₀.map PadicInt.Coe.ringHom
  have hht_m : ht.Monic := hhm.map PadicInt.Coe.ringHom
  have hΦ_mem : Φ ∈ P := mem_mumfordCoordIdeal_of_dvd r A hpq
  have hΦ_conj_mul : Φ * conj Φ = ofK r A (C c * u * ht) := by
    have h1 := rep_mul_conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) p q
    have h2 : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p -
        AdjoinRoot.of _ q * AdjoinRoot.root _ = conj Φ := by
      have hc := conj_rep (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) p q
      exact hc.symm
    rw [← h2]
    exact h1.trans (congrArg (ofK r A) hnorm)
  have hprod_ne : C c * u * ht ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) hum.ne_zero) hht_m.ne_zero
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hΦ_conj_mul
    exact hprod_ne (of_injective (hΦ_conj_mul.symm.trans (map_zero (ofK r A)).symm))
  obtain ⟨J', hJ'_eq⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hΦ_mem)
  have hJ'_ne : J' ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mul_bot, Ideal.span_singleton_eq_bot] at hJ'_eq
    exact hΦ_ne hJ'_eq
  set σ := (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom
  have hconj_eq : Ideal.span {conj Φ} = Ideal.map σ P * Ideal.map σ J' := by
    have hm := congrArg (Ideal.map σ) hJ'_eq
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul] at hm
    exact hm
  obtain ⟨q_u, hq_u⟩ := hudvd
  have hP_mul_conj : P * Ideal.map σ P = Ideal.span {ofK r A u} := by
    rw [mumfordCoordIdeal_map_conj]
    exact mumfordCoordIdeal_mul_conj r A (u := q_u) (h := u) (v := v)
      (by rw [hq_u, mul_comm])
  -- Show every x₁ ∈ P * J' and x₂ ∈ Ideal.map σ P * Ideal.map σ J' satisfies
  -- ∃ m ∈ J', x₁ * x₂ = ofK r A u * m (using ring multiplication, avoiding Ideal CommSemiring whnf):
  have hfour_mul : ∀ {x₁ x₂ : CoordRing ℚ_[r] r (A : ℚ_[r])},
      x₁ ∈ P * J' → x₂ ∈ Ideal.map σ P * Ideal.map σ J' →
      ∃ m ∈ J', x₁ * x₂ = ofK r A u * m := by
    intro x₁ x₂ hx₁ hx₂
    refine Submodule.mul_induction_on hx₁ ?_ ?_
    · intro p₁ hp₁ j₁ hj₁
      refine Submodule.mul_induction_on hx₂ ?_ ?_
      · intro p₂ hp₂ j₂ _
        have hp₁₂ : p₁ * p₂ ∈ Ideal.span {ofK r A u} :=
          hP_mul_conj ▸ Ideal.mul_mem_mul hp₁ hp₂
        obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton.mp hp₁₂
        refine ⟨r₀ * (j₁ * j₂), J'.mul_mem_left r₀ (J'.mul_mem_right j₂ hj₁), ?_⟩
        calc (p₁ * j₁) * (p₂ * j₂)
            = (p₁ * p₂) * (j₁ * j₂) := mul_mul_mul_comm p₁ j₁ p₂ j₂
          _ = (ofK r A u * r₀) * (j₁ * j₂) := by rw [hr₀]
          _ = ofK r A u * (r₀ * (j₁ * j₂)) := mul_assoc _ _ _
      · rintro y₁ y₂ ⟨m₁, hm₁, he₁⟩ ⟨m₂, hm₂, he₂⟩
        exact ⟨m₁ + m₂, J'.add_mem hm₁ hm₂, by rw [mul_add, he₁, he₂, mul_add]⟩
    · rintro y₁ y₂ ⟨m₁, hm₁, he₁⟩ ⟨m₂, hm₂, he₂⟩
      exact ⟨m₁ + m₂, J'.add_mem hm₁ hm₂, by rw [add_mul, he₁, he₂, mul_add]⟩
  have hΦ_in : Φ ∈ P * J' := hJ'_eq ▸ Ideal.mem_span_singleton_self Φ
  have hcΦ_in : conj Φ * ofK r A (C c⁻¹) ∈ Ideal.map σ P * Ideal.map σ J' :=
    (Ideal.map σ P * Ideal.map σ J').mul_mem_right (ofK r A (C c⁻¹))
      (hconj_eq ▸ Ideal.mem_span_singleton_self (conj Φ))
  obtain ⟨m, hm_mem, hm_eq⟩ := hfour_mul hΦ_in hcΦ_in
  have hlhs_eq : Φ * (conj Φ * ofK r A (C c⁻¹)) = ofK r A u * ofK r A ht := by
    have hpoly_eq : (C c * u * ht) * C c⁻¹ = u * ht := by
      have hc1 : C c * C c⁻¹ = (1 : ℚ_[r][X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
      calc (C c * u * ht) * C c⁻¹ = (C c * C c⁻¹) * (u * ht) := by ring
        _ = u * ht := by rw [hc1, one_mul]
    rw [← mul_assoc, hΦ_conj_mul, ← map_mul (ofK r A), hpoly_eq, map_mul (ofK r A)]
  have hu_ne_K : ofK r A u ≠ 0 :=
    fun h0 => hum.ne_zero (of_injective (h0.trans (map_zero (ofK r A)).symm))
  have hht_eq_m : ofK r A ht = m := mul_left_cancel₀ hu_ne_K (hlhs_eq.symm.trans hm_eq)
  have hht_mem_J' : ofK r A ht ∈ J' := hht_eq_m ▸ hm_mem
  have hJ'_tube : HasTubeSupport r A J' := ⟨hJ'_ne, h₀, hhm, hhu, hht_mem_J'⟩
  have htop_tube : HasTubeSupport r A ⊤ :=
    ⟨top_ne_bot, 1, monic_one, by rw [eval_one]; exact isUnit_one, Submodule.mem_top⟩
  refine ⟨⊤, J', htop_tube, hJ'_tube, ?_⟩
  have hcls := congrArg (coordCls r A) hJ'_eq
  rw [coordCls_span_singleton, coordCls_mul r A (mumfordCoordIdeal_ne_bot r A u v) hJ'_ne] at hcls
  rw [coordCls_top, zero_sub]
  exact eq_neg_of_add_eq_zero_left hcls.symm

end NormFactor

/-! ## 2. Residue field `AdjoinRoot u` and integral lattice characteristic polynomial -/

section ResidueField

variable (r : ℕ) [Fact r.Prime] [Fact (Odd r)]

/-- Evaluation homomorphism `CoordRing ℚ_[r] r A →+* AdjoinRoot u` sending `x ↦ root u` and
`y ↦ mk u v` when `u ∣ X^r + A - v^2`. -/
private noncomputable def evL (A : ℤ) {u v : ℚ_[r][X]} (hdvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    CoordRing ℚ_[r] r (A : ℚ_[r]) →+* AdjoinRoot u :=
  AdjoinRoot.lift (AdjoinRoot.mk u) (AdjoinRoot.mk u v) (by
    rw [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← map_pow, ← map_sub]
    exact AdjoinRoot.mk_eq_zero.mpr (by
      obtain ⟨q, hq⟩ := hdvd
      exact ⟨-q, by linear_combination -hq⟩))

private theorem evL_ofK (A : ℤ) {u v : ℚ_[r][X]} (hdvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2)
    (p : ℚ_[r][X]) :
    evL r A hdvd (ofK r A p) = AdjoinRoot.mk u p :=
  AdjoinRoot.lift_of _

private theorem evL_y (A : ℤ) {u v : ℚ_[r][X]} (hdvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    evL r A hdvd (CoordRing.y ℚ_[r] r (A : ℚ_[r])) = AdjoinRoot.mk u v :=
  AdjoinRoot.lift_root _

private theorem evL_surjective (A : ℤ) {u v : ℚ_[r][X]} (hdvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    Function.Surjective (evL r A hdvd) := by
  intro z
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  exact ⟨ofK r A p, evL_ofK r A hdvd p⟩

/-- The kernel of `evL` is `mumfordCoordIdeal r A u v`. -/
private theorem ker_evL (A : ℤ) {u v : ℚ_[r][X]} (hdvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    RingHom.ker (evL r A hdvd) = mumfordCoordIdeal r A u v := by
  apply le_antisymm
  · intro z hz
    rw [RingHom.mem_ker] at hz
    obtain ⟨p, q, rfl⟩ := exists_rep z
    change evL r A hdvd (ofK r A p + ofK r A q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) = 0 at hz
    rw [map_add, map_mul, evL_ofK, evL_ofK, evL_y, ← map_mul, ← map_add] at hz
    exact mem_mumfordCoordIdeal_of_dvd r A (AdjoinRoot.mk_eq_zero.mp hz)
  · rw [mumfordCoordIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · change evL r A hdvd (ofK r A u) = 0
      rw [evL_ofK, AdjoinRoot.mk_self]
    · change evL r A hdvd (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - ofK r A v) = 0
      rw [map_sub, evL_y, evL_ofK, sub_self]

/-- When `u` is irreducible, `(mumfordCoordIdeal r A u v).comap (iotaO r A)` is a prime ideal of
`OInt r A`. -/
theorem isPrime_comap_mumford (A : ℤ) {u v : ℚ_[r][X]} (hui : Irreducible u)
    (hdvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    ((mumfordCoordIdeal r A u v).comap (iotaO r A)).IsPrime := by
  haveI : Fact (Irreducible u) := ⟨hui⟩
  have hker : (mumfordCoordIdeal r A u v).comap (iotaO r A) =
      RingHom.ker ((evL r A hdvd).comp (iotaO r A)) := by
    rw [← ker_evL r A hdvd]
    rfl
  rw [hker]
  exact RingHom.ker_isPrime _

/-- Clearing `r`-denominators simultaneously for a finite family in `ℚ_[r]`. -/
theorem exists_pow_mul_family_padicInt {ι : Type*} (s : Finset ι) (f : ι → ℚ_[r]) :
    ∃ (K : ℕ) (g : ι → ℤ_[r]), ∀ i ∈ s, (g i : ℚ_[r]) = (r : ℚ_[r]) ^ K * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨K₁, g₁, hg₁⟩ := ih
    obtain ⟨K₂, z₂, hz₂⟩ := exists_pow_mul_mem_padicInt r (f a)
    refine ⟨K₁ + K₂, fun i => if i = a then (r : ℤ_[r]) ^ K₁ * z₂ else (r : ℤ_[r]) ^ K₂ * g₁ i,
      fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · simp only [ ↓reduceIte, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, hz₂,
        pow_add]
      ring
    · have hne : i ≠ a := fun h => ha (h ▸ his)
      simp only [hne, ↓reduceIte, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
        hg₁ i his, pow_add]
      ring

/-- When `u₀ ∈ ℤ_[r][X]` is monic, `u = u₀.map Coe` is irreducible, and `u ∣ X^r + A - v^2`, the
quotient `M = OInt r A ⧸ (mumfordCoordIdeal r A u v).comap (iotaO r A)` is finite and free over
`ℤ_[r]`, and multiplication by `x` on `M` has characteristic polynomial `u₀`. -/
theorem charpoly_mul_x_comap_mumford (A : ℤ) {u₀ : ℤ_[r][X]} {v : ℚ_[r][X]}
    (hu₀m : u₀.Monic) (hui : Irreducible (u₀.map PadicInt.Coe.ringHom))
    (hdvd : u₀.map PadicInt.Coe.ringHom ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    let I_P := (mumfordCoordIdeal r A (u₀.map PadicInt.Coe.ringHom) v).comap (iotaO r A)
    ∃ (hfree : Module.Free ℤ_[r] (OInt r A ⧸ I_P))
      (hfin : Module.Finite ℤ_[r] (OInt r A ⧸ I_P)),
      @LinearMap.charpoly ℤ_[r] (OInt r A ⧸ I_P) _ _ _ hfree hfin
        (Algebra.lmul ℤ_[r] (OInt r A ⧸ I_P) (Ideal.Quotient.mk I_P (OInt.x r A))) = u₀ := by
  classical
  set u := u₀.map PadicInt.Coe.ringHom
  have hum : u.Monic := hu₀m.map PadicInt.Coe.ringHom
  haveI : Fact (Irreducible u) := ⟨hui⟩
  haveI : Module.Finite ℚ_[r] (AdjoinRoot u) := hum.finite_adjoinRoot
  set P := mumfordCoordIdeal r A u v
  set I_P := P.comap (iotaO r A)
  have hu₀_mem : AdjoinRoot.of _ u₀ ∈ I_P := by
    rw [Ideal.mem_comap]
    change iotaO r A (ofO r A u₀) ∈ P
    rw [iotaO_ofO]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hle : Ideal.span {AdjoinRoot.of _ u₀} ≤ I_P :=
    (Ideal.span_singleton_le_iff_mem I_P).mpr hu₀_mem
  obtain ⟨_, hfin₀⟩ := free_finite_quot_span_monic r A u₀ hu₀m
  let factorL : (OInt r A ⧸ Ideal.span {AdjoinRoot.of _ u₀}) →ₗ[ℤ_[r]] (OInt r A ⧸ I_P) :=
    { toFun := Ideal.Quotient.factor hle
      map_add' := map_add _
      map_smul' := fun c q => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.factor hle (Ideal.Quotient.mk _ (c • z)) =
          c • Ideal.Quotient.factor hle (Ideal.Quotient.mk _ z)
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Algebra.smul_def, Algebra.smul_def,
          map_mul]
        rfl }
  have hfin : Module.Finite ℤ_[r] (OInt r A ⧸ I_P) :=
    Module.Finite.of_surjective factorL (Ideal.Quotient.factor_surjective hle)
  have htf : Module.IsTorsionFree ℤ_[r] (OInt r A ⧸ I_P) := isTorsionFree_quot_comap r A P
  have hfree : Module.Free ℤ_[r] (OInt r A ⧸ I_P) := Module.free_of_finite_type_torsion_free'
  haveI : Module.Free ℤ_[r] (OInt r A ⧸ I_P) := hfree
  haveI : Module.Finite ℤ_[r] (OInt r A ⧸ I_P) := hfin
  refine ⟨hfree, hfin, ?_⟩
  -- Build the injective map φ̄ : (OInt r A ⧸ I_P) →+* AdjoinRoot u
  set φ₀ : OInt r A →+* AdjoinRoot u := (evL r A hdvd).comp (iotaO r A)
  have hker_φ₀ : I_P = RingHom.ker φ₀ := by
    ext z
    simp only [I_P, P, φ₀, Ideal.mem_comap, ← ker_evL r A hdvd, RingHom.mem_ker,
      RingHom.comp_apply]
  let φ : (OInt r A ⧸ I_P) →+* AdjoinRoot u :=
    Ideal.Quotient.lift I_P φ₀ (fun z hz => RingHom.mem_ker.mp (hker_φ₀ ▸ hz))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_φ₀.symm ▸ RingHom.mem_ker.mpr hq)
  have hφ_smul : ∀ (c : ℤ_[r]) (m : OInt r A ⧸ I_P), φ (c • m) = (c : ℚ_[r]) • φ m := by
    intro c m
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℤ_[r] (OInt r A) (OInt r A ⧸ I_P),
      Ideal.Quotient.algebraMap_eq, ← map_mul (Ideal.Quotient.mk I_P)]
    change φ₀ (algebraMap ℤ_[r] (OInt r A) c * z) =
      algebraMap ℚ_[r] (AdjoinRoot u) (c : ℚ_[r]) * φ₀ z
    rw [map_mul φ₀]
    congr 1
    simp [φ₀, evL, iotaO_algebraMap, AdjoinRoot.algebraMap_eq]
  let ι := @Module.Free.ChooseBasisIndex ℤ_[r] (OInt r A ⧸ I_P) _ _ _ hfree
  let b : Module.Basis ι ℤ_[r] (OInt r A ⧸ I_P) :=
    @Module.Free.chooseBasis ℤ_[r] (OInt r A ⧸ I_P) _ _ _ hfree
  haveI : Fintype ι := @Module.Free.ChooseBasisIndex.fintype ℤ_[r] (OInt r A ⧸ I_P) _ _ _ hfree hfin
  -- Show φ ∘ b is a ℚ_[r]-basis of AdjoinRoot u
  have hli : LinearIndependent ℚ_[r] (fun i => φ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    obtain ⟨K, g, hg⟩ := exists_pow_mul_family_padicInt r Finset.univ f
    have hsum_z : φ (∑ j, g j • b j) = 0 := by
      rw [map_sum]
      simp_rw [hφ_smul]
      have hscale : ∑ j, (g j : ℚ_[r]) • φ (b j) = (r : ℚ_[r]) ^ K • ∑ j, f j • φ (b j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hg j hj, mul_smul]
      rw [hscale, hf, smul_zero]
    have hsum0 : ∑ j, g j • b j = 0 := hφ_inj (hsum_z.trans (map_zero φ).symm)
    have hgi : g i = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent g hsum0 i
    have hfi := hg i (Finset.mem_univ i)
    rw [hgi, PadicInt.coe_zero] at hfi
    have hrK : (r : ℚ_[r]) ^ K ≠ 0 :=
      pow_ne_zero K (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
    exact (mul_eq_zero.mp hfi.symm).resolve_left hrK
  have hspan : ⊤ ≤ Submodule.span ℚ_[r] (Set.range (fun i => φ (b i))) := by
    intro y _
    obtain ⟨w, rfl⟩ := evL_surjective r A hdvd y
    obtain ⟨K, z₀, hz₀⟩ := exists_pow_mul_iotaO r A w
    set m₀ := Ideal.Quotient.mk I_P z₀
    have hφ_m₀ : φ m₀ = (r : ℚ_[r]) ^ K • evL r A hdvd w := by
      rw [Algebra.smul_def]
      change evL r A hdvd (iotaO r A z₀) =
        algebraMap ℚ_[r] (AdjoinRoot u) ((r : ℚ_[r]) ^ K) * evL r A hdvd w
      rw [hz₀, map_mul]
      congr 1
      have hrw : (r : CoordRing ℚ_[r] r (A : ℚ_[r])) ^ K = ofK r A (C ((r : ℚ_[r]) ^ K)) := by
        rw [C_pow, map_pow, C_eq_natCast, map_natCast]
      rw [hrw, evL_ofK, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
    have hm₀_eq := b.sum_repr m₀
    have hφ_sum : φ m₀ = ∑ i, (b.repr m₀ i : ℚ_[r]) • φ (b i) := by
      conv_lhs => rw [← hm₀_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hφ_smul _ _
    have hrK : (r : ℚ_[r]) ^ K ≠ 0 :=
      pow_ne_zero K (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
    have hy_eq : evL r A hdvd w = ∑ i, (((r : ℚ_[r]) ^ K)⁻¹ * (b.repr m₀ i : ℚ_[r])) • φ (b i) := by
      have h1 := congrArg (fun t : AdjoinRoot u => ((r : ℚ_[r]) ^ K)⁻¹ • t) (hφ_m₀.symm.trans hφ_sum)
      rw [smul_smul, inv_mul_cancel₀ hrK, one_smul, Finset.smul_sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)
    rw [hy_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bQ : Module.Basis ι ℚ_[r] (AdjoinRoot u) := Module.Basis.mk hli hspan
  have hbQ_apply : ∀ i, bQ i = φ (b i) := fun i => congrFun (Module.Basis.coe_mk hli hspan) i
  set Tx : (OInt r A ⧸ I_P) →ₗ[ℤ_[r]] (OInt r A ⧸ I_P) :=
    Algebra.lmul ℤ_[r] (OInt r A ⧸ I_P) (Ideal.Quotient.mk I_P (OInt.x r A))
  set T_Q : AdjoinRoot u →ₗ[ℚ_[r]] AdjoinRoot u :=
    Algebra.lmul ℚ_[r] (AdjoinRoot u) (AdjoinRoot.root u)
  -- Matrix of T_Q in basis bQ equals (toMatrix b b Tx).map Coe
  have hmat : LinearMap.toMatrix bQ bQ T_Q =
      (LinearMap.toMatrix b b Tx).map PadicInt.Coe.ringHom := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    have hTx_bj : Tx (b j) = ∑ k, b.repr (Tx (b j)) k • b k := (b.sum_repr (Tx (b j))).symm
    have hTQ_bQj : T_Q (bQ j) = ∑ k, (PadicInt.Coe.ringHom (b.repr (Tx (b j)) k)) • bQ k := by
      change AdjoinRoot.root u * bQ j = _
      rw [hbQ_apply j]
      have hroot : AdjoinRoot.root u = φ (Ideal.Quotient.mk I_P (OInt.x r A)) := by
        change AdjoinRoot.root u = evL r A hdvd (iotaO r A (OInt.x r A))
        rw [iotaO_x, show CoordRing.x ℚ_[r] r (A : ℚ_[r]) = ofK r A X from rfl, evL_ofK,
          AdjoinRoot.mk_X]
      rw [hroot, ← map_mul φ]
      change φ (Tx (b j)) = _
      conv_lhs => rw [hTx_bj]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hφ_smul, hbQ_apply k]
      rfl
    rw [hTQ_bQj, bQ.repr_sum_self]
  -- Compute T_Q.charpoly = u
  have hchar_TQ : T_Q.charpoly = u := by
    have hch := LinearMap.aeval_self_charpoly T_Q
    have happ : ∀ p : ℚ_[r][X], ((aeval T_Q) p) 1 = aeval (AdjoinRoot.root u) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f₁ f₂ hf₁ hf₂ =>
        rw [map_add, LinearMap.add_apply, hf₁, hf₂, map_add]
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow,
          aeval_C, aeval_X]
        have hpow : ∀ k : ℕ, (T_Q ^ k) 1 = AdjoinRoot.root u ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ' T_Q k, mul_apply_eq_comp, ih, pow_succ']
            rfl
        rw [mul_apply_eq_comp, hpow n, Module.algebraMap_end_apply, Algebra.smul_def]
    have haeval0 : aeval (AdjoinRoot.root u) T_Q.charpoly = 0 := by
      rw [← happ, hch, LinearMap.zero_apply]
    have hmin : minpoly ℚ_[r] (AdjoinRoot.root u) = u := by
      rw [AdjoinRoot.minpoly_root hum.ne_zero, hum.leadingCoeff, inv_one, C_1, mul_one]
    have hdvd_ch : u ∣ T_Q.charpoly := by
      have hdvd_m := minpoly.dvd ℚ_[r] (AdjoinRoot.root u) haeval0
      rwa [hmin] at hdvd_m
    obtain ⟨w, hw⟩ := hdvd_ch
    have hch_m : T_Q.charpoly.Monic := LinearMap.charpoly_monic T_Q
    have hwm : w.Monic := hum.of_mul_monic_left (hw ▸ hch_m)
    have hdeg_ch : T_Q.charpoly.natDegree = u.natDegree := by
      rw [LinearMap.charpoly_natDegree, (AdjoinRoot.powerBasis hum.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim]
    have hdeg_mul : T_Q.charpoly.natDegree = u.natDegree + w.natDegree := by
      rw [hw, hum.natDegree_mul hwm]
    have hw1 : w = 1 := eq_one_of_monic_natDegree_zero hwm (by omega)
    rw [hw, hw1, mul_one]
  -- Deduce Tx.charpoly = u₀ by injectivity of Coe.ringHom
  apply Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective
  have h1 : (LinearMap.toMatrix b b Tx).charpoly = Tx.charpoly := LinearMap.charpoly_toMatrix Tx b
  have h2 : (LinearMap.toMatrix bQ bQ T_Q).charpoly = T_Q.charpoly :=
    LinearMap.charpoly_toMatrix T_Q bQ
  rw [← h1, ← Matrix.charpoly_map, ← hmat, h2, hchar_TQ]

end ResidueField

/-! ## 3. PID cokernel cardinality over `ℤ_[r]` -/

section PadicIndex

variable (r : ℕ) [Fact r.Prime]

/-- Associated non-zero elements in `ℤ_[r]` have equal valuation. -/
theorem valuation_eq_of_associated {a b : ℤ_[r]} (ha : a ≠ 0) (hass : Associated a b) :
    a.valuation = b.valuation := by
  obtain ⟨u, rfl⟩ := hass
  have hb : a * (u : ℤ_[r]) ≠ 0 := mul_ne_zero ha u.ne_zero
  have hsa := PadicInt.unitCoeff_spec ha
  have hsb := PadicInt.unitCoeff_spec hb
  have heq : ((PadicInt.unitCoeff ha * u : ℤ_[r]ˣ) : ℤ_[r]) * (r : ℤ_[r]) ^ a.valuation =
      (PadicInt.unitCoeff hb : ℤ_[r]) * (r : ℤ_[r]) ^ (a * (u : ℤ_[r])).valuation := by
    calc ((PadicInt.unitCoeff ha : ℤ_[r]) * (u : ℤ_[r])) * (r : ℤ_[r]) ^ a.valuation
        = ((PadicInt.unitCoeff ha : ℤ_[r]) * (r : ℤ_[r]) ^ a.valuation) * (u : ℤ_[r]) := by ring
      _ = a * (u : ℤ_[r]) := by rw [← hsa]
      _ = (PadicInt.unitCoeff hb : ℤ_[r]) * (r : ℤ_[r]) ^ (a * (u : ℤ_[r])).valuation := hsb
  by_contra hne
  rcases lt_trichotomy a.valuation (a * (u : ℤ_[r])).valuation with hlt | he | hgt
  · obtain ⟨d, hd, hsum⟩ : ∃ d > 0, (a * (u : ℤ_[r])).valuation = a.valuation + d :=
      ⟨_, Nat.sub_pos_of_lt hlt, (Nat.add_sub_of_le (le_of_lt hlt)).symm⟩
    have hp_ne : (r : ℤ_[r]) ^ a.valuation ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
    have hcan : ((PadicInt.unitCoeff ha * u : ℤ_[r]ˣ) : ℤ_[r]) =
        (PadicInt.unitCoeff hb : ℤ_[r]) * (r : ℤ_[r]) ^ d := by
      apply mul_right_cancel₀ hp_ne
      rw [heq, hsum, pow_add]
      ring
    obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
    have hdvd : (r : ℤ_[r]) ∣ ((PadicInt.unitCoeff ha * u : ℤ_[r]ˣ) : ℤ_[r]) :=
      ⟨(PadicInt.unitCoeff hb : ℤ_[r]) * (r : ℤ_[r]) ^ j, by rw [hcan, pow_succ']; ring⟩
    have hlt1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hdvd
    have heq1 := PadicInt.isUnit_iff.mp (PadicInt.unitCoeff ha * u).isUnit
    linarith
  · exact hne he
  · obtain ⟨d, hd, hsum⟩ : ∃ d > 0, a.valuation = (a * (u : ℤ_[r])).valuation + d :=
      ⟨_, Nat.sub_pos_of_lt hgt, (Nat.add_sub_of_le (le_of_lt hgt)).symm⟩
    have hp_ne : (r : ℤ_[r]) ^ (a * (u : ℤ_[r])).valuation ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
    have hcan : (PadicInt.unitCoeff hb : ℤ_[r]) =
        ((PadicInt.unitCoeff ha * u : ℤ_[r]ˣ) : ℤ_[r]) * (r : ℤ_[r]) ^ d := by
      apply mul_right_cancel₀ hp_ne
      rw [← heq, hsum, pow_add]
      ring
    obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
    have hdvd : (r : ℤ_[r]) ∣ (PadicInt.unitCoeff hb : ℤ_[r]) :=
      ⟨((PadicInt.unitCoeff ha * u : ℤ_[r]ˣ) : ℤ_[r]) * (r : ℤ_[r]) ^ j,
        by rw [hcan, pow_succ']; ring⟩
    have hlt1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hdvd
    have heq1 := PadicInt.isUnit_iff.mp (PadicInt.unitCoeff hb).isUnit
    linarith

/-- Valuation of a product of non-zero `r`-adic integers is the sum of their valuations. -/
theorem valuation_mul_padicInt {a b : ℤ_[r]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).valuation = a.valuation + b.valuation := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hsa := PadicInt.unitCoeff_spec ha
  have hsb := PadicInt.unitCoeff_spec hb
  set k := a.valuation + b.valuation
  set uab : ℤ_[r]ˣ := PadicInt.unitCoeff ha * PadicInt.unitCoeff hb
  have hass : Associated (a * b) ((r : ℤ_[r]) ^ k) := by
    refine ⟨uab⁻¹, ?_⟩
    have hmul : a * b = (uab : ℤ_[r]) * (r : ℤ_[r]) ^ k := by
      conv_lhs => rw [hsa, hsb]
      simp only [uab, k, pow_add, Units.val_mul]
      ring
    have hu_inv : (uab : ℤ_[r]) * (↑uab⁻¹ : ℤ_[r]) = 1 := Units.mul_inv uab
    calc (a * b) * (↑uab⁻¹ : ℤ_[r])
        = ((uab : ℤ_[r]) * (↑uab⁻¹ : ℤ_[r])) * (r : ℤ_[r]) ^ k := by rw [hmul]; ring
      _ = (r : ℤ_[r]) ^ k := by rw [hu_inv, one_mul]
  rw [valuation_eq_of_associated r hab hass]
  have hrk_ne : (r : ℤ_[r]) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
  have hspec := PadicInt.unitCoeff_spec hrk_ne
  set vk := ((r : ℤ_[r]) ^ k).valuation
  change vk = k
  by_contra hne
  rcases lt_trichotomy vk k with hlt | he | hgt
  · obtain ⟨d, hd, hsum⟩ : ∃ d > 0, k = vk + d :=
      ⟨_, Nat.sub_pos_of_lt hlt, (Nat.add_sub_of_le (le_of_lt hlt)).symm⟩
    have hp_ne : (r : ℤ_[r]) ^ vk ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
    have hcan : (PadicInt.unitCoeff hrk_ne : ℤ_[r]) = (r : ℤ_[r]) ^ d := by
      apply mul_right_cancel₀ hp_ne
      calc (PadicInt.unitCoeff hrk_ne : ℤ_[r]) * (r : ℤ_[r]) ^ vk
          = (r : ℤ_[r]) ^ k := hspec.symm
        _ = (r : ℤ_[r]) ^ d * (r : ℤ_[r]) ^ vk := by rw [hsum, pow_add, mul_comm]
    obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
    have hdvd : (r : ℤ_[r]) ∣ (PadicInt.unitCoeff hrk_ne : ℤ_[r]) :=
      ⟨(r : ℤ_[r]) ^ j, by rw [hcan, pow_succ', mul_comm]⟩
    have hlt1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hdvd
    have heq1 := PadicInt.isUnit_iff.mp (PadicInt.unitCoeff hrk_ne).isUnit
    linarith
  · exact hne he
  · obtain ⟨d, hd, hsum⟩ : ∃ d > 0, vk = k + d :=
      ⟨_, Nat.sub_pos_of_lt hgt, (Nat.add_sub_of_le (le_of_lt hgt)).symm⟩
    have hpow_vk : (r : ℤ_[r]) ^ vk = (r : ℤ_[r]) ^ d * (r : ℤ_[r]) ^ k := by
      rw [hsum, pow_add, mul_comm]
    have hcan : (1 : ℤ_[r]) = (PadicInt.unitCoeff hrk_ne : ℤ_[r]) * (r : ℤ_[r]) ^ d := by
      apply mul_right_cancel₀ hrk_ne
      calc (1 : ℤ_[r]) * (r : ℤ_[r]) ^ k
          = (r : ℤ_[r]) ^ k := one_mul _
        _ = (PadicInt.unitCoeff hrk_ne : ℤ_[r]) * (r : ℤ_[r]) ^ vk := hspec
        _ = (PadicInt.unitCoeff hrk_ne : ℤ_[r]) * ((r : ℤ_[r]) ^ d * (r : ℤ_[r]) ^ k) :=
            congrArg _ hpow_vk
        _ = ((PadicInt.unitCoeff hrk_ne : ℤ_[r]) * (r : ℤ_[r]) ^ d) * (r : ℤ_[r]) ^ k :=
            (mul_assoc _ _ _).symm
    obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
    have hdvd : (r : ℤ_[r]) ∣ (1 : ℤ_[r]) :=
      ⟨(PadicInt.unitCoeff hrk_ne : ℤ_[r]) * (r : ℤ_[r]) ^ j, by
        rw [hcan, pow_succ']; ring⟩
    have hlt1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hdvd
    rw [norm_one] at hlt1
    linarith

theorem valuation_prod_padicInt {ι : Type*} (s : Finset ι) (f : ι → ℤ_[r])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).valuation = ∑ i ∈ s, (f i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    have h1 : (1 : ℤ_[r]) ≠ 0 := one_ne_zero
    have hmul := valuation_mul_padicInt r h1 h1
    rw [one_mul] at hmul
    omega
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hprod_ne : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [valuation_mul_padicInt r hfa hprod_ne, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- For `c ≠ 0` in `ℤ_[r]`, `Nat.card (ℤ_[r] ⧸ Ideal.span {c}) = r ^ c.valuation`. -/
theorem natCard_quot_span_padicInt {c : ℤ_[r]} (hc : c ≠ 0) :
    Nat.card (ℤ_[r] ⧸ Ideal.span {c}) = r ^ c.valuation := by
  set k := c.valuation
  have hspec := PadicInt.unitCoeff_spec hc
  have hspan_eq : Ideal.span {c} = Ideal.span {(r : ℤ_[r]) ^ k} := by
    conv_lhs => rw [hspec]
    exact Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hc).isUnit ((r : ℤ_[r]) ^ k)
  have hker : RingHom.ker (PadicInt.toZModPow k : ℤ_[r] →+* ZMod (r ^ k)) =
      Ideal.span {(r : ℤ_[r]) ^ k} := PadicInt.ker_toZModPow k
  have hsurj : Function.Surjective (PadicInt.toZModPow k : ℤ_[r] →+* ZMod (r ^ k)) := by
    intro z
    refine ⟨(z.val : ℤ_[r]), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [hspan_eq, ← hker]
  have hequiv := RingHom.quotientKerEquivOfSurjective hsurj
  haveI : NeZero (r ^ k) := ⟨pow_ne_zero k (Fact.out : r.Prime).ne_zero⟩
  rw [Nat.card_congr hequiv.toEquiv, Nat.card_zmod]

/-- **PID index formula over `ℤ_[r]`.** For any finite free `ℤ_[r]`-module `V` and endomorphism
`F : V →ₗ[ℤ_[r]] V` with `LinearMap.det F ≠ 0`,
`Nat.card (V ⧸ LinearMap.range F) = r ^ (LinearMap.det F).valuation`. -/
theorem natCard_quot_range_eq_pow_valuation_det {V : Type*} [AddCommGroup V] [Module ℤ_[r] V]
    [Module.Free ℤ_[r] V] [Module.Finite ℤ_[r] V] (F : V →ₗ[ℤ_[r]] V)
    (hdet : LinearMap.det F ≠ 0) :
    Nat.card (V ⧸ LinearMap.range F) = r ^ (LinearMap.det F).valuation := by
  classical
  let b := Module.Free.chooseBasis ℤ_[r] V
  -- Injectivity of F from Cramer's rule (adjugate * M = det • 1):
  have hF_inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    set M := LinearMap.toMatrix b b F
    have hdetM : M.det = LinearMap.det F := LinearMap.det_toMatrix b F
    have hMv : M.mulVec (fun i => b.repr v i) = 0 := by
      have h1 := LinearMap.toMatrix_mulVec_repr b b F v
      rw [hv, map_zero] at h1
      exact h1
    have hadj := congrArg (fun w => M.adjugate.mulVec w) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, hdetM] at hadj
    apply b.repr.injective
    rw [map_zero]
    refine Finsupp.ext fun i => ?_
    have hi := congrArg (fun f => f i) hadj
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hdet
  set N := LinearMap.range F
  let eF : V ≃ₗ[ℤ_[r]] N := LinearEquiv.ofInjective F hF_inj
  have hrank : Module.finrank ℤ_[r] N = Module.finrank ℤ_[r] V := eF.symm.finrank_eq
  let a := Submodule.smithNormalFormCoeffs b hrank
  let b' := Submodule.smithNormalFormTopBasis b hrank
  let ab := Submodule.smithNormalFormBotBasis b hrank
  have ab_eq := Submodule.smithNormalFormBotBasis_def b hrank
  let e' : V ≃ₗ[ℤ_[r]] N := b'.equiv ab (Equiv.refl _)
  let f : V →ₗ[ℤ_[r]] V := N.subtype.comp (e' : V →ₗ[ℤ_[r]] N)
  have hF_comp : N.subtype.comp (eF : V →ₗ[ℤ_[r]] N) = F := by
    ext x
    rfl
  have hass : Associated (LinearMap.det F) (LinearMap.det f) := by
    rw [← hF_comp]
    exact LinearMap.associated_det_comp_equiv N.subtype eF e'
  have ha_diag : LinearMap.toMatrix b' b' f = Matrix.diagonal a := by
    ext i j
    have hfi : f (b' j) = a j • b' j := by
      change (b'.equiv ab (Equiv.refl _) (b' j) : V) = a j • b' j
      rw [b'.equiv_apply, Equiv.refl_apply]
      exact ab_eq j
    rw [LinearMap.toMatrix_apply, hfi, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply]
    by_cases hij : j = i
    · subst hij
      simp
    · have hij' : i ≠ j := Ne.symm hij
      simp [hij, hij']
  have hdet_f : LinearMap.det f = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b' f, ha_diag, Matrix.det_diagonal]
  have ha_ne : ∀ i, a i ≠ 0 := fun i => Submodule.smithNormalFormCoeffs_ne_zero b hrank i
  have hval_eq : (LinearMap.det F).valuation = ∑ i, (a i).valuation := by
    rw [valuation_eq_of_associated r hdet hass, hdet_f]
    exact valuation_prod_padicInt r Finset.univ a (fun i _ => ha_ne i)
  have hequiv_quot := N.quotientEquivPiSpan b hrank
  rw [Nat.card_congr hequiv_quot.toEquiv, Nat.card_pi, hval_eq]
  have hcard_i : ∀ i,
      Nat.card (ℤ_[r] ⧸ Submodule.span ℤ_[r] ({a i} : Set ℤ_[r])) = r ^ (a i).valuation :=
    fun i => natCard_quot_span_padicInt r (ha_ne i)
  calc ∏ i, Nat.card (ℤ_[r] ⧸ Submodule.span ℤ_[r] ({a i} : Set ℤ_[r]))
      = ∏ i, r ^ (a i).valuation := Finset.prod_congr rfl fun i _ => hcard_i i
    _ = r ^ ∑ i, (a i).valuation := Finset.prod_pow_eq_pow_sum _ _ _

/-- Valuation of `(r : ℤ_[r])` is `1`. -/
theorem valuation_natCast_r : (r : ℤ_[r]).valuation = 1 := by
  have hr_ne : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero
  have hspec := PadicInt.unitCoeff_spec hr_ne
  set vr := (r : ℤ_[r]).valuation
  change vr = 1
  by_contra hne
  rcases lt_trichotomy vr 1 with hlt | he | hgt
  · have hv0 : vr = 0 := by omega
    have hr_eq : (r : ℤ_[r]) = (PadicInt.unitCoeff hr_ne : ℤ_[r]) := by
      calc (r : ℤ_[r]) = (PadicInt.unitCoeff hr_ne : ℤ_[r]) * (r : ℤ_[r]) ^ vr := hspec
        _ = (PadicInt.unitCoeff hr_ne : ℤ_[r]) * 1 := by rw [hv0, pow_zero]
        _ = (PadicInt.unitCoeff hr_ne : ℤ_[r]) := mul_one _
    have hu := PadicInt.isUnit_iff.mp (hr_eq.symm ▸ (PadicInt.unitCoeff hr_ne).isUnit)
    have hrn : ‖(r : ℤ_[r])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd (r : ℤ_[r])).mpr dvd_rfl
    linarith
  · exact hne he
  · obtain ⟨d, hd, hsum⟩ : ∃ d > 0, vr = 1 + d :=
      ⟨vr - 1, Nat.sub_pos_of_lt hgt, (Nat.add_sub_of_le (le_of_lt hgt)).symm⟩
    have hpow : (r : ℤ_[r]) ^ vr = (r : ℤ_[r]) ^ d * (r : ℤ_[r]) := by
      rw [hsum, pow_add, pow_one, mul_comm]
    have hcan : (1 : ℤ_[r]) = (PadicInt.unitCoeff hr_ne : ℤ_[r]) * (r : ℤ_[r]) ^ d := by
      apply mul_right_cancel₀ hr_ne
      calc (1 : ℤ_[r]) * (r : ℤ_[r]) = (r : ℤ_[r]) := one_mul _
        _ = (PadicInt.unitCoeff hr_ne : ℤ_[r]) * (r : ℤ_[r]) ^ vr := hspec
        _ = (PadicInt.unitCoeff hr_ne : ℤ_[r]) * ((r : ℤ_[r]) ^ d * (r : ℤ_[r])) :=
            congrArg _ hpow
        _ = ((PadicInt.unitCoeff hr_ne : ℤ_[r]) * (r : ℤ_[r]) ^ d) * (r : ℤ_[r]) :=
            (mul_assoc _ _ _).symm
    obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
    have hdvd : (r : ℤ_[r]) ∣ 1 :=
      ⟨(PadicInt.unitCoeff hr_ne : ℤ_[r]) * (r : ℤ_[r]) ^ j, by rw [hcan, pow_succ']; ring⟩
    have hlt1 := (PadicInt.norm_lt_one_iff_dvd 1).mpr hdvd
    rw [norm_one] at hlt1
    linarith

end PadicIndex

/-! ## 4. Moving higher-degree cusp primes (`MoveCuspIrred`, proved) -/

section CuspMoving

/-- The quadratic ring `ℤ_[r][ϖ] / (ϖ^2 - π)` represented explicitly as pairs `(re, im)` so ring
and `ℤ_[r]`-module operations elaborate without `AdjoinRoot` quotient overhead. -/
private structure CuspDVR (r : ℕ) [Fact r.Prime] (π : ℤ_[r]) where
  re : ℤ_[r]
  im : ℤ_[r]

namespace CuspDVR

section RingStruct

variable {r : ℕ} [Fact r.Prime] {π : ℤ_[r]}

@[ext]
private theorem ext {x y : CuspDVR r π} (h₁ : x.re = y.re) (h₂ : x.im = y.im) : x = y := by
  cases x; cases y; congr

private noncomputable def mulAux (x y : CuspDVR r π) : CuspDVR r π :=
  ⟨x.re * y.re + π * x.im * y.im, x.re * y.im + x.im * y.re⟩

private noncomputable instance : CommRing (CuspDVR r π) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul := mulAux
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  nsmul_zero a := ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n a := ext (succ_nsmul _ n) (succ_nsmul _ n)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' a := ext (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  mul_assoc a b c := ext
    (show (a.re * b.re + π * a.im * b.im) * c.re + π * (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re + π * b.im * c.im) + π * a.im * (b.re * c.im + b.im * c.re) by ring)
    (show (a.re * b.re + π * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + π * b.im * c.im) by ring)
  one_mul a := ext
    (show 1 * a.re + π * 0 * a.im = a.re by ring)
    (show 1 * a.im + 0 * a.re = a.im by ring)
  mul_one a := ext
    (show a.re * 1 + π * a.im * 0 = a.re by ring)
    (show a.re * 0 + a.im * 1 = a.im by ring)
  zero_mul a := ext
    (show 0 * a.re + π * 0 * a.im = 0 by ring)
    (show 0 * a.im + 0 * a.re = 0 by ring)
  mul_zero a := ext
    (show a.re * 0 + π * a.im * 0 = 0 by ring)
    (show a.re * 0 + a.im * 0 = 0 by ring)
  left_distrib a b c := ext
    (show a.re * (b.re + c.re) + π * a.im * (b.im + c.im) =
      (a.re * b.re + π * a.im * b.im) + (a.re * c.re + π * a.im * c.im) by ring)
    (show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re) by ring)
  right_distrib a b c := ext
    (show (a.re + b.re) * c.re + π * (a.im + b.im) * c.im =
      (a.re * c.re + π * a.im * c.im) + (b.re * c.re + π * b.im * c.im) by ring)
    (show (a.re + b.re) * c.im + (a.im + b.im) * c.re =
      (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re) by ring)
  mul_comm a b := ext
    (show a.re * b.re + π * a.im * b.im = b.re * a.re + π * b.im * a.im by ring)
    (show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re by ring)
  natCast_zero := ext Nat.cast_zero rfl
  natCast_succ n := ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := ext rfl rfl
  intCast_negSucc n := ext (Int.cast_negSucc n) neg_zero.symm

@[simp] private theorem zero_re : (0 : CuspDVR r π).re = 0 := rfl
@[simp] private theorem zero_im : (0 : CuspDVR r π).im = 0 := rfl
@[simp] private theorem one_re : (1 : CuspDVR r π).re = 1 := rfl
@[simp] private theorem one_im : (1 : CuspDVR r π).im = 0 := rfl
@[simp] private theorem add_re (x y : CuspDVR r π) : (x + y).re = x.re + y.re := rfl
@[simp] private theorem add_im (x y : CuspDVR r π) : (x + y).im = x.im + y.im := rfl
@[simp] private theorem neg_re (x : CuspDVR r π) : (-x).re = -x.re := rfl
@[simp] private theorem neg_im (x : CuspDVR r π) : (-x).im = -x.im := rfl
@[simp] private theorem sub_re (x y : CuspDVR r π) : (x - y).re = x.re - y.re := rfl
@[simp] private theorem sub_im (x y : CuspDVR r π) : (x - y).im = x.im - y.im := rfl
@[simp] private theorem mul_re (x y : CuspDVR r π) :
    (x * y).re = x.re * y.re + π * x.im * y.im := rfl
@[simp] private theorem mul_im (x y : CuspDVR r π) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

private noncomputable def ofPadicInt : ℤ_[r] →+* CuspDVR r π where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

private noncomputable instance : Algebra ℤ_[r] (CuspDVR r π) :=
  ofPadicInt.toAlgebra

@[simp] private theorem algebraMap_apply (c : ℤ_[r]) :
    algebraMap ℤ_[r] (CuspDVR r π) c = ⟨c, 0⟩ := rfl

@[simp] private theorem smul_re (c : ℤ_[r]) (x : CuspDVR r π) : (c • x).re = c * x.re := by
  rw [Algebra.smul_def, algebraMap_apply, mul_re]
  dsimp
  ring

@[simp] private theorem smul_im (c : ℤ_[r]) (x : CuspDVR r π) : (c • x).im = c * x.im := by
  rw [Algebra.smul_def, algebraMap_apply, mul_im]
  dsimp
  ring

/-- Linear equivalence `CuspDVR r π ≃ₗ[ℤ_[r]] (Fin 2 → ℤ_[r])`. -/
private noncomputable def equivFinTwo : CuspDVR r π ≃ₗ[ℤ_[r]] (Fin 2 → ℤ_[r]) where
  toFun x := ![x.re, x.im]
  invFun f := ⟨f 0, f 1⟩
  left_inv x := by ext <;> rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' c x := by
    funext i
    fin_cases i <;> simp

private instance : Module.Free ℤ_[r] (CuspDVR r π) :=
  Module.Free.of_equiv equivFinTwo.symm

private instance : Module.Finite ℤ_[r] (CuspDVR r π) :=
  Module.Finite.equiv equivFinTwo.symm

/-- The uniformizer `ϖ = ⟨0, 1⟩` with `ϖ ^ 2 = π`. -/
private noncomputable def unif : CuspDVR r π := ⟨0, 1⟩

private theorem unif_sq : (unif : CuspDVR r π) ^ 2 = algebraMap ℤ_[r] (CuspDVR r π) π := by
  rw [sq]
  ext <;> simp [unif]

/-- The quadratic norm `re^2 - π * im^2 : ℤ_[r]`. -/
private noncomputable def norm (x : CuspDVR r π) : ℤ_[r] :=
  x.re ^ 2 - π * x.im ^ 2

private theorem norm_mul (x y : CuspDVR r π) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_re, mul_im]
  ring

private theorem norm_algebraMap (c : ℤ_[r]) :
    norm (algebraMap ℤ_[r] (CuspDVR r π) c) = c ^ 2 := by
  simp [norm]

private theorem norm_unif : norm (unif : CuspDVR r π) = -π := by
  simp [norm, unif]

private theorem isUnit_of_isUnit_norm {x : CuspDVR r π} (hu : IsUnit (norm x)) :
    IsUnit x := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap ℤ_[r] (CuspDVR r π) v * ⟨x.re, -x.im⟩, ?_⟩
  have hprod : x * ⟨x.re, -x.im⟩ = algebraMap ℤ_[r] (CuspDVR r π) (norm x) := by
    ext <;> simp [norm] <;> ring
  calc x * (algebraMap ℤ_[r] (CuspDVR r π) v * ⟨x.re, -x.im⟩)
      = (x * ⟨x.re, -x.im⟩) * algebraMap ℤ_[r] (CuspDVR r π) v := by ring
    _ = algebraMap ℤ_[r] (CuspDVR r π) (norm x * v) := by rw [hprod, ← map_mul]
    _ = 1 := by rw [hv, map_one]

/-- When `π = u_c * r` (`u_c` a unit in `ℤ_[r]`), every `z ≠ 0` in `CuspDVR r π` has `norm z ≠ 0`
and factors as `u_z * unif ^ (norm z).valuation` for a unit `u_z`. -/
private theorem exists_unit_mul_unif_pow {u_c : ℤ_[r]ˣ}
    (hπ : π = (u_c : ℤ_[r]) * (r : ℤ_[r])) {z : CuspDVR r π} (hz : z ≠ 0) :
    norm z ≠ 0 ∧ ∃ u_z : CuspDVR r π, IsUnit u_z ∧
      z = u_z * (unif : CuspDVR r π) ^ (norm z).valuation := by
  have hr_ne : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero
  have hπ_ne : π ≠ 0 := by rw [hπ]; exact mul_ne_zero u_c.ne_zero hr_ne
  have hr_val : (r : ℤ_[r]).valuation = 1 := valuation_natCast_r r
  have hneg_π_val : (-π).valuation = 1 := by
    have hass : Associated (r : ℤ_[r]) (-π) := ⟨-u_c, by rw [hπ]; simp; ring⟩
    exact (valuation_eq_of_associated r hr_ne hass).symm.trans hr_val
  have hr_unif : ∀ k : ℕ, algebraMap ℤ_[r] (CuspDVR r π) ((r : ℤ_[r]) ^ k) =
      algebraMap ℤ_[r] (CuspDVR r π) ((↑u_c⁻¹ : ℤ_[r]) ^ k) * (unif : CuspDVR r π) ^ (2 * k) := by
    intro k
    have h1 : algebraMap ℤ_[r] (CuspDVR r π) (r : ℤ_[r]) =
        algebraMap ℤ_[r] (CuspDVR r π) (↑u_c⁻¹ : ℤ_[r]) * (unif : CuspDVR r π) ^ 2 := by
      rw [unif_sq, ← map_mul, hπ, ← mul_assoc, Units.inv_mul, one_mul]
    rw [map_pow, h1, mul_pow, ← pow_mul, mul_comm 2 k, ← map_pow]
  have hunit_val0 : ∀ {w : ℤ_[r]}, IsUnit w → w.valuation = 0 := by
    intro w hw
    have hw_ne : w ≠ 0 := hw.ne_zero
    have hass : Associated (1 : ℤ_[r]) w := ⟨hw.unit, by simp⟩
    have h1_val : (1 : ℤ_[r]).valuation = 0 := by
      have hm := valuation_mul_padicInt r one_ne_zero one_ne_zero
      rw [one_mul] at hm
      omega
    exact (valuation_eq_of_associated r one_ne_zero hass).symm.trans h1_val
  set a := z.re
  set b := z.im
  have hz_eq : z = ⟨a, b⟩ := rfl
  by_cases hb0 : b = 0
  · have ha0 : a ≠ 0 := fun ha => hz (by ext <;> simp [a, b, ha, hb0])
    set ka := a.valuation
    set ua := PadicInt.unitCoeff ha0
    have ha_spec : a = (ua : ℤ_[r]) * (r : ℤ_[r]) ^ ka := PadicInt.unitCoeff_spec ha0
    have hnz : norm z = a ^ 2 := by simp [norm, a, b, hb0]
    have hnz_ne : norm z ≠ 0 := by rw [hnz]; exact pow_ne_zero 2 ha0
    have hnz_val : (norm z).valuation = 2 * ka := by
      rw [hnz, sq, valuation_mul_padicInt r ha0 ha0]
      change ka + ka = 2 * ka
      ring
    refine ⟨hnz_ne, algebraMap ℤ_[r] (CuspDVR r π) ((ua : ℤ_[r]) * (↑u_c⁻¹ : ℤ_[r]) ^ ka),
      (ua.isUnit.mul (u_c⁻¹.isUnit.pow ka)).map _, ?_⟩
    have hz_alg : z = algebraMap ℤ_[r] (CuspDVR r π) a := ext rfl hb0
    rw [hnz_val, hz_alg, ha_spec, map_mul, hr_unif ka, ← mul_assoc, ← map_mul]
  · by_cases ha0 : a = 0
    · set kb := b.valuation
      set ub := PadicInt.unitCoeff hb0
      have hb_spec : b = (ub : ℤ_[r]) * (r : ℤ_[r]) ^ kb := PadicInt.unitCoeff_spec hb0
      have hnz : norm z = (-π) * b ^ 2 := by
        change a ^ 2 - π * b ^ 2 = (-π) * b ^ 2
        rw [ha0]
        ring
      have hnz_ne : norm z ≠ 0 := by
        rw [hnz]
        exact mul_ne_zero (neg_ne_zero.mpr hπ_ne) (pow_ne_zero 2 hb0)
      have hnz_val : (norm z).valuation = 2 * kb + 1 := by
        rw [hnz, valuation_mul_padicInt r (neg_ne_zero.mpr hπ_ne) (pow_ne_zero 2 hb0), hneg_π_val,
          sq, valuation_mul_padicInt r hb0 hb0]
        change 1 + (kb + kb) = 2 * kb + 1
        ring
      refine ⟨hnz_ne, algebraMap ℤ_[r] (CuspDVR r π) ((ub : ℤ_[r]) * (↑u_c⁻¹ : ℤ_[r]) ^ kb),
        (ub.isUnit.mul (u_c⁻¹.isUnit.pow kb)).map _, ?_⟩
      have hz_alg : z = algebraMap ℤ_[r] (CuspDVR r π) b * unif := ext (by simp [a, ha0, unif]) (by simp [b, unif])
      rw [hnz_val, hz_alg, hb_spec, map_mul, hr_unif kb, pow_succ (unif : CuspDVR r π) (2 * kb)]
      calc algebraMap ℤ_[r] (CuspDVR r π) (ub : ℤ_[r]) *
            (algebraMap ℤ_[r] (CuspDVR r π) ((↑u_c⁻¹ : ℤ_[r]) ^ kb) * unif ^ (2 * kb)) * unif
          = (algebraMap ℤ_[r] (CuspDVR r π) (ub : ℤ_[r]) *
              algebraMap ℤ_[r] (CuspDVR r π) ((↑u_c⁻¹ : ℤ_[r]) ^ kb)) *
              (unif ^ (2 * kb) * unif) := by ring
        _ = algebraMap ℤ_[r] (CuspDVR r π) ((ub : ℤ_[r]) * (↑u_c⁻¹ : ℤ_[r]) ^ kb) *
              (unif ^ (2 * kb) * unif) := by rw [← map_mul]
    · set ka := a.valuation
      set ua := PadicInt.unitCoeff ha0
      have ha_spec : a = (ua : ℤ_[r]) * (r : ℤ_[r]) ^ ka := PadicInt.unitCoeff_spec ha0
      set kb := b.valuation
      set ub := PadicInt.unitCoeff hb0
      have hb_spec : b = (ub : ℤ_[r]) * (r : ℤ_[r]) ^ kb := PadicInt.unitCoeff_spec hb0
      by_cases hle : ka ≤ kb
      · set b' : ℤ_[r] := (ub : ℤ_[r]) * (r : ℤ_[r]) ^ (kb - ka)
        have hb_eq : b = (r : ℤ_[r]) ^ ka * b' := by
          simp only [b']
          rw [hb_spec, mul_comm ((r : ℤ_[r]) ^ ka), mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        set w₀ : CuspDVR r π := ⟨(ua : ℤ_[r]), b'⟩
        have hw₀_norm_unit : IsUnit (norm w₀) := by
          refine LogUnique.isUnit_of_dvd_sub (ua.isUnit.pow 2) ?_
          exact ⟨-(u_c : ℤ_[r]) * b' ^ 2, by simp only [norm, w₀, hπ]; ring⟩
        have hw₀_unit : IsUnit w₀ := isUnit_of_isUnit_norm hw₀_norm_unit
        have hz_fac : z = algebraMap ℤ_[r] (CuspDVR r π) ((r : ℤ_[r]) ^ ka) * w₀ := by
          ext
          · simp [a, w₀, ha_spec, mul_comm]
          · simp [b, w₀, hb_eq]
        have hrka_ne : (r : ℤ_[r]) ^ ka ≠ 0 := pow_ne_zero ka hr_ne
        have hr2ka_val : (((r : ℤ_[r]) ^ ka) ^ 2).valuation = 2 * ka := by
          have h1 : (((r : ℤ_[r]) ^ ka) ^ 2) = (r : ℤ_[r]) ^ (2 * ka) := by
            rw [← pow_mul, mul_comm]
          rw [h1]
          induction (2 * ka) with
          | zero =>
            simp only [pow_zero]
            exact hunit_val0 isUnit_one
          | succ m ih =>
            rw [pow_succ, valuation_mul_padicInt r (pow_ne_zero m hr_ne) hr_ne, ih, hr_val]
        have hnz_eq : norm z = ((r : ℤ_[r]) ^ ka) ^ 2 * norm w₀ := by
          rw [hz_fac, norm_mul, norm_algebraMap]
        have hnz_ne : norm z ≠ 0 := by
          rw [hnz_eq]
          exact mul_ne_zero (pow_ne_zero 2 hrka_ne) hw₀_norm_unit.ne_zero
        have hnz_val : (norm z).valuation = 2 * ka := by
          rw [hnz_eq, valuation_mul_padicInt r (pow_ne_zero 2 hrka_ne) hw₀_norm_unit.ne_zero,
            hr2ka_val, hunit_val0 hw₀_norm_unit, add_zero]
        refine ⟨hnz_ne, algebraMap ℤ_[r] (CuspDVR r π) ((↑u_c⁻¹ : ℤ_[r]) ^ ka) * w₀,
          ((u_c⁻¹.isUnit.pow ka).map _).mul hw₀_unit, ?_⟩
        rw [hnz_val, hz_fac, hr_unif ka]
        ring
      · have hlt : kb < ka := not_le.mp hle
        set a' : ℤ_[r] := (ua : ℤ_[r]) * (r : ℤ_[r]) ^ (ka - (kb + 1))
        have ha_eq : a = (r : ℤ_[r]) ^ kb * ((r : ℤ_[r]) * a') := by
          simp only [a']
          have hexp : kb + (1 + (ka - (kb + 1))) = ka := by omega
          calc a = (ua : ℤ_[r]) * (r : ℤ_[r]) ^ (kb + (1 + (ka - (kb + 1)))) := by
                rw [ha_spec, hexp]
            _ = (r : ℤ_[r]) ^ kb * ((r : ℤ_[r]) * ((ua : ℤ_[r]) * (r : ℤ_[r]) ^ (ka - (kb + 1)))) := by
                rw [pow_add, pow_add, pow_one]; ring
        set w₁ : CuspDVR r π := ⟨(ub : ℤ_[r]), (↑u_c⁻¹ : ℤ_[r]) * a'⟩
        have hw₁_norm_unit : IsUnit (norm w₁) := by
          refine LogUnique.isUnit_of_dvd_sub (ub.isUnit.pow 2) ?_
          exact ⟨-(u_c : ℤ_[r]) * ((↑u_c⁻¹ : ℤ_[r]) * a') ^ 2, by
            simp only [norm, w₁, hπ]; ring⟩
        have hw₁_unit : IsUnit w₁ := isUnit_of_isUnit_norm hw₁_norm_unit
        have hπ_uc : π * (↑u_c⁻¹ : ℤ_[r]) = (r : ℤ_[r]) := by
          rw [hπ, mul_comm (u_c : ℤ_[r]), mul_assoc, Units.mul_inv, mul_one]
        have hz_fac : z = algebraMap ℤ_[r] (CuspDVR r π) ((r : ℤ_[r]) ^ kb) * (w₁ * unif) := by
          refine ext ?_ ?_
          · simp only [algebraMap_apply, mul_re, mul_im, w₁, unif]
            change a = _
            rw [ha_eq]
            linear_combination -((r : ℤ_[r]) ^ kb * a') * hπ_uc
          · simp only [algebraMap_apply, mul_im, mul_re, w₁, unif]
            change b = _
            rw [hb_spec]
            ring
        have hrkb_ne : (r : ℤ_[r]) ^ kb ≠ 0 := pow_ne_zero kb hr_ne
        have hr2kb_val : (((r : ℤ_[r]) ^ kb) ^ 2).valuation = 2 * kb := by
          have h1 : (((r : ℤ_[r]) ^ kb) ^ 2) = (r : ℤ_[r]) ^ (2 * kb) := by
            rw [← pow_mul, mul_comm]
          rw [h1]
          induction (2 * kb) with
          | zero =>
            simp only [pow_zero]
            exact hunit_val0 isUnit_one
          | succ m ih =>
            rw [pow_succ, valuation_mul_padicInt r (pow_ne_zero m hr_ne) hr_ne, ih, hr_val]
        have hnz_eq : norm z = ((r : ℤ_[r]) ^ kb) ^ 2 * (norm w₁ * (-π)) := by
          rw [hz_fac, norm_mul, norm_mul, norm_algebraMap, norm_unif]
        have hnz_ne : norm z ≠ 0 := by
          rw [hnz_eq]
          exact mul_ne_zero (pow_ne_zero 2 hrkb_ne)
            (mul_ne_zero hw₁_norm_unit.ne_zero (neg_ne_zero.mpr hπ_ne))
        have hnz_val : (norm z).valuation = 2 * kb + 1 := by
          rw [hnz_eq, valuation_mul_padicInt r (pow_ne_zero 2 hrkb_ne)
              (mul_ne_zero hw₁_norm_unit.ne_zero (neg_ne_zero.mpr hπ_ne)),
            valuation_mul_padicInt r hw₁_norm_unit.ne_zero (neg_ne_zero.mpr hπ_ne),
            hr2kb_val, hunit_val0 hw₁_norm_unit, hneg_π_val, zero_add]
        refine ⟨hnz_ne, algebraMap ℤ_[r] (CuspDVR r π) ((↑u_c⁻¹ : ℤ_[r]) ^ kb) * w₁,
          ((u_c⁻¹.isUnit.pow kb).map _).mul hw₁_unit, ?_⟩
        rw [hnz_val, hz_fac, hr_unif kb, pow_succ (unif : CuspDVR r π) (2 * kb)]
        ring

/-- Determinant of multiplication by `unif ^ k` on `CuspDVR r π` equals `(-π) ^ k`. -/
private theorem det_lmul_unif_pow (k : ℕ) :
    LinearMap.det (Algebra.lmul ℤ_[r] (CuspDVR r π) ((unif : CuspDVR r π) ^ k)) = (-π) ^ k := by
  rw [map_pow, map_pow LinearMap.det _ k]
  congr 1
  let b2 : Module.Basis (Fin 2) ℤ_[r] (CuspDVR r π) :=
    (Pi.basisFun ℤ_[r] (Fin 2)).map equivFinTwo.symm
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  have hb0 : b2 0 = ⟨1, 0⟩ := by simp [b2, equivFinTwo]
  have hb1 : b2 1 = ⟨0, 1⟩ := by simp [b2, equivFinTwo]
  have hm0 : Algebra.lmul ℤ_[r] (CuspDVR r π) unif (b2 0) = ⟨0, 1⟩ := by
    rw [hb0]; ext <;> simp [unif]
  have hm1 : Algebra.lmul ℤ_[r] (CuspDVR r π) unif (b2 1) = ⟨π, 0⟩ := by
    rw [hb1]; ext <;> simp [unif]
  have hr00 : b2.repr ⟨0, 1⟩ 0 = 0 := by simp [b2, equivFinTwo]
  have hr01 : b2.repr ⟨0, 1⟩ 1 = 1 := by simp [b2, equivFinTwo]
  have hr10 : b2.repr ⟨π, 0⟩ 0 = π := by simp [b2, equivFinTwo]
  have hr11 : b2.repr ⟨π, 0⟩ 1 = 0 := by simp [b2, equivFinTwo]
  simp only [LinearMap.toMatrix_apply, hm0, hm1, hr00, hr01, hr10, hr11]
  ring

end RingStruct

end CuspDVR

section CuspProof

variable (r : ℕ) [Fact r.Prime] [Fact (Odd r)]

/-- Under `CuspRegular r A` (for any `A : ℤ`, without needing `r ∤ A`), `(-A)^r + A` is divisible
by `r` and not by `r^2`, so `(((-A)^r + A : ℤ) : ℤ_[r]) = u_c * r` for a unit `u_c : ℤ_[r]ˣ`. -/
private theorem exists_unit_mul_r_of_cuspRegular {A : ℤ} (hreg : CuspRegular r A) :
    ∃ u_c : ℤ_[r]ˣ, (((-A) ^ r + A : ℤ) : ℤ_[r]) = (u_c : ℤ_[r]) * (r : ℤ_[r]) := by
  have hdvd_r : (r : ℤ) ∣ (-A) ^ r + A := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [(Fact.out : Odd r).neg_pow, ZMod.pow_card, neg_add_cancel]
  have hnot_sq : ¬((r : ℤ) ^ 2 ∣ (-A) ^ r + A) := by
    rintro ⟨c_sq, hcsq⟩
    obtain ⟨s, hs, hmem⟩ := hreg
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
            coe_evalRingHom, eval_add, eval_pow, eval_X, eval_C, map_intCast, hc0,
            zero_pow two_ne_zero, sub_zero])
    have hker : Ideal.span {OInt.x r A + (A : OInt r A), OInt.y r A} ≤ RingHom.ker ψ := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · change ψ (OInt.x r A + (A : OInt r A)) = 0
        rw [map_add ψ, map_intCast ψ]
        simp [ψ, OInt.x]
      · change ψ (OInt.y r A) = 0
        simp [ψ, OInt.y]
    have hψ_sr : ψ (s * (r : OInt r A)) = 0 := hker hmem
    let π₂ : ZMod (r ^ 2) →+* ZMod r := ZMod.castHom (dvd_pow_self r two_ne_zero) (ZMod r)
    have hπ_comp : π₂.comp ψ = cuspHom r A := by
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
      · simp [ψ, cuspHom, π₂]
      · simp [ψ, cuspHom]
    have hπ_s : π₂ (ψ s) = cuspHom r A s := RingHom.congr_fun hπ_comp s
    rw [map_mul ψ, map_natCast ψ] at hψ_sr
    have hdvd_sq : r ^ 2 ∣ (ψ s).val * r := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hψ_sr
    obtain ⟨k, hk⟩ := hdvd_sq
    have hdvd_val : r ∣ (ψ s).val :=
      ⟨k, Nat.eq_of_mul_eq_mul_right (Fact.out : r.Prime).pos (by linear_combination hk)⟩
    have hπ0 : π₂ (ψ s) = 0 := by
      have h1 : ((ψ s).val : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_val
      have h2 : π₂ (ψ s) = ((ψ s).val : ZMod r) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (ψ s)]
        rw [map_natCast]
      rw [h2, h1]
    exact hs (hπ_s ▸ hπ0)
  obtain ⟨c_int, hc_int⟩ := hdvd_r
  have hndvd_c : ¬(r : ℤ) ∣ c_int := by
    rintro ⟨d_int, rfl⟩
    exact hnot_sq ⟨d_int, by rw [hc_int]; ring⟩
  have hu_c : IsUnit (c_int : ℤ_[r]) := LogUnique.isUnit_intCast hndvd_c
  refine ⟨hu_c.unit, ?_⟩
  rw [hc_int, Int.cast_mul, Int.cast_natCast, IsUnit.unit_spec, mul_comm]

/-- Quotient map `OInt r A →+* CuspDVR r (((-A)^r + A : ℤ) : ℤ_[r])` modulo `x + A`. -/
private noncomputable def cuspDVRHom (A : ℤ) :
    OInt r A →+* CuspDVR r (((-A) ^ r + A : ℤ) : ℤ_[r]) :=
  AdjoinRoot.lift
    ((CuspDVR.ofPadicInt (r := r) (π := (((-A) ^ r + A : ℤ) : ℤ_[r]))).comp
      (evalRingHom (-(A : ℤ_[r]))))
    CuspDVR.unif
    (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply, coe_evalRingHom,
        eval_add, eval_pow, eval_X, eval_C, CuspDVR.unif_sq]
      ext <;> simp [CuspDVR.ofPadicInt])

private theorem cuspDVRHom_rep (A : ℤ) (p q : ℤ_[r][X]) :
    cuspDVRHom r A (AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A) =
      ⟨p.eval (-(A : ℤ_[r])), q.eval (-(A : ℤ_[r]))⟩ := by
  rw [map_add, map_mul]
  change (cuspDVRHom r A) (ofO r A p) + (cuspDVRHom r A) (ofO r A q) *
      (cuspDVRHom r A) (OInt.y r A) = _
  have hp : cuspDVRHom r A (ofO r A p) = ⟨p.eval (-(A : ℤ_[r])), 0⟩ :=
    AdjoinRoot.lift_of _
  have hq : cuspDVRHom r A (ofO r A q) = ⟨q.eval (-(A : ℤ_[r])), 0⟩ :=
    AdjoinRoot.lift_of _
  have hy : cuspDVRHom r A (OInt.y r A) = CuspDVR.unif :=
    AdjoinRoot.lift_root _
  rw [hp, hq, hy]
  ext <;> simp [CuspDVR.unif]

private theorem cuspDVRHom_surjective (A : ℤ) :
    Function.Surjective (cuspDVRHom r A) := by
  intro w
  refine ⟨AdjoinRoot.of _ (C w.re) + AdjoinRoot.of _ (C w.im) * OInt.y r A, ?_⟩
  rw [cuspDVRHom_rep, eval_C, eval_C]

private theorem ker_cuspDVRHom (A : ℤ) :
    RingHom.ker (cuspDVRHom r A) = Ideal.span {OInt.x r A + (A : OInt r A)} := by
  apply le_antisymm
  · intro z hz
    rw [RingHom.mem_ker] at hz
    obtain ⟨p, q, rfl⟩ := OInt.exists_rep r A z
    rw [cuspDVRHom_rep] at hz
    have hp0 : p.eval (-(A : ℤ_[r])) = 0 := congrArg CuspDVR.re hz
    have hq0 : q.eval (-(A : ℤ_[r])) = 0 := congrArg CuspDVR.im hz
    have hxA : (X - C (-(A : ℤ_[r])) : ℤ_[r][X]) = X + C (A : ℤ_[r]) := by
      simp [sub_neg_eq_add]
    obtain ⟨p₁, hp₁⟩ : X + C (A : ℤ_[r]) ∣ p := by
      rw [← hxA, dvd_iff_isRoot]
      exact hp0
    obtain ⟨q₁, hq₁⟩ : X + C (A : ℤ_[r]) ∣ q := by
      rw [← hxA, dvd_iff_isRoot]
      exact hq0
    rw [Ideal.mem_span_singleton]
    refine ⟨ofO r A p₁ + ofO r A q₁ * OInt.y r A, ?_⟩
    change ofO r A p + ofO r A q * OInt.y r A = _
    rw [hp₁, hq₁, map_mul (ofO r A), map_mul (ofO r A), ofO_X_add_C r A]
    ring
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, ← ofO_X_add_C r A]
    have h1 : ofO r A (X + C (A : ℤ_[r])) =
        AdjoinRoot.of _ (X + C (A : ℤ_[r])) + AdjoinRoot.of _ 0 * OInt.y r A := by
      rw [map_zero, zero_mul, add_zero]
      rfl
    rw [h1, cuspDVRHom_rep, eval_add, eval_X, eval_C, eval_zero, neg_add_cancel]
    rfl

/-- For any ideal `I` of `OInt r A` with finite free quotient over `ℤ_[r]`, evaluating the
characteristic polynomial of multiplication by `x` at `-A` gives `(-1)^n * det(lmul (x + A))`. -/
private theorem eval_charpoly_mul_x_neg_A (A : ℤ) (I : Ideal (OInt r A))
    [Module.Free ℤ_[r] (OInt r A ⧸ I)] [Module.Finite ℤ_[r] (OInt r A ⧸ I)] :
    ∃ n : ℕ,
      (Algebra.lmul ℤ_[r] (OInt r A ⧸ I) (Ideal.Quotient.mk I (OInt.x r A))).charpoly.eval
        (-(A : ℤ_[r])) =
      (-1 : ℤ_[r]) ^ n *
        LinearMap.det
          (Algebra.lmul ℤ_[r] (OInt r A ⧸ I)
            (Ideal.Quotient.mk I (OInt.x r A + (A : OInt r A)))) := by
  classical
  set Tx : (OInt r A ⧸ I) →ₗ[ℤ_[r]] (OInt r A ⧸ I) :=
    Algebra.lmul ℤ_[r] (OInt r A ⧸ I) (Ideal.Quotient.mk I (OInt.x r A))
  set T : (OInt r A ⧸ I) →ₗ[ℤ_[r]] (OInt r A ⧸ I) :=
    Algebra.lmul ℤ_[r] (OInt r A ⧸ I) (Ideal.Quotient.mk I (OInt.x r A + (A : OInt r A)))
  let bM := Module.Free.chooseBasis ℤ_[r] (OInt r A ⧸ I)
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℤ_[r] (OInt r A ⧸ I)), ?_⟩
  have hdef : Tx.charpoly = (LinearMap.toMatrix bM bM Tx).charpoly := LinearMap.charpoly_def Tx
  have hTu : T = Tx + (A : ℤ_[r]) • LinearMap.id := by
    refine LinearMap.ext fun q => ?_
    change Ideal.Quotient.mk I (OInt.x r A + (A : OInt r A)) * q =
      Ideal.Quotient.mk I (OInt.x r A) * q + (A : ℤ_[r]) • q
    rw [map_add (Ideal.Quotient.mk I), add_mul, Algebra.smul_def,
      map_intCast (Ideal.Quotient.mk I) A, map_intCast (algebraMap ℤ_[r] (OInt r A ⧸ I)) A]
  have hmat_eq : Matrix.scalar _ (-(A : ℤ_[r])) - LinearMap.toMatrix bM bM Tx =
      -LinearMap.toMatrix bM bM T := by
    have hmap : LinearMap.toMatrix bM bM T =
        LinearMap.toMatrix bM bM Tx + (A : ℤ_[r]) • (1 : Matrix _ _ ℤ_[r]) := by
      rw [hTu, map_add (LinearMap.toMatrix bM bM), map_smul (LinearMap.toMatrix bM bM),
        LinearMap.toMatrix_id]
    rw [hmap]
    ext i j
    by_cases hij : i = j
    · simp [hij, Matrix.scalar_apply]; ring
    · simp [hij, Matrix.scalar_apply]
  rw [hdef, Matrix.eval_charpoly, hmat_eq, Matrix.det_neg, LinearMap.det_toMatrix]

end CuspProof

/-- **Statement `MoveCuspIrred` (moving higher-degree cusp primes onto the tube), proved.** -/
theorem moveCuspIrred_proved (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)] (A : ℤ)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] : MoveCuspIrred r A := by
  intro hreg u₀ v hu₀m hui h2le hdeg_le hnu_cusp hdvd
  obtain ⟨u_c, hπ_eq⟩ := exists_unit_mul_r_of_cuspRegular r hreg
  set π_A : ℤ_[r] := (((-A) ^ r + A : ℤ) : ℤ_[r])
  set u := u₀.map PadicInt.Coe.ringHom
  have hum : u.Monic := hu₀m.map PadicInt.Coe.ringHom
  have hu₀_deg_eq : u.natDegree = u₀.natDegree :=
    natDegree_map_eq_of_injective Subtype.coe_injective u₀
  -- Step 1: u₀.eval (-A) ≠ 0 (since u is irreducible of degree ≥ 2)
  have hu₀_eval_ne : u₀.eval (-(A : ℤ_[r])) ≠ 0 := by
    intro hev0
    have hxA : (X - C (-(A : ℤ_[r])) : ℤ_[r][X]) = X + C (A : ℤ_[r]) := by simp [sub_neg_eq_add]
    have hdvd₀ : X + C (A : ℤ_[r]) ∣ u₀ := by
      rw [← hxA, dvd_iff_isRoot]
      exact hev0
    obtain ⟨w₀, hw₀⟩ := hdvd₀
    have hw₀m : w₀.Monic := (monic_X_add_C (A : ℤ_[r])).of_mul_monic_left (hw₀ ▸ hu₀m)
    have hmap_u : u = (X + C (A : ℚ_[r])) * w₀.map PadicInt.Coe.ringHom := by
      simp [u, hw₀, Polynomial.map_mul, Polynomial.map_add]
    have hdeg_w : (w₀.map PadicInt.Coe.ringHom).natDegree + 1 = u₀.natDegree := by
      have hd := congrArg natDegree hw₀
      rw [(monic_X_add_C (A : ℤ_[r])).natDegree_mul hw₀m, natDegree_X_add_C] at hd
      rw [natDegree_map_eq_of_injective Subtype.coe_injective w₀]
      omega
    rcases hui.isUnit_or_isUnit hmap_u with hu1 | hu2
    · have hd1 := natDegree_eq_zero_of_isUnit hu1
      rw [natDegree_X_add_C] at hd1
      omega
    · have hd2 := natDegree_eq_zero_of_isUnit hu2
      omega
  set μ := (u₀.eval (-(A : ℤ_[r]))).valuation
  -- Step 2: Set up I_P, M = OInt r A ⧸ I_P, and T = lmul (x + A) on M
  set P := mumfordCoordIdeal r A u v
  obtain ⟨hfree_M, hfin_M, hchar_Tx⟩ := charpoly_mul_x_comap_mumford r A hu₀m hui hdvd
  generalize hIP_def : P.comap (iotaO r A) = I_P at hfree_M hfin_M hchar_Tx
  haveI : Module.Free ℤ_[r] (OInt r A ⧸ I_P) := hfree_M
  haveI : Module.Finite ℤ_[r] (OInt r A ⧸ I_P) := hfin_M
  set T : (OInt r A ⧸ I_P) →ₗ[ℤ_[r]] (OInt r A ⧸ I_P) :=
    Algebra.lmul ℤ_[r] (OInt r A ⧸ I_P) (Ideal.Quotient.mk I_P (OInt.x r A + (A : OInt r A)))
  obtain ⟨n_dim, hdet_T_raw⟩ := eval_charpoly_mul_x_neg_A r A I_P
  have hdet_T_eq : u₀.eval (-(A : ℤ_[r])) = (-1 : ℤ_[r]) ^ n_dim * LinearMap.det T := by
    rwa [hchar_Tx] at hdet_T_raw
  have hdet_T_ne : LinearMap.det T ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_T_eq
    exact hu₀_eval_ne hdet_T_eq
  have hass_T : Associated (LinearMap.det T) (u₀.eval (-(A : ℤ_[r]))) :=
    ⟨((-1 : ℤ_[r]ˣ) ^ n_dim), by rw [hdet_T_eq, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, mul_comm]⟩
  have hdet_T_val : (LinearMap.det T).valuation = μ :=
    valuation_eq_of_associated r hdet_T_ne hass_T
  have hcard_M : Nat.card ((OInt r A ⧸ I_P) ⧸ LinearMap.range T) = r ^ μ := by
    rw [natCard_quot_range_eq_pow_valuation_det r T hdet_T_ne, hdet_T_val]
  -- Step 3: Choose minimal norm valuation λ among non-zero elements of cuspDVRHom(I_P)
  set ψ := cuspDVRHom r A
  have hu₀_in_IP : ofO r A u₀ ∈ I_P := by
    rw [← hIP_def, Ideal.mem_comap, iotaO_ofO]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hψ_u₀ : ψ (ofO r A u₀) = ⟨u₀.eval (-(A : ℤ_[r])), 0⟩ := by
    have h1 : ofO r A u₀ = AdjoinRoot.of _ u₀ + AdjoinRoot.of _ 0 * OInt.y r A := by
      rw [map_zero, zero_mul, add_zero]
      rfl
    rw [h1, cuspDVRHom_rep, eval_zero]
  have hψ_u₀_ne : ψ (ofO r A u₀) ≠ 0 := by
    intro h0
    exact hu₀_eval_ne (by have := congrArg CuspDVR.re (hψ_u₀.symm.trans h0); exact this)
  have hex_val : ∃ k : ℕ, ∃ g ∈ I_P, ψ g ≠ 0 ∧ (CuspDVR.norm (ψ g)).valuation = k :=
    ⟨(CuspDVR.norm (ψ (ofO r A u₀))).valuation, ofO r A u₀, hu₀_in_IP, hψ_u₀_ne, rfl⟩
  classical
  set lam := Nat.find hex_val
  obtain ⟨g₀, hg₀_mem, hg₀_ψ_ne, hlam_eq⟩ := Nat.find_spec hex_val
  set ϖ : CuspDVR r π_A := CuspDVR.unif
  -- Step 4: Ideal.map ψ I_P = Ideal.span {ϖ ^ lam}
  have hmap_ψ_eq : Ideal.map ψ I_P = Ideal.span {ϖ ^ lam} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap]
      by_cases hψz : ψ z = 0
      · rw [hψz]; exact Ideal.zero_mem _
      · obtain ⟨_, u_z, _, hz_fac⟩ := CuspDVR.exists_unit_mul_unif_pow hπ_eq hψz
        set vz := (CuspDVR.norm (ψ z)).valuation
        have hle_lam : lam ≤ vz := by
          by_contra hlt
          exact Nat.find_min hex_val (not_le.mp hlt) ⟨z, hz, hψz, rfl⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨u_z * ϖ ^ (vz - lam), ?_⟩
        calc ψ z = u_z * ϖ ^ vz := hz_fac
          _ = u_z * ϖ ^ (lam + (vz - lam)) := by rw [Nat.add_sub_of_le hle_lam]
          _ = ϖ ^ lam * (u_z * ϖ ^ (vz - lam)) := by rw [pow_add]; ring
    · rw [Ideal.span_singleton_le_iff_mem]
      obtain ⟨_, u_g, hu_g, hg₀_fac⟩ := CuspDVR.exists_unit_mul_unif_pow hπ_eq hg₀_ψ_ne
      rw [hlam_eq] at hg₀_fac
      obtain ⟨v_g, hv_g⟩ := hu_g.exists_left_inv
      have hmem_g : ψ g₀ ∈ Ideal.map ψ I_P := Ideal.mem_map_of_mem ψ hg₀_mem
      have hmul_mem := (Ideal.map ψ I_P).mul_mem_left v_g hmem_g
      rwa [hg₀_fac, ← mul_assoc, hv_g, one_mul] at hmul_mem
  -- Step 5: Equate Nat.card to deduce lam = μ
  set J_lam : Ideal (CuspDVR r π_A) := Ideal.span {ϖ ^ lam}
  let θ₀ : OInt r A →ₗ[ℤ_[r]] (CuspDVR r π_A ⧸ J_lam) :=
    { toFun := fun z => Ideal.Quotient.mk J_lam (ψ z)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, map_mul, Algebra.smul_def]
        congr 1
        have h1 : algebraMap ℤ_[r] (OInt r A) c =
            AdjoinRoot.of _ (C c) + AdjoinRoot.of _ 0 * OInt.y r A := by
          rw [map_zero, zero_mul, add_zero, ← ofO_C r A]
          rfl
        rw [h1, cuspDVRHom_rep, eval_C, eval_zero]
        rfl }
  have hIP_le_ker : I_P.restrictScalars ℤ_[r] ≤ LinearMap.ker θ₀ := by
    intro z hz
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk J_lam (ψ z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hmap_ψ_eq]
    exact Ideal.mem_map_of_mem ψ hz
  let θ : (OInt r A ⧸ I_P) →ₗ[ℤ_[r]] (CuspDVR r π_A ⧸ J_lam) :=
    Submodule.liftQ (I_P.restrictScalars ℤ_[r]) θ₀ hIP_le_ker
  have hθ_surj : Function.Surjective θ := by
    intro q
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨z, rfl⟩ := cuspDVRHom_surjective r A w
    exact ⟨Ideal.Quotient.mk I_P z, rfl⟩
  have hker_θ : LinearMap.ker θ = LinearMap.range T := by
    ext q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change Ideal.Quotient.mk J_lam (ψ z) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hmap_ψ_eq]
    constructor
    · intro hmem
      obtain ⟨g, hg_mem, hψ_eq⟩ :=
        Ideal.mem_image_of_mem_map_of_surjective ψ (cuspDVRHom_surjective r A) hmem
      have hdiff_ker : z - g ∈ RingHom.ker ψ := by
        rw [RingHom.mem_ker, map_sub, hψ_eq, sub_self]
      rw [ker_cuspDVRHom, Ideal.mem_span_singleton] at hdiff_ker
      obtain ⟨a, ha⟩ := hdiff_ker
      refine ⟨Ideal.Quotient.mk I_P a, ?_⟩
      change (Ideal.Quotient.mk I_P (OInt.x r A + (A : OInt r A))) * Ideal.Quotient.mk I_P a =
        Ideal.Quotient.mk I_P z
      rw [← map_mul, Ideal.Quotient.eq]
      have hzg : (OInt.x r A + (A : OInt r A)) * a - z = -g := by
        calc (OInt.x r A + (A : OInt r A)) * a - z
            = (z - g) - z := by rw [← ha]
          _ = -g := sub_sub_cancel_left z g
      rw [hzg]
      exact I_P.neg_mem hg_mem
    · rintro ⟨q_a, hq_a⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q_a
      change Ideal.Quotient.mk I_P (OInt.x r A + (A : OInt r A)) * Ideal.Quotient.mk I_P a =
        Ideal.Quotient.mk I_P z at hq_a
      rw [← map_mul, Ideal.Quotient.eq] at hq_a
      set g := z - (OInt.x r A + (A : OInt r A)) * a
      have hg_in : g ∈ I_P := by
        have hneg := I_P.neg_mem hq_a
        have heq : -((OInt.x r A + (A : OInt r A)) * a - z) = g := neg_sub _ _
        rwa [heq] at hneg
      have hψ_xa : ψ (OInt.x r A + (A : OInt r A)) = 0 := by
        rw [← RingHom.mem_ker, ker_cuspDVRHom]
        exact Ideal.mem_span_singleton_self _
      have hψ_eq : ψ z = ψ g := by
        simp only [g, map_sub, map_mul, hψ_xa, zero_mul, sub_zero]
      rw [hψ_eq]
      exact Ideal.mem_map_of_mem ψ hg_in
  have hequiv_M_DVR : ((OInt r A ⧸ I_P) ⧸ LinearMap.range T) ≃ₗ[ℤ_[r]]
      (CuspDVR r π_A ⧸ J_lam) :=
    (Submodule.quotEquivOfEq _ _ hker_θ.symm).trans (θ.quotKerEquivOfSurjective hθ_surj)
  -- Identify J_lam with LinearMap.range (lmul (ϖ ^ lam)) and compute Nat.card = r ^ lam
  set F_lam : CuspDVR r π_A →ₗ[ℤ_[r]] CuspDVR r π_A :=
    Algebra.lmul ℤ_[r] (CuspDVR r π_A) (ϖ ^ lam)
  have hJ_eq_range : J_lam.restrictScalars ℤ_[r] = LinearMap.range F_lam := by
    ext w
    change w ∈ Ideal.span {ϖ ^ lam} ↔ ∃ y, ϖ ^ lam * y = w
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  have hdet_Flam : LinearMap.det F_lam = (-π_A) ^ lam := CuspDVR.det_lmul_unif_pow lam
  have hr_ne : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero
  have hneg_π_ne : -π_A ≠ 0 := neg_ne_zero.mpr (by
    change π_A ≠ 0
    rw [hπ_eq]
    exact mul_ne_zero u_c.ne_zero hr_ne)
  have hdet_Flam_ne : LinearMap.det F_lam ≠ 0 := by
    rw [hdet_Flam]
    exact pow_ne_zero lam hneg_π_ne
  have hneg_π_val : (-π_A).valuation = 1 := by
    have hass : Associated (-π_A) (r : ℤ_[r]) := ⟨(-u_c)⁻¹, by
      have h1 : -π_A = ((-u_c : ℤ_[r]ˣ) : ℤ_[r]) * (r : ℤ_[r]) := by
        change -π_A = -(u_c : ℤ_[r]) * (r : ℤ_[r])
        rw [hπ_eq]
        ring
      have h2 : ((-u_c : ℤ_[r]ˣ) : ℤ_[r]) * (((-u_c)⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) = 1 := Units.mul_inv _
      calc (-π_A) * (((-u_c)⁻¹ : ℤ_[r]ˣ) : ℤ_[r])
          = (((-u_c : ℤ_[r]ˣ) : ℤ_[r]) * (((-u_c)⁻¹ : ℤ_[r]ˣ) : ℤ_[r])) * (r : ℤ_[r]) := by
            rw [h1]; ring
        _ = (r : ℤ_[r]) := by rw [h2, one_mul]⟩
    exact (valuation_eq_of_associated r hneg_π_ne hass).trans (valuation_natCast_r r)
  have hdet_Flam_val : (LinearMap.det F_lam).valuation = lam := by
    rw [hdet_Flam]
    induction lam with
    | zero =>
      simp only [pow_zero]
      have hm := valuation_mul_padicInt r (one_ne_zero (α := ℤ_[r])) one_ne_zero
      rw [one_mul] at hm
      omega
    | succ m ih =>
      rw [pow_succ, valuation_mul_padicInt r (pow_ne_zero m hneg_π_ne) hneg_π_ne, ih, hneg_π_val]
  have hcard_DVR : Nat.card (CuspDVR r π_A ⧸ J_lam) = r ^ lam := by
    have heq_q : (CuspDVR r π_A ⧸ J_lam) ≃ₗ[ℤ_[r]] (CuspDVR r π_A ⧸ LinearMap.range F_lam) :=
      Submodule.quotEquivOfEq (J_lam.restrictScalars ℤ_[r]) (LinearMap.range F_lam) hJ_eq_range
    rw [Nat.card_congr heq_q.toEquiv,
      natCard_quot_range_eq_pow_valuation_det r F_lam hdet_Flam_ne, hdet_Flam_val]
  have hpow_eq : r ^ μ = r ^ lam := by
    rw [← hcard_M, ← hcard_DVR]
    exact Nat.card_congr hequiv_M_DVR.toEquiv
  have hlam_eq_μ : lam = μ := Nat.pow_right_injective (Fact.out : r.Prime).two_le hpow_eq.symm
  -- Step 6: Lift g₀ = p₀(x) + q₀(x) y, shift p_Φ = p₀ + (X + A)^N u₀ to make norm monic in ℤ_[r][X]
  obtain ⟨p₀, q₀, hg₀_rep⟩ := OInt.exists_rep r A g₀
  set N := r + p₀.natDegree + q₀.natDegree + 1
  have hN_pos : 1 ≤ N := by omega
  set p_Φ : ℤ_[r][X] := p₀ + (X + C (A : ℤ_[r])) ^ N * u₀
  set q_Φ : ℤ_[r][X] := q₀
  set N_Φ : ℤ_[r][X] := p_Φ ^ 2 - q_Φ ^ 2 * (X ^ r + C (A : ℤ_[r]))
  have hshift_m : ((X + C (A : ℤ_[r])) ^ N * u₀).Monic :=
    ((monic_X_add_C (A : ℤ_[r])).pow N).mul hu₀m
  have hshift_deg : ((X + C (A : ℤ_[r])) ^ N * u₀).natDegree = N + u₀.natDegree := by
    rw [((monic_X_add_C (A : ℤ_[r])).pow N).natDegree_mul hu₀m,
      (monic_X_add_C (A : ℤ_[r])).natDegree_pow, natDegree_X_add_C, mul_one]
  have hp₀_lt_shift : p₀.natDegree < ((X + C (A : ℤ_[r])) ^ N * u₀).natDegree := by
    rw [hshift_deg]; omega
  have hp_Φ_monic : p_Φ.Monic := by
    change (p₀ + (X + C (A : ℤ_[r])) ^ N * u₀).Monic
    rw [add_comm]
    exact hshift_m.add_of_left (degree_lt_degree hp₀_lt_shift)
  have hp_Φ_deg : p_Φ.natDegree = N + u₀.natDegree := by
    change (p₀ + (X + C (A : ℤ_[r])) ^ N * u₀).natDegree = _
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt hp₀_lt_shift, hshift_deg]
  have hq2f_lt : (q_Φ ^ 2 * (X ^ r + C (A : ℤ_[r]))).natDegree < (p_Φ ^ 2).natDegree := by
    have hd_p2 : (p_Φ ^ 2).natDegree = 2 * (N + u₀.natDegree) := by
      rw [hp_Φ_monic.natDegree_pow, hp_Φ_deg]
    have hd_q2 : (q_Φ ^ 2).natDegree ≤ 2 * q₀.natDegree := natDegree_pow_le
    have hd_f : (X ^ r + C (A : ℤ_[r])).natDegree ≤ r := by
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · rw [natDegree_C]; exact Nat.zero_le r
    have hd_prod : (q_Φ ^ 2 * (X ^ r + C (A : ℤ_[r]))).natDegree ≤
        (q_Φ ^ 2).natDegree + (X ^ r + C (A : ℤ_[r])).natDegree := natDegree_mul_le
    omega
  have hN_Φ_monic : N_Φ.Monic :=
    (hp_Φ_monic.pow 2).sub_of_left (degree_lt_degree hq2f_lt)
  -- Membership Φ_O ∈ I_P gives u ∣ p_Φ.map Coe + q_Φ.map Coe * v and u ∣ N_Φ.map Coe
  set Φ_O : OInt r A := AdjoinRoot.of _ p_Φ + AdjoinRoot.of _ q_Φ * OInt.y r A
  have hΦ_O_mem : Φ_O ∈ I_P := by
    have heq : Φ_O = g₀ + ofO r A ((X + C (A : ℤ_[r])) ^ N) * ofO r A u₀ := by
      simp only [Φ_O, p_Φ, q_Φ, hg₀_rep]
      change ofO r A (p₀ + (X + C (A : ℤ_[r])) ^ N * u₀) + ofO r A q₀ * OInt.y r A =
        (ofO r A p₀ + ofO r A q₀ * OInt.y r A) +
          ofO r A ((X + C (A : ℤ_[r])) ^ N) * ofO r A u₀
      rw [map_add (ofO r A), map_mul (ofO r A)]
      ring
    rw [heq]
    exact I_P.add_mem hg₀_mem (I_P.mul_mem_left _ hu₀_in_IP)
  set p_Q := p_Φ.map PadicInt.Coe.ringHom
  set q_Q := q_Φ.map PadicInt.Coe.ringHom
  have hΦ_Q_mem : ofK r A p_Q + ofK r A q_Q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ∈ P := by
    have hiota : iotaO r A Φ_O = ofK r A p_Q + ofK r A q_Q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
      change iotaO r A (ofO r A p_Φ + ofO r A q_Φ * OInt.y r A) = _
      rw [map_add (iotaO r A), map_mul (iotaO r A), iotaO_ofO, iotaO_ofO, iotaO_y]
    rw [← hiota]
    exact Ideal.mem_comap.mp (hIP_def ▸ hΦ_O_mem)
  have hpq_dvd : u ∣ p_Q + q_Q * v := by
    change ofK r A p_Q + ofK r A q_Q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) ∈
      mumfordCoordIdeal r A u v at hΦ_Q_mem
    rw [← ker_evL r A hdvd, RingHom.mem_ker, map_add, map_mul, evL_ofK, evL_ofK, evL_y,
      ← map_mul, ← map_add] at hΦ_Q_mem
    exact AdjoinRoot.mk_eq_zero.mp hΦ_Q_mem
  have hu_dvd_N : u ∣ N_Φ.map PadicInt.Coe.ringHom := by
    have hmap_N : N_Φ.map PadicInt.Coe.ringHom = p_Q ^ 2 - q_Q ^ 2 * (X ^ r + C (A : ℚ_[r])) := by
      simp [N_Φ, p_Q, q_Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_add]
    rw [hmap_N]
    obtain ⟨a_pq, ha_pq⟩ := hpq_dvd
    obtain ⟨b_f, hb_f⟩ := hdvd
    refine ⟨a_pq * (p_Q - q_Q * v) - q_Q ^ 2 * b_f, ?_⟩
    linear_combination (p_Q - q_Q * v) * ha_pq - q_Q ^ 2 * hb_f
  -- Exact monic division N_Φ = u₀ * h₀ in ℤ_[r][X]
  set h₀ := N_Φ /ₘ u₀
  have hrem0 : N_Φ %ₘ u₀ = 0 := by
    apply Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective
    rw [Polynomial.map_zero]
    have hdiv_add := modByMonic_add_div N_Φ u₀
    have hmap_div := congrArg (Polynomial.map PadicInt.Coe.ringHom) hdiv_add
    rw [Polynomial.map_add, Polynomial.map_mul] at hmap_div
    obtain ⟨w_q, hw_q⟩ := hu_dvd_N
    have hu_dvd_rem : u ∣ (N_Φ %ₘ u₀).map PadicInt.Coe.ringHom :=
      ⟨w_q - h₀.map PadicInt.Coe.ringHom, by
        calc (N_Φ %ₘ u₀).map PadicInt.Coe.ringHom
            = N_Φ.map PadicInt.Coe.ringHom - u * h₀.map PadicInt.Coe.ringHom :=
              eq_sub_of_add_eq hmap_div
          _ = u * w_q - u * h₀.map PadicInt.Coe.ringHom := by rw [hw_q]
          _ = u * (w_q - h₀.map PadicInt.Coe.ringHom) := (mul_sub _ _ _).symm⟩
    by_contra hne0
    have hdeg_le_rem := natDegree_le_of_dvd hu_dvd_rem hne0
    have hdeg_lt_rem : ((N_Φ %ₘ u₀).map PadicInt.Coe.ringHom).natDegree < u.natDegree := by
      rw [natDegree_map_eq_of_injective Subtype.coe_injective, hu₀_deg_eq]
      exact natDegree_modByMonic_lt N_Φ hu₀m (by
        rintro rfl; rw [natDegree_one] at h2le; omega)
    omega
  have hN_Φ_fac : N_Φ = u₀ * h₀ := by
    have hdiv_add := modByMonic_add_div N_Φ u₀
    rw [hrem0, zero_add] at hdiv_add
    exact hdiv_add.symm
  have hh₀_monic : h₀.Monic := hu₀m.of_mul_monic_left (hN_Φ_fac ▸ hN_Φ_monic)
  -- Check IsUnit (h₀.eval (-A)) by comparing valuations at -A
  have hN_eval_eq : N_Φ.eval (-(A : ℤ_[r])) = CuspDVR.norm (ψ g₀) := by
    have hp_ev : p_Φ.eval (-(A : ℤ_[r])) = p₀.eval (-(A : ℤ_[r])) := by
      obtain ⟨j, hjN⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
      simp only [p_Φ, eval_add, eval_mul, eval_pow, eval_X, eval_C, hjN, pow_succ',
        neg_add_cancel, zero_mul, add_zero]
    have hψ_g₀ : ψ g₀ = ⟨p₀.eval (-(A : ℤ_[r])), q₀.eval (-(A : ℤ_[r]))⟩ := by
      rw [hg₀_rep, cuspDVRHom_rep]
    have hπ_ev : (-(A : ℤ_[r])) ^ r + (A : ℤ_[r]) = π_A := by
      simp [π_A]
    simp only [N_Φ, q_Φ, eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_C, hp_ev, hπ_ev,
      CuspDVR.norm, hψ_g₀]
    ring
  obtain ⟨hnorm_g₀_ne, _⟩ := CuspDVR.exists_unit_mul_unif_pow hπ_eq hg₀_ψ_ne
  have hprod_eval : u₀.eval (-(A : ℤ_[r])) * h₀.eval (-(A : ℤ_[r])) = CuspDVR.norm (ψ g₀) := by
    rw [← eval_mul, ← hN_Φ_fac, hN_eval_eq]
  have hh₀_eval_ne : h₀.eval (-(A : ℤ_[r])) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod_eval
    exact hnorm_g₀_ne hprod_eval.symm
  have hlam_eq' : (CuspDVR.norm (ψ g₀)).valuation = lam := hlam_eq
  have hval_sum : μ + (h₀.eval (-(A : ℤ_[r]))).valuation = μ := by
    have hv := congrArg PadicInt.valuation hprod_eval
    rw [valuation_mul_padicInt r hu₀_eval_ne hh₀_eval_ne, hlam_eq', hlam_eq_μ] at hv
    exact hv
  have hh₀_val0 : (h₀.eval (-(A : ℤ_[r]))).valuation = 0 := by omega
  have hh₀_unit : IsUnit (h₀.eval (-(A : ℤ_[r]))) := by
    have hspec := PadicInt.unitCoeff_spec hh₀_eval_ne
    rw [hh₀_val0, pow_zero, mul_one] at hspec
    rw [hspec]
    exact (PadicInt.unitCoeff hh₀_eval_ne).isUnit
  -- Apply Master Norm-Factorization Lemma with c = 1
  refine exists_tube_diff_of_norm_factor r A hum hdvd hpq_dvd (c := 1) one_ne_zero
    hh₀_monic hh₀_unit ?_
  have hmap_fac := congrArg (Polynomial.map PadicInt.Coe.ringHom) hN_Φ_fac
  have hmap_lhs : N_Φ.map PadicInt.Coe.ringHom = p_Q ^ 2 - q_Q ^ 2 * (X ^ r + C (A : ℚ_[r])) := by
    simp [N_Φ, p_Q, q_Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_add]
  rw [hmap_lhs, Polynomial.map_mul] at hmap_fac
  rw [C_1, one_mul]
  exact hmap_fac

end CuspMoving

/-! ## 5. Moving higher-degree primes at infinity (`MoveInfIrred`, proved) -/

section InfMoving

/-- Explicit `(a_j(X), b_j(X))` representation of `(y - 1)^j = a_j(x) + b_j(x) y` in `OInt r A`. -/
private noncomputable def ySubOnePowRep {r : ℕ} [Fact r.Prime] (A : ℤ) :
    ℕ → ℤ_[r][X] × ℤ_[r][X]
  | 0 => (1, 0)
  | j + 1 =>
    let pq := ySubOnePowRep A j
    (-pq.1 + pq.2 * (X ^ r + C (A : ℤ_[r])), pq.1 - pq.2)

section InfHelpers

variable (r : ℕ) [Fact r.Prime] [Fact (Odd r)]

private theorem ySubOnePowRep_spec (A : ℤ) (j : ℕ) :
    ofO r A (ySubOnePowRep (r := r) A j).1 +
        ofO r A (ySubOnePowRep (r := r) A j).2 * OInt.y r A =
      (OInt.y r A - 1) ^ j := by
  induction j with
  | zero =>
    simp [ySubOnePowRep]
  | succ j ih =>
    have hy2 : OInt.y r A * OInt.y r A = ofO r A (X ^ r + C (A : ℤ_[r])) := by
      rw [← sq]
      exact OInt.y_sq r A
    calc ofO r A (ySubOnePowRep A (j + 1)).1 +
            ofO r A (ySubOnePowRep A (j + 1)).2 * OInt.y r A
        = -(ofO r A (ySubOnePowRep A j).1) +
            ofO r A (ySubOnePowRep A j).2 * ofO r A (X ^ r + C (A : ℤ_[r])) +
            (ofO r A (ySubOnePowRep A j).1 - ofO r A (ySubOnePowRep A j).2) * OInt.y r A := by
            simp only [ySubOnePowRep, map_add, map_neg, map_mul, map_sub]
      _ = -(ofO r A (ySubOnePowRep A j).1) +
            ofO r A (ySubOnePowRep A j).2 * (OInt.y r A * OInt.y r A) +
            (ofO r A (ySubOnePowRep A j).1 - ofO r A (ySubOnePowRep A j).2) * OInt.y r A := by
            rw [hy2]
      _ = (ofO r A (ySubOnePowRep A j).1 + ofO r A (ySubOnePowRep A j).2 * OInt.y r A) *
            (OInt.y r A - 1) := by ring
      _ = (OInt.y r A - 1) ^ j * (OInt.y r A - 1) := by rw [ih]
      _ = (OInt.y r A - 1) ^ (j + 1) := (pow_succ _ j).symm

private theorem ySubOnePowRep_norm (A : ℤ) (j : ℕ) :
    (ySubOnePowRep (r := r) A j).1 ^ 2 -
        (ySubOnePowRep (r := r) A j).2 ^ 2 * (X ^ r + C (A : ℤ_[r])) =
      (1 - (X ^ r + C (A : ℤ_[r]))) ^ j := by
  induction j with
  | zero => simp [ySubOnePowRep]
  | succ j ih =>
    calc (ySubOnePowRep (r := r) A (j + 1)).1 ^ 2 -
            (ySubOnePowRep (r := r) A (j + 1)).2 ^ 2 * (X ^ r + C (A : ℤ_[r]))
        = ((ySubOnePowRep (r := r) A j).1 ^ 2 -
            (ySubOnePowRep (r := r) A j).2 ^ 2 * (X ^ r + C (A : ℤ_[r]))) *
            (1 - (X ^ r + C (A : ℤ_[r]))) := by
            simp only [ySubOnePowRep]
            ring
      _ = (1 - (X ^ r + C (A : ℤ_[r]))) ^ j * (1 - (X ^ r + C (A : ℤ_[r]))) := by rw [ih]
      _ = (1 - (X ^ r + C (A : ℤ_[r]))) ^ (j + 1) := (pow_succ _ j).symm

private theorem ySubOnePowRep_deg_map (A : ℤ) (j : ℕ) :
    2 * ((ySubOnePowRep (r := r) A j).1.map PadicInt.Coe.ringHom).natDegree ≤ j * r ∧
      ((ySubOnePowRep (r := r) A j).2.map PadicInt.Coe.ringHom = 0 ∨
        2 * ((ySubOnePowRep (r := r) A j).2.map PadicInt.Coe.ringHom).natDegree + r ≤ j * r) := by
  have hr_pos : 1 ≤ r := (Fact.out : r.Prime).one_le
  set f : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
  have hf_deg : f.natDegree = r := natDegree_X_pow_add_C
  induction j with
  | zero =>
    simp [ySubOnePowRep]
  | succ j ih =>
    obtain ⟨ha, hb⟩ := ih
    set a_Q := (ySubOnePowRep (r := r) A j).1.map PadicInt.Coe.ringHom
    set b_Q := (ySubOnePowRep (r := r) A j).2.map PadicInt.Coe.ringHom
    have ha1_eq : (ySubOnePowRep (r := r) A (j + 1)).1.map PadicInt.Coe.ringHom =
        -a_Q + b_Q * f := by
      simp [ySubOnePowRep, a_Q, b_Q, f, Polynomial.map_add, Polynomial.map_neg,
        Polynomial.map_mul, Polynomial.map_pow]
    have hb1_eq : (ySubOnePowRep (r := r) A (j + 1)).2.map PadicInt.Coe.ringHom =
        a_Q - b_Q := by
      simp [ySubOnePowRep, a_Q, b_Q, Polynomial.map_sub]
    have hjr1 : (j + 1) * r = j * r + r := by ring
    rw [ha1_eq, hb1_eq, hjr1]
    generalize j * r = jr at ha hb ⊢
    constructor
    · rcases hb with hb0 | hble
      · rw [hb0, zero_mul, add_zero, natDegree_neg]
        omega
      · have hd1 : (-a_Q + b_Q * f).natDegree ≤ max (-a_Q).natDegree (b_Q * f).natDegree :=
          natDegree_add_le _ _
        rw [natDegree_neg] at hd1
        have hd2 : (b_Q * f).natDegree ≤ b_Q.natDegree + r :=
          (natDegree_mul_le (p := b_Q) (q := f)).trans (by rw [hf_deg])
        omega
    · by_cases hsub0 : a_Q - b_Q = 0
      · exact Or.inl hsub0
      · right
        rcases hb with hb0 | hble
        · rw [hb0, sub_zero]
          omega
        · have hd_sub : (a_Q - b_Q).natDegree ≤ max a_Q.natDegree b_Q.natDegree :=
            natDegree_sub_le _ _
          omega

private theorem natDegree_sum_le_of_forall_le {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Ultrametric equality when one term strictly dominates in `MulAlgebraNorm`. -/
private theorem spectral_add_eq_left_of_lt {L : Type*} [Field L] [Algebra ℚ_[r] L]
    [Algebra.IsAlgebraic ℚ_[r] L] {x y : L}
    (hlt : spectralMulAlgNorm ℚ_[r] L y < spectralMulAlgNorm ℚ_[r] L x) :
    spectralMulAlgNorm ℚ_[r] L (x + y) = spectralMulAlgNorm ℚ_[r] L x := by
  set sn := spectralMulAlgNorm ℚ_[r] L
  have hna : IsNonarchimedean sn := isNonarchimedean_spectralNorm
  have hle : sn (x + y) ≤ max (sn x) (sn y) := hna x y
  rw [max_eq_left_of_lt hlt] at hle
  have hge : sn x ≤ max (sn (x + y)) (sn (-y)) := by
    have heq : x = (x + y) + (-y) := by ring
    conv_lhs => rw [heq]
    exact hna (x + y) (-y)
  have hneg : sn (-y) = sn y := map_neg_eq_map sn y
  rw [hneg] at hge
  rcases max_cases (sn (x + y)) (sn y) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm] at hge
    exact le_antisymm hle hge
  · rw [hm] at hge
    linarith

/-- If `spectralValue P < 1` for a monic polynomial `P : ℚ_[r][X]`, then `‖P.coeff n‖ < 1` for
all `n < P.natDegree` and `‖P.coeff n‖ ≤ 1` for all `n`. -/
private theorem coeff_norm_lt_one_of_spectralValue_lt_one {P : ℚ_[r][X]} (hPm : P.Monic)
    (hlt : spectralValue P < 1) :
    (∀ n : ℕ, ‖P.coeff n‖ ≤ 1) ∧ ∀ n < P.natDegree, ‖P.coeff n‖ < 1 := by
  refine ⟨(spectralValue_le_one_iff hPm).mp (le_of_lt hlt), fun n hn => ?_⟩
  have hterm : spectralValueTerms P n < 1 :=
    lt_of_le_of_lt (le_ciSup (spectralValueTerms_bddAbove P) n) hlt
  rw [spectralValueTerms_of_lt_natDegree P hn] at hterm
  by_contra hge
  have h1le : 1 ≤ ‖P.coeff n‖ := not_lt.mp hge
  have hexp_nonneg : 0 ≤ 1 / (P.natDegree - n : ℝ) := by
    apply div_nonneg zero_le_one
    rw [sub_nonneg, Nat.cast_le]
    exact le_of_lt hn
  have hrpow := Real.one_le_rpow h1le hexp_nonneg
  linarith

/-- Power of spectral norm equals norm of constant term of `minpoly`. -/
private theorem spectralMulAlgNorm_pow_minpoly_deg {L : Type*} [Field L] [Algebra ℚ_[r] L]
    [Algebra.IsAlgebraic ℚ_[r] L] (x : L) :
    (spectralMulAlgNorm ℚ_[r] L x) ^ (minpoly ℚ_[r] x).natDegree =
      ‖(minpoly ℚ_[r] x).coeff 0‖ := by
  have hpos : 0 < (minpoly ℚ_[r] x).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
  have hpos_r : (0 : ℝ) < ((minpoly ℚ_[r] x).natDegree : ℝ) := Nat.cast_pos.mpr hpos
  have heq := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[r]) (L := L) x
  rw [spectralMulAlgNorm_def, heq, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg ((minpoly ℚ_[r] x).coeff 0)),
    one_div_mul_cancel (ne_of_gt hpos_r), Real.rpow_one]

/-- Step A of `MoveInfIrred`: for non-integral monic irreducible `u : ℚ_[r][X]`, the root `α` in
`AdjoinRoot u` has spectral norm `> 1` and `‖(u.coeff 0)⁻¹ * u.coeff j‖ < 1` for `1 ≤ j ≤ d`. -/
private theorem inf_nonint_spectral_bounds {u : ℚ_[r][X]} [Fact (Irreducible u)]
    [Algebra.IsAlgebraic ℚ_[r] (AdjoinRoot u)] (hum : u.Monic) (h2le : 2 ≤ u.natDegree)
    (hnot_int : ¬∃ u₀ : ℤ_[r][X], u₀.Monic ∧ u₀.map PadicInt.Coe.ringHom = u) :
    1 < spectralMulAlgNorm ℚ_[r] (AdjoinRoot u) (AdjoinRoot.root u) ∧
      (AdjoinRoot.root u : AdjoinRoot u) ≠ 0 ∧
      u.coeff 0 ≠ 0 ∧
      (∀ j, 1 ≤ j → j ≤ u.natDegree → ‖(u.coeff 0)⁻¹ * u.coeff j‖ < 1) := by
  set L := AdjoinRoot u
  set d := u.natDegree
  set sn := spectralMulAlgNorm ℚ_[r] L
  set α : L := AdjoinRoot.root u
  have hmin_α : minpoly ℚ_[r] α = u := by
    rw [AdjoinRoot.minpoly_root hum.ne_zero, hum.leadingCoeff, inv_one, C_1, mul_one]
  have hsn_α_gt : 1 < sn α := by
    by_contra hle
    have hval_le : spectralValue u ≤ 1 := by
      have : sn α ≤ 1 := not_lt.mp hle
      rwa [spectralMulAlgNorm_def, spectralNorm, hmin_α] at this
    have hcoeff_le : ∀ i : ℕ, ‖u.coeff i‖ ≤ 1 := (spectralValue_le_one_iff hum).mp hval_le
    let u₀ : ℤ_[r][X] := ∑ i ∈ range (d + 1), monomial i ⟨u.coeff i, hcoeff_le i⟩
    have hu₀_map : u₀.map PadicInt.Coe.ringHom = u := by
      simp only [u₀, Polynomial.map_sum]
      exact (Finset.sum_congr rfl fun i _ =>
        Polynomial.map_monomial PadicInt.Coe.ringHom).trans u.as_sum_range.symm
    have hu₀_monic : u₀.Monic := by
      have hinj : Function.Injective (PadicInt.Coe.ringHom : ℤ_[r] →+* ℚ_[r]) :=
        Subtype.coe_injective
      have hdeg_eq : (u₀.map PadicInt.Coe.ringHom).natDegree = u₀.natDegree :=
        natDegree_map_eq_of_injective hinj u₀
      rw [Monic, leadingCoeff, ← hdeg_eq]
      exact hinj (by rw [← coeff_map, hu₀_map]; exact hum.leadingCoeff)
    exact hnot_int ⟨u₀, hu₀_monic, hu₀_map⟩
  have hsn_α_pos : 0 < sn α := lt_trans zero_lt_one hsn_α_gt
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hsn_α_gt
    linarith
  have hsn_inv_α : sn α⁻¹ = (sn α)⁻¹ := by
    apply mul_left_cancel₀ (ne_of_gt hsn_α_pos)
    rw [← map_mul sn, mul_inv_cancel₀ hα_ne, map_one sn, mul_inv_cancel₀ (ne_of_gt hsn_α_pos)]
  have hsn_inv_α_lt : sn α⁻¹ < 1 := by
    rw [hsn_inv_α]
    exact inv_lt_one_of_one_lt₀ hsn_α_gt
  have hu0_norm : ‖u.coeff 0‖ = sn α ^ d := by
    have h := (spectralMulAlgNorm_pow_minpoly_deg r α).symm
    rwa [hmin_α] at h
  have hu0_ne : u.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu0_norm
    have hgt : 1 < sn α ^ d := one_lt_pow₀ hsn_α_gt (by omega)
    linarith
  set u_rev : ℚ_[r][X] :=
    C (u.coeff 0)⁻¹ * ∑ j ∈ range (d + 1), monomial j (u.coeff (d - j))
  have hu_rev_coeff : ∀ i ≤ d, u_rev.coeff i = (u.coeff 0)⁻¹ * u.coeff (d - i) := by
    intro i hi
    change (C (u.coeff 0)⁻¹ * ∑ j ∈ range (d + 1), monomial j (u.coeff (d - j))).coeff i = _
    rw [coeff_C_mul, finsetSum_coeff]
    have hcongr : ∑ j ∈ range (d + 1), (monomial j (u.coeff (d - j))).coeff i =
        ∑ j ∈ range (d + 1), if j = i then u.coeff (d - j) else 0 :=
      Finset.sum_congr rfl fun j _ => by rw [coeff_monomial, Finsupp.single_apply]
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  have hu_rev_coeff_gt : ∀ i, d < i → u_rev.coeff i = 0 := by
    intro i hi
    have hnot : i ∉ range (d + 1) := by rw [Finset.mem_range]; omega
    change (C (u.coeff 0)⁻¹ * ∑ j ∈ range (d + 1), monomial j (u.coeff (d - j))).coeff i = 0
    rw [coeff_C_mul, finsetSum_coeff]
    have hcongr : ∑ j ∈ range (d + 1), (monomial j (u.coeff (d - j))).coeff i =
        ∑ j ∈ range (d + 1), if j = i then u.coeff (d - j) else 0 :=
      Finset.sum_congr rfl fun j _ => by rw [coeff_monomial, Finsupp.single_apply]
    rw [hcongr, Finset.sum_ite_eq', ite_eq_right hnot, mul_zero]
  have hu_rev_deg : u_rev.natDegree = d := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr hu_rev_coeff_gt
    · refine le_natDegree_of_ne_zero ?_
      rw [hu_rev_coeff d le_rfl, Nat.sub_self, inv_mul_cancel₀ hu0_ne]
      exact one_ne_zero
  have hu_rev_monic : u_rev.Monic := by
    rw [Monic, leadingCoeff, hu_rev_deg, hu_rev_coeff d le_rfl, Nat.sub_self,
      inv_mul_cancel₀ hu0_ne]
  have hu_rev_aeval : aeval α⁻¹ u_rev = 0 := by
    have hc0_L_ne : algebraMap ℚ_[r] L (u.coeff 0) ≠ 0 :=
      fun h0 => hu0_ne ((algebraMap ℚ_[r] L).injective (h0.trans (map_zero _).symm))
    have hmul_ne : algebraMap ℚ_[r] L (u.coeff 0) * α ^ d ≠ 0 :=
      mul_ne_zero hc0_L_ne (pow_ne_zero d hα_ne)
    apply mul_left_cancel₀ hmul_ne
    rw [mul_zero]
    simp only [u_rev, map_mul, aeval_C, map_sum, aeval_monomial]
    have h1 : algebraMap ℚ_[r] L (u.coeff 0) * α ^ d *
        (algebraMap ℚ_[r] L (u.coeff 0)⁻¹ *
          ∑ i ∈ range (d + 1), algebraMap ℚ_[r] L (u.coeff (d - i)) * (α⁻¹) ^ i) =
        ∑ i ∈ range (d + 1), algebraMap ℚ_[r] L (u.coeff (d - i)) * ((α⁻¹) ^ i * α ^ d) := by
      have hc1 : algebraMap ℚ_[r] L (u.coeff 0) * algebraMap ℚ_[r] L (u.coeff 0)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hu0_ne, map_one]
      calc algebraMap ℚ_[r] L (u.coeff 0) * α ^ d *
            (algebraMap ℚ_[r] L (u.coeff 0)⁻¹ *
              ∑ i ∈ range (d + 1), algebraMap ℚ_[r] L (u.coeff (d - i)) * (α⁻¹) ^ i)
          = (algebraMap ℚ_[r] L (u.coeff 0) * algebraMap ℚ_[r] L (u.coeff 0)⁻¹) *
              (α ^ d * ∑ i ∈ range (d + 1), algebraMap ℚ_[r] L (u.coeff (d - i)) * (α⁻¹) ^ i) := by
              ring
        _ = α ^ d * ∑ i ∈ range (d + 1), algebraMap ℚ_[r] L (u.coeff (d - i)) * (α⁻¹) ^ i := by
              rw [hc1, one_mul]
        _ = ∑ i ∈ range (d + 1), α ^ d * (algebraMap ℚ_[r] L (u.coeff (d - i)) * (α⁻¹) ^ i) :=
              Finset.mul_sum _ _ _
        _ = ∑ i ∈ range (d + 1), algebraMap ℚ_[r] L (u.coeff (d - i)) * ((α⁻¹) ^ i * α ^ d) :=
              Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    have hpow_sub : ∀ i ∈ range (d + 1), (α⁻¹) ^ i * α ^ d = α ^ (d - i) := by
      intro i hi
      have hle : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hexp : d = i + (d - i) := (Nat.add_sub_of_le hle).symm
      calc (α⁻¹) ^ i * α ^ d = (α⁻¹) ^ i * (α ^ i * α ^ (d - i)) := by rw [← pow_add, ← hexp]
        _ = ((α⁻¹ * α) ^ i) * α ^ (d - i) := by rw [mul_pow]; ring
        _ = α ^ (d - i) := by rw [inv_mul_cancel₀ hα_ne, one_pow, one_mul]
    have h2 : ∑ i ∈ range (d + 1), algebraMap ℚ_[r] L (u.coeff (d - i)) * ((α⁻¹) ^ i * α ^ d) =
        ∑ i ∈ range (d + 1), algebraMap ℚ_[r] L (u.coeff (d - i)) * α ^ (d - i) :=
      Finset.sum_congr rfl fun i hi => by rw [hpow_sub i hi]
    rw [h2]
    have hrefl := Finset.sum_range_reflect
      (fun j => algebraMap ℚ_[r] L (u.coeff j) * α ^ j) (d + 1)
    simp only [Nat.add_sub_cancel_right] at hrefl
    rw [hrefl]
    have haeval_u : aeval α u = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [aeval_eq_sum_range' (Nat.lt_succ_self d)] at haeval_u
    simpa [Algebra.smul_def] using haeval_u
  have hmin_inv_α : minpoly ℚ_[r] α⁻¹ = u_rev := by
    have hdvd_rev : minpoly ℚ_[r] α⁻¹ ∣ u_rev := minpoly.dvd ℚ_[r] α⁻¹ hu_rev_aeval
    obtain ⟨w_r, hw_r⟩ := hdvd_rev
    have hm_min : (minpoly ℚ_[r] α⁻¹).Monic :=
      minpoly.monic (Algebra.IsIntegral.isIntegral α⁻¹)
    have hwm_r : w_r.Monic := hm_min.of_mul_monic_left (hw_r ▸ hu_rev_monic)
    have hadj_top : IntermediateField.adjoin ℚ_[r] ({α⁻¹} : Set L) = ⊤ := by
      have hα_in : α ∈ IntermediateField.adjoin ℚ_[r] ({α⁻¹} : Set L) := by
        have h1 := inv_mem (IntermediateField.mem_adjoin_simple_self ℚ_[r] α⁻¹)
        rwa [inv_inv] at h1
      have hall_p : ∀ p_z : ℚ_[r][X],
          aeval α p_z ∈ IntermediateField.adjoin ℚ_[r] ({α⁻¹} : Set L) := by
        intro p_z
        induction p_z using Polynomial.induction_on' with
        | add f₁ f₂ hf₁ hf₂ =>
          rw [map_add]
          exact add_mem hf₁ hf₂
        | monomial n c =>
          rw [aeval_monomial]
          exact mul_mem (IntermediateField.algebraMap_mem _ c) (pow_mem hα_in n)
      rw [eq_top_iff]
      intro z _
      obtain ⟨p_z, rfl⟩ := AdjoinRoot.mk_surjective z
      rw [← AdjoinRoot.aeval_eq]
      exact hall_p p_z
    have hdeg_min : (minpoly ℚ_[r] α⁻¹).natDegree = d := by
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α⁻¹), hadj_top,
        IntermediateField.finrank_top', (AdjoinRoot.powerBasis hum.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim]
    have hdeg_sum : d = (minpoly ℚ_[r] α⁻¹).natDegree + w_r.natDegree := by
      rw [← hu_rev_deg, hw_r, hm_min.natDegree_mul hwm_r]
    have hw_r1 : w_r = 1 := eq_one_of_monic_natDegree_zero hwm_r (by omega)
    rw [hw_r, hw_r1, mul_one]
  have hval_rev_lt : spectralValue u_rev < 1 := by
    have : sn α⁻¹ < 1 := hsn_inv_α_lt
    rwa [spectralMulAlgNorm_def, spectralNorm, hmin_inv_α] at this
  refine ⟨hsn_α_gt, hα_ne, hu0_ne, fun j hj1 hjd => ?_⟩
  have hn_lt : d - j < u_rev.natDegree := by rw [hu_rev_deg]; omega
  have hlt := (coeff_norm_lt_one_of_spectralValue_lt_one r hu_rev_monic hval_rev_lt).2
    (d - j) hn_lt
  rwa [hu_rev_coeff (d - j) (by omega), Nat.sub_sub_self hjd] at hlt

/-- Step B of `MoveInfIrred`: construction of `Q₀ = (minpoly ℚ_[r] η)^m ∈ ℤ_[r][X]` of degree `d`
with `Q₀ mod r = X^d` and `‖(Q.coeff 0)^2 * u.coeff 0‖ = 1`. -/
private theorem inf_exists_unit_poly_Q [NeZero r] (A : ℤ) {u v : ℚ_[r][X]}
    [Fact (Irreducible u)] [Algebra.IsAlgebraic ℚ_[r] (AdjoinRoot u)]
    (hum : u.Monic) (h2le : 2 ≤ u.natDegree)
    (hdvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2)
    (hsn_α_gt : 1 < spectralMulAlgNorm ℚ_[r] (AdjoinRoot u) (AdjoinRoot.root u)) :
    ∃ Q₀ : ℤ_[r][X],
      Q₀.Monic ∧
      Q₀.natDegree = u.natDegree ∧
      Q₀.map PadicInt.toZMod = X ^ u.natDegree ∧
      aeval ((AdjoinRoot.mk u v - 1) * ((AdjoinRoot.root u)⁻¹) ^ ((r + 1) / 2))
        (Q₀.map PadicInt.Coe.ringHom) = 0 ∧
      ‖((Q₀.map PadicInt.Coe.ringHom).coeff 0) ^ 2 * u.coeff 0‖ = 1 := by
  set L := AdjoinRoot u
  set d := u.natDegree
  set g1 := (r + 1) / 2
  obtain ⟨rodd_k, hrodd⟩ := (Fact.out : Odd r)
  have hg1_two : 2 * g1 = r + 1 := by omega
  have hr_ne : r ≠ 0 := (Fact.out : r.Prime).ne_zero
  set sn := spectralMulAlgNorm ℚ_[r] L
  have hsn_mul : ∀ x y : L, sn (x * y) = sn x * sn y := map_mul sn
  have hsn_pow : ∀ (x : L) (k : ℕ), sn (x ^ k) = sn x ^ k := map_pow sn
  have hsn_one : sn 1 = 1 := map_one sn
  have hsn_ext : ∀ k : ℚ_[r], sn (algebraMap ℚ_[r] L k) = ‖k‖ := fun k => by
    rw [spectralMulAlgNorm_def, spectralNorm_extends]
  have hsn_nonneg : ∀ x : L, 0 ≤ sn x := apply_nonneg sn
  set α : L := AdjoinRoot.root u
  set β : L := AdjoinRoot.mk u v
  have hmin_α : minpoly ℚ_[r] α = u := by
    rw [AdjoinRoot.minpoly_root hum.ne_zero, hum.leadingCoeff, inv_one, C_1, mul_one]
  have hsn_α_pos : 0 < sn α := lt_trans zero_lt_one hsn_α_gt
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hsn_α_gt
    linarith
  have hsn_inv_α : sn α⁻¹ = (sn α)⁻¹ := by
    apply mul_left_cancel₀ (ne_of_gt hsn_α_pos)
    rw [← hsn_mul, mul_inv_cancel₀ hα_ne, hsn_one, mul_inv_cancel₀ (ne_of_gt hsn_α_pos)]
  have hsn_inv_α_lt : sn α⁻¹ < 1 := by
    rw [hsn_inv_α]
    exact inv_lt_one_of_one_lt₀ hsn_α_gt
  have hu0_norm : ‖u.coeff 0‖ = sn α ^ d := by
    have h := (spectralMulAlgNorm_pow_minpoly_deg r α).symm
    rwa [hmin_α] at h
  have hβ_sq : β ^ 2 = α ^ r + algebraMap ℚ_[r] L (A : ℚ_[r]) := by
    change AdjoinRoot.mk u (v ^ 2) = AdjoinRoot.mk u (X ^ r + C (A : ℚ_[r]))
    apply eq_of_sub_eq_zero
    rw [← map_sub]
    obtain ⟨q_d, hq_d⟩ := hdvd
    exact AdjoinRoot.mk_eq_zero.mpr ⟨-q_d, by linear_combination -hq_d⟩
  have hnorm_A_le : ‖(A : ℚ_[r])‖ ≤ 1 := by
    change ‖((A : ℤ_[r]) : ℚ_[r])‖ ≤ 1
    exact PadicInt.norm_le_one (A : ℤ_[r])
  have hsn_xr_gt : 1 < sn (α ^ r) := by
    rw [hsn_pow]
    exact one_lt_pow₀ hsn_α_gt hr_ne
  have hsn_β_sq : sn β ^ 2 = sn α ^ r := by
    rw [← hsn_pow, hβ_sq, spectral_add_eq_left_of_lt r, hsn_pow]
    rw [hsn_ext]
    exact lt_of_le_of_lt hnorm_A_le hsn_xr_gt
  have hsn_β_gt : 1 < sn β := by
    by_contra hle
    have h1 : sn β ≤ 1 := not_lt.mp hle
    have hsq_le : sn β ^ 2 ≤ 1 := pow_le_one₀ (hsn_nonneg β) h1
    rw [hsn_β_sq] at hsq_le
    have hgt : 1 < sn α ^ r := one_lt_pow₀ hsn_α_gt hr_ne
    linarith
  set η : L := (β - 1) * (α⁻¹) ^ g1
  have hsn_β_sub : sn (β - 1) = sn β := by
    rw [sub_eq_add_neg]
    refine spectral_add_eq_left_of_lt r ?_
    rw [map_neg_eq_map, hsn_one]
    exact hsn_β_gt
  have hsn_η_sq : sn η ^ 2 = (sn α)⁻¹ := by
    calc sn η ^ 2 = (sn (β - 1) * sn ((α⁻¹) ^ g1)) ^ 2 := by rw [← hsn_mul]
      _ = sn β ^ 2 * (sn α⁻¹) ^ (2 * g1) := by
          rw [hsn_β_sub, hsn_pow, mul_pow, ← pow_mul, mul_comm g1 2]
      _ = sn α ^ r * ((sn α)⁻¹) ^ (r + 1) := by rw [hsn_β_sq, hsn_inv_α, hg1_two]
      _ = (sn α ^ r * ((sn α)⁻¹) ^ r) * (sn α)⁻¹ := by rw [pow_succ]; ring
      _ = (sn α * (sn α)⁻¹) ^ r * (sn α)⁻¹ := by rw [← mul_pow]
      _ = (sn α)⁻¹ := by rw [mul_inv_cancel₀ (ne_of_gt hsn_α_pos), one_pow, one_mul]
  have hsn_η_lt : sn η < 1 := by
    by_contra hge
    have h1 : 1 ≤ sn η := not_lt.mp hge
    have hsq_ge : 1 ≤ sn η ^ 2 := one_le_pow₀ h1
    rw [hsn_η_sq] at hsq_ge
    have hinv_lt : (sn α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsn_α_gt
    linarith
  set δ : L := algebraMap ℚ_[r] L ((A : ℚ_[r]) + 1) * (α⁻¹) ^ r -
      algebraMap ℚ_[r] L 2 * β * (α⁻¹) ^ r
  have hη_sq_mul_α : η ^ 2 * α = 1 + δ := by
    have hinv_g1 : ((α⁻¹) ^ g1) ^ 2 * α = (α⁻¹) ^ r := by
      rw [← pow_mul, mul_comm g1 2, hg1_two, pow_succ (α⁻¹) r, mul_assoc,
        inv_mul_cancel₀ hα_ne, mul_one]
    have hinv_r : α ^ r * (α⁻¹) ^ r = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hα_ne, one_pow]
    calc η ^ 2 * α = (β - 1) ^ 2 * (((α⁻¹) ^ g1) ^ 2 * α) := by simp only [η]; ring
      _ = (β ^ 2 - 2 * β + 1) * (α⁻¹) ^ r := by rw [hinv_g1]; ring
      _ = (α ^ r + algebraMap ℚ_[r] L (A : ℚ_[r]) - 2 * β + 1) * (α⁻¹) ^ r := by rw [hβ_sq]
      _ = α ^ r * (α⁻¹) ^ r +
            (algebraMap ℚ_[r] L (A : ℚ_[r]) + 1) * (α⁻¹) ^ r -
            2 * β * (α⁻¹) ^ r := by ring
      _ = 1 + δ := by
          rw [hinv_r]
          simp only [δ, map_add, map_one, map_ofNat]
          ring
  have hsn_δ_lt : sn δ < 1 := by
    set t₁ : L := algebraMap ℚ_[r] L ((A : ℚ_[r]) + 1) * (α⁻¹) ^ r
    set t₂ : L := -(algebraMap ℚ_[r] L 2 * β * (α⁻¹) ^ r)
    have ht₁_lt : sn t₁ < 1 := by
      have hA1_le : ‖(A : ℚ_[r]) + 1‖ ≤ 1 := by
        refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hnorm_A_le ?_)
        rw [norm_one]
      rw [hsn_mul, hsn_ext, hsn_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg (hsn_nonneg _) r) hA1_le)
        (pow_lt_one₀ (hsn_nonneg _) hsn_inv_α_lt hr_ne)
    have ht₂_lt : sn t₂ < 1 := by
      have h2_le : ‖(2 : ℚ_[r])‖ ≤ 1 := by
        change ‖((2 : ℤ_[r]) : ℚ_[r])‖ ≤ 1
        exact PadicInt.norm_le_one 2
      have hsq_lt : sn t₂ ^ 2 < 1 := by
        rw [map_neg_eq_map, hsn_mul, hsn_mul, hsn_ext, hsn_pow, mul_pow, mul_pow, hsn_β_sq,
          hsn_inv_α]
        have hprod_inv : sn α ^ r * (((sn α)⁻¹) ^ r) ^ 2 = ((sn α)⁻¹) ^ r := by
          have h1 : sn α ^ r * ((sn α)⁻¹) ^ r = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hsn_α_pos), one_pow]
          calc sn α ^ r * (((sn α)⁻¹) ^ r) ^ 2
              = (sn α ^ r * ((sn α)⁻¹) ^ r) * ((sn α)⁻¹) ^ r := by ring
            _ = ((sn α)⁻¹) ^ r := by rw [h1, one_mul]
        calc ‖(2 : ℚ_[r])‖ ^ 2 * sn α ^ r * (((sn α)⁻¹) ^ r) ^ 2
            = ‖(2 : ℚ_[r])‖ ^ 2 * (sn α ^ r * (((sn α)⁻¹) ^ r) ^ 2) := by ring
          _ = ‖(2 : ℚ_[r])‖ ^ 2 * ((sn α)⁻¹) ^ r := by rw [hprod_inv]
          _ ≤ 1 * ((sn α)⁻¹) ^ r :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) h2_le)
                (pow_nonneg (inv_nonneg.mpr (le_of_lt hsn_α_pos)) r)
          _ < 1 := by
              rw [one_mul]
              exact pow_lt_one₀ (inv_nonneg.mpr (le_of_lt hsn_α_pos))
                (inv_lt_one_of_one_lt₀ hsn_α_gt) hr_ne
      by_contra hge
      have h1 : 1 ≤ sn t₂ := not_lt.mp hge
      linarith [one_le_pow₀ (n := 2) h1]
    have hδ_eq : δ = t₁ + t₂ := sub_eq_add_neg _ _
    rw [hδ_eq]
    exact lt_of_le_of_lt (isNonarchimedean_spectralNorm t₁ t₂) (max_lt ht₁_lt ht₂_lt)
  have hsn_η2α_eq : sn (η ^ 2 * α) = 1 := by
    rw [hη_sq_mul_α, spectral_add_eq_left_of_lt r (by rwa [hsn_one]), hsn_one]
  set P_η := minpoly ℚ_[r] η
  set k_η := P_η.natDegree
  have hP_η_monic : P_η.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral η)
  have hk_η_pos : 0 < k_η := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral η)
  set E_η := IntermediateField.adjoin ℚ_[r] ({η} : Set L)
  haveI : FiniteDimensional ℚ_[r] E_η :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral η)
  set m_η := Module.finrank E_η L
  have hmk_eq_d : k_η * m_η = d := by
    have htower := Module.finrank_mul_finrank ℚ_[r] E_η L
    have hfk : Module.finrank ℚ_[r] E_η = k_η :=
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral η)
    have hfd : Module.finrank ℚ_[r] L = d := by
      rw [(AdjoinRoot.powerBasis hum.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    rw [hfk, hfd] at htower
    exact htower
  have hm_η_pos : 1 ≤ m_η := by
    by_contra hm0
    have hm_z : m_η = 0 := by omega
    rw [hm_z, mul_zero] at hmk_eq_d
    omega
  have hP_η_val_lt : spectralValue P_η < 1 := by
    simpa [sn, spectralMulAlgNorm_def, spectralNorm, P_η] using hsn_η_lt
  obtain ⟨hP_η_le, hP_η_lt⟩ := coeff_norm_lt_one_of_spectralValue_lt_one r hP_η_monic hP_η_val_lt
  let P₀ : ℤ_[r][X] := ∑ i ∈ range (k_η + 1), monomial i ⟨P_η.coeff i, hP_η_le i⟩
  have hP₀_map : P₀.map PadicInt.Coe.ringHom = P_η := by
    simp only [P₀, Polynomial.map_sum]
    exact (Finset.sum_congr rfl fun i _ =>
      Polynomial.map_monomial PadicInt.Coe.ringHom).trans P_η.as_sum_range.symm
  have hinj_coe : Function.Injective (PadicInt.Coe.ringHom : ℤ_[r] →+* ℚ_[r]) :=
    Subtype.coe_injective
  have hP₀_monic : P₀.Monic := by
    have hdeg_eq : (P₀.map PadicInt.Coe.ringHom).natDegree = P₀.natDegree :=
      natDegree_map_eq_of_injective hinj_coe P₀
    rw [Monic, leadingCoeff, ← hdeg_eq]
    exact hinj_coe (by rw [← coeff_map, hP₀_map]; exact hP_η_monic.leadingCoeff)
  have hP₀_deg : P₀.natDegree = k_η := by
    rw [← natDegree_map_eq_of_injective hinj_coe P₀, hP₀_map]
  have hP₀_mod_r : P₀.map PadicInt.toZMod = X ^ k_η := by
    ext i
    rw [coeff_map, coeff_X_pow]
    rcases lt_trichotomy i k_η with hlt | rfl | hgt
    · rw [ite_eq_right (ne_of_lt hlt)]
      have hcoeff_eq : (P₀.coeff i : ℚ_[r]) = P_η.coeff i := by
        rw [← PadicInt.Coe.ringHom_apply, ← coeff_map, hP₀_map]
      have hn_lt : ‖P₀.coeff i‖ < 1 := by
        change ‖(P₀.coeff i : ℚ_[r])‖ < 1
        rw [hcoeff_eq]
        exact hP_η_lt i hlt
      obtain ⟨w_r, hw_r⟩ := (PadicInt.norm_lt_one_iff_dvd (P₀.coeff i)).mp hn_lt
      rw [hw_r, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    · rw [ite_eq_left rfl, ← hP₀_deg, hP₀_monic.coeff_natDegree, map_one]
    · rw [ite_eq_right (ne_of_gt hgt), coeff_eq_zero_of_natDegree_lt (hP₀_deg ▸ hgt), map_zero]
  set Q₀ : ℤ_[r][X] := P₀ ^ m_η
  set Q : ℚ_[r][X] := Q₀.map PadicInt.Coe.ringHom
  have hQ_eq_pow : Q = P_η ^ m_η := by simp [Q, Q₀, Polynomial.map_pow, hP₀_map]
  have hQ₀_monic : Q₀.Monic := hP₀_monic.pow m_η
  have hQ₀_deg : Q₀.natDegree = d := by
    rw [hP₀_monic.natDegree_pow, hP₀_deg, mul_comm, hmk_eq_d]
  have hQ₀_mod_r : Q₀.map PadicInt.toZMod = X ^ d := by
    rw [Polynomial.map_pow, hP₀_mod_r, ← pow_mul, hmk_eq_d]
  have hQ_aeval : aeval η Q = 0 := by
    rw [hQ_eq_pow, map_pow, minpoly.aeval, zero_pow (by omega)]
  have hQ0_norm : ‖Q.coeff 0‖ = sn η ^ d := by
    have hP0_norm : ‖P_η.coeff 0‖ = sn η ^ k_η :=
      (spectralMulAlgNorm_pow_minpoly_deg r η).symm
    have hQ0_pow : Q.coeff 0 = (P_η.coeff 0) ^ m_η := by
      rw [hQ_eq_pow, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    rw [hQ0_pow, norm_pow, hP0_norm, ← pow_mul, hmk_eq_d]
  have hc₀2_u0_norm : ‖(Q.coeff 0) ^ 2 * u.coeff 0‖ = 1 := by
    rw [norm_mul, norm_pow, hQ0_norm, hu0_norm]
    calc (sn η ^ d) ^ 2 * sn α ^ d
        = ((sn η ^ 2) * sn α) ^ d := by ring
      _ = (sn (η ^ 2 * α)) ^ d := by rw [← hsn_pow, hsn_mul]
      _ = 1 := by rw [hsn_η2α_eq, one_pow]
  exact ⟨Q₀, hQ₀_monic, hQ₀_deg, hQ₀_mod_r, hQ_aeval, hc₀2_u0_norm⟩

/-- Step C of `MoveInfIrred`: polynomial representation `(p₀, q₀)` of `x^(d*g1) Q(η̃)` in `OInt r A`
and degree/leadingCoeff/cusp-residue properties of its norm `N₀ = p₀^2 - q₀^2 (X^r + A)`. -/
private theorem inf_poly_rep_props [NeZero r] (A : ℤ) {u v : ℚ_[r][X]}
    [Fact (Irreducible u)] (h2le : 2 ≤ u.natDegree)
    (hdvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2)
    (hα_ne : (AdjoinRoot.root u : AdjoinRoot u) ≠ 0)
    {Q₀ : ℤ_[r][X]} (hQ₀_deg : Q₀.natDegree = u.natDegree)
    (hQ₀_mod_r : Q₀.map PadicInt.toZMod = X ^ u.natDegree)
    (hQ_aeval :
      aeval ((AdjoinRoot.mk u v - 1) * ((AdjoinRoot.root u)⁻¹) ^ ((r + 1) / 2))
        (Q₀.map PadicInt.Coe.ringHom) = 0)
    (hc₀_ne : (Q₀.map PadicInt.Coe.ringHom).coeff 0 ≠ 0) :
    ∃ (p₀ q₀ : ℤ_[r][X]),
      let N₀ := p₀ ^ 2 - q₀ ^ 2 * (X ^ r + C (A : ℤ_[r]))
      u ∣ p₀.map PadicInt.Coe.ringHom + q₀.map PadicInt.Coe.ringHom * v ∧
      (N₀.map PadicInt.Coe.ringHom).natDegree = u.natDegree * (r + 1) ∧
      (N₀.map PadicInt.Coe.ringHom).leadingCoeff = ((Q₀.map PadicInt.Coe.ringHom).coeff 0) ^ 2 ∧
      PadicInt.toZMod (N₀.eval (-(A : ℤ_[r]))) = 1 := by
  set L := AdjoinRoot u
  set d := u.natDegree
  set g1 := (r + 1) / 2
  obtain ⟨rodd_k, hrodd⟩ := (Fact.out : Odd r)
  have hg1_two : 2 * g1 = r + 1 := by omega
  have hr_pos : 1 ≤ r := (Fact.out : r.Prime).one_le
  set α : L := AdjoinRoot.root u
  set β : L := AdjoinRoot.mk u v
  set η : L := (β - 1) * (α⁻¹) ^ g1
  set Q : ℚ_[r][X] := Q₀.map PadicInt.Coe.ringHom
  set c₀ := Q.coeff 0
  set p₀ : ℤ_[r][X] :=
    ∑ j ∈ range (d + 1), C (Q₀.coeff j) * X ^ ((d - j) * g1) * (ySubOnePowRep (r := r) A j).1
  set q₀ : ℤ_[r][X] :=
    ∑ j ∈ range (d + 1), C (Q₀.coeff j) * X ^ ((d - j) * g1) * (ySubOnePowRep (r := r) A j).2
  refine ⟨p₀, q₀, ?_⟩
  set N₀ : ℤ_[r][X] := p₀ ^ 2 - q₀ ^ 2 * (X ^ r + C (A : ℤ_[r]))
  set p_Q := p₀.map PadicInt.Coe.ringHom
  set q_Q := q₀.map PadicInt.Coe.ringHom
  -- Part 1: u ∣ p_Q + q_Q * v
  have hpq_dvd : u ∣ p_Q + q_Q * v := by
    suffices h0 : evL r A hdvd (ofK r A p_Q + ofK r A q_Q * CoordRing.y ℚ_[r] r (A : ℚ_[r])) = 0 by
      rw [map_add, map_mul, evL_ofK, evL_ofK, evL_y, ← map_mul, ← map_add] at h0
      exact AdjoinRoot.mk_eq_zero.mp h0
    set Φ_O : OInt r A := ofO r A p₀ + ofO r A q₀ * OInt.y r A
    have hiota : iotaO r A Φ_O = ofK r A p_Q + ofK r A q_Q * CoordRing.y ℚ_[r] r (A : ℚ_[r]) := by
      simp only [Φ_O, p_Q, q_Q]
      rw [map_add (iotaO r A), map_mul (iotaO r A), iotaO_ofO, iotaO_ofO, iotaO_y]
    rw [← hiota]
    have hΦ_sum : Φ_O = ∑ j ∈ range (d + 1),
        algebraMap ℤ_[r] (OInt r A) (Q₀.coeff j) * OInt.x r A ^ ((d - j) * g1) *
          (OInt.y r A - 1) ^ j := by
      simp only [Φ_O, p₀, q₀, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul (ofO r A), map_mul (ofO r A), map_mul (ofO r A), map_mul (ofO r A),
        ofO_C, map_pow (ofO r A), ofO_X]
      have hrep_j := ySubOnePowRep_spec r A j
      calc algebraMap ℤ_[r] (OInt r A) (Q₀.coeff j) * OInt.x r A ^ ((d - j) * g1) *
              ofO r A (ySubOnePowRep A j).1 +
            algebraMap ℤ_[r] (OInt r A) (Q₀.coeff j) * OInt.x r A ^ ((d - j) * g1) *
              ofO r A (ySubOnePowRep A j).2 * OInt.y r A
          = algebraMap ℤ_[r] (OInt r A) (Q₀.coeff j) * OInt.x r A ^ ((d - j) * g1) *
              (ofO r A (ySubOnePowRep A j).1 + ofO r A (ySubOnePowRep A j).2 * OInt.y r A) := by
              ring
        _ = algebraMap ℤ_[r] (OInt r A) (Q₀.coeff j) * OInt.x r A ^ ((d - j) * g1) *
              (OInt.y r A - 1) ^ j := by rw [hrep_j]
    rw [hΦ_sum, map_sum (iotaO r A), map_sum (evL r A hdvd)]
    have hev_term : ∀ j ∈ range (d + 1),
        evL r A hdvd (iotaO r A (algebraMap ℤ_[r] (OInt r A) (Q₀.coeff j) *
          OInt.x r A ^ ((d - j) * g1) * (OInt.y r A - 1) ^ j)) =
        α ^ (d * g1) * (algebraMap ℚ_[r] L (Q.coeff j) * η ^ j) := by
      intro j hj
      have hle : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_one, map_mul, map_mul, map_pow,
        map_pow, map_sub, map_one, iotaO_algebraMap, iotaO_x, iotaO_y]
      have hc_ev : evL r A hdvd (AdjoinRoot.of _ (C (Q₀.coeff j : ℚ_[r]))) =
          algebraMap ℚ_[r] L (Q.coeff j) := by
        change evL r A hdvd (ofK r A (C (Q₀.coeff j : ℚ_[r]))) = _
        have hcj : (Q₀.coeff j : ℚ_[r]) = Q.coeff j := by
          simp [Q, coeff_map]
        rw [hcj, evL_ofK, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
      have hx_ev : evL r A hdvd (CoordRing.x ℚ_[r] r (A : ℚ_[r])) = α := by
        change evL r A hdvd (ofK r A X) = α
        rw [evL_ofK, AdjoinRoot.mk_X]
      rw [hc_ev, hx_ev, evL_y]
      change algebraMap ℚ_[r] L (Q.coeff j) * α ^ ((d - j) * g1) * (β - 1) ^ j =
        α ^ (d * g1) * (algebraMap ℚ_[r] L (Q.coeff j) * ((β - 1) * (α⁻¹) ^ g1) ^ j)
      have hexp : d * g1 = (d - j) * g1 + j * g1 := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      have hpow_cancel : α ^ (j * g1) * ((α⁻¹) ^ g1) ^ j = 1 := by
        rw [← pow_mul, mul_comm g1 j, ← mul_pow, mul_inv_cancel₀ hα_ne, one_pow]
      calc algebraMap ℚ_[r] L (Q.coeff j) * α ^ ((d - j) * g1) * (β - 1) ^ j
          = algebraMap ℚ_[r] L (Q.coeff j) * α ^ ((d - j) * g1) *
              (α ^ (j * g1) * ((α⁻¹) ^ g1) ^ j) * (β - 1) ^ j := by rw [hpow_cancel, mul_one]
        _ = (α ^ ((d - j) * g1) * α ^ (j * g1)) *
              (algebraMap ℚ_[r] L (Q.coeff j) * ((β - 1) ^ j * ((α⁻¹) ^ g1) ^ j)) := by ring
        _ = α ^ (d * g1) * (algebraMap ℚ_[r] L (Q.coeff j) * ((β - 1) * (α⁻¹) ^ g1) ^ j) := by
              rw [← pow_add, ← hexp, mul_pow]
    rw [Finset.sum_congr rfl hev_term, ← Finset.mul_sum]
    have hinj_coe : Function.Injective (PadicInt.Coe.ringHom : ℤ_[r] →+* ℚ_[r]) :=
      Subtype.coe_injective
    have hQ_deg : Q.natDegree = d := by
      rw [natDegree_map_eq_of_injective hinj_coe Q₀, hQ₀_deg]
    have hlt_d : Q.natDegree < d + 1 := by rw [hQ_deg]; exact Nat.lt_succ_self d
    have haeval_sum : ∑ j ∈ range (d + 1), algebraMap ℚ_[r] L (Q.coeff j) * η ^ j = aeval η Q := by
      rw [aeval_eq_sum_range' hlt_d]
      exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
    rw [haeval_sum, hQ_aeval, mul_zero]
  -- Part 2: Degree and leadingCoeff of N_Q
  set N_Q := N₀.map PadicInt.Coe.ringHom
  have hN_Q_eq : N_Q = p_Q ^ 2 - q_Q ^ 2 * (X ^ r + C (A : ℚ_[r])) := by
    simp [N_Q, N₀, p_Q, q_Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_add]
  have hrng : range (d + 1) = insert 0 (Ico 1 (d + 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : 0 ∉ Ico 1 (d + 1) := by
    rw [Finset.mem_Ico]
    omega
  have hp_Q_lead : p_Q.natDegree = d * g1 ∧ p_Q.leadingCoeff = c₀ := by
    have hp_split : p_Q = C c₀ * X ^ (d * g1) +
        ∑ j ∈ Ico 1 (d + 1),
          C (Q.coeff j) * X ^ ((d - j) * g1) *
            ((ySubOnePowRep (r := r) A j).1.map PadicInt.Coe.ringHom) := by
      change p₀.map PadicInt.Coe.ringHom = _
      rw [show p₀ = _ from rfl, Polynomial.map_sum, hrng, Finset.sum_insert h0_not_mem]
      congr 1
      · simp [ySubOnePowRep, c₀, Q, coeff_map]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [Q, coeff_map, Polynomial.map_mul, Polynomial.map_pow]
    have htop_deg : (C c₀ * X ^ (d * g1)).natDegree = d * g1 :=
      natDegree_C_mul_X_pow (d * g1) c₀ hc₀_ne
    have hd_g1_pos : 0 < d * g1 := Nat.mul_pos (by omega) (by omega)
    have hrest_le : (∑ j ∈ Ico 1 (d + 1),
        C (Q.coeff j) * X ^ ((d - j) * g1) *
          ((ySubOnePowRep (r := r) A j).1.map PadicInt.Coe.ringHom)).natDegree ≤
        d * g1 - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ (d * g1 - 1) fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have h1 := (ySubOnePowRep_deg_map r A j).1
      have hd_mul : (C (Q.coeff j) * X ^ ((d - j) * g1) *
          ((ySubOnePowRep (r := r) A j).1.map PadicInt.Coe.ringHom)).natDegree ≤
          (d - j) * g1 + ((ySubOnePowRep (r := r) A j).1.map PadicInt.Coe.ringHom).natDegree :=
        natDegree_mul_le.trans (add_le_add (natDegree_C_mul_X_pow_le _ _) le_rfl)
      have hsub : 2 * ((d - j) * g1) = (d - j) * (r + 1) := by
        calc 2 * ((d - j) * g1) = (d - j) * (2 * g1) := by ring
          _ = (d - j) * (r + 1) := by rw [hg1_two]
      have htot : 2 * (d * g1) = d * (r + 1) := by
        calc 2 * (d * g1) = d * (2 * g1) := by ring
          _ = d * (r + 1) := by rw [hg1_two]
      have hsplit_d : d * (r + 1) = (d - j) * (r + 1) + j * (r + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hj_mul : j * (r + 1) = j * r + j := by ring
      omega
    have hrest_lt : (∑ j ∈ Ico 1 (d + 1),
        C (Q.coeff j) * X ^ ((d - j) * g1) *
          ((ySubOnePowRep (r := r) A j).1.map PadicInt.Coe.ringHom)).natDegree < d * g1 :=
      lt_of_le_of_lt hrest_le (by omega)
    have hp_deg : p_Q.natDegree = d * g1 := by
      rw [hp_split, natDegree_add_eq_left_of_natDegree_lt (htop_deg.symm ▸ hrest_lt), htop_deg]
    refine ⟨hp_deg, ?_⟩
    rw [leadingCoeff, hp_deg, hp_split, coeff_add, coeff_eq_zero_of_natDegree_lt hrest_lt,
      add_zero, coeff_C_mul, coeff_X_pow_self, mul_one]
  have hq2f_lt : (q_Q ^ 2 * (X ^ r + C (A : ℚ_[r]))).natDegree < d * (r + 1) := by
    have hq_split : q_Q = ∑ j ∈ Ico 1 (d + 1),
        C (Q.coeff j) * X ^ ((d - j) * g1) *
          ((ySubOnePowRep (r := r) A j).2.map PadicInt.Coe.ringHom) := by
      change q₀.map PadicInt.Coe.ringHom = _
      rw [show q₀ = _ from rfl, Polynomial.map_sum, hrng, Finset.sum_insert h0_not_mem]
      have hj0 : (C (Q₀.coeff 0) * X ^ ((d - 0) * g1) *
          (ySubOnePowRep (r := r) A 0).2).map PadicInt.Coe.ringHom = 0 := by
        simp [ySubOnePowRep]
      rw [hj0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Q, coeff_map, Polynomial.map_mul, Polynomial.map_pow]
    set B := (d * (r + 1) - 1 - r) / 2
    have hq_le_B : q_Q.natDegree ≤ B := by
      rw [hq_split]
      refine natDegree_sum_le_of_forall_le _ _ B fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rcases (ySubOnePowRep_deg_map r A j).2 with hb0 | hble
      · rw [hb0, mul_zero, natDegree_zero]
        exact Nat.zero_le B
      · have hd_mul : (C (Q.coeff j) * X ^ ((d - j) * g1) *
            ((ySubOnePowRep (r := r) A j).2.map PadicInt.Coe.ringHom)).natDegree ≤
            (d - j) * g1 + ((ySubOnePowRep (r := r) A j).2.map PadicInt.Coe.ringHom).natDegree :=
          natDegree_mul_le.trans (add_le_add (natDegree_C_mul_X_pow_le _ _) le_rfl)
        have hsub : 2 * ((d - j) * g1) = (d - j) * (r + 1) := by
          calc 2 * ((d - j) * g1) = (d - j) * (2 * g1) := by ring
            _ = (d - j) * (r + 1) := by rw [hg1_two]
        have hsplit_d : d * (r + 1) = (d - j) * (r + 1) + j * (r + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hj_mul : j * (r + 1) = j * r + j := by ring
        omega
    have hd_prod : (q_Q ^ 2 * (X ^ r + C (A : ℚ_[r]))).natDegree ≤ 2 * q_Q.natDegree + r := by
      refine natDegree_mul_le.trans ?_
      have hf_deg : (X ^ r + C (A : ℚ_[r])).natDegree = r := natDegree_X_pow_add_C
      rw [hf_deg]
      exact add_le_add (natDegree_pow_le) le_rfl
    have h2r_le : 2 * (r + 1) ≤ d * (r + 1) := Nat.mul_le_mul_right (r + 1) h2le
    omega
  have hp2_deg : (p_Q ^ 2).natDegree = d * (r + 1) := by
    rw [natDegree_pow' (pow_ne_zero 2 (hp_Q_lead.2.trans_ne hc₀_ne)), hp_Q_lead.1]
    calc 2 * (d * g1) = d * (2 * g1) := by ring
      _ = d * (r + 1) := by rw [hg1_two]
  have hN_Q_deg : N_Q.natDegree = d * (r + 1) := by
    rw [hN_Q_eq, sub_eq_add_neg,
      natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg, hp2_deg]; exact hq2f_lt),
      hp2_deg]
  have hN_Q_lc : N_Q.leadingCoeff = c₀ ^ 2 := by
    have hp2_lc : (p_Q ^ 2).leadingCoeff = c₀ ^ 2 := by
      rw [leadingCoeff_pow' (pow_ne_zero 2 (hp_Q_lead.2.trans_ne hc₀_ne)), hp_Q_lead.2]
    rw [leadingCoeff, hN_Q_deg, hN_Q_eq, coeff_sub,
      coeff_eq_zero_of_natDegree_lt hq2f_lt, sub_zero, ← hp2_deg, ← leadingCoeff, hp2_lc]
  -- Part 3: Evaluate N₀.eval (-A) mod r = 1
  have hQ₀_c_mod : ∀ j ∈ range (d + 1),
      PadicInt.toZMod (Q₀.coeff j) = if j = d then 1 else 0 := by
    intro j _
    have h1 := congrArg (fun p : (ZMod r)[X] => p.coeff j) hQ₀_mod_r
    rwa [coeff_map, coeff_X_pow] at h1
  have hp₀_mod : p₀.map PadicInt.toZMod =
      (ySubOnePowRep (r := r) A d).1.map PadicInt.toZMod := by
    simp only [p₀, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    have hcongr : ∑ j ∈ range (d + 1),
        C (PadicInt.toZMod (Q₀.coeff j)) * X ^ ((d - j) * g1) *
          ((ySubOnePowRep (r := r) A j).1.map PadicInt.toZMod) =
        ∑ j ∈ range (d + 1),
          if j = d then (ySubOnePowRep (r := r) A d).1.map PadicInt.toZMod else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hQ₀_c_mod j hj]
      split_ifs with hjd
      · subst hjd
        simp
      · simp
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self d))]
  have hq₀_mod : q₀.map PadicInt.toZMod =
      (ySubOnePowRep (r := r) A d).2.map PadicInt.toZMod := by
    simp only [q₀, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    have hcongr : ∑ j ∈ range (d + 1),
        C (PadicInt.toZMod (Q₀.coeff j)) * X ^ ((d - j) * g1) *
          ((ySubOnePowRep (r := r) A j).2.map PadicInt.toZMod) =
        ∑ j ∈ range (d + 1),
          if j = d then (ySubOnePowRep (r := r) A d).2.map PadicInt.toZMod else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hQ₀_c_mod j hj]
      split_ifs with hjd
      · subst hjd
        simp
      · simp
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self d))]
  have hN₀_mod : N₀.map PadicInt.toZMod =
      (1 - (X ^ r + (C (A : ℤ_[r])).map PadicInt.toZMod)) ^ d := by
    have hnorm_d := congrArg (Polynomial.map PadicInt.toZMod) (ySubOnePowRep_norm r A d)
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X] at hnorm_d
    simp only [N₀, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_X, hp₀_mod, hq₀_mod]
    exact hnorm_d
  have hN₀_eval_mod : PadicInt.toZMod (N₀.eval (-(A : ℤ_[r]))) = 1 := by
    have hev : (N₀.map PadicInt.toZMod).eval (PadicInt.toZMod (-(A : ℤ_[r]))) =
        PadicInt.toZMod (N₀.eval (-(A : ℤ_[r]))) := eval_map_apply PadicInt.toZMod (-(A : ℤ_[r]))
    rw [← hev, hN₀_mod, Polynomial.map_C, map_neg, map_intCast]
    simp only [eval_pow, eval_sub, eval_one, eval_add, eval_X, eval_C]
    rw [(Fact.out : Odd r).neg_pow, ZMod.pow_card, neg_add_cancel, sub_zero, one_pow]
  exact ⟨hpq_dvd, hN_Q_deg, hN_Q_lc, hN₀_eval_mod⟩

end InfHelpers

/-- **Statement `MoveInfIrred` (moving higher-degree primes at infinity onto the tube), proved.** -/
theorem moveInfIrred_proved (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)] (A : ℤ)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] : MoveInfIrred r A := by
  intro u v hum hui h2le hdeg_le hdvd hnot_int
  haveI : Fact (Irreducible u) := ⟨hui⟩
  haveI : Module.Finite ℚ_[r] (AdjoinRoot u) := hum.finite_adjoinRoot
  haveI : Algebra.IsAlgebraic ℚ_[r] (AdjoinRoot u) := Algebra.IsAlgebraic.of_finite ℚ_[r] _
  set d := u.natDegree
  have hr_pos : 1 ≤ r := (Fact.out : r.Prime).one_le
  obtain ⟨hsn_α_gt, hα_ne, hu0_ne, hu_ratio_lt⟩ :=
    inf_nonint_spectral_bounds r hum h2le hnot_int
  obtain ⟨Q₀, _hQ₀_monic, hQ₀_deg, hQ₀_mod_r, hQ_aeval, hc₀2_u0_norm⟩ :=
    inf_exists_unit_poly_Q r A hum h2le hdvd hsn_α_gt
  set c₀ := (Q₀.map PadicInt.Coe.ringHom).coeff 0
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul, norm_zero] at hc₀2_u0_norm
    linarith
  have hc₀2_ne : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀_ne
  obtain ⟨p₀, q₀, hpq_dvd, hN_Q_deg, hN_Q_lc, hN₀_eval_mod⟩ :=
    inf_poly_rep_props r A h2le hdvd hα_ne hQ₀_deg hQ₀_mod_r hQ_aeval hc₀_ne
  set N₀ : ℤ_[r][X] := p₀ ^ 2 - q₀ ^ 2 * (X ^ r + C (A : ℤ_[r]))
  set p_Q := p₀.map PadicInt.Coe.ringHom
  set q_Q := q₀.map PadicInt.Coe.ringHom
  set N_Q := N₀.map PadicInt.Coe.ringHom
  have hN_Q_eq : N_Q = p_Q ^ 2 - q_Q ^ 2 * (X ^ r + C (A : ℚ_[r])) := by
    simp [N_Q, N₀, p_Q, q_Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_add]
  have hu_dvd_NQ : u ∣ N_Q := by
    rw [hN_Q_eq]
    obtain ⟨a_pq, ha_pq⟩ := hpq_dvd
    obtain ⟨b_f, hb_f⟩ := hdvd
    refine ⟨a_pq * (p_Q - q_Q * v) - q_Q ^ 2 * b_f, ?_⟩
    linear_combination (p_Q - q_Q * v) * ha_pq - q_Q ^ 2 * hb_f
  obtain ⟨h_raw, hh_raw⟩ := hu_dvd_NQ
  set u_sc : ℚ_[r][X] := C (c₀ ^ 2) * u
  set ht : ℚ_[r][X] := C (c₀ ^ 2)⁻¹ * h_raw
  have hNQ_fac : N_Q = u_sc * ht := by
    simp only [u_sc, ht]
    have hc1 : C (c₀ ^ 2) * C (c₀ ^ 2)⁻¹ = (1 : ℚ_[r][X]) := by
      rw [← C_mul, mul_inv_cancel₀ hc₀2_ne, C_1]
    calc N_Q = u * h_raw := hh_raw
      _ = (C (c₀ ^ 2) * C (c₀ ^ 2)⁻¹) * (u * h_raw) := by rw [hc1, one_mul]
      _ = (C (c₀ ^ 2) * u) * (C (c₀ ^ 2)⁻¹ * h_raw) := by ring
  have hu_sc_lc : u_sc.leadingCoeff = c₀ ^ 2 := by
    simp only [u_sc]
    rw [leadingCoeff_mul, leadingCoeff_C, hum.leadingCoeff, mul_one]
  have hht_monic : ht.Monic := by
    have hlc := congrArg leadingCoeff hNQ_fac
    rw [hN_Q_lc, leadingCoeff_mul, hu_sc_lc] at hlc
    exact mul_left_cancel₀ hc₀2_ne (hlc.symm.trans (mul_one _).symm)
  have hu_sc_c0 : ‖u_sc.coeff 0‖ = 1 := by
    simp only [u_sc, coeff_C_mul, hc₀2_u0_norm]
  have hu_sc_pos_lt : ∀ j : ℕ, 1 ≤ j → ‖u_sc.coeff j‖ < 1 := by
    intro j hj1
    by_cases hjd : j ≤ d
    · simp only [u_sc, coeff_C_mul]
      have hsplit : c₀ ^ 2 * u.coeff j = (c₀ ^ 2 * u.coeff 0) * ((u.coeff 0)⁻¹ * u.coeff j) := by
        calc c₀ ^ 2 * u.coeff j
            = c₀ ^ 2 * (u.coeff 0 * (u.coeff 0)⁻¹) * u.coeff j := by
                rw [mul_inv_cancel₀ hu0_ne, mul_one]
          _ = (c₀ ^ 2 * u.coeff 0) * ((u.coeff 0)⁻¹ * u.coeff j) := by ring
      rw [hsplit, norm_mul, hc₀2_u0_norm, one_mul]
      exact hu_ratio_lt j hj1 hjd
    · have hgt : d < j := not_le.mp hjd
      simp only [u_sc, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hgt, mul_zero, norm_zero]
      exact zero_lt_one
  have hu_sc_le : ∀ j : ℕ, ‖u_sc.coeff j‖ ≤ 1 := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj0
    · exact le_of_eq hu_sc_c0
    · exact le_of_lt (hu_sc_pos_lt j (Nat.pos_of_ne_zero hj0))
  have hht_le : ∀ i : ℕ, ‖ht.coeff i‖ ≤ 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have hci := congrArg (fun p : ℚ_[r][X] => p.coeff i) hNQ_fac
      have hNQ_ci_le : ‖N_Q.coeff i‖ ≤ 1 := by
        simp only [N_Q, coeff_map, PadicInt.Coe.ringHom_apply]
        exact PadicInt.norm_le_one (N₀.coeff i)
      rw [coeff_mul] at hci
      have hmem_0i : (0, i) ∈ antidiagonal i := by simp
      rw [← Finset.add_sum_erase _ _ hmem_0i] at hci
      have heq_term : u_sc.coeff 0 * ht.coeff i =
          N_Q.coeff i - ∑ x ∈ (antidiagonal i).erase (0, i), u_sc.coeff x.1 * ht.coeff x.2 :=
        eq_sub_of_add_eq hci.symm
      have hnorm_lhs : ‖u_sc.coeff 0 * ht.coeff i‖ = ‖ht.coeff i‖ := by
        rw [norm_mul, hu_sc_c0, one_mul]
      rw [← hnorm_lhs, heq_term, sub_eq_add_neg]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hNQ_ci_le ?_)
      rw [norm_neg]
      have hsum_le : ∀ s : Finset (ℕ × ℕ),
          (∀ x ∈ s, ‖u_sc.coeff x.1 * ht.coeff x.2‖ ≤ 1) →
          ‖∑ x ∈ s, u_sc.coeff x.1 * ht.coeff x.2‖ ≤ 1 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.sum_empty, norm_zero]
          exact zero_le_one
        | @insert a s ha ihs =>
          intro hs
          rw [Finset.sum_insert ha]
          refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
          · exact hs a (Finset.mem_insert_self a s)
          · exact ihs fun x hx => hs x (Finset.mem_insert_of_mem hx)
      refine hsum_le _ fun x hx => ?_
      obtain ⟨hx_ne, hx_anti⟩ := Finset.mem_erase.mp hx
      rw [mem_antidiagonal] at hx_anti
      have hx2_lt : x.2 < i := by
        rcases x with ⟨x1, x2⟩
        simp only at hx_ne hx_anti ⊢
        by_contra hge
        have hx2_eq : x2 = i := by omega
        have hx1_eq : x1 = 0 := by omega
        exact hx_ne (Prod.ext hx1_eq hx2_eq)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu_sc_le x.1)).trans (ih x.2 hx2_lt)
  let u_sc₀ : ℤ_[r][X] := ∑ j ∈ range (d + 1), monomial j ⟨u_sc.coeff j, hu_sc_le j⟩
  have hu_sc₀_map : u_sc₀.map PadicInt.Coe.ringHom = u_sc := by
    have hu_sc_deg : u_sc.natDegree ≤ d := natDegree_C_mul_le (c₀ ^ 2) u
    simp only [u_sc₀, Polynomial.map_sum]
    exact (Finset.sum_congr rfl fun j _ =>
      Polynomial.map_monomial PadicInt.Coe.ringHom).trans
        (as_sum_range' u_sc (d + 1) (Nat.lt_succ_of_le hu_sc_deg)).symm
  let ht₀ : ℤ_[r][X] := ∑ i ∈ range (ht.natDegree + 1), monomial i ⟨ht.coeff i, hht_le i⟩
  have hht₀_map : ht₀.map PadicInt.Coe.ringHom = ht := by
    simp only [ht₀, Polynomial.map_sum]
    exact (Finset.sum_congr rfl fun i _ =>
      Polynomial.map_monomial PadicInt.Coe.ringHom).trans ht.as_sum_range.symm
  have hinj_coe : Function.Injective (PadicInt.Coe.ringHom : ℤ_[r] →+* ℚ_[r]) :=
    Subtype.coe_injective
  have hht₀_monic : ht₀.Monic := by
    have hdeg_eq : (ht₀.map PadicInt.Coe.ringHom).natDegree = ht₀.natDegree :=
      natDegree_map_eq_of_injective hinj_coe ht₀
    rw [Monic, leadingCoeff, ← hdeg_eq]
    exact hinj_coe (by rw [← coeff_map, hht₀_map]; exact hht_monic.leadingCoeff)
  have hN₀_fac : N₀ = u_sc₀ * ht₀ := by
    apply Polynomial.map_injective PadicInt.Coe.ringHom hinj_coe
    rw [Polynomial.map_mul, hu_sc₀_map, hht₀_map]
    exact hNQ_fac
  have hht₀_unit : IsUnit (ht₀.eval (-(A : ℤ_[r]))) := by
    rw [padic_isUnit_iff_toZMod]
    intro h0
    have hfac_ev := congrArg (fun p : ℤ_[r][X] => PadicInt.toZMod (p.eval (-(A : ℤ_[r])))) hN₀_fac
    rw [hN₀_eval_mod, eval_mul, map_mul, h0, mul_zero] at hfac_ev
    exact one_ne_zero hfac_ev
  refine exists_tube_diff_of_norm_factor r A hum hdvd hpq_dvd hc₀2_ne hht₀_monic hht₀_unit ?_
  rw [← hN_Q_eq, hNQ_fac, ← hht₀_map]

end InfMoving

end LogCM3

/-- **Statement `MoveInfIrred` of `GenFermat/FiveFiveLogCM.lean`, proved unconditionally.** -/
theorem moveInfIrred_proved (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)] (A : ℤ)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] : MoveInfIrred r A :=
  LogCM3.moveInfIrred_proved r A

/-- **Statement `MoveCuspIrred` of `GenFermat/FiveFiveLogCM.lean`, proved unconditionally.** -/
theorem moveCuspIrred_proved (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)] (A : ℤ)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] : MoveCuspIrred r A :=
  LogCM3.moveCuspIrred_proved r A

section Construct

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **LOG-m-inf, proved (`LOGm_inf` of the bridge specification and
the logarithm specification, word for word).** -/
theorem LOGm_inf_proved (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) [IsSmooth ℚ_[r] r (A : ℚ_[r])] :
    MoveInfIrred r A :=
  moveInfIrred_proved r A

/-- **LOG-m-cusp, proved (`LOGm_cusp` of the bridge specification and
the logarithm specification, word for word).** -/
theorem LOGm_cusp_proved (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) [IsSmooth ℚ_[r] r (A : ℚ_[r])] :
    MoveCuspIrred r A :=
  moveCuspIrred_proved r A

/-- **LOG-m, proved (`LOGm_moving` of the logarithm specification, word for word).**
Every class of `J(ℚ_r)` is the class of a tube ideal when `r ∤ A` and
`(fermatQuotient r A : ZMod r) ≠ 0`. -/
theorem LOGm_moving_proved (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (D : J ℚ_[r] r (A : ℚ_[r])) :
    ∃ I : Ideal (OInt r A), IsTubeIdeal r A I ∧ tubeCls r A I = D :=
  LOGm_moving_of_moveIrred h7 A hA hq (moveInfIrred_proved r A) (moveCuspIrred_proved r A) D

end Construct

end GenFermat.Bridge
