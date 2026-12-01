/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstruct
import Mathlib.Tactic

/-!
# LOG-h reduced to Weierstrass trace representation and Lagrange–Bürmann

Skeleton the logarithm specification, statement `LOGh_abel` (Abel's theorem on the tube, trace
form);

Every proof in this file is complete. The theorem
`LOGh_abel_of_weierstrass_lb` has the statement `LOGh_abel` of the logarithm specification
word for word, with two smaller hypotheses added after its own:

* `TubeWeierstrassMod r A` (Weierstrass trace representation of a principal tube ideal modulo
  `r ^ n`): for a non-unit principal tube ideal `(φ)` of `𝒪 = ℤ_r[x, y] / (y² - x^r - A)` and a
  tube parameter `w ∈ 𝒪 / (φ)`, `φ` has a curve representation `p(x) + q(x) y` of pole order
  `M ≥ 1` at `∞` (`w = 0`) such that, for `c' = -p(-A)⁻¹` and `Ψ(w) = w ^ M (φ(w) - p(-A))`,
  some degree-`M` Weierstrass factor `W_n(w)` of `w ^ M - c' Ψ(w)` modulo `r ^ n` computes the
  trace over `𝒪 / (φ)` of every polynomial in `w` modulo `r ^ n`.
* `LagrangeBurmannMod r` (the Lagrange–Bürmann trace formula modulo `r ^ n`): for `M ≥ 1`,
  restricted power series `F, Ψ ∈ ℤ_r⟨w⟩` with `F(0) = 0` and `deg(Ψ mod r) < M`, and `c' ∈ ℤ_r`,
  the trace of a modulo-`r ^ n` truncation of `F(w)` over `ℤ_r[w] / (W_n(w))` is congruent modulo
  `r ^ n` to a finite partial sum `∑_{k=1}^K c' ^ k · lbCoeff M k F Ψ`.

What is proved completely in this module:
1. Uniqueness, evenness, modulo-`r` congruence, and restrictedness of `S = Q(w) ^ (-1/2)` and
   `R = S · Q(w) = Q(w) ^ (1/2)`.
2. Multiplicativity (`tubeLift_mul`, `tubeLift_pow`), restrictedness (`restricted_tubeLift`), and
   modulo-`r` degree bound `< M` (`dvd_coeff_tubeLift_sub_eval`) of the cleared tube expansion
   `tubeLift`.
3. Non-vanishing at the cusp (`isUnit_eval_neg_of_isTubeIdeal`): for every principal tube ideal
   `(φ)` with `φ = p(x) + q(x) y`, `p(-A)` is a unit of `ℤ_r`.
4. Existence of the Weierstrass factorisation modulo `r ^ n` (`exists_weierstrass_mod`) for any
   restricted series `Ψ` with `deg(Ψ mod r) < M`, by monic Euclidean Hensel lifting.
5. The division-free Lagrange–Bürmann coefficient formula `lbCoeff`, its integration-by-parts
   identity `(k : ℤ_r) * lbCoeff M k F Ψ = [w ^ (k M - 1)] (F'(w) Ψ(w) ^ k)` (`lbCoeff_mul_natCast`),
   and its `r`-adic decay (`lbCoeff_restricted`).
6. The residue/parity vanishing theorem (`coeff_deriv_mul_tubeLift_eq_zero` and
   `lbCoeff_tubeLift_eq_zero`): for `1 ≤ m ≤ (r - 1) / 2` and `F` satisfying `IsTubePrimitive`,
   the `p(x)` part vanishes by parity (`LogSeries.Ev`) and the `q(x) y` part cancels `R · S = 1`
   and vanishes by pole bound (`LogSeries.Van`), forcing `lbCoeff M k F Ψ = 0` in `ℤ_r` for every
   `k ≥ 1`.
7. The complete reduction `LOGh_abel_of_weierstrass_lb` via `r`-adic Hausdorffness of `ℤ_r`.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped Polynomial

/-! ## 1. The cleared tube expansion and the division-free Lagrange–Bürmann coefficients -/

section Definitions

/-- Pole-order condition ensuring `w ^ K (p(w⁻² - A) + q(w⁻² - A) y)` has no negative powers of `w`:
`2 deg p ≤ K`, and `2 deg q + r ≤ K` whenever `q ≠ 0`. -/
def ValidLift {r : ℕ} [Fact r.Prime] (K : ℕ) (p q : ℤ_[r][X]) : Prop :=
  2 * p.natDegree ≤ K ∧ (q = 0 ∨ 2 * q.natDegree + r ≤ K)

/-- The cleared polynomial expansion `w ^ K p(w⁻² - A) = ∑ᵢ pᵢ w ^ (K - 2 i) (1 - A w²) ^ i` in
`ℤ_r⟦w⟧` (`w = X`). -/
noncomputable def polyLift (r : ℕ) [Fact r.Prime] (A : ℤ) (K : ℕ)
    (p : ℤ_[r][X]) : PowerSeries ℤ_[r] :=
  p.sum fun i c => PowerSeries.C c * PowerSeries.X ^ (K - 2 * i)
    * (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) ^ i

/-- The cleared tube expansion `w ^ K (p(w⁻² - A) + q(w⁻² - A) w⁻ʳ R(w))` of `p(x) + q(x) y` in
`ℤ_r⟦w⟧`, where `R` stands for `Q(w) ^ (1/2) = S(w) Q(w)`. -/
noncomputable def tubeLift (r : ℕ) [Fact r.Prime] (A : ℤ) (K : ℕ)
    (p q : ℤ_[r][X]) (R : PowerSeries ℤ_[r]) : PowerSeries ℤ_[r] :=
  polyLift r A K p + polyLift r A (K - r) q * R

/-- The `k`-th Lagrange–Bürmann trace coefficient of `F(w)` along the family `w ^ M = c' Ψ(w)`,
defined over `ℤ_r` without dividing by `k`:
`[w ^ (k M)] (F(w) Ψ(w) ^ (k - 1) (M Ψ(w) - w Ψ'(w)))`. -/
noncomputable def lbCoeff {r : ℕ} [Fact r.Prime] (M k : ℕ)
    (F Ψ : PowerSeries ℤ_[r]) : ℤ_[r] :=
  PowerSeries.coeff (k * M)
    (F * Ψ ^ (k - 1)
      * ((M : PowerSeries ℤ_[r]) * Ψ - PowerSeries.X * PowerSeries.derivative Ψ))

/-- `(U, W)` is a degree-`M` Weierstrass factorisation modulo `r ^ n` of `w ^ M - c' Ψ(w)`:
`W` is monic of degree `M`, `U = 1 + r V` as a polynomial, and `w ^ M - c' Ψ ≡ U W (mod r ^ n)`
coefficient by coefficient. -/
def IsWeierstrassFactorMod (r : ℕ) [Fact r.Prime] (M n : ℕ) (c' : ℤ_[r])
    (Ψ : PowerSeries ℤ_[r]) (U W : Polynomial ℤ_[r]) : Prop :=
  W.Monic ∧ W.natDegree = M ∧
    (∃ V : Polynomial ℤ_[r], U = 1 + Polynomial.C (r : ℤ_[r]) * V) ∧
    ∀ k : ℕ, (r : ℤ_[r]) ^ n ∣
      (PowerSeries.coeff k (PowerSeries.X ^ M - PowerSeries.C c' * Ψ) - (U * W).coeff k)

/-- Pointwise Weierstrass trace representation for a generator `φ` of a non-unit principal tube
ideal, square root `S = Q(w) ^ (-1/2)`, and tube parameter `w ∈ 𝒪 / (φ)`: `φ` has a curve
representation `p(x) + q(x) y` of pole bound `M ≥ 1` such that at every precision `r ^ n` and for
`c' = -p(-A)⁻¹`, some Weierstrass factorisation `(U, W)` of `w ^ M - c' Ψ(w)` modulo `r ^ n`
computes the trace of every polynomial in `w` over `𝒪 / (φ)` modulo `r ^ n`. -/
def IsTubeWeierstrassAt (r : ℕ) [Fact r.Prime] (A : ℤ) (S : PowerSeries ℤ_[r])
    (φ : OInt r A) (w : OInt r A ⧸ Ideal.span {φ}) : Prop :=
  ∃ (M : ℕ) (p q : ℤ_[r][X]), 1 ≤ M ∧
    φ = AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A ∧
    ValidLift M p q ∧
    ∀ (n : ℕ) (c' : ℤ_[r]), c' * p.eval (-(A : ℤ_[r])) = -1 →
      ∃ U W : ℤ_[r][X],
        IsWeierstrassFactorMod r M n c'
          (tubeLift r A M (p - Polynomial.C (p.eval (-(A : ℤ_[r])))) q (S * tubeQ r A)) U W ∧
        ∀ P : ℤ_[r][X], (r : ℤ_[r]) ^ n ∣
          Algebra.trace ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) (Polynomial.aeval w P)
            - Algebra.trace ℤ_[r] (AdjoinRoot W) (AdjoinRoot.mk W P)

/-- **Smaller statement 1: Weierstrass trace representation of principal tube ideals modulo
`r ^ n`.** For every non-unit principal tube ideal `(φ)` of `𝒪 = ℤ_r[x, y] / (y² - x^r - A)` and
every tube parameter `w ∈ 𝒪 / (φ)`, `IsTubeWeierstrassAt` holds. -/
def TubeWeierstrassMod (r : ℕ) [Fact r.Prime] (A : ℤ) : Prop :=
  ∀ (S : PowerSeries ℤ_[r]), PowerSeries.constantCoeff S = 1 → S ^ 2 * tubeQ r A = 1 →
    ∀ (φ : OInt r A), IsTubeIdeal r A (Ideal.span {φ}) →
      Nontrivial (OInt r A ⧸ Ideal.span {φ}) →
      ∀ (w : OInt r A ⧸ Ideal.span {φ}),
        w ^ 2 * Ideal.Quotient.mkₐ ℤ_[r] (Ideal.span {φ}) (OInt.x r A + (A : OInt r A)) = 1 →
        (∃ c, w * Ideal.Quotient.mkₐ ℤ_[r] (Ideal.span {φ})
            (OInt.x r A + (A : OInt r A)) ^ ((r - 1) / 2 + 1)
          = Ideal.Quotient.mkₐ ℤ_[r] (Ideal.span {φ}) (OInt.y r A) + (r : _) * c) →
        IsTubeWeierstrassAt r A S φ w

/-- Pointwise Lagrange–Bürmann trace congruence at `(M, n, c', F, Ψ)`: for every modulo-`r ^ n`
polynomial truncation `P` of `F` and every Weierstrass factorisation `(U, W)` of `w ^ M - c' Ψ(w)`
modulo `r ^ n`, the trace of `P(w)` over `ℤ_r[w] / (W(w))` agrees modulo `r ^ n` with a finite
partial sum `∑_{k=1}^K c' ^ k · lbCoeff M k F Ψ`. -/
def IsLagrangeBurmannAt (r : ℕ) [Fact r.Prime] (M n : ℕ) (c' : ℤ_[r])
    (F Ψ : PowerSeries ℤ_[r]) : Prop :=
  ∀ (P U W : ℤ_[r][X]),
    (∀ k : ℕ, (r : ℤ_[r]) ^ n ∣ PowerSeries.coeff k F - P.coeff k) →
    IsWeierstrassFactorMod r M n c' Ψ U W →
    ∃ K : ℕ, (r : ℤ_[r]) ^ n ∣
      Algebra.trace ℤ_[r] (AdjoinRoot W) (AdjoinRoot.mk W P)
        - ∑ k ∈ Icc 1 K, c' ^ k * lbCoeff M k F Ψ

/-- **Smaller statement 2: Lagrange–Bürmann trace formula modulo `r ^ n`.** For `M ≥ 1`, restricted
power series `F, Ψ ∈ ℤ_r⟨w⟩` with `F(0) = 0` and `deg(Ψ mod r) < M`, and `c' ∈ ℤ_r`,
`IsLagrangeBurmannAt` holds at every precision `r ^ n`. -/
def LagrangeBurmannMod (r : ℕ) [Fact r.Prime] : Prop :=
  ∀ (M n : ℕ), 1 ≤ M → ∀ (c' : ℤ_[r]) (F Ψ : PowerSeries ℤ_[r]),
    PowerSeries.constantCoeff F = 0 → Restricted r F → Restricted r Ψ →
    (∀ d ≥ M, (r : ℤ_[r]) ∣ PowerSeries.coeff d Ψ) →
    IsLagrangeBurmannAt r M n c' F Ψ

end Definitions

namespace LogCH

open PowerSeries LogSeries

variable {r : ℕ} [Fact r.Prime]

/-! ## 2. Properties of `Restricted`, `S = Q(w) ^ (-1/2)`, and `R = S · Q(w)` -/

theorem restricted_add {P Q : ℤ_[r]⟦X⟧} (hP : Restricted r P) (hQ : Restricted r Q) :
    Restricted r (P + Q) := by
  intro n
  obtain ⟨N₁, h₁⟩ := hP n
  obtain ⟨N₂, h₂⟩ := hQ n
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  rw [map_add]
  exact dvd_add (h₁ k (le_of_max_le_left hk)) (h₂ k (le_of_max_le_right hk))

theorem restricted_neg {P : ℤ_[r]⟦X⟧} (hP : Restricted r P) : Restricted r (-P) := by
  intro n
  obtain ⟨N, h⟩ := hP n
  refine ⟨N, fun k hk => ?_⟩
  rw [map_neg]
  exact (h k hk).neg_right

theorem restricted_sub {P Q : ℤ_[r]⟦X⟧} (hP : Restricted r P) (hQ : Restricted r Q) :
    Restricted r (P - Q) := by
  rw [sub_eq_add_neg]
  exact restricted_add hP (restricted_neg hQ)

theorem restricted_mul {P Q : ℤ_[r]⟦X⟧} (hP : Restricted r P) (hQ : Restricted r Q) :
    Restricted r (P * Q) := by
  intro n
  obtain ⟨N₁, h₁⟩ := hP n
  obtain ⟨N₂, h₂⟩ := hQ n
  refine ⟨N₁ + N₂, fun k hk => ?_⟩
  rw [coeff_mul]
  refine Finset.dvd_sum fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases hi : N₁ ≤ ij.1
  · exact (h₁ ij.1 hi).mul_right _
  · exact (h₂ ij.2 (by omega)).mul_left _

theorem restricted_of_van {K : ℕ} {P : ℤ_[r]⟦X⟧} (hP : Van K P) : Restricted r P :=
  fun _ => ⟨K + 1, fun k hk => by rw [hP k (by omega)]; exact dvd_zero _⟩

theorem restricted_C (c : ℤ_[r]) : Restricted r (C c) :=
  restricted_of_van (van_C c)

theorem restricted_coe_pol (p : ℤ_[r][X]) : Restricted r (p : ℤ_[r]⟦X⟧) := by
  refine restricted_of_van (K := p.natDegree) fun k hk => ?_
  rw [Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hk

theorem constantCoeff_tubeQ (A : ℤ) : constantCoeff (tubeQ r A) = 1 := by
  have h : tubeQ r A = tubeH r A + 1 := by rw [tubeH]; ring
  rw [h, map_add, constantCoeff_tubeH, map_one, zero_add]

theorem tubeQ_ne_zero (A : ℤ) : tubeQ r A ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [constantCoeff_tubeQ, map_zero] at this
  exact one_ne_zero this

theorem ev_tubeQ (A : ℤ) : Ev (tubeQ r A) := by
  have h : tubeQ r A = tubeH r A + C 1 := by rw [tubeH, map_one]; ring
  rw [h]
  exact ev_add (tubeH_ev A) (ev_C 1)

theorem van_tubeQ (A : ℤ) : Van (2 * r) (tubeQ r A) := by
  have h : tubeQ r A = tubeH r A + C 1 := by rw [tubeH, map_one]; ring
  rw [h]
  exact van_add (tubeH_van A) (van_mono (van_C 1) (Nat.zero_le _))

/-- `S = Q(w) ^ (-1/2)` with constant term `1` is unique in `ℤ_r⟦w⟧`. -/
theorem sq_mul_tubeQ_unique {A : ℤ} {S₁ S₂ : ℤ_[r]⟦X⟧}
    (h₁0 : constantCoeff S₁ = 1) (h₁ : S₁ ^ 2 * tubeQ r A = 1)
    (h₂0 : constantCoeff S₂ = 1) (h₂ : S₂ ^ 2 * tubeQ r A = 1) : S₁ = S₂ := by
  have hdiff : (S₁ - S₂) * (S₁ + S₂) * tubeQ r A = 0 := by linear_combination h₁ - h₂
  rcases mul_eq_zero.mp hdiff with h12 | hQ
  · rcases mul_eq_zero.mp h12 with hsub | hsum
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hc := congrArg constantCoeff hsum
      rw [map_add, h₁0, h₂0, map_zero] at hc
      exact ( two_ne_zero : (2 : ℤ_[r]) ≠ 0 ) (by linear_combination hc)
  · exact absurd hQ (tubeQ_ne_zero A)

/-- `S` equals the substituted binomial series of `FiveFiveLogSeries`. -/
theorem eq_subst_binomial (h7 : 7 ≤ r) {A : ℤ} {S : ℤ_[r]⟦X⟧}
    (hS0 : constantCoeff S = 1) (hSQ : S ^ 2 * tubeQ r A = 1) :
    ∃ c : ℤ_[r], 2 * c = -1 ∧ S = subst (tubeH r A) (binomialSeries ℤ_[r] c) := by
  obtain ⟨c, hc⟩ := exists_half (r := r) h7
  have hs := hasSubst_tubeH (r := r) A
  set S₀ : ℤ_[r]⟦X⟧ := subst (tubeH r A) (binomialSeries ℤ_[r] c)
  have hS₀_decomp : S₀ = 1 + C c * tubeH r A + tubeH r A ^ 2
      * subst (tubeH r A) (mk fun i => coeff (i + 2) (binomialSeries ℤ_[r] c)) :=
    (subst_decomp A (binomialSeries ℤ_[r] c) 1).trans (by rw [aeval_trunc_two])
  have hS₀_0 : constantCoeff S₀ = 1 := by
    rw [hS₀_decomp]
    simp [constantCoeff_tubeH]
  have hS₀_Q : S₀ ^ 2 * tubeQ r A = 1 := by
    have hQ : tubeQ r A = 1 + tubeH r A := by rw [tubeH]; ring
    have e : S₀ ^ 2 * (1 + tubeH r A) = substAlgHom hs
        (binomialSeries ℤ_[r] c * binomialSeries ℤ_[r] c * (1 + X)) := by
      rw [map_mul, map_mul, map_add, map_one, substAlgHom_X hs, coe_substAlgHom]
      ring
    rw [hQ, e, binomial_sq_mul c hc, map_one]
  exact ⟨c, hc, sq_mul_tubeQ_unique hS0 hSQ hS₀_0 hS₀_Q⟩

/-- Any `S` with `S(0) = 1` and `S ^ 2 · Q(w) = 1` is an even power series. -/
theorem ev_of_sq_mul_tubeQ {A : ℤ} {S : ℤ_[r]⟦X⟧}
    (hS0 : constantCoeff S = 1) (hSQ : S ^ 2 * tubeQ r A = 1) : Ev S := by
  have hQ_resc : rescale (-1 : ℤ_[r]) (tubeQ r A) = tubeQ r A := by
    ext k
    rw [coeff_rescale]
    rcases Nat.even_or_odd k with hk | hk
    · simp [hk.neg_one_pow]
    · rw [ev_tubeQ A k hk, mul_zero]
  have hS_resc0 : constantCoeff (rescale (-1 : ℤ_[r]) S) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hS0]
  have hS_rescQ : (rescale (-1 : ℤ_[r]) S) ^ 2 * tubeQ r A = 1 := by
    have := congrArg (rescale (-1 : ℤ_[r])) hSQ
    rwa [map_mul, map_pow, hQ_resc, map_one] at this
  have heq : rescale (-1 : ℤ_[r]) S = S :=
    sq_mul_tubeQ_unique hS_resc0 hS_rescQ hS0 hSQ
  intro k hk
  have hk_eq := congrArg (coeff k) heq
  rw [coeff_rescale, hk.neg_one_pow] at hk_eq
  have h2 : (2 : ℤ_[r]) * coeff k S = 0 := by linear_combination -hk_eq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Any `S` with `S(0) = 1` and `S ^ 2 · Q(w) = 1` is restricted (`S ∈ ℤ_r⟨w⟩`). -/
theorem restricted_of_sq_mul_tubeQ (h7 : 7 ≤ r) {A : ℤ} {S : ℤ_[r]⟦X⟧}
    (hS0 : constantCoeff S = 1) (hSQ : S ^ 2 * tubeQ r A = 1) : Restricted r S := by
  obtain ⟨c, -, rfl⟩ := eq_subst_binomial h7 hS0 hSQ
  intro n
  rcases n with _ | n'
  · exact ⟨0, fun _ _ => by rw [pow_zero]; exact one_dvd _⟩
  · exact ⟨2 * r * n' + 1, fun k hk => coeff_subst_dvd h7 A _ n' k (by omega)⟩

/-- For `R = S · Q(w)`, every coefficient of `R - 1` is divisible by `r`. -/
theorem dv_R_sub_one (h7 : 7 ≤ r) {A : ℤ} {S : ℤ_[r]⟦X⟧}
    (hS0 : constantCoeff S = 1) (hSQ : S ^ 2 * tubeQ r A = 1) :
    Dv r 1 (S * tubeQ r A - 1) := by
  obtain ⟨c, -, rfl⟩ := eq_subst_binomial h7 hS0 hSQ
  set S₀ := subst (tubeH r A) (binomialSeries ℤ_[r] c)
  have hS₀_decomp : S₀ = 1 + C c * tubeH r A + tubeH r A ^ 2
      * subst (tubeH r A) (mk fun i => coeff (i + 2) (binomialSeries ℤ_[r] c)) :=
    (subst_decomp A (binomialSeries ℤ_[r] c) 1).trans (by rw [aeval_trunc_two])
  have hR : S₀ * tubeQ r A - 1 = tubeH r A * (S₀ + C c + tubeH r A
      * subst (tubeH r A) (mk fun i => coeff (i + 2) (binomialSeries ℤ_[r] c))) := by
    have hQ : tubeQ r A = 1 + tubeH r A := by rw [tubeH]; ring
    rw [hQ]
    linear_combination hS₀_decomp
  rw [hR]
  simpa using dv_mul (tubeH_dv h7 A) (dv_zero _)

/-! ## 3. Algebraic properties of `polyLift` and `tubeLift` -/

theorem polyLift_zero (A : ℤ) (K : ℕ) : polyLift r A K 0 = 0 := by
  simp [polyLift]

theorem polyLift_monomial (A : ℤ) (K i : ℕ) (c : ℤ_[r]) :
    polyLift r A K (Polynomial.monomial i c)
      = C c * X ^ (K - 2 * i) * (1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ i := by
  unfold polyLift
  rw [Polynomial.sum_monomial_index]
  simp

theorem polyLift_C (A : ℤ) (K : ℕ) (c : ℤ_[r]) :
    polyLift r A K (Polynomial.C c) = C c * X ^ K := by
  rw [← Polynomial.monomial_zero_left, polyLift_monomial]
  simp

theorem polyLift_add (A : ℤ) (K : ℕ) (p₁ p₂ : ℤ_[r][X]) :
    polyLift r A K (p₁ + p₂) = polyLift r A K p₁ + polyLift r A K p₂ := by
  unfold polyLift
  refine Polynomial.sum_add_index p₁ p₂ _ (fun _ => by simp) (fun _ b₁ b₂ => ?_)
  rw [map_add]
  ring

theorem polyLift_neg (A : ℤ) (K : ℕ) (p : ℤ_[r][X]) :
    polyLift r A K (-p) = -polyLift r A K p := by
  have h : polyLift r A K (p + (-p)) = 0 := by rw [add_neg_cancel, polyLift_zero]
  rw [polyLift_add] at h
  exact eq_neg_of_add_eq_zero_right h

theorem polyLift_sub (A : ℤ) (K : ℕ) (p₁ p₂ : ℤ_[r][X]) :
    polyLift r A K (p₁ - p₂) = polyLift r A K p₁ - polyLift r A K p₂ := by
  rw [sub_eq_add_neg, polyLift_add, polyLift_neg, sub_eq_add_neg]

theorem polyLift_sum {ι : Type*} (A : ℤ) (K : ℕ) (s : Finset ι) (f : ι → ℤ_[r][X]) :
    polyLift r A K (∑ i ∈ s, f i) = ∑ i ∈ s, polyLift r A K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyLift_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, polyLift_add, ih, Finset.sum_insert ha]

theorem X_pow_mul_polyLift (A : ℤ) {K : ℕ} (d : ℕ) {p : ℤ_[r][X]} (hp : 2 * p.natDegree ≤ K) :
    (X : ℤ_[r]⟦X⟧) ^ d * polyLift r A K p = polyLift r A (d + K) p := by
  unfold polyLift
  rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have hexp : d + (K - 2 * i) = d + K - 2 * i := by omega
  calc (X : ℤ_[r]⟦X⟧) ^ d * (C (p.coeff i) * X ^ (K - 2 * i) * (1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ i)
      = C (p.coeff i) * (X ^ d * X ^ (K - 2 * i)) * (1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ i := by ring
    _ = C (p.coeff i) * X ^ (d + K - 2 * i) * (1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ i := by
        rw [← pow_add, hexp]

theorem polyLift_mul (A : ℤ) {K₁ K₂ : ℕ} {p₁ p₂ : ℤ_[r][X]}
    (h₁ : 2 * p₁.natDegree ≤ K₁) (h₂ : 2 * p₂.natDegree ≤ K₂) :
    polyLift r A K₁ p₁ * polyLift r A K₂ p₂ = polyLift r A (K₁ + K₂) (p₁ * p₂) := by
  have hdecomp : p₁ * p₂ = ∑ i ∈ p₁.support, ∑ j ∈ p₂.support,
      Polynomial.monomial (i + j) (p₁.coeff i * p₂.coeff j) := by
    conv_lhs => rw [p₁.as_sum_support_C_mul_X_pow, p₂.as_sum_support_C_mul_X_pow]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, pow_add]
    ring
  rw [hdecomp, polyLift_sum]
  conv_lhs => unfold polyLift; rw [Polynomial.sum_def, Polynomial.sum_def]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [polyLift_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi_le : i ≤ p₁.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have hj_le : j ≤ p₂.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
  rw [polyLift_monomial, map_mul, pow_add]
  have hexp : (K₁ - 2 * i) + (K₂ - 2 * j) = K₁ + K₂ - 2 * (i + j) := by omega
  calc (C (p₁.coeff i) * X ^ (K₁ - 2 * i) * (1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ i)
        * (C (p₂.coeff j) * X ^ (K₂ - 2 * j) * (1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ j)
      = C (p₁.coeff i) * C (p₂.coeff j) * (X ^ (K₁ - 2 * i) * X ^ (K₂ - 2 * j))
          * ((1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ i * (1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ j) := by ring
    _ = C (p₁.coeff i) * C (p₂.coeff j) * X ^ (K₁ + K₂ - 2 * (i + j))
          * ((1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ i * (1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ j) := by
        rw [← pow_add, hexp]

theorem polyLift_curve_eq_tubeQ (A : ℤ) :
    polyLift r A (2 * r) (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])) = tubeQ r A := by
  have hXr : (Polynomial.X ^ r : ℤ_[r][X]) = Polynomial.monomial r 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [polyLift_add, hXr, polyLift_monomial, polyLift_C, tubeQ, map_one, one_mul, Nat.sub_self,
    pow_zero, one_mul, intCast_eq_C]

theorem van_polyLift (A : ℤ) {K : ℕ} {p : ℤ_[r][X]} (hp : 2 * p.natDegree ≤ K) :
    Van K (polyLift r A K p) := by
  unfold polyLift
  rw [Polynomial.sum_def]
  refine van_sum _ _ fun i hi => ?_
  have hi_le : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  rw [intCast_eq_C]
  exact van_mono (van_mul (van_mul (van_C _) (van_X_pow (K - 2 * i)))
    (van_pow (van_P A) i)) (by omega)

theorem ev_polyLift_even (A : ℤ) {L : ℕ} {p : ℤ_[r][X]} (hp : p.natDegree ≤ L) :
    Ev (polyLift r A (2 * L) p) := by
  unfold polyLift
  rw [Polynomial.sum_def]
  intro k hk
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_le : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have hev : Even (2 * L - 2 * i) := ⟨L - i, by omega⟩
  rw [intCast_eq_C]
  exact ev_mul (ev_mul (ev_C _) (ev_X_pow_even hev)) (ev_pow (ev_P A) i) k hk

theorem coeff_self_polyLift (A : ℤ) {M : ℕ} {p : ℤ_[r][X]} (hp : 2 * p.natDegree ≤ M) :
    coeff M (polyLift r A M p) = p.eval (-(A : ℤ_[r])) := by
  unfold polyLift
  rw [Polynomial.sum_def, Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have h1 : M - 2 * i ≤ M := by omega
  have h2 : 2 ∣ 2 * i := dvd_mul_right 2 i
  rw [intCast_eq_C, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_left_iff.mpr fun h => absurd h1 h,
    show M - (M - 2 * i) = 2 * i by omega, coeff_one_sub_sq_pow,
    ite_eq_left_iff.mpr fun h => absurd h2 h,
    Nat.mul_div_cancel_left i two_pos, Nat.choose_self, Nat.cast_one, one_mul]

theorem validLift_mul {K₁ K₂ : ℕ} {p₁ q₁ p₂ q₂ : ℤ_[r][X]}
    (h₁ : ValidLift K₁ p₁ q₁) (h₂ : ValidLift K₂ p₂ q₂) :
    ValidLift (K₁ + K₂)
      (p₁ * p₂ + q₁ * q₂ * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])))
      (p₁ * q₂ + q₁ * p₂) := by
  obtain ⟨hp₁, hq₁⟩ := h₁
  obtain ⟨hp₂, hq₂⟩ := h₂
  have hdeg_f : (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])).natDegree ≤ r := by
    have h1 := Polynomial.natDegree_add_le (Polynomial.X ^ r : ℤ_[r][X]) (Polynomial.C (A : ℤ_[r]))
    have h2 : (Polynomial.X ^ r : ℤ_[r][X]).natDegree = r := Polynomial.natDegree_X_pow r
    have h3 : (Polynomial.C (A : ℤ_[r])).natDegree = 0 := Polynomial.natDegree_C _
    omega
  constructor
  · have h_pp : 2 * (p₁ * p₂).natDegree ≤ K₁ + K₂ := by
      have := Polynomial.natDegree_mul_le (p := p₁) (q := p₂)
      omega
    have h_qq : 2 * (q₁ * q₂ * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r]))).natDegree
        ≤ K₁ + K₂ := by
      rcases eq_or_ne q₁ 0 with rfl | hq₁0
      · simp
      rcases eq_or_ne q₂ 0 with rfl | hq₂0
      · simp
      have hq₁' := hq₁.resolve_left hq₁0
      have hq₂' := hq₂.resolve_left hq₂0
      have hm1 := Polynomial.natDegree_mul_le (p := q₁ * q₂)
        (q := Polynomial.X ^ r + Polynomial.C (A : ℤ_[r]))
      have hm2 := Polynomial.natDegree_mul_le (p := q₁) (q := q₂)
      omega
    have h_add := Polynomial.natDegree_add_le (p₁ * p₂)
      (q₁ * q₂ * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])))
    omega
  · by_cases h0 : p₁ * q₂ + q₁ * p₂ = 0
    · exact Or.inl h0
    · right
      have h_pq : p₁ * q₂ = 0 ∨ 2 * (p₁ * q₂).natDegree + r ≤ K₁ + K₂ := by
        rcases eq_or_ne (p₁ * q₂) 0 with h | h
        · exact Or.inl h
        · right
          have hq₂0 : q₂ ≠ 0 := right_ne_zero_of_mul h
          have hq₂' := hq₂.resolve_left hq₂0
          have hm := Polynomial.natDegree_mul_le (p := p₁) (q := q₂)
          omega
      have h_qp : q₁ * p₂ = 0 ∨ 2 * (q₁ * p₂).natDegree + r ≤ K₁ + K₂ := by
        rcases eq_or_ne (q₁ * p₂) 0 with h | h
        · exact Or.inl h
        · right
          have hq₁0 : q₁ ≠ 0 := left_ne_zero_of_mul h
          have hq₁' := hq₁.resolve_left hq₁0
          have hm := Polynomial.natDegree_mul_le (p := q₁) (q := p₂)
          omega
      rcases h_pq with hz1 | hle1
      · rw [hz1, zero_add] at h0 ⊢
        exact h_qp.resolve_left h0
      · rcases h_qp with hz2 | hle2
        · rw [hz2, add_zero]
          exact hle1
        · have h_add := Polynomial.natDegree_add_le (p₁ * q₂) (q₁ * p₂)
          omega

theorem tubeLift_mul (A : ℤ) {K₁ K₂ : ℕ} {p₁ q₁ p₂ q₂ : ℤ_[r][X]} {R : ℤ_[r]⟦X⟧}
    (hR : R ^ 2 = tubeQ r A) (h₁ : ValidLift K₁ p₁ q₁) (h₂ : ValidLift K₂ p₂ q₂) :
    tubeLift r A K₁ p₁ q₁ R * tubeLift r A K₂ p₂ q₂ R
      = tubeLift r A (K₁ + K₂)
          (p₁ * p₂ + q₁ * q₂ * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])))
          (p₁ * q₂ + q₁ * p₂) R := by
  obtain ⟨hp₁, hq₁⟩ := h₁
  obtain ⟨hp₂, hq₂⟩ := h₂
  unfold tubeLift
  have ht1 : polyLift r A K₁ p₁ * polyLift r A K₂ p₂ = polyLift r A (K₁ + K₂) (p₁ * p₂) :=
    polyLift_mul A hp₁ hp₂
  have ht2 : polyLift r A K₁ p₁ * polyLift r A (K₂ - r) q₂
      = polyLift r A (K₁ + K₂ - r) (p₁ * q₂) := by
    rcases hq₂ with rfl | hq₂'
    · simp [polyLift_zero]
    · rw [polyLift_mul A hp₁ (by omega : 2 * q₂.natDegree ≤ K₂ - r),
        show K₁ + (K₂ - r) = K₁ + K₂ - r by omega]
  have ht3 : polyLift r A (K₁ - r) q₁ * polyLift r A K₂ p₂
      = polyLift r A (K₁ + K₂ - r) (q₁ * p₂) := by
    rcases hq₁ with rfl | hq₁'
    · simp [polyLift_zero]
    · rw [polyLift_mul A (by omega : 2 * q₁.natDegree ≤ K₁ - r) hp₂,
        show K₁ - r + K₂ = K₁ + K₂ - r by omega]
  have ht4 : polyLift r A (K₁ - r) q₁ * polyLift r A (K₂ - r) q₂ * R ^ 2
      = polyLift r A (K₁ + K₂)
          (q₁ * q₂ * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r]))) := by
    rcases hq₁ with rfl | hq₁'
    · simp [polyLift_zero]
    rcases hq₂ with rfl | hq₂'
    · simp [polyLift_zero]
    have hqq_deg : 2 * (q₁ * q₂).natDegree ≤ (K₁ - r) + (K₂ - r) := by
      have := Polynomial.natDegree_mul_le (p := q₁) (q := q₂)
      omega
    have h_fdeg : 2 * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])).natDegree ≤ 2 * r := by
      have h1 := Polynomial.natDegree_add_le (Polynomial.X ^ r : ℤ_[r][X]) (Polynomial.C (A : ℤ_[r]))
      have h2 : (Polynomial.X ^ r : ℤ_[r][X]).natDegree = r := Polynomial.natDegree_X_pow r
      have h3 : (Polynomial.C (A : ℤ_[r])).natDegree = 0 := Polynomial.natDegree_C _
      omega
    rw [polyLift_mul A (by omega) (by omega), hR, ← polyLift_curve_eq_tubeQ A,
      polyLift_mul A hqq_deg h_fdeg,
      show (K₁ - r) + (K₂ - r) + 2 * r = K₁ + K₂ by omega]
  rw [polyLift_add, polyLift_add]
  linear_combination ht1 + ht2 * R + ht3 * R + ht4

/-- Powers of a `tubeLift` remain `tubeLift`s at multiples of the pole bound. -/
theorem tubeLift_pow (A : ℤ) {M : ℕ} {p q : ℤ_[r][X]} {R : ℤ_[r]⟦X⟧}
    (hR : R ^ 2 = tubeQ r A) (hM : ValidLift M p q) (k : ℕ) :
    ∃ p_k q_k : ℤ_[r][X], ValidLift (k * M) p_k q_k ∧
      tubeLift r A M p q R ^ k = tubeLift r A (k * M) p_k q_k R := by
  induction k with
  | zero =>
    refine ⟨1, 0, ⟨by simp, Or.inl rfl⟩, ?_⟩
    have h10 : polyLift r A 0 (1 : ℤ_[r][X]) = 1 := by
      rw [← Polynomial.C_1, polyLift_C, map_one, pow_zero, one_mul]
    simp [tubeLift, polyLift_zero, h10]
  | succ k ih =>
    obtain ⟨p_k, q_k, hvk, heqk⟩ := ih
    refine ⟨p_k * p + q_k * q * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])),
      p_k * q + q_k * p, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact validLift_mul (A := A) hvk hM
    · rw [pow_succ, heqk, Nat.succ_mul]
      exact tubeLift_mul A hR hvk hM

theorem X_pow_mul_tubeLift (A : ℤ) {K : ℕ} (d : ℕ) {p q : ℤ_[r][X]} {R : ℤ_[r]⟦X⟧}
    (hv : ValidLift K p q) :
    (X : ℤ_[r]⟦X⟧) ^ d * tubeLift r A K p q R = tubeLift r A (d + K) p q R := by
  obtain ⟨hp, hq⟩ := hv
  unfold tubeLift
  rw [mul_add, X_pow_mul_polyLift A d hp]
  congr 1
  rcases hq with rfl | hq'
  · simp [polyLift_zero]
  · rw [← mul_assoc, X_pow_mul_polyLift A d (by omega),
      show d + (K - r) = d + K - r by omega]

theorem restricted_tubeLift (h7 : 7 ≤ r) (A : ℤ) {K : ℕ} (p q : ℤ_[r][X]) {S : ℤ_[r]⟦X⟧}
    (hS0 : constantCoeff S = 1) (hSQ : S ^ 2 * tubeQ r A = 1) :
    Restricted r (tubeLift r A K p q (S * tubeQ r A)) := by
  unfold tubeLift
  have hp_r : ∀ (K' : ℕ) (f : ℤ_[r][X]), Restricted r (polyLift r A K' f) := by
    intro K' f
    unfold polyLift
    rw [Polynomial.sum_def]
    exact restricted_of_van (K := K' + 2 * f.natDegree) (van_sum _ _ fun i hi => by
      have hi_le : i ≤ f.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
      rw [intCast_eq_C]
      exact van_mono (van_mul (van_mul (van_C _) (van_X_pow _)) (van_pow (van_P A) i))
        (by omega))
  exact restricted_add (hp_r K p)
    (restricted_mul (hp_r (K - r) q)
      (restricted_mul (restricted_of_sq_mul_tubeQ h7 hS0 hSQ) (restricted_of_van (van_tubeQ A))))

/-- Subtracting `p(-A)` makes `Ψ(w) = w ^ M (φ(w) - p(-A))` have degree `< M` modulo `r`. -/
theorem dvd_coeff_tubeLift_sub_eval (h7 : 7 ≤ r) (A : ℤ) {M : ℕ} {p q : ℤ_[r][X]} {S : ℤ_[r]⟦X⟧}
    (hS0 : constantCoeff S = 1) (hSQ : S ^ 2 * tubeQ r A = 1) (hv : ValidLift M p q) :
    ∀ d ≥ M, (r : ℤ_[r]) ∣
      coeff d (tubeLift r A M (p - Polynomial.C (p.eval (-(A : ℤ_[r])))) q (S * tubeQ r A)) := by
  obtain ⟨hp, hq⟩ := hv
  set p₀ := p - Polynomial.C (p.eval (-(A : ℤ_[r])))
  have hp₀_le : p₀.natDegree ≤ p.natDegree :=
    le_trans (Polynomial.natDegree_sub_le p (Polynomial.C (p.eval (-(A : ℤ_[r])))))
      (max_le_iff.mpr ⟨le_rfl, by simp⟩)
  have hp₀ : 2 * p₀.natDegree ≤ M := by omega
  intro d hd
  unfold tubeLift
  rw [map_add]
  have hp₀_zero : coeff d (polyLift r A M p₀) = 0 := by
    rcases eq_or_lt_of_le hd with rfl | hlt
    · rw [coeff_self_polyLift A hp₀]
      simp [p₀]
    · exact van_polyLift A hp₀ d hlt
  rw [hp₀_zero, zero_add]
  rcases hq with rfl | hq'
  · simp [polyLift_zero]
  · have hsplit : polyLift r A (M - r) q * (S * tubeQ r A)
        = polyLift r A (M - r) q + polyLift r A (M - r) q * (S * tubeQ r A - 1) := by ring
    rw [hsplit, map_add, van_polyLift A (by omega : 2 * q.natDegree ≤ M - r) d (by omega), zero_add]
    have hdv := dv_mul (dv_zero (polyLift r A (M - r) q)) (dv_R_sub_one h7 hS0 hSQ) d
    rwa [zero_add, pow_one] at hdv

theorem X_pow_sub_C_mul_tubeLift (A : ℤ) (M : ℕ) (p q : ℤ_[r][X]) (R : ℤ_[r]⟦X⟧)
    {c' : ℤ_[r]} (hc' : c' * p.eval (-(A : ℤ_[r])) = -1) :
    (X : ℤ_[r]⟦X⟧) ^ M
        - C c' * tubeLift r A M (p - Polynomial.C (p.eval (-(A : ℤ_[r])))) q R
      = C (-c') * tubeLift r A M p q R := by
  unfold tubeLift
  rw [polyLift_sub, polyLift_C, map_neg]
  have hc'' : C c' * C (p.eval (-(A : ℤ_[r]))) = (-1 : ℤ_[r]⟦X⟧) := by
    rw [← map_mul, hc', map_neg, map_one]
  linear_combination (X : ℤ_[r]⟦X⟧) ^ M * hc''

/-! ## 4. Non-vanishing at the cusp and Weierstrass factorisation modulo `r ^ n` -/

/-- For a principal tube ideal `(φ)` with `φ = p(x) + q(x) y`, `p(-A)` is a unit of `ℤ_r`. -/
theorem isUnit_eval_neg_of_isTubeIdeal [Fact (Odd r)] (A : ℤ) {φ : OInt r A}
    (hφ : IsTubeIdeal r A (Ideal.span {φ})) {p q : ℤ_[r][X]}
    (hrep : φ = AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A) :
    IsUnit (p.eval (-(A : ℤ_[r]))) := by
  rw [padic_isUnit_iff_toZMod]
  intro h0
  have hcusp : cuspHom r A φ = 0 := by
    rw [hrep, map_add, map_mul]
    have hy0 : cuspHom r A (OInt.y r A) = 0 := by simp [cuspHom, OInt.y]
    have hp0 : cuspHom r A (AdjoinRoot.of _ p) = PadicInt.toZMod (p.eval (-(A : ℤ_[r]))) := by
      simp only [cuspHom, AdjoinRoot.lift_of, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.eval_map]
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      simp
    rw [hy0, mul_zero, add_zero, hp0, h0]
  have hle : Ideal.span {φ} ≤ RingHom.ker (cuspHom r A) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr hcusp
  let bar : (OInt r A ⧸ Ideal.span {φ}) →+* ZMod r :=
    Ideal.Quotient.lift (Ideal.span {φ}) (cuspHom r A) fun _ ha => RingHom.mem_ker.mp (hle ha)
  have hu := hφ.2.2.map bar
  have hbar : bar (Ideal.Quotient.mk (Ideal.span {φ}) (OInt.x r A + (A : OInt r A))) = 0 := by
    change cuspHom r A (OInt.x r A + (A : OInt r A)) = 0
    exact cuspHom_x_add r A
  rw [hbar] at hu
  exact not_isUnit_zero hu

private theorem monic_and_natDegree_of_coeffs {M : ℕ} {P : ℤ_[r][X]}
    (hM : P.coeff M = 1) (hgt : ∀ k > M, P.coeff k = 0) :
    P.Monic ∧ P.natDegree = M := by
  have hle : P.natDegree ≤ M := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
  have hge : M ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hM]; exact one_ne_zero)
  have hd : P.natDegree = M := le_antisymm hle hge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hM], hd⟩

private theorem coeff_sum_pol {ι : Type*} (s : Finset ι) (f : ι → ℤ_[r][X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- **Weierstrass factorisation modulo `r ^ n`, proved.** Every series `w ^ M - c' Ψ(w)` with
`Ψ ∈ ℤ_r⟨w⟩` and `deg(Ψ mod r) < M` factors modulo `r ^ n` as `U(w) W(w)` with `W` monic of
degree `M` and `U = 1 + r V` a polynomial. -/
theorem exists_weierstrass_mod (M n : ℕ) (c' : ℤ_[r]) (Ψ : ℤ_[r]⟦X⟧)
    (hΨr : Restricted r Ψ) (hΨdeg : ∀ d ≥ M, (r : ℤ_[r]) ∣ coeff d Ψ) :
    ∃ U W : ℤ_[r][X], IsWeierstrassFactorMod r M n c' Ψ U W := by
  rcases n with _ | n'
  · refine ⟨1, Polynomial.X ^ M, Polynomial.monic_X_pow M, Polynomial.natDegree_X_pow M,
      ⟨0, by simp⟩, fun k => ?_⟩
    rw [pow_zero]
    exact one_dvd _
  · obtain ⟨N, hN⟩ := hΨr (n' + 1)
    let A₀ : ℤ_[r][X] := ∑ d ∈ range M, Polynomial.C (c' * coeff d Ψ) * Polynomial.X ^ d
    let P₀ : ℤ_[r][X] := Polynomial.X ^ M - A₀
    have hA₀_gt : ∀ k ≥ M, A₀.coeff k = 0 := by
      intro k hk
      simp only [A₀, coeff_sum_pol, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [ite_eq_right_iff.mpr fun h => by omega, mul_zero]
    have hP₀ : P₀.Monic ∧ P₀.natDegree = M := by
      refine monic_and_natDegree_of_coeffs ?_ ?_
      · simp [P₀, Polynomial.coeff_X_pow, hA₀_gt M le_rfl]
      · intro k hk
        simp [P₀, Polynomial.coeff_X_pow, show k ≠ M by omega, hA₀_gt k (le_of_lt hk)]
    choose h hh using fun d => hΨdeg (M + d) (Nat.le_add_right M d)
    let H₀ : ℤ_[r][X] := ∑ i ∈ range (N - M),
      Polynomial.C (-c' * h i) * Polynomial.X ^ (M + i)
    let G : ℤ_[r][X] := P₀ + Polynomial.C (r : ℤ_[r]) * H₀
    have hG_approx : ∀ k : ℕ, (r : ℤ_[r]) ^ (n' + 1) ∣
        (coeff k ((X : ℤ_[r]⟦X⟧) ^ M - C c' * Ψ) - G.coeff k) := by
      intro k
      rw [map_sub, coeff_X_pow, coeff_C_mul]
      rcases lt_or_ge k M with hkM | hkM
      · have hA₀k : A₀.coeff k = c' * coeff k Ψ := by
          simp only [A₀, coeff_sum_pol, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single k
            (fun d _ hd => by rw [ite_eq_right_iff.mpr fun h => False.elim (hd h.symm), mul_zero])
            (fun hk' => absurd (Finset.mem_range.mpr hkM) hk')]
          simp
        have hH₀k : H₀.coeff k = 0 := by
          simp only [H₀, coeff_sum_pol, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [ite_eq_right_iff.mpr fun h => by omega, mul_zero]
        simp [G, P₀, Polynomial.coeff_X_pow, show k ≠ M by omega, hA₀k, hH₀k]
      · rcases lt_or_ge k N with hkN | hkN
        · obtain ⟨i, rfl⟩ : ∃ i, k = M + i := ⟨k - M, by omega⟩
          have hH₀k : H₀.coeff (M + i) = -c' * h i := by
            simp only [H₀, coeff_sum_pol, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            rw [Finset.sum_eq_single i
              (fun j _ hj => by
                rw [ite_eq_right_iff.mpr fun heq =>
                  False.elim (hj (Nat.add_left_cancel heq).symm), mul_zero])
              (fun hi' => absurd (Finset.mem_range.mpr (by omega : i < N - M)) hi')]
            simp
          have hP₀k : P₀.coeff (M + i) = if M + i = M then 1 else 0 := by
            simp [P₀, Polynomial.coeff_X_pow, hA₀_gt (M + i) (Nat.le_add_right M i)]
          have hg_eq : G.coeff (M + i) = (if M + i = M then 1 else 0) + (r : ℤ_[r]) * (-c' * h i) := by
            simp [G, hP₀k, hH₀k]
          rw [hg_eq, hh i]
          exact ⟨0, by ring⟩
        · have hH₀k : H₀.coeff k = 0 := by
            simp only [H₀, coeff_sum_pol, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [ite_eq_right_iff.mpr fun h => by omega, mul_zero]
          rcases eq_or_lt_of_le hkM with rfl | hgt
          · have hgM : G.coeff M = 1 := by
              simp [G, P₀, hA₀_gt M le_rfl, hH₀k]
            rw [ite_eq_left_iff.mpr fun h => absurd rfl h, hgM]
            obtain ⟨z, hz⟩ := hN M hkN
            exact ⟨-c' * z, by rw [hz]; ring⟩
          · have hg0 : G.coeff k = 0 := by
              simp [G, P₀, Polynomial.coeff_X_pow, show k ≠ M by omega, hA₀_gt k hkM, hH₀k]
            rw [ite_eq_right_iff.mpr fun h => by omega, hg0]
            obtain ⟨z, hz⟩ := hN k hkN
            exact ⟨-c' * z, by rw [hz]; ring⟩
    have hstep : ∀ j : ℕ, ∃ U W V E : ℤ_[r][X],
        W.Monic ∧ W.natDegree = M ∧
        U = 1 + Polynomial.C (r : ℤ_[r]) * V ∧
        G - U * W = Polynomial.C ((r : ℤ_[r]) ^ (j + 1)) * E := by
      intro j
      induction j with
      | zero =>
        exact ⟨1, P₀, 0, H₀, hP₀.1, hP₀.2, by simp, by simp [G, pow_one]⟩
      | succ j ih =>
        obtain ⟨U, W, V, E, hWm, hWd, hUV, hGE⟩ := ih
        let Q := E /ₘ W
        let R₀ := E %ₘ W
        have hdiv : R₀ + W * Q = E := Polynomial.modByMonic_add_div E W
        have hR₀_gt : ∀ k ≥ M, R₀.coeff k = 0 := by
          intro k hk
          have hdeg : R₀.degree < W.degree := Polynomial.degree_modByMonic_lt E hWm
          rw [Polynomial.degree_eq_natDegree hWm.ne_zero, hWd] at hdeg
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hk))
        let U' := U + Polynomial.C ((r : ℤ_[r]) ^ (j + 1)) * Q
        let W' := W + Polynomial.C ((r : ℤ_[r]) ^ (j + 1)) * R₀
        have hW' : W'.Monic ∧ W'.natDegree = M := by
          refine monic_and_natDegree_of_coeffs ?_ ?_
          · have hWM : W.coeff M = 1 := by rw [← hWd, ← Polynomial.leadingCoeff, hWm.leadingCoeff]
            rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hWM, hR₀_gt M le_rfl, mul_zero,
              add_zero]
          · intro k hk
            have hWk : W.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hWk, hR₀_gt k (le_of_lt hk),
              mul_zero, add_zero]
        refine ⟨U', W', V + Polynomial.C ((r : ℤ_[r]) ^ j) * Q,
          -(V * R₀ + Polynomial.C ((r : ℤ_[r]) ^ j) * (Q * R₀)),
          hW'.1, hW'.2, ?_, ?_⟩
        · simp only [U', hUV, pow_succ', map_mul]
          ring
        · have hr1 : Polynomial.C ((r : ℤ_[r]) ^ (j + 1))
              = Polynomial.C (r : ℤ_[r]) * Polynomial.C ((r : ℤ_[r]) ^ j) := by
            rw [← map_mul, pow_succ']
          have hr2 : Polynomial.C ((r : ℤ_[r]) ^ (j + 1 + 1))
              = Polynomial.C (r : ℤ_[r]) * Polynomial.C ((r : ℤ_[r]) ^ (j + 1)) := by
            rw [← map_mul, pow_succ']
          dsimp only [U', W']
          rw [hr2]
          linear_combination hGE - Polynomial.C ((r : ℤ_[r]) ^ (j + 1)) * hdiv
            - (R₀ * Polynomial.C ((r : ℤ_[r]) ^ (j + 1))) * hUV
            - (Q * R₀ * Polynomial.C ((r : ℤ_[r]) ^ (j + 1))) * hr1
    obtain ⟨U, W, V, E, hWm, hWd, hUV, hGE⟩ := hstep n'
    refine ⟨U, W, hWm, hWd, ⟨V, hUV⟩, fun k => ?_⟩
    have hsplit : coeff k ((X : ℤ_[r]⟦X⟧) ^ M - C c' * Ψ) - (U * W).coeff k
        = (coeff k ((X : ℤ_[r]⟦X⟧) ^ M - C c' * Ψ) - G.coeff k)
          + (G - U * W).coeff k := by
      rw [Polynomial.coeff_sub]
      ring
    rw [hsplit]
    refine dvd_add (hG_approx k) ?_
    rw [hGE, Polynomial.coeff_C_mul]
    exact dvd_mul_right _ _

/-! ## 5. Integration by parts, decay, and residue/parity vanishing for `lbCoeff` -/

/-- **Integration by parts for `lbCoeff`, without division by `k`.**
`(k : ℤ_r) · lbCoeff M k F Ψ = [w ^ (k M - 1)] (F'(w) Ψ(w) ^ k)` for `M ≥ 1` and `k ≥ 1`. -/
theorem lbCoeff_mul_natCast {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (F Ψ : ℤ_[r]⟦X⟧) :
    (k : ℤ_[r]) * lbCoeff M k F Ψ = coeff (k * M - 1) (d⁄dX F * Ψ ^ k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hkM : 1 ≤ (k' + 1) * M := Nat.mul_pos (Nat.succ_pos k') hM
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, (k' + 1) * M = n₀ + 1 := ⟨(k' + 1) * M - 1, by omega⟩
  unfold lbCoeff
  rw [Nat.add_sub_cancel]
  set H : ℤ_[r]⟦X⟧ := F * Ψ ^ (k' + 1)
  have hderiv : d⁄dX H = F * (((k' + 1 : ℕ) : ℤ_[r]⟦X⟧) * Ψ ^ k' * d⁄dX Ψ)
      + d⁄dX F * Ψ ^ (k' + 1) := by
    simp only [H, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
      Nat.add_sub_cancel]
    ring
  have hid : C ((k' + 1 : ℕ) : ℤ_[r])
        * (F * Ψ ^ k' * ((M : ℤ_[r]⟦X⟧) * Ψ - X * d⁄dX Ψ))
      = C (((k' + 1) * M : ℕ) : ℤ_[r]) * H - X * d⁄dX H
        + X * (d⁄dX F * Ψ ^ (k' + 1)) := by
    rw [hderiv]
    dsimp only [H]
    rw [pow_succ]
    simp only [map_natCast]
    push_cast
    ring
  have hcoeff := congrArg (coeff (n₀ + 1)) hid
  rw [← hn₀] at hcoeff
  rw [hn₀, show n₀ + 1 - 1 = n₀ by omega]
  rw [hn₀] at hcoeff
  rw [coeff_C_mul, map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative,
    coeff_succ_X_mul] at hcoeff
  have hcancel : (((n₀ + 1 : ℕ) : ℤ_[r]) * coeff (n₀ + 1) H - coeff (n₀ + 1) H * ((n₀ : ℤ_[r]) + 1))
      = 0 := by
    push_cast
    ring
  rw [hcancel, zero_add] at hcoeff
  exact hcoeff

/-- The sequence `lbCoeff M k F Ψ` tends to `0` `r`-adically when `F, Ψ ∈ ℤ_r⟨w⟩` and
`deg(Ψ mod r) < M`. -/
theorem lbCoeff_restricted {M : ℕ} (hM : 1 ≤ M) {F Ψ : ℤ_[r]⟦X⟧}
    (hFr : Restricted r F) (hΨr : Restricted r Ψ)
    (hΨdeg : ∀ d ≥ M, (r : ℤ_[r]) ∣ coeff d Ψ) :
    Restricted r (mk fun k => if k = 0 then 0 else lbCoeff M k F Ψ) := by
  intro n
  rcases n with _ | n'
  · exact ⟨0, fun _ _ => by rw [pow_zero]; exact one_dvd _⟩
  · obtain ⟨NF, hNF⟩ := hFr (n' + 1)
    obtain ⟨NΨ, hNΨ⟩ := hΨr (n' + 1)
    set D := max M NΨ
    let A : ℤ_[r]⟦X⟧ := mk fun d => if d < M then coeff d Ψ else 0
    choose b hb using fun d => hΨdeg d
    let B : ℤ_[r]⟦X⟧ := mk fun d =>
      if h : M ≤ d then (if d < D then b d h else 0) else 0
    let TΨ : ℤ_[r]⟦X⟧ := mk fun d => if D ≤ d then coeff d Ψ else 0
    have hΨ_split : Ψ = A + (C (r : ℤ_[r]) * B + TΨ) := by
      ext d
      simp only [map_add, coeff_mk, coeff_C_mul, A, B, TΨ]
      rcases lt_or_ge d M with h1 | h1
      · have h2 : ¬M ≤ d := by omega
        have h3 : ¬D ≤ d := by omega
        simp [h1, h2, h3]
      · rcases lt_or_ge d D with h2 | h2
        · have h3 : ¬D ≤ d := by omega
          simp [show ¬d < M by omega, h1, h2, h3, ← hb d h1]
        · simp [show ¬d < M by omega, h1, show ¬d < D by omega, h2]
    have hAv : Van (M - 1) A := fun d hd => by
      simp [A, show ¬d < M by omega]
    have hBv : Van D (C (r : ℤ_[r]) * B) := fun d hd => by
      simp [B, show ¬d < D by omega]
    have hTd : Dv r (n' + 1) TΨ := fun d => by
      simp only [TΨ, coeff_mk]
      split_ifs with hd
      · exact hNΨ d (le_trans (le_max_right M NΨ) hd)
      · exact dvd_zero _
    let F₀ : ℤ_[r]⟦X⟧ := mk fun d => if d < NF then coeff d F else 0
    let TF : ℤ_[r]⟦X⟧ := mk fun d => if NF ≤ d then coeff d F else 0
    have hF_split : F = F₀ + TF := by
      ext d
      simp only [map_add, coeff_mk, F₀, TF]
      by_cases h : d < NF <;> simp [h, show NF ≤ d ↔ ¬d < NF by omega]
    have hF₀v : Van NF F₀ := fun d hd => by simp [F₀, show ¬d < NF by omega]
    have hTFd : Dv r (n' + 1) TF := fun d => by
      simp only [TF, coeff_mk]
      split_ifs with hd
      · exact hNF d hd
      · exact dvd_zero _
    let LΨ := (M : ℤ_[r]⟦X⟧) * Ψ - X * d⁄dX Ψ
    let LA := (M : ℤ_[r]⟦X⟧) * A - X * d⁄dX A
    let LB := (M : ℤ_[r]⟦X⟧) * B - X * d⁄dX B
    let LT := (M : ℤ_[r]⟦X⟧) * TΨ - X * d⁄dX TΨ
    have hL_split : LΨ = LA + (C (r : ℤ_[r]) * LB + LT) := by
      have hd_eq : d⁄dX Ψ = d⁄dX A + (C (r : ℤ_[r]) * d⁄dX B + d⁄dX TΨ) := by
        conv_lhs => rw [hΨ_split]
        simp [Derivation.leibniz]
      dsimp only [LΨ, LA, LB, LT]
      rw [hd_eq]
      conv_lhs => rw [hΨ_split]
      ring
    have hvan_lin : ∀ {K : ℕ} {P : ℤ_[r]⟦X⟧}, Van K P →
        Van K ((M : ℤ_[r]⟦X⟧) * P - X * d⁄dX P) := by
      intro K P hP d hd
      rw [map_sub, show ((M : ℤ_[r]⟦X⟧)) = C (M : ℤ_[r]) by simp, coeff_C_mul, hP d hd, mul_zero,
        zero_sub]
      rcases d with _ | d'
      · simp
      · rw [coeff_succ_X_mul, coeff_derivative, hP (d' + 1) hd, zero_mul, neg_zero]
    have hLAv : Van (M - 1) LA := hvan_lin hAv
    have hLBv : Van D (C (r : ℤ_[r]) * LB) := by
      have : C (r : ℤ_[r]) * LB = (M : ℤ_[r]⟦X⟧) * (C (r : ℤ_[r]) * B)
          - X * d⁄dX (C (r : ℤ_[r]) * B) := by
        simp [LB, Derivation.leibniz]
        ring
      rw [this]
      exact hvan_lin hBv
    have hLTd : Dv r (n' + 1) LT := by
      intro d
      rw [map_sub, show ((M : ℤ_[r]⟦X⟧)) = C (M : ℤ_[r]) by simp, coeff_C_mul]
      refine dvd_sub ((hTd d).mul_left _) ?_
      rcases d with _ | d'
      · simp
      · rw [coeff_succ_X_mul, coeff_derivative]
        exact (hTd (d' + 1)).mul_right _
    -- Bound on `(A + E)^m` modulo `r^(n'+1)`: modulo `Dv r (n'+1)`, `Van (m*(M-1) + n'*D)` when `E = rB + T`
    have hpow_mod : ∀ m : ℕ, ∃ P_m R_m : ℤ_[r]⟦X⟧,
        Ψ ^ m = P_m + R_m ∧ Van (m * (M - 1) + n' * D) P_m ∧ Dv r (n' + 1) R_m := by
      suffices hgen : ∀ m : ℕ, ∃ Q_m : Fin (n' + 1) → ℤ_[r]⟦X⟧, ∃ R_m : ℤ_[r]⟦X⟧,
          Ψ ^ m = (∑ j : Fin (n' + 1), Q_m j) + R_m ∧
          (∀ j : Fin (n' + 1), Van (m * (M - 1) + (j : ℕ) * D) (Q_m j) ∧ Dv r (j : ℕ) (Q_m j)) ∧
          Dv r (n' + 1) R_m by
        intro m
        obtain ⟨Q_m, R_m, heq, hQ, hR⟩ := hgen m
        refine ⟨∑ j : Fin (n' + 1), Q_m j, R_m, heq, van_sum _ _ fun j _ => ?_, hR⟩
        exact van_mono (hQ j).1 (by have := j.isLt; nlinarith)
      intro m
      induction m with
      | zero =>
        refine ⟨fun j => if (j : ℕ) = 0 then 1 else 0, 0, ?_, ?_, fun _ => dvd_zero _⟩
        · rw [pow_zero, add_zero, Finset.sum_eq_single ⟨0, Nat.succ_pos n'⟩
            (fun j _ hj => ite_eq_right_iff.mpr fun h => False.elim (Fin.val_ne_of_ne hj h))
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
        · intro j
          dsimp only
          split_ifs with hj
          · rw [hj]
            exact ⟨by simpa using van_C (1 : ℤ_[r]), dv_zero _⟩
          · exact ⟨fun k _ => map_zero (coeff k), fun _ => by simp⟩
      | succ m ih =>
        obtain ⟨Q_m, R_m, heq, hQ, hR⟩ := ih
        let Q_next : Fin (n' + 1) → ℤ_[r]⟦X⟧ := fun j =>
          Q_m j * A + if h0 : 0 < (j : ℕ) then
            Q_m ⟨(j : ℕ) - 1, by omega⟩ * (C (r : ℤ_[r]) * B) else 0
        let R_next : ℤ_[r]⟦X⟧ :=
          R_m * Ψ + (∑ j : Fin (n' + 1), Q_m j) * TΨ
            + Q_m (Fin.last n') * (C (r : ℤ_[r]) * B)
        refine ⟨Q_next, R_next, ?_, ?_, ?_⟩
        · rw [pow_succ, heq, add_mul]
          conv_lhs => rw [hΨ_split]
          have hsum_split : (∑ j : Fin (n' + 1), Q_m j) * (C (r : ℤ_[r]) * B)
              = (∑ j : Fin (n' + 1), if h0 : 0 < (j : ℕ) then
                  Q_m ⟨(j : ℕ) - 1, by omega⟩ * (C (r : ℤ_[r]) * B) else 0)
                + Q_m (Fin.last n') * (C (r : ℤ_[r]) * B) := by
            rw [Finset.sum_mul]
            rcases n' with _ | n''
            · simp
            · rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ
                (f := fun j : Fin (n'' + 2) => if h0 : 0 < (j : ℕ) then
                  Q_m ⟨(j : ℕ) - 1, by omega⟩ * (C (r : ℤ_[r]) * B) else 0)]
              have hzero : (if h0 : 0 < ((0 : Fin (n'' + 2)) : ℕ) then
                  Q_m ⟨((0 : Fin (n'' + 2)) : ℕ) - 1, by omega⟩ * (C (r : ℤ_[r]) * B) else 0) = 0 := by
                simp
              have hsucc : ∀ i : Fin (n'' + 1),
                  (if h0 : 0 < (i.succ : ℕ) then
                    Q_m ⟨(i.succ : ℕ) - 1, by omega⟩ * (C (r : ℤ_[r]) * B) else 0)
                  = Q_m i.castSucc * (C (r : ℤ_[r]) * B) := by
                intro i
                split_ifs with hpos
                · congr 2
                · exact absurd (Fin.succ_pos i) hpos
              rw [hzero, zero_add, Finset.sum_congr rfl fun i _ => hsucc i, add_comm]
          have hQn_sum : ∑ j : Fin (n' + 1), Q_next j
              = (∑ j : Fin (n' + 1), Q_m j) * A
                + ∑ j : Fin (n' + 1), (if h0 : 0 < (j : ℕ) then
                    Q_m ⟨(j : ℕ) - 1, by omega⟩ * (C (r : ℤ_[r]) * B) else 0) := by
            simp only [Q_next, Finset.sum_add_distrib, Finset.sum_mul]
          dsimp only [R_next]
          linear_combination -hQn_sum + hsum_split - R_m * hΨ_split
        · intro j
          simp only [Q_next]
          have h1v : Van ((m + 1) * (M - 1) + (j : ℕ) * D) (Q_m j * A) := by
            rw [Nat.succ_mul]
            exact van_mono (van_mul (hQ j).1 hAv) (by omega)
          have h1d : Dv r (j : ℕ) (Q_m j * A) := by
            simpa using dv_mul (hQ j).2 (dv_zero A)
          split_ifs with h0
          · have h2v : Van ((m + 1) * (M - 1) + (j : ℕ) * D)
                (Q_m ⟨(j : ℕ) - 1, by omega⟩ * (C (r : ℤ_[r]) * B)) := by
              have hDM : M - 1 ≤ D := le_trans (Nat.sub_le M 1) (le_max_left M NΨ)
              refine van_mono (van_mul (hQ ⟨(j : ℕ) - 1, by omega⟩).1 hBv) ?_
              dsimp only
              have hjD : ((j : ℕ) - 1) * D + D = (j : ℕ) * D := by
                have hj1 : (j : ℕ) - 1 + 1 = (j : ℕ) := by omega
                calc ((j : ℕ) - 1) * D + D = ((j : ℕ) - 1 + 1) * D := by ring
                  _ = (j : ℕ) * D := by rw [hj1]
              rw [Nat.succ_mul]
              omega
            have h2d : Dv r (j : ℕ) (Q_m ⟨(j : ℕ) - 1, by omega⟩ * (C (r : ℤ_[r]) * B)) := by
              have hBd : Dv r 1 (C (r : ℤ_[r]) * B) := fun d => by
                rw [pow_one, coeff_C_mul]; exact dvd_mul_right _ _
              have := dv_mul (hQ ⟨(j : ℕ) - 1, by omega⟩).2 hBd
              rwa [show (j : ℕ) - 1 + 1 = (j : ℕ) by omega] at this
            exact ⟨van_add h1v h2v, fun d => by rw [map_add]; exact dvd_add (h1d d) (h2d d)⟩
          · rw [add_zero]
            exact ⟨h1v, h1d⟩
        · intro d
          simp only [R_next, map_add]
          have hd1 := dv_mul hR (dv_zero Ψ) d
          rw [add_zero] at hd1
          have hd2 := dv_mul (dv_zero (∑ j : Fin (n' + 1), Q_m j)) hTd d
          rw [zero_add] at hd2
          have hBd : Dv r 1 (C (r : ℤ_[r]) * B) := fun d' => by
            rw [pow_one, coeff_C_mul]; exact dvd_mul_right _ _
          have hd3 := dv_mul (hQ (Fin.last n')).2 hBd d
          exact dvd_add (dvd_add hd1 hd2) hd3
    refine ⟨NF + (n' + 1) * D + 2, fun k hk => ?_⟩
    rw [coeff_mk, ite_eq_right_iff.mpr fun h => by omega]
    unfold lbCoeff
    obtain ⟨P_k, R_k, hΨk, hPv, hRd⟩ := hpow_mod (k - 1)
    have hLA_LB_v : Van D (LA + C (r : ℤ_[r]) * LB) :=
      van_add (van_mono hLAv (le_trans (Nat.sub_le M 1) (le_max_left M NΨ))) hLBv
    have hprod_eq : F * Ψ ^ (k - 1) * LΨ
        = F₀ * P_k * (LA + C (r : ℤ_[r]) * LB)
          + (TF * (Ψ ^ (k - 1) * LΨ) + F₀ * R_k * LΨ + F₀ * P_k * LT) := by
      linear_combination (Ψ ^ (k - 1) * LΨ) * hF_split + (F₀ * LΨ) * hΨk
        + (F₀ * P_k) * hL_split
    rw [hprod_eq, map_add]
    have hmain_zero : coeff (k * M) (F₀ * P_k * (LA + C (r : ℤ_[r]) * LB)) = 0 := by
      refine van_mul (van_mul hF₀v hPv) hLA_LB_v (k * M) ?_
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hk ⊢
      nlinarith
    rw [hmain_zero, zero_add, map_add, map_add]
    have ht1 := dv_mul hTFd (dv_zero (Ψ ^ (k - 1) * LΨ)) (k * M)
    rw [add_zero] at ht1
    have ht2 := dv_mul (dv_mul (dv_zero F₀) hRd) (dv_zero LΨ) (k * M)
    rw [zero_add, add_zero] at ht2
    have ht3 := dv_mul (dv_zero (F₀ * P_k)) hLTd (k * M)
    rw [zero_add] at ht3
    exact dvd_add (dvd_add ht1 ht2) ht3

/-- **Residue and parity vanishing, proved.** For `1 ≤ m ≤ (r - 1) / 2` and a primitive `F` of
`ω_m` on the tube (`F' = -2 (1 - A w²) ^ (m - 1) w ^ (r - 1 - 2 m) S`), the residue
`[w ^ (K - 1)] (F'(w) · tubeLift K p q (S · Q(w)))` is `0` for every curve polynomial pair
`(p, q)` with `ValidLift K p q` and `K ≥ 1`. -/
theorem coeff_deriv_mul_tubeLift_eq_zero [Fact (Odd r)] (A : ℤ) {m : ℕ}
    (hm : m ∈ Icc 1 ((r - 1) / 2)) {F S : ℤ_[r]⟦X⟧}
    (hS0 : constantCoeff S = 1) (hSQ : S ^ 2 * tubeQ r A = 1)
    (hFd : d⁄dX F = -2 * (1 - (A : ℤ_[r]⟦X⟧) * X ^ 2) ^ (m - 1) * X ^ (r - 1 - 2 * m) * S)
    {K : ℕ} (hK : 1 ≤ K) {p q : ℤ_[r][X]} (hv : ValidLift K p q) :
    coeff (K - 1) (d⁄dX F * tubeLift r A K p q (S * tubeQ r A)) = 0 := by
  rw [Finset.mem_Icc] at hm
  obtain ⟨t, ht⟩ := (Fact.out : Odd r)
  obtain ⟨L, hL⟩ : ∃ L, L = K + r + q.natDegree := ⟨_, rfl⟩
  set d := 2 * L - K
  have hdK : d + K = 2 * L := by omega
  have hd_le : d ≤ 2 * L - 1 := by omega
  have hsub_d : 2 * L - 1 - d = K - 1 := by omega
  have hshift : coeff (K - 1) (d⁄dX F * tubeLift r A K p q (S * tubeQ r A))
      = coeff (2 * L - 1) (d⁄dX F * tubeLift r A (2 * L) p q (S * tubeQ r A)) := by
    have h1 : coeff (2 * L - 1)
        ((X : ℤ_[r]⟦X⟧) ^ d * (d⁄dX F * tubeLift r A K p q (S * tubeQ r A)))
      = coeff (K - 1) (d⁄dX F * tubeLift r A K p q (S * tubeQ r A)) := by
      rw [coeff_X_pow_mul', ite_eq_left_iff.mpr fun h => absurd hd_le h, hsub_d]
    rw [← h1, show (X : ℤ_[r]⟦X⟧) ^ d * (d⁄dX F * tubeLift r A K p q (S * tubeQ r A))
        = d⁄dX F * ((X : ℤ_[r]⟦X⟧) ^ d * tubeLift r A K p q (S * tubeQ r A)) by ring,
      X_pow_mul_tubeLift A d hv, hdK]
  rw [hshift, tubeLift, mul_add, map_add]
  -- Part 1: `d⁄dX F * polyLift r A (2 * L) p` is even, so its odd coefficient `2 * L - 1` is `0`.
  have hp_zero : coeff (2 * L - 1) (d⁄dX F * polyLift r A (2 * L) p) = 0 := by
    have hj_ev : Even (r - 1 - 2 * m) := ⟨t - m, by omega⟩
    have hFd_ev : Ev (d⁄dX F) := by
      rw [hFd, show (-2 : ℤ_[r]⟦X⟧) = C (-2 : ℤ_[r]) by rw [map_neg, map_ofNat], intCast_eq_C]
      exact ev_mul (ev_mul (ev_mul (ev_C _) (ev_pow (ev_P A) (m - 1))) (ev_X_pow_even hj_ev))
        (ev_of_sq_mul_tubeQ hS0 hSQ)
    have hp_ev : Ev (polyLift r A (2 * L) p) :=
      ev_polyLift_even A (by have := hv.1; omega)
    exact ev_mul hFd_ev hp_ev (2 * L - 1) ⟨L - 1, by omega⟩
  -- Part 2: `S * (S * tubeQ) = 1` cancels `S`, leaving degree at most `2 * L - 3 < 2 * L - 1`.
  have hq_zero : coeff (2 * L - 1) (d⁄dX F * (polyLift r A (2 * L - r) q * (S * tubeQ r A)))
      = 0 := by
    have hcancel : d⁄dX F * (polyLift r A (2 * L - r) q * (S * tubeQ r A))
        = C (-2 : ℤ_[r]) * ((1 - C (A : ℤ_[r]) * X ^ 2) ^ (m - 1) * X ^ (r - 1 - 2 * m))
          * polyLift r A (2 * L - r) q := by
      rw [hFd, intCast_eq_C, map_neg, map_ofNat]
      linear_combination (-2 * (1 - C (A : ℤ_[r]) * X ^ 2) ^ (m - 1) * X ^ (r - 1 - 2 * m)
        * polyLift r A (2 * L - r) q) * hSQ
    rw [hcancel]
    have hW_van : Van (r - 3)
        (C (-2 : ℤ_[r]) * ((1 - C (A : ℤ_[r]) * X ^ 2) ^ (m - 1) * X ^ (r - 1 - 2 * m))) := by
      have := van_W (r := r) A (r - 1 - 2 * m) (m - 1) (by omega)
      simpa using van_mul (van_C (-2 : ℤ_[r])) this
    have hq_van : Van (2 * L - r) (polyLift r A (2 * L - r) q) :=
      van_polyLift A (by omega)
    exact van_mul hW_van hq_van (2 * L - 1) (by omega)
  rw [hp_zero, hq_zero, add_zero]

/-- **Every Lagrange–Bürmann coefficient of `F_m` along a curve `tubeLift` vanishes in `ℤ_r`.** -/
theorem lbCoeff_tubeLift_eq_zero [Fact (Odd r)] (A : ℤ) {m : ℕ}
    (hm : m ∈ Icc 1 ((r - 1) / 2)) {F : ℤ_[r]⟦X⟧} (hF : IsTubePrimitive r A m F)
    {S : ℤ_[r]⟦X⟧} (hS0 : constantCoeff S = 1) (hSQ : S ^ 2 * tubeQ r A = 1)
    {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) {p q : ℤ_[r][X]} (hv : ValidLift M p q) :
    lbCoeff M k F (tubeLift r A M p q (S * tubeQ r A)) = 0 := by
  obtain ⟨-, S', hS'0, hS'Q, hFd⟩ := hF
  have hSS' : S' = S := sq_mul_tubeQ_unique hS'0 hS'Q hS0 hSQ
  rw [hSS'] at hFd
  have hRQ : (S * tubeQ r A) ^ 2 = tubeQ r A := by
    calc (S * tubeQ r A) ^ 2 = (S ^ 2 * tubeQ r A) * tubeQ r A := by ring
      _ = tubeQ r A := by rw [hSQ, one_mul]
  obtain ⟨p_k, q_k, hvk, hpow⟩ := tubeLift_pow A hRQ hv k
  have hibp := lbCoeff_mul_natCast hM hk F (tubeLift r A M p q (S * tubeQ r A))
  rw [hpow, coeff_deriv_mul_tubeLift_eq_zero A hm hS0 hSQ hFd
    (Nat.mul_pos hk hM) hvk] at hibp
  have hk0 : (k : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hibp).resolve_left hk0

end LogCH

/-! ## 6. The reduction of `LOGh_abel` -/

section Reduction

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

private theorem aeval_trunc_eq_sum {B : Type*} [CommRing B] [Algebra ℤ_[r] B]
    (F : PowerSeries ℤ_[r]) (w : B) (N' : ℕ) :
    Polynomial.aeval w (PowerSeries.trunc N' F)
      = ∑ k ∈ range N', PowerSeries.coeff k F • w ^ k := by
  rcases N' with _ | m
  · have ht0 : PowerSeries.trunc 0 F = 0 := by ext d; simp
    simp [ht0]
  · rw [Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt F m)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h => absurd hk h]

/-- **LOG-h reduced to `TubeWeierstrassMod` and `LagrangeBurmannMod`.**
The statement is `LOGh_abel` of the logarithm specification word for word, with the two
smaller hypotheses `TubeWeierstrassMod r A` and `LagrangeBurmannMod r` added after its own. -/
theorem LOGh_abel_of_weierstrass_lb (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) (m : ℕ)
    (hm : m ∈ Icc 1 ((r - 1) / 2)) (F : PowerSeries ℤ_[r]) (hF : IsTubePrimitive r A m F)
    (hFr : Restricted r F) (φ : OInt r A) (hφ : IsTubeIdeal r A (Ideal.span {φ}))
    (b : OInt r A ⧸ Ideal.span {φ})
    (hb : IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (Ideal.span {φ})) b)
    (hW : TubeWeierstrassMod r A) (hLB : LagrangeBurmannMod r) :
    Algebra.trace ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) b = 0 := by
  by_cases hsub : Subsingleton (OInt r A ⧸ Ideal.span {φ})
  · rw [Subsingleton.elim b 0, map_zero]
  · have hnt : Nontrivial (OInt r A ⧸ Ideal.span {φ}) := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨hF0, S, hS0, hSQ, hFd⟩ := hF
    obtain ⟨w, hw1, hw2, hlim⟩ := hb
    obtain ⟨M, p, q, hM1, hrep, hv, hW_at⟩ :=
      hW S hS0 hSQ φ hφ hnt w hw1 hw2
    have hu_cusp : IsUnit (p.eval (-(A : ℤ_[r]))) :=
      LogCH.isUnit_eval_neg_of_isTubeIdeal A hφ hrep
    obtain ⟨u_inv, hu_inv⟩ := hu_cusp.exists_left_inv
    set c' : ℤ_[r] := -u_inv
    have hc' : c' * p.eval (-(A : ℤ_[r])) = -1 := by
      simp only [c', neg_mul, hu_inv]
    set p₀ : ℤ_[r][X] := p - Polynomial.C (p.eval (-(A : ℤ_[r])))
    set Ψ : PowerSeries ℤ_[r] := tubeLift r A M p₀ q (S * tubeQ r A)
    have hvp₀ : ValidLift M p₀ q := by
      refine ⟨?_, hv.2⟩
      have hp₀_le : p₀.natDegree ≤ p.natDegree :=
        le_trans (Polynomial.natDegree_sub_le p (Polynomial.C (p.eval (-(A : ℤ_[r])))))
          (max_le_iff.mpr ⟨le_rfl, by simp⟩)
      have := hv.1
      omega
    have hΨr : Restricted r Ψ := LogCH.restricted_tubeLift h7 A p₀ q hS0 hSQ
    have hΨdeg : ∀ d ≥ M, (r : ℤ_[r]) ∣ PowerSeries.coeff d Ψ :=
      LogCH.dvd_coeff_tubeLift_sub_eval h7 A hS0 hSQ hv
    refine LogUnique.eq_zero_of_forall_dvd _ fun n => ?_
    obtain ⟨N₁, hN₁⟩ := hlim n
    obtain ⟨N₂, hN₂⟩ := hFr n
    set N' := max N₁ N₂
    obtain ⟨c_rem, hc_rem⟩ := hN₁ N' (le_max_left N₁ N₂)
    set P := PowerSeries.trunc N' F
    have htr_diff1 : (r : ℤ_[r]) ^ n ∣
        Algebra.trace ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) b
          - Algebra.trace ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) (Polynomial.aeval w P) := by
      rw [← map_sub, aeval_trunc_eq_sum F w N', hc_rem]
      have hsmul : ((r : OInt r A ⧸ Ideal.span {φ}) ^ n * c_rem)
          = ((r : ℤ_[r]) ^ n) • c_rem := by
        rw [Algebra.smul_def, map_pow, map_natCast]
      rw [hsmul, map_smul, smul_eq_mul]
      exact dvd_mul_right _ _
    obtain ⟨U, W, hUW, htrW⟩ := hW_at n c' hc'
    have htr_diff2 : (r : ℤ_[r]) ^ n ∣
        Algebra.trace ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) (Polynomial.aeval w P)
          - Algebra.trace ℤ_[r] (AdjoinRoot W) (AdjoinRoot.mk W P) := htrW P
    have hFP : ∀ k : ℕ, (r : ℤ_[r]) ^ n ∣ PowerSeries.coeff k F - P.coeff k := by
      intro k
      simp only [P, PowerSeries.coeff_trunc]
      split_ifs with hk
      · simp
      · have hk' : N' ≤ k := Nat.not_lt.mp hk
        simpa using hN₂ k (le_trans (le_max_right N₁ N₂) hk')
    obtain ⟨K, hLB_K⟩ := hLB M n hM1 c' F Ψ hF0 hFr hΨr hΨdeg P U W hFP hUW
    have hsum_zero : ∑ k ∈ Icc 1 K, c' ^ k * lbCoeff M k F Ψ = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [LogCH.lbCoeff_tubeLift_eq_zero A hm ⟨hF0, S, hS0, hSQ, hFd⟩ hS0 hSQ hM1 hk.1 hvp₀,
        mul_zero]
    rw [hsum_zero, sub_zero] at hLB_K
    have htot := dvd_add (dvd_add htr_diff1 htr_diff2) hLB_K
    convert htot using 1
    ring

end Reduction

end GenFermat.Bridge
