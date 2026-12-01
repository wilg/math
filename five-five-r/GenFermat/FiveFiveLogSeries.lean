/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

/-!
# LOG-g: the primitive `F_m` on the tube

Every proof in this file is complete.

Proof outline. Put `H = Q - 1` (`Q = tubeQ r A`): a polynomial of degree `≤ 2 r`, even, with every
coefficient divisible by `r`. `S = (1 + X) ^ (-1/2)` substituted at `H` (Mathlib's
`binomialSeries` over the binomial ring `ℤ_r`), so `S ^ 2 Q = 1`. Truncating the binomial series
gives `S = P_n + H ^ (n + 1) S_n` with `P_n` of degree `≤ 2 r n`; hence the coefficient of `w ^ b`
in `S` is divisible by `r ^ (n + 1)` once `b > 2 r n`. With `W = (1 - A w²) ^ (m - 1) w ^ (r-1-2m)`,
`D = -2 W S` and `T = w ^ (r - 2m) (1 - A w²) ^ m`, the key identity is
`m D - T' = r W (m G - (1 - A w²)) - 2 m W H² S₂` (`H = r G`), and every coefficient of
`w ^ (N - 1)` in it is divisible by `r N`: for `N ≤ 3 r - 2` by parity and the binomial
congruence `C(r + m - 1, m - 1) ≡ 1 (mod r)` (the case `N = r`), and for larger `N` by the
valuation bound on `S`. Dividing by `N` gives `F` and the congruence; the same bound gives
`F ∈ ℤ_r⟨w⟩`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset

section Tube

variable (r : ℕ) [Fact r.Prime]

/-- `Q(w) = (1 - A w ^ 2) ^ r + A w ^ (2 r) = 1 + r G(w ^ 2)` (section 6.2). -/
noncomputable def tubeQ (A : ℤ) : PowerSeries ℤ_[r] :=
  (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) ^ r
    + (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ (2 * r)

/-- `F` is the primitive, vanishing at `w = 0`, of `ω_m` in the parameter `w` ((6.1)):
`F' = -2 (1 - A w ^ 2) ^ (m - 1) w ^ (r - 1 - 2 m) Q(w) ^ (-1/2)`. -/
def IsTubePrimitive (A : ℤ) (m : ℕ) (F : PowerSeries ℤ_[r]) : Prop :=
  PowerSeries.constantCoeff F = 0 ∧ ∃ S : PowerSeries ℤ_[r],
    PowerSeries.constantCoeff S = 1 ∧ S ^ 2 * tubeQ r A = 1 ∧
    PowerSeries.derivative F = -2 * (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) ^ (m - 1)
      * PowerSeries.X ^ (r - 1 - 2 * m) * S

/-- The coefficients tend to `0`: `F ∈ ℤ_r⟨w⟩`. -/
def Restricted (F : PowerSeries ℤ_[r]) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ k ≥ N, (r : ℤ_[r]) ^ n ∣ PowerSeries.coeff k F

end Tube

namespace LogSeries

open PowerSeries

variable {r : ℕ} [Fact r.Prime]

/-! ## Three predicates on power series and their closure properties -/

/-- Every coefficient beyond degree `K` vanishes. -/
def Van {R : Type*} [CommRing R] (K : ℕ) (P : R⟦X⟧) : Prop := ∀ k, K < k → coeff k P = 0

/-- Every odd coefficient vanishes. -/
def Ev {R : Type*} [CommRing R] (P : R⟦X⟧) : Prop := ∀ k, Odd k → coeff k P = 0

/-- Every coefficient is divisible by `r ^ n`. -/
def Dv (r : ℕ) [Fact r.Prime] (n : ℕ) (P : ℤ_[r]⟦X⟧) : Prop := ∀ k, (r : ℤ_[r]) ^ n ∣ coeff k P

section Closure

variable {R : Type*} [CommRing R]

theorem van_mul {K L : ℕ} {P Q : R⟦X⟧} (hP : Van K P) (hQ : Van L Q) : Van (K + L) (P * Q) := by
  intro k hk
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  rw [mem_antidiagonal] at hij
  by_cases hi : K < ij.1
  · rw [hP _ hi, zero_mul]
  · rw [hQ ij.2 (by omega), mul_zero]

theorem van_mono {K L : ℕ} {P : R⟦X⟧} (hP : Van K P) (h : K ≤ L) : Van L P :=
  fun k hk => hP k (by omega)

theorem van_add {K : ℕ} {P Q : R⟦X⟧} (hP : Van K P) (hQ : Van K Q) : Van K (P + Q) := by
  intro k hk; rw [map_add, hP k hk, hQ k hk, add_zero]

theorem van_sub {K : ℕ} {P Q : R⟦X⟧} (hP : Van K P) (hQ : Van K Q) : Van K (P - Q) := by
  intro k hk; rw [map_sub, hP k hk, hQ k hk, sub_zero]

theorem van_pow {K : ℕ} {P : R⟦X⟧} (hP : Van K P) (n : ℕ) : Van (n * K) (P ^ n) := by
  induction n with
  | zero => intro k hk; rw [pow_zero, coeff_one]; exact ite_eq_right_iff.2 fun h => by omega
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact van_mul ih hP

theorem van_C (c : R) : Van 0 (C c) := by
  intro k hk; rw [coeff_C]; exact ite_eq_right_iff.2 fun h => by omega

theorem van_X_pow (n : ℕ) : Van n ((X : R⟦X⟧) ^ n) := by
  intro k hk; rw [coeff_X_pow]; exact ite_eq_right_iff.2 fun h => by omega

theorem ev_mul {P Q : R⟦X⟧} (hP : Ev P) (hQ : Ev Q) : Ev (P * Q) := by
  intro k hk
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  rw [mem_antidiagonal] at hij
  rcases Nat.even_or_odd ij.1 with hi | hi
  · have : Odd ij.2 := by
      rw [← hij] at hk; exact (Nat.odd_add'.1 hk).2 hi
    rw [hQ _ this, mul_zero]
  · rw [hP _ hi, zero_mul]

theorem ev_add {P Q : R⟦X⟧} (hP : Ev P) (hQ : Ev Q) : Ev (P + Q) := by
  intro k hk; rw [map_add, hP k hk, hQ k hk, add_zero]

theorem ev_sub {P Q : R⟦X⟧} (hP : Ev P) (hQ : Ev Q) : Ev (P - Q) := by
  intro k hk; rw [map_sub, hP k hk, hQ k hk, sub_zero]

theorem ev_pow {P : R⟦X⟧} (hP : Ev P) (n : ℕ) : Ev (P ^ n) := by
  induction n with
  | zero => intro k hk; rw [pow_zero, coeff_one]; exact ite_eq_right_iff.2 fun h => by subst h; simp at hk
  | succ n ih => rw [pow_succ]; exact ev_mul ih hP

theorem ev_C (c : R) : Ev (C c) := by
  intro k hk; rw [coeff_C]; exact ite_eq_right_iff.2 fun h => by subst h; simp at hk

theorem ev_X_pow_even {n : ℕ} (hn : Even n) : Ev ((X : R⟦X⟧) ^ n) := by
  intro k hk; rw [coeff_X_pow]; exact ite_eq_right_iff.2 fun h => by subst h; exact absurd hn (Nat.not_even_iff_odd.2 hk)

end Closure

theorem dv_mul {a b : ℕ} {P Q : ℤ_[r]⟦X⟧} (hP : Dv r a P) (hQ : Dv r b Q) :
    Dv r (a + b) (P * Q) := by
  intro k
  rw [coeff_mul]
  exact dvd_sum fun ij _ => pow_add (r : ℤ_[r]) a b ▸ mul_dvd_mul (hP _) (hQ _)

theorem dv_zero (P : ℤ_[r]⟦X⟧) : Dv r 0 P := fun k => by rw [pow_zero]; exact one_dvd _

theorem dv_pow {a : ℕ} {P : ℤ_[r]⟦X⟧} (hP : Dv r a P) (n : ℕ) : Dv r (n * a) (P ^ n) := by
  induction n with
  | zero => rw [zero_mul]; exact dv_zero _
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact dv_mul ih hP

/-! ## The coefficients of `(1 - b X²) ^ n` -/

theorem coeff_one_sub_pow (b : ℤ_[r]) (n j : ℕ) :
    coeff j ((1 - C b * X) ^ n : ℤ_[r]⟦X⟧) = (n.choose j : ℤ_[r]) * (-b) ^ j := by
  have h : ((1 - C b * X) ^ n : ℤ_[r]⟦X⟧) = rescale (-b) (binomialSeries ℤ_[r] (n : ℤ_[r])) := by
    rw [binomialSeries_nat, map_pow, map_add, map_one, rescale_X, map_neg, neg_mul, ← sub_eq_add_neg]
  rw [h, coeff_rescale, binomialSeries_coeff, Ring.choose_natCast]; simp [mul_comm]

theorem coeff_one_sub_sq_pow (b : ℤ_[r]) (n k : ℕ) :
    coeff k ((1 - C b * X ^ 2) ^ n : ℤ_[r]⟦X⟧)
      = if 2 ∣ k then (n.choose (k / 2) : ℤ_[r]) * (-b) ^ (k / 2) else 0 := by
  have hs : HasSubst ((X : ℤ_[r]⟦X⟧) ^ 2) := HasSubst.X_pow two_ne_zero
  have h : ((1 - C b * X ^ 2) ^ n : ℤ_[r]⟦X⟧) = subst ((X : ℤ_[r]⟦X⟧) ^ 2) ((1 - C b * X) ^ n) := by
    rw [← coe_substAlgHom hs, map_pow, map_sub, map_one, map_mul, substAlgHom_X hs]
    congr 3
    exact ((substAlgHom hs).commutes b).symm
  rw [h, coeff_subst_X_pow two_ne_zero]
  split_ifs
  · rw [coeff_one_sub_pow]; rfl
  · rfl

/-! ## `H = Q - 1`: degree `≤ 2 r`, even, divisible by `r` -/

/-- `H = Q - 1`. -/
noncomputable def tubeH (r : ℕ) [Fact r.Prime] (A : ℤ) : ℤ_[r]⟦X⟧ := tubeQ r A - 1

theorem intCast_eq_C (A : ℤ) : ((A : ℤ_[r]⟦X⟧)) = C (A : ℤ_[r]) := (map_intCast (C : ℤ_[r] →+* ℤ_[r]⟦X⟧) A).symm

theorem coeff_tubeH (A : ℤ) (k : ℕ) : coeff k (tubeH r A) =
    (if 2 ∣ k then (r.choose (k / 2) : ℤ_[r]) * (-(A : ℤ_[r])) ^ (k / 2) else 0)
      + (if k = 2 * r then (A : ℤ_[r]) else 0) - (if k = 0 then 1 else 0) := by
  rw [tubeH, tubeQ, intCast_eq_C, map_sub, map_add, coeff_one_sub_sq_pow, coeff_C_mul,
    coeff_X_pow, coeff_one]
  split_ifs <;> simp

theorem tubeH_van (A : ℤ) : Van (2 * r) (tubeH r A) := by
  intro k hk
  rw [coeff_tubeH]
  have h1 : k ≠ 2 * r := by omega
  have h2 : k ≠ 0 := by omega
  simp only [h1, h2, ite_false, add_zero, sub_zero]
  split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < k / 2)]; simp
  · rfl

theorem tubeH_ev (A : ℤ) : Ev (tubeH r A) := by
  intro k hk
  obtain ⟨j, rfl⟩ := hk
  rw [coeff_tubeH]
  have h1 : ¬ 2 ∣ 2 * j + 1 := by omega
  have h2 : 2 * j + 1 ≠ 2 * r := by omega
  have h3 : 2 * j + 1 ≠ 0 := by omega
  simp only [h1, h2, h3, ite_false, add_zero, sub_zero]

theorem tubeH_dv (hr : 7 ≤ r) (A : ℤ) : Dv r 1 (tubeH r A) := by
  intro k
  rw [pow_one, coeff_tubeH]
  have hp : r.Prime := Fact.out
  have hodd : Odd r := hp.odd_of_ne_two (by omega)
  by_cases h2 : 2 ∣ k
  · obtain ⟨i, rfl⟩ := h2
    rw [if_pos (dvd_mul_right 2 i), Nat.mul_div_cancel_left i two_pos]
    rcases Nat.lt_trichotomy i r with hi | hi | hi
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have : (0 : ℕ) ≠ 2 * r := by omega
        simp [this]
      · have hd : (r : ℤ_[r]) ∣ (r.choose i : ℤ_[r]) :=
          Nat.cast_dvd_cast (Nat.Prime.dvd_choose_self hp hi0.ne' hi)
        have h1 : 2 * i ≠ 2 * r := by omega
        have h3 : 2 * i ≠ 0 := by omega
        simp only [h1, h3, ite_false, add_zero, sub_zero]
        exact hd.mul_right _
    · rw [hi]
      have h3 : 2 * r ≠ 0 := by omega
      simp only [ite_true, h3, ite_false, sub_zero, Nat.choose_self, Nat.cast_one, one_mul,
        hodd.neg_pow]
      have hz : (r : ℤ) ∣ A - A ^ r := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card]; ring
      have := map_dvd (Int.castRingHom ℤ_[r]) hz
      simp only [map_natCast, map_sub, map_pow, eq_intCast] at this
      convert this using 1; ring
    · have h1 : 2 * i ≠ 2 * r := by omega
      have h3 : 2 * i ≠ 0 := by omega
      simp [Nat.choose_eq_zero_of_lt hi, h1, h3]
  · have h1 : k ≠ 2 * r := by omega
    have h3 : k ≠ 0 := by omega
    simp [h2, h1, h3]

theorem constantCoeff_tubeH (A : ℤ) : constantCoeff (tubeH r A) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_tubeH]
  have : (0 : ℕ) ≠ 2 * r := by have := (Fact.out : r.Prime).two_le; omega
  simp [this]

theorem exists_G (hr : 7 ≤ r) (A : ℤ) :
    ∃ G : ℤ_[r]⟦X⟧, tubeH r A = C (r : ℤ_[r]) * G ∧ Van (2 * r) G ∧ Ev G := by
  have hd := tubeH_dv hr A
  have hr0 : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : r.Prime).ne_zero
  choose g hg using fun k => (pow_one (r : ℤ_[r])) ▸ hd k
  have hG : tubeH r A = C (r : ℤ_[r]) * mk g := by
    ext k; rw [coeff_C_mul, coeff_mk, ← hg k]
  refine ⟨mk g, hG, fun k hk => ?_, fun k hk => ?_⟩
  · have := tubeH_van (r := r) A k hk
    rw [hg k] at this
    rw [coeff_mk]; exact (mul_eq_zero.1 this).resolve_left hr0
  · have := tubeH_ev (r := r) A k hk
    rw [hg k] at this
    rw [coeff_mk]; exact (mul_eq_zero.1 this).resolve_left hr0

/-! ## Units of `ℤ_r` and `c = -1/2` -/

theorem isUnit_natCast_of_not_dvd {n : ℕ} (h : ¬ r ∣ n) : IsUnit (n : ℤ_[r]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => h ?_)
  have := (PadicInt.norm_int_lt_one_iff_dvd (n : ℤ)).1 (by exact_mod_cast hlt)
  exact_mod_cast this

theorem exists_half (hr : 7 ≤ r) : ∃ c : ℤ_[r], 2 * c = -1 := by
  have hu : IsUnit ((2 : ℕ) : ℤ_[r]) :=
    isUnit_natCast_of_not_dvd fun h => by have := Nat.le_of_dvd two_pos h; omega
  refine ⟨-(hu.unit⁻¹ : ℤ_[r]ˣ), ?_⟩
  have := hu.mul_val_inv
  push_cast at this
  rw [mul_neg, this]

/-! ## The square root `S = Q ^ (-1/2)` and the valuation of its coefficients -/

theorem binomial_sq_mul (c : ℤ_[r]) (hc : 2 * c = -1) :
    binomialSeries ℤ_[r] c * binomialSeries ℤ_[r] c * (1 + X) = 1 := by
  have h1 : (1 + X : ℤ_[r]⟦X⟧) = binomialSeries ℤ_[r] ((1 : ℕ) : ℤ_[r]) := by
    rw [binomialSeries_nat, pow_one]
  rw [h1, ← binomialSeries_add, ← binomialSeries_add,
    show c + c + ((1 : ℕ) : ℤ_[r]) = 0 by push_cast; linear_combination hc, binomialSeries_zero]

theorem hasSubst_tubeH (A : ℤ) : HasSubst (tubeH r A) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_tubeH A)

/-- The decomposition `S = P_n + H ^ (n + 1) S_n`. -/
theorem subst_decomp (A : ℤ) (f : ℤ_[r]⟦X⟧) (n : ℕ) :
    subst (tubeH r A) f = Polynomial.aeval (tubeH r A) (trunc (n + 1) f)
      + tubeH r A ^ (n + 1) * subst (tubeH r A) (mk fun i => coeff (i + (n + 1)) f) := by
  have hs := hasSubst_tubeH (r := r) A
  conv_lhs => rw [eq_X_pow_mul_shift_add_trunc (n + 1) f]
  rw [← coe_substAlgHom hs, map_add, map_mul, map_pow, substAlgHom_X hs, substAlgHom_coe hs,
    add_comm]

theorem van_sum {R : Type*} [CommRing R] {K : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧)
    (h : ∀ i ∈ s, Van K (f i)) : Van K (∑ i ∈ s, f i) := by
  intro k hk; rw [map_sum]; exact sum_eq_zero fun i hi => h i hi k hk

theorem van_aeval_trunc (A : ℤ) (f : ℤ_[r]⟦X⟧) (n : ℕ) :
    Van (2 * r * n) (Polynomial.aeval (tubeH r A) (trunc (n + 1) f)) := by
  rw [Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt f n)]
  refine van_sum _ _ fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  intro k hk
  rw [map_smul, van_mono (van_pow (tubeH_van (r := r) A) i) (by nlinarith) k hk, smul_zero]

theorem coeff_subst_dvd (hr : 7 ≤ r) (A : ℤ) (f : ℤ_[r]⟦X⟧) (n b : ℕ) (hb : 2 * r * n < b) :
    (r : ℤ_[r]) ^ (n + 1) ∣ coeff b (subst (tubeH r A) f) := by
  rw [subst_decomp A f n, map_add, van_aeval_trunc A f n b hb, zero_add]
  have := dv_mul (dv_pow (tubeH_dv hr A) (n + 1)) (dv_zero (subst (tubeH r A)
    (mk fun i => coeff (i + (n + 1)) f)))
  simpa using this b

theorem aeval_trunc_two (A : ℤ) (c : ℤ_[r]) :
    Polynomial.aeval (tubeH r A) (trunc 2 (binomialSeries ℤ_[r] c)) = 1 + C c * tubeH r A := by
  rw [Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt _ 1)]
  simp [sum_range_succ, coeff_trunc, smul_eq_C_mul]


/-! ## The derivative of `T = X ^ (j + 1) (1 - b X²) ^ (m' + 1)` and the key identity -/

theorem deriv_T (b : ℤ_[r]) (j m' : ℕ) :
    d⁄dX ((X : ℤ_[r]⟦X⟧) ^ (j + 1) * (1 - C b * X ^ 2) ^ (m' + 1))
      = (1 - C b * X ^ 2) ^ m' * X ^ j * (((j + 1 : ℕ) : ℤ_[r]⟦X⟧)
        - ((j + 1 + 2 * (m' + 1) : ℕ) : ℤ_[r]⟦X⟧) * C b * X ^ 2) := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    derivative_C, derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

theorem key_identity (A : ℤ) (j m' : ℕ) (c : ℤ_[r]) (hc : 2 * c = -1) (G S₂ : ℤ_[r]⟦X⟧)
    (hG : tubeH r A = C (r : ℤ_[r]) * G) (hrj : r = j + 1 + 2 * (m' + 1)) :
    C ((m' + 1 : ℕ) : ℤ_[r]) * (-2 * (1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j
        * (1 + C c * tubeH r A + tubeH r A ^ 2 * S₂))
      - d⁄dX ((X : ℤ_[r]⟦X⟧) ^ (j + 1) * (1 - C (A : ℤ_[r]) * X ^ 2) ^ (m' + 1))
      = C (r : ℤ_[r]) * ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j
          * (C ((m' + 1 : ℕ) : ℤ_[r]) * G - (1 - C (A : ℤ_[r]) * X ^ 2)))
        - C (2 * ((m' + 1 : ℕ) : ℤ_[r])) * ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j
          * tubeH r A ^ 2 * S₂) := by
  rw [deriv_T]
  have hc' : (2 : ℤ_[r]⟦X⟧) * C c = -1 := by
    have := congrArg (C : ℤ_[r] →+* ℤ_[r]⟦X⟧) hc
    rw [map_mul, map_neg, map_one, map_ofNat] at this; exact this
  have hr' : (C (r : ℤ_[r]) : ℤ_[r]⟦X⟧) = ((j + 1 + 2 * (m' + 1) : ℕ) : ℤ_[r]⟦X⟧) := by
    rw [map_natCast]; exact congrArg _ hrj
  rw [hG, hr']
  simp only [map_mul, map_natCast, map_ofNat]
  push_cast
  linear_combination (-(((m' : ℤ_[r]⟦X⟧) + 1)) * (1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j
    * (((j : ℤ_[r]⟦X⟧) + 1 + 2 * ((m' : ℤ_[r]⟦X⟧) + 1)) * G)) * hc'

/-! ## The binomial congruence: the coefficient of `w ^ (r - 1)` (the case `N = r`) -/

theorem choose_congr (m' : ℕ) (hm : m' < r) :
    ∃ z : ℤ_[r], (((r + m').choose m' : ℕ) : ℤ_[r]) = 1 + r * z := by
  have h := (Choose.choose_modEq_choose_mod_mul_choose_div (n := r + m') (k := m') (p := r)).symm.dvd
  have hp : r.Prime := Fact.out
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hm, Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt hm] at h
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  have := congrArg (Int.cast : ℤ → ℤ_[r]) hz
  push_cast at this
  linear_combination this

theorem coeff_r_sub_one (A : ℤ) (j m' : ℕ) (G : ℤ_[r]⟦X⟧)
    (hG : tubeH r A = C (r : ℤ_[r]) * G) (hrj : r = j + 1 + 2 * (m' + 1)) :
    (r : ℤ_[r]) ∣ coeff (r - 1) ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j
      * (C ((m' + 1 : ℕ) : ℤ_[r]) * G - (1 - C (A : ℤ_[r]) * X ^ 2))) := by
  set P : ℤ_[r]⟦X⟧ := 1 - C (A : ℤ_[r]) * X ^ 2 with hP
  have hp : r.Prime := Fact.out
  have hr0 : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hH : tubeH r A = P ^ r + C (A : ℤ_[r]) * X ^ (2 * r) - 1 := by
    rw [tubeH, tubeQ, intCast_eq_C]
  have e1 : C (r : ℤ_[r]) * (P ^ m' * X ^ j * (C ((m' + 1 : ℕ) : ℤ_[r]) * G - P))
      = X ^ j * (C ((m' + 1 : ℕ) : ℤ_[r]) * (P ^ (m' + r) + X ^ (2 * r) * (C (A : ℤ_[r]) * P ^ m')
          - P ^ m') - C (r : ℤ_[r]) * P ^ (m' + 1)) := by
    have : C (r : ℤ_[r]) * G = P ^ r + C (A : ℤ_[r]) * X ^ (2 * r) - 1 := by rw [← hG, hH]
    linear_combination (X ^ j * P ^ m' * C ((m' + 1 : ℕ) : ℤ_[r])) * this
  have key := congrArg (coeff (r - 1)) e1
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos (show j ≤ r - 1 by omega),
    show r - 1 - j = 2 * (m' + 1) by omega] at key
  simp only [map_sub, map_add, coeff_C_mul] at key
  rw [coeff_X_pow_mul', if_neg (show ¬ (2 * r ≤ 2 * (m' + 1)) by omega), hP] at key
  simp only [coeff_one_sub_sq_pow, dvd_mul_right, ite_true,
    show 2 * (m' + 1) / 2 = m' + 1 by omega, Nat.choose_succ_self, Nat.choose_self] at key
  obtain ⟨z, hz⟩ := choose_congr (r := r) m' (by omega)
  have hn := Nat.choose_succ_right_eq (m' + r) m'
  rw [show m' + r - m' = r by omega, add_comm m' r] at hn
  have hn' : (((r + m').choose (m' + 1) : ℕ) : ℤ_[r]) * ((m' + 1 : ℕ) : ℤ_[r])
      = (((r + m').choose m' : ℕ) : ℤ_[r]) * (r : ℤ_[r]) := by exact_mod_cast hn
  rw [add_comm m' r] at key
  refine ⟨(-(A : ℤ_[r])) ^ (m' + 1) * z, mul_left_cancel₀ hr0 ?_⟩
  rw [key]
  simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, sub_zero]
  linear_combination (-(A : ℤ_[r])) ^ (m' + 1) * hn'
    + (-(A : ℤ_[r])) ^ (m' + 1) * (r : ℤ_[r]) * hz

/-! ## Valuations: `r ^ (n + 1)` divides the coefficients of `W S` far out -/

theorem coeff_mul_dvd {W S : ℤ_[r]⟦X⟧} {K : ℕ} (hW : Van K W)
    (hS : ∀ n b, 2 * r * n < b → (r : ℤ_[r]) ^ (n + 1) ∣ coeff b S) (n k : ℕ)
    (hk : 2 * r * n + K < k) : (r : ℤ_[r]) ^ (n + 1) ∣ coeff k (W * S) := by
  rw [coeff_mul]
  refine dvd_sum fun ij hij => ?_
  rw [mem_antidiagonal] at hij
  by_cases ha : K < ij.1
  · rw [hW _ ha, zero_mul]; exact dvd_zero _
  · exact (hS n ij.2 (by omega)).mul_left _

omit [Fact r.Prime] in
theorem pow_bound (hr : 7 ≤ r) (w : ℕ) (hw : 1 ≤ w) : 7 * r * w ≤ r ^ (w + 1) := by
  induction w, hw using Nat.le_induction with
  | base => show 7 * r * 1 ≤ r ^ 2; rw [sq]; nlinarith
  | succ w hw ih =>
    have h1 : r ^ 2 ≤ r ^ (w + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ]
    nlinarith

theorem split_N (N : ℕ) (hN : N ≠ 0) :
    ∃ v N₀ : ℕ, N = r ^ v * N₀ ∧ IsUnit (N₀ : ℤ_[r]) ∧ r ^ v ≤ N := by
  have hp : r.Prime := Fact.out
  refine ⟨N.factorization r, N / r ^ N.factorization r,
    (Nat.ordProj_mul_ordCompl_eq_self N r).symm,
    isUnit_natCast_of_not_dvd (Nat.not_dvd_ordCompl hp hN), Nat.ordProj_le r hN⟩


/-! ## The key lemma: `r N` divides the coefficient of `w ^ (N - 1)` in `m D - T'` -/

theorem van_P (A : ℤ) : Van 2 (1 - C (A : ℤ_[r]) * X ^ 2 : ℤ_[r]⟦X⟧) := by
  intro k hk
  simp [coeff_one, coeff_X_pow, show k ≠ 0 by omega, show k ≠ 2 by omega]

theorem ev_P (A : ℤ) : Ev (1 - C (A : ℤ_[r]) * X ^ 2 : ℤ_[r]⟦X⟧) := by
  intro k hk
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  have h2 : k ≠ 2 := by rintro rfl; exact absurd hk (by decide)
  simp [coeff_one, coeff_X_pow, h0, h2]

theorem van_W (A : ℤ) (j m' : ℕ) (hrj : r = j + 1 + 2 * (m' + 1)) :
    Van (r - 3) ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j : ℤ_[r]⟦X⟧) :=
  van_mono (van_mul (van_pow (van_P A) m') (van_X_pow j)) (by omega)

theorem kl (hr7 : 7 ≤ r) (A : ℤ) (j m' : ℕ) (hrj : r = j + 1 + 2 * (m' + 1)) (hj : Even j)
    (c : ℤ_[r]) (hc : 2 * c = -1) (G S₂ S : ℤ_[r]⟦X⟧) (hG : tubeH r A = C (r : ℤ_[r]) * G)
    (hGv : Van (2 * r) G) (hGe : Ev G)
    (hS : S = 1 + C c * tubeH r A + tubeH r A ^ 2 * S₂)
    (hSval : ∀ n b, 2 * r * n < b → (r : ℤ_[r]) ^ (n + 1) ∣ coeff b S) (k : ℕ) :
    (r : ℤ_[r]) * ((k + 1 : ℕ) : ℤ_[r]) ∣ coeff k (C ((m' + 1 : ℕ) : ℤ_[r])
      * (-2 * (1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * S)
      - d⁄dX ((X : ℤ_[r]⟦X⟧) ^ (j + 1) * (1 - C (A : ℤ_[r]) * X ^ 2) ^ (m' + 1))) := by
  have hWS : (1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * S
      = (1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * (1 + C c * tubeH r A)
        + (1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * tubeH r A ^ 2 * S₂ := by rw [hS]; ring
  rw [hS, key_identity A j m' c hc G S₂ hG hrj, map_sub, coeff_C_mul, coeff_C_mul]
  have hWv := van_W A j m' hrj
  have hWe : Ev ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j : ℤ_[r]⟦X⟧) :=
    ev_mul (ev_pow (ev_P A) m') (ev_X_pow_even hj)
  have hYv : Van (2 * r) (C ((m' + 1 : ℕ) : ℤ_[r]) * G - (1 - C (A : ℤ_[r]) * X ^ 2)) :=
    van_sub ((zero_add (2 * r)) ▸ van_mul (van_C _) hGv) (van_mono (van_P A) (by omega))
  have hYe : Ev (C ((m' + 1 : ℕ) : ℤ_[r]) * G - (1 - C (A : ℤ_[r]) * X ^ 2)) :=
    ev_sub (ev_mul (ev_C _) hGe) (ev_P A)
  have hW1v := van_mul hWv hYv
  have hW1e := ev_mul hWe hYe
  have hW2d : Dv r 2 ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * tubeH r A ^ 2 * S₂) := by
    have := dv_mul (dv_mul (dv_zero ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j))
      (dv_pow (tubeH_dv hr7 A) 2)) (dv_zero S₂)
    simpa using this
  by_cases hk : k ≤ 3 * r - 3
  · obtain ⟨z2, hz2⟩ := hW2d k
    rw [hz2]
    by_cases hdiv : r ∣ k + 1
    · obtain ⟨q, hq⟩ := hdiv
      have hq12 : q = 1 ∨ q = 2 := by
        rcases q with _ | _ | _ | q
        · omega
        · left; rfl
        · right; rfl
        · exfalso
          have : 3 * r ≤ r * (q + 1 + 1 + 1) := by nlinarith
          omega
      rcases hq12 with rfl | rfl
      · obtain ⟨y, hy⟩ := coeff_r_sub_one A j m' G hG hrj
        rw [show k = r - 1 by omega, show r - 1 + 1 = r by omega, hy]
        exact ⟨y - 2 * ((m' + 1 : ℕ) : ℤ_[r]) * z2, by ring⟩
      · have hodd : Odd k := ⟨r - 1, by omega⟩
        rw [hW1e k hodd, hq]
        exact ⟨-(((m' + 1 : ℕ) : ℤ_[r]) * z2), by push_cast; ring⟩
    · obtain ⟨ui, hui⟩ := (isUnit_natCast_of_not_dvd hdiv).exists_right_inv
      refine ⟨ui * (coeff k ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j
        * (C ((m' + 1 : ℕ) : ℤ_[r]) * G - (1 - C (A : ℤ_[r]) * X ^ 2)))
          - 2 * ((m' + 1 : ℕ) : ℤ_[r]) * r * z2), ?_⟩
      linear_combination (-((r : ℤ_[r]) * (coeff k ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j
        * (C ((m' + 1 : ℕ) : ℤ_[r]) * G - (1 - C (A : ℤ_[r]) * X ^ 2)))
          - 2 * ((m' + 1 : ℕ) : ℤ_[r]) * r * z2))) * hui
  · have hW1z := hW1v k (by omega)
    rw [hW1z]
    have h0 : coeff k ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * (1 + C c * tubeH r A)) = 0 :=
      van_mul hWv (van_add (van_mono (by simpa using van_C (1 : ℤ_[r])) (Nat.zero_le (2 * r)))
        ((zero_add (2 * r)) ▸ van_mul (van_C c) (tubeH_van A))) k (by omega)
    have hW2eq := congrArg (coeff k) hWS
    rw [map_add, h0, zero_add] at hW2eq
    rw [← hW2eq]
    obtain ⟨v, N₀, hN, hu, hle⟩ := split_N (r := r) (k + 1) (by omega)
    have cond : 2 * r * v + (r - 3) < k := by
      rcases Nat.lt_or_ge v 2 with hv | hv
      · interval_cases v <;> omega
      · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
        have := pow_bound hr7 w (by omega)
        have h1 : r ≤ r * w := Nat.le_mul_of_pos_right r (by omega)
        suffices 2 * r * (w + 1) + r ≤ k by omega
        nlinarith
    obtain ⟨z, hz⟩ := coeff_mul_dvd hWv hSval v k cond
    obtain ⟨ni, hni⟩ := hu.exists_right_inv
    rw [hz, hN]
    refine ⟨-2 * ((m' + 1 : ℕ) : ℤ_[r]) * z * ni, ?_⟩
    push_cast
    linear_combination (2 * ((m' : ℤ_[r]) + 1) * (r : ℤ_[r]) ^ (v + 1) * z) * hni

end LogSeries

section Main

variable (r : ℕ) [Fact r.Prime]

open PowerSeries LogSeries in
/-- **LOG-g (ours; Lemma 6.3).** The primitive exists with coefficients in `ℤ_r`
tending to `0`, and `m F_m ≡ w ^ (r - 2 m) (1 - A w ^ 2) ^ m` modulo `r`, coefficient by
coefficient. -/
theorem LOGg_series (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) (m : ℕ)
    (hm : m ∈ Icc 1 ((r - 1) / 2)) :
    ∃ F : PowerSeries ℤ_[r], IsTubePrimitive r A m F ∧ Restricted r F ∧
      ∀ k : ℕ, (r : ℤ_[r]) ∣ (m : ℤ_[r]) * PowerSeries.coeff k F
        - PowerSeries.coeff k (PowerSeries.X ^ (r - 2 * m)
            * (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) ^ m) := by
  have hp : r.Prime := Fact.out
  have hr0 : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, hjdef⟩ : ∃ j, j = r - 1 - 2 * (m' + 1) := ⟨_, rfl⟩
  have hrj : r = j + 1 + 2 * (m' + 1) := by omega
  have hj : Even j := ⟨t - (m' + 1), by omega⟩
  obtain ⟨c, hc⟩ := exists_half h7
  obtain ⟨G, hG, hGv, hGe⟩ := exists_G h7 A
  have hs := hasSubst_tubeH (r := r) A
  obtain ⟨S, hSdef⟩ : ∃ S, S = subst (tubeH r A) (binomialSeries ℤ_[r] c) := ⟨_, rfl⟩
  have hS : S = 1 + C c * tubeH r A + tubeH r A ^ 2
      * subst (tubeH r A) (mk fun i => coeff (i + (1 + 1)) (binomialSeries ℤ_[r] c)) := by
    rw [hSdef, subst_decomp A _ 1, aeval_trunc_two]
  have hSval : ∀ n b, 2 * r * n < b → (r : ℤ_[r]) ^ (n + 1) ∣ coeff b S := by
    rw [hSdef]; exact coeff_subst_dvd h7 A _
  have hS0 : constantCoeff S = 1 := by rw [hS]; simp [constantCoeff_tubeH]
  have hSQ : S ^ 2 * tubeQ r A = 1 := by
    have hQ : tubeQ r A = 1 + tubeH r A := by rw [tubeH]; ring
    have e : S ^ 2 * (1 + tubeH r A) = substAlgHom hs
        (binomialSeries ℤ_[r] c * binomialSeries ℤ_[r] c * (1 + X)) := by
      rw [map_mul, map_mul, map_add, map_one, substAlgHom_X hs, coe_substAlgHom, ← hSdef]; ring
    rw [hQ, e, binomial_sq_mul c hc, map_one]
  have hkl := kl h7 A j m' hrj hj c hc G _ S hG hGv hGe hS hSval
  have hmu : IsUnit ((m' + 1 : ℕ) : ℤ_[r]) :=
    isUnit_natCast_of_not_dvd fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨mi, hmi⟩ := hmu.exists_right_inv
  have hf : ∀ k, ∃ f : ℤ_[r],
      coeff k (-2 * (1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * S) = ((k + 1 : ℕ) : ℤ_[r]) * f ∧
      (r : ℤ_[r]) ∣ ((m' + 1 : ℕ) : ℤ_[r]) * f
        - coeff (k + 1) ((X : ℤ_[r]⟦X⟧) ^ (j + 1) * (1 - C (A : ℤ_[r]) * X ^ 2) ^ (m' + 1)) := by
    intro k
    obtain ⟨z, hz⟩ := hkl k
    rw [map_sub, coeff_C_mul, coeff_derivative] at hz
    push_cast at hz hmi ⊢
    refine ⟨mi * (coeff (k + 1) ((X : ℤ_[r]⟦X⟧) ^ (j + 1) * (1 - C (A : ℤ_[r]) * X ^ 2) ^ (m' + 1))
      + r * z), ?_, z, ?_⟩
    · linear_combination (-(coeff k (-2 * (1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * S))) * hmi
        + mi * hz
    · linear_combination (coeff (k + 1) ((X : ℤ_[r]⟦X⟧) ^ (j + 1)
        * (1 - C (A : ℤ_[r]) * X ^ 2) ^ (m' + 1)) + r * z) * hmi
  choose f hf1 hf2 using hf
  have hexp1 : m' + 1 - 1 = m' := by omega
  have hexp2 : r - 1 - 2 * (m' + 1) = j := hjdef.symm
  have hexp3 : r - 2 * (m' + 1) = j + 1 := by omega
  refine ⟨X * mk f, ⟨by simp, S, hS0, hSQ, ?_⟩, ?_, ?_⟩
  · ext k
    rw [coeff_derivative, coeff_succ_X_mul, coeff_mk, hexp1, hexp2, intCast_eq_C, hf1 k]
    push_cast; ring
  · intro n
    refine ⟨4 * r * n + r + 1, fun k hk => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [coeff_succ_X_mul, coeff_mk]
    rcases n with _ | n'
    · rw [pow_zero]; exact one_dvd _
    obtain ⟨v, N₀, hN, hu, hle⟩ := split_N (r := r) (k' + 1) (by omega)
    have cond : 2 * r * (v + n') + (r - 3) < k' := by
      suffices 2 * r * (v + n') + r ≤ k' by omega
      rcases Nat.lt_or_ge v (n' + 2) with hv | hv
      · have := Nat.mul_le_mul_left r (show v ≤ n' + 1 by omega)
        nlinarith
      · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
        have := pow_bound h7 w (by omega)
        have h1 := Nat.mul_le_mul_left r (show n' + 1 ≤ w by omega)
        have h2 : r ≤ r * w := Nat.le_mul_of_pos_right r (by omega)
        nlinarith
    obtain ⟨z, hz⟩ := coeff_mul_dvd (van_W A j m' hrj) hSval (v + n') k' cond
    have e : (-2 * (1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * S : ℤ_[r]⟦X⟧)
        = C (-2 : ℤ_[r]) * ((1 - C (A : ℤ_[r]) * X ^ 2) ^ m' * X ^ j * S) := by
      rw [map_neg, map_ofNat]; ring
    have h1 := hf1 k'
    rw [e, coeff_C_mul, hz, hN] at h1
    push_cast at h1
    have h2 : (r : ℤ_[r]) ^ v * ((N₀ : ℤ_[r]) * f k')
        = (r : ℤ_[r]) ^ v * ((r : ℤ_[r]) ^ (n' + 1) * (-2 * z)) := by
      linear_combination -h1
    have h3 := mul_left_cancel₀ (pow_ne_zero v hr0) h2
    obtain ⟨ni, hni⟩ := hu.exists_right_inv
    exact ⟨-2 * z * ni, by linear_combination (-(f k')) * hni + ni * h3⟩
  · intro k
    rw [hexp3, intCast_eq_C]
    rcases k with _ | k
    · rw [coeff_zero_X_mul, coeff_X_pow_mul', if_neg (by omega)]; simp
    · rw [coeff_succ_X_mul, coeff_mk]
      exact hf2 k

end Main

end GenFermat.Bridge
