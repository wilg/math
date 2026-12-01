/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstruct
import Mathlib.Tactic

/-!
# LOG-tie: the tie on a residue disc

Nothing here proves any case of `GenFermat.Conjecture`.

## Proof outline

1. **Reduction to `ℤ_r`.** By `trace_eq_evBar`, the traces of `b₀` and `b` over the point quotients
   `𝒪 / ptIdeal` are their evaluations `v₀, v₁ ∈ ℤ_r` under `evBar`, which are the `r`-adic limits
   of `∑ F.coeff k · w₀ ^ k` and `∑ F.coeff k · w₁ ^ k` for `w₀, w₁ ∈ ℤ_r` satisfying
   `w_i ^ 2 (x_i + A) = 1` and `w_i (x_i + A) ^ (g + 1) ≡ y_i (mod r)`.
2. **Algebraic expansion of `w₁ - w₀`.** From `x ≡ x₀ (mod r)` and `y ≡ y₀ (mod r)`, one gets
   `w₁ ≡ w₀ (mod r)`, so `w₁ + w₀ ≡ 2 w₀ (mod r)` is a unit of `ℤ_r` (`r ≥ 7`). Subtracting
   `w₁ ^ 2 (x₀ + s + A) = 1` and `w₀ ^ 2 (x₀ + A) = 1` (`s = x - x₀`) gives
   `(w₁ - w₀) (w₁ + w₀) (x₀ + A) = -s w₁ ^ 2`, hence `w₁ - w₀ = s δ` with
   `2 δ + w₀ ^ 3 ∈ s ℤ_r` (`δ ≡ -w₀ ^ 3 / 2 (mod s)`), purely algebraically and without dividing
   by `s`.
3. **Second-order Taylor expansion in `ℤ_r`.** For every `k`,
   `w₁ ^ k - w₀ ^ k = (w₁ - w₀) · k w₀ ^ (k - 1) + (w₁ - w₀) ^ 2 · q₂(k, w₁, w₀)` with
   `q₂(k, w₁, w₀) ∈ ℤ_r`. Since `F` is restricted (`F.coeff k → 0`), both `(F')(w₀)` and
   `∑ F.coeff k · q₂(k, w₁, w₀)` converge in `ℤ_r`, and Hausdorffness (`InvPow.padic_haus`) gives
   `v₁ - v₀ = (w₁ - w₀) d₀ + (w₁ - w₀) ^ 2 E`.
4. **Identification of `d₀ = (F')(w₀)`.** In `IsTubePrimitive r A m F`, the series `S` with
   `S(0) = 1` and `S ^ 2 · tubeQ = 1` equals `subst tubeH (binomialSeries ℤ_r (-1/2))` in the
   domain `ℤ_r⟦X⟧`, so `S` is restricted with `S(w₀) ≡ 1 (mod r)` and
   `S(w₀) ^ 2 · (w₀ ^ r y₀) ^ 2 = 1`. Since `w₀ ^ r y₀ ≡ 1 (mod r)` and `r ≥ 7`, we have
   `S(w₀) · w₀ ^ r · y₀ = 1` in `ℤ_r`. Evaluating `F'` at `w₀` via Cauchy products gives
   `d₀ = -2 x₀ ^ (m - 1) w₀ ^ (r - 3) S(w₀)`, so `(w₁ - w₀) d₀ y₀ = s x₀ ^ (m - 1) + s ^ 2 (...)`.
-/

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

/-! ### 1. Exact polynomial Taylor identity to second order -/

section TaylorPoly

variable {R : Type*} [CommRing R]

private theorem pow_sub_pow_geom (w₁ w₀ : R) (k : ℕ) :
    w₁ ^ k - w₀ ^ k = (w₁ - w₀) * ∑ j ∈ range k, w₁ ^ j * w₀ ^ (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ j ∈ range k, w₁ ^ j * w₀ ^ (k - j)
        = (∑ j ∈ range k, w₁ ^ j * w₀ ^ (k - 1 - j)) * w₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]
      ring
    rw [hsum, mul_add, ← mul_assoc, ← ih, pow_succ, pow_succ]
    ring

private theorem pow_sub_pow_taylor (w₁ w₀ : R) (k : ℕ) :
    w₁ ^ k - w₀ ^ k = (w₁ - w₀) * ((k : R) * w₀ ^ (k - 1))
      + (w₁ - w₀) ^ 2 * ∑ i ∈ range k,
          (∑ j ∈ range i, w₁ ^ j * w₀ ^ (i - 1 - j)) * w₀ ^ (k - 1 - i) := by
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [pow_sub_pow_geom w₁ w₀ (k + 1)]
    simp only [Nat.add_sub_cancel]
    have hsplit : ∑ i ∈ range (k + 1), w₁ ^ i * w₀ ^ (k - i)
        = ((k + 1 : ℕ) : R) * w₀ ^ k
          + (w₁ - w₀) * ∑ i ∈ range (k + 1),
              (∑ j ∈ range i, w₁ ^ j * w₀ ^ (i - 1 - j)) * w₀ ^ (k - i) := by
      have hterm : ∀ i ∈ range (k + 1), w₁ ^ i * w₀ ^ (k - i)
          = w₀ ^ k + (w₁ - w₀)
              * ((∑ j ∈ range i, w₁ ^ j * w₀ ^ (i - 1 - j)) * w₀ ^ (k - i)) := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : w₀ ^ i * w₀ ^ (k - i) = w₀ ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hik]
        have hgeom := pow_sub_pow_geom w₁ w₀ i
        linear_combination hpow + w₀ ^ (k - i) * hgeom
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsplit]
    push_cast
    ring

private theorem sum_taylor_partial (F : PowerSeries R) (w₁ w₀ : R) (M : ℕ) :
    ∑ k ∈ range (M + 1), PowerSeries.coeff k F * w₁ ^ k
        - ∑ k ∈ range (M + 1), PowerSeries.coeff k F * w₀ ^ k
      = (w₁ - w₀) * (∑ j ∈ range M, PowerSeries.coeff j (PowerSeries.derivative F) * w₀ ^ j)
        + (w₁ - w₀) ^ 2 * ∑ k ∈ range (M + 1), PowerSeries.coeff k F
            * (∑ i ∈ range k, (∑ j ∈ range i, w₁ ^ j * w₀ ^ (i - 1 - j)) * w₀ ^ (k - 1 - i)) := by
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ k ∈ range (M + 1), PowerSeries.coeff k F * w₁ ^ k - PowerSeries.coeff k F * w₀ ^ k
      = (w₁ - w₀) * (PowerSeries.coeff k F * ((k : R) * w₀ ^ (k - 1)))
        + (w₁ - w₀) ^ 2 * (PowerSeries.coeff k F
            * (∑ i ∈ range k, (∑ j ∈ range i, w₁ ^ j * w₀ ^ (i - 1 - j)) * w₀ ^ (k - 1 - i))) := by
    intro k _
    linear_combination PowerSeries.coeff k F * pow_sub_pow_taylor w₁ w₀ k
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel,
    PowerSeries.coeff_derivative]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

end TaylorPoly

/-! ### 2. Convergence and Cauchy products of restricted series in `ℤ_r` -/

section PadicSeries

variable {r : ℕ} [Fact r.Prime]

private theorem dvd_sum_range_sub {g : ℕ → ℤ_[r]} {n N₀ : ℕ}
    (hg : ∀ k ≥ N₀, (r : ℤ_[r]) ^ n ∣ g k) {a b : ℕ} (ha : N₀ ≤ a) (hab : a ≤ b) :
    (r : ℤ_[r]) ^ n ∣ ∑ k ∈ range b, g k - ∑ k ∈ range a, g k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_range_succ,
      show (∑ k ∈ range b, g k + g b) - ∑ k ∈ range a, g k
        = (∑ k ∈ range b, g k - ∑ k ∈ range a, g k) + g b by ring]
    exact dvd_add ih (hg b (le_trans ha hab))

private theorem exists_sum_lim (g : ℕ → ℤ_[r])
    (hg : ∀ n : ℕ, ∃ N : ℕ, ∀ k ≥ N, (r : ℤ_[r]) ^ n ∣ g k) :
    ∃ v : ℤ_[r], ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ v - ∑ k ∈ range N', g k := by
  choose N₀ hN₀ using hg
  let M : ℕ → ℕ := fun n => Nat.rec (N₀ 0) (fun k m => max m (N₀ (k + 1))) n
  have hM_ge : ∀ n, N₀ n ≤ M n := by
    intro n
    rcases n with _ | k
    · exact le_rfl
    · exact le_max_right _ _
  have hM_mono : ∀ n, M n ≤ M (n + 1) := fun _ => le_max_left _ _
  obtain ⟨v, hv⟩ := InvPow.padic_lim (fun n => ∑ k ∈ range (M n), g k) fun n =>
    dvd_sum_range_sub (hN₀ n) (hM_ge n) (hM_mono n)
  refine ⟨v, fun n => ⟨M n, fun N' hN' => ?_⟩⟩
  have h1 := hv n
  have h2 := dvd_sum_range_sub (hN₀ n) (hM_ge n) hN'
  have heq : v - ∑ k ∈ range N', g k
      = -((∑ k ∈ range (M n), g k) - v)
        - (∑ k ∈ range N', g k - ∑ k ∈ range (M n), g k) := by ring
  rw [heq]
  exact dvd_sub (dvd_neg.mpr h1) h2

private theorem sum_lim_unique {g : ℕ → ℤ_[r]} {u v : ℤ_[r]}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N, (r : ℤ_[r]) ^ n ∣ u - ∑ k ∈ range N', g k)
    (hv : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N, (r : ℤ_[r]) ^ n ∣ v - ∑ k ∈ range N', g k) :
    u = v := by
  refine sub_eq_zero.mp (InvPow.padic_haus _ fun n => ?_)
  obtain ⟨N₁, hN₁⟩ := hu n
  obtain ⟨N₂, hN₂⟩ := hv n
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  have heq : u - v = (u - ∑ k ∈ range (max N₁ N₂), g k)
      - (v - ∑ k ∈ range (max N₁ N₂), g k) := by ring
  rw [heq]
  exact dvd_sub h1 h2

private theorem restricted_C (a : ℤ_[r]) : Restricted r (PowerSeries.C a) :=
  fun _ => ⟨1, fun k hk => by
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h => by omega]
    exact dvd_zero _⟩

private theorem restricted_X : Restricted r (PowerSeries.X : PowerSeries ℤ_[r]) :=
  fun _ => ⟨2, fun k hk => by
    rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h => by omega]
    exact dvd_zero _⟩

private theorem restricted_add {P Q : PowerSeries ℤ_[r]} (hP : Restricted r P)
    (hQ : Restricted r Q) : Restricted r (P + Q) := by
  intro n
  obtain ⟨N₁, hN₁⟩ := hP n
  obtain ⟨N₂, hN₂⟩ := hQ n
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  rw [map_add]
  exact dvd_add (hN₁ k (le_trans (le_max_left _ _) hk))
    (hN₂ k (le_trans (le_max_right _ _) hk))

private theorem restricted_sub {P Q : PowerSeries ℤ_[r]} (hP : Restricted r P)
    (hQ : Restricted r Q) : Restricted r (P - Q) := by
  intro n
  obtain ⟨N₁, hN₁⟩ := hP n
  obtain ⟨N₂, hN₂⟩ := hQ n
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  rw [map_sub]
  exact dvd_sub (hN₁ k (le_trans (le_max_left _ _) hk))
    (hN₂ k (le_trans (le_max_right _ _) hk))

private theorem restricted_mul {P Q : PowerSeries ℤ_[r]} (hP : Restricted r P)
    (hQ : Restricted r Q) : Restricted r (P * Q) := by
  intro n
  obtain ⟨N₁, hN₁⟩ := hP n
  obtain ⟨N₂, hN₂⟩ := hQ n
  refine ⟨N₁ + N₂, fun k hk => ?_⟩
  rw [PowerSeries.coeff_mul]
  refine Finset.dvd_sum fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases ha : N₁ ≤ ij.1
  · exact (hN₁ ij.1 ha).mul_right _
  · exact (hN₂ ij.2 (by omega)).mul_left _

private theorem restricted_pow {P : PowerSeries ℤ_[r]} (hP : Restricted r P) (d : ℕ) :
    Restricted r (P ^ d) := by
  induction d with
  | zero => rw [pow_zero, ← map_one PowerSeries.C]; exact restricted_C 1
  | succ d ih => rw [pow_succ]; exact restricted_mul ih hP

private theorem series_lim_C (a w : ℤ_[r]) :
    ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ a - ∑ k ∈ range N', PowerSeries.coeff k (PowerSeries.C a) * w ^ k := by
  intro n
  refine ⟨1, fun N' hN' => ?_⟩
  have hsum : ∑ k ∈ range N', PowerSeries.coeff k (PowerSeries.C a) * w ^ k = a := by
    induction N', hN' using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_range_succ, PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h => by omega,
        zero_mul, add_zero, ih]
  rw [hsum, sub_self]
  exact dvd_zero _

private theorem series_lim_X (w : ℤ_[r]) :
    ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣
        w - ∑ k ∈ range N', PowerSeries.coeff k (PowerSeries.X : PowerSeries ℤ_[r]) * w ^ k := by
  intro n
  refine ⟨2, fun N' hN' => ?_⟩
  have hsum : ∑ k ∈ range N', PowerSeries.coeff k (PowerSeries.X : PowerSeries ℤ_[r]) * w ^ k
      = w := by
    induction N', hN' using Nat.le_induction with
    | base => rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    | succ m hm ih =>
      rw [Finset.sum_range_succ, PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h => by omega,
        zero_mul, add_zero, ih]
  rw [hsum, sub_self]
  exact dvd_zero _

private theorem series_lim_add {P Q : PowerSeries ℤ_[r]} {w u v : ℤ_[r]}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ u - ∑ k ∈ range N', PowerSeries.coeff k P * w ^ k)
    (hv : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ v - ∑ k ∈ range N', PowerSeries.coeff k Q * w ^ k) :
    ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ (u + v) - ∑ k ∈ range N', PowerSeries.coeff k (P + Q) * w ^ k := by
  intro n
  obtain ⟨N₁, hN₁⟩ := hu n
  obtain ⟨N₂, hN₂⟩ := hv n
  refine ⟨max N₁ N₂, fun N' hN' => ?_⟩
  have h1 := hN₁ N' (le_trans (le_max_left _ _) hN')
  have h2 := hN₂ N' (le_trans (le_max_right _ _) hN')
  have hsum : ∑ k ∈ range N', PowerSeries.coeff k (P + Q) * w ^ k
      = ∑ k ∈ range N', PowerSeries.coeff k P * w ^ k
        + ∑ k ∈ range N', PowerSeries.coeff k Q * w ^ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [map_add, add_mul]
  rw [hsum, add_sub_add_comm]
  exact dvd_add h1 h2

private theorem series_lim_sub {P Q : PowerSeries ℤ_[r]} {w u v : ℤ_[r]}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ u - ∑ k ∈ range N', PowerSeries.coeff k P * w ^ k)
    (hv : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ v - ∑ k ∈ range N', PowerSeries.coeff k Q * w ^ k) :
    ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ (u - v) - ∑ k ∈ range N', PowerSeries.coeff k (P - Q) * w ^ k := by
  intro n
  obtain ⟨N₁, hN₁⟩ := hu n
  obtain ⟨N₂, hN₂⟩ := hv n
  refine ⟨max N₁ N₂, fun N' hN' => ?_⟩
  have h1 := hN₁ N' (le_trans (le_max_left _ _) hN')
  have h2 := hN₂ N' (le_trans (le_max_right _ _) hN')
  have hsum : ∑ k ∈ range N', PowerSeries.coeff k (P - Q) * w ^ k
      = ∑ k ∈ range N', PowerSeries.coeff k P * w ^ k
        - ∑ k ∈ range N', PowerSeries.coeff k Q * w ^ k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [map_sub, sub_mul]
  rw [hsum, sub_sub_sub_comm]
  exact dvd_sub h1 h2

private theorem series_lim_mul {P Q : PowerSeries ℤ_[r]} {w u v : ℤ_[r]}
    (hP : Restricted r P) (hQ : Restricted r Q)
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ u - ∑ k ∈ range N', PowerSeries.coeff k P * w ^ k)
    (hv : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ v - ∑ k ∈ range N', PowerSeries.coeff k Q * w ^ k) :
    ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ (u * v) - ∑ k ∈ range N', PowerSeries.coeff k (P * Q) * w ^ k := by
  classical
  intro n
  obtain ⟨M₁, hM₁⟩ := hP n
  obtain ⟨M₂, hM₂⟩ := hQ n
  obtain ⟨N₁, hN₁⟩ := hu n
  obtain ⟨N₂, hN₂⟩ := hv n
  set M := max (max M₁ M₂) (max N₁ N₂)
  refine ⟨2 * M, fun N' hN' => ?_⟩
  have hMM₁ : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMM₂ : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMN₁ : N₁ ≤ N' := by
    have : N₁ ≤ M := le_trans (le_max_left N₁ N₂) (le_max_right _ _)
    omega
  have hMN₂ : N₂ ≤ N' := by
    have : N₂ ≤ M := le_trans (le_max_right N₁ N₂) (le_max_right _ _)
    omega
  set SP := ∑ i ∈ range N', PowerSeries.coeff i P * w ^ i
  set SQ := ∑ j ∈ range N', PowerSeries.coeff j Q * w ^ j
  set SPQ := ∑ k ∈ range N', PowerSeries.coeff k (P * Q) * w ^ k
  have hprod_approx : (r : ℤ_[r]) ^ n ∣ u * v - SP * SQ := by
    have heq : u * v - SP * SQ = (u - SP) * v + SP * (v - SQ) := by ring
    rw [heq]
    exact dvd_add ((hN₁ N' hMN₁).mul_right _) ((hN₂ N' hMN₂).mul_left _)
  let term : ℕ × ℕ → ℤ_[r] := fun p =>
    PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q * w ^ (p.1 + p.2)
  have hrect : SP * SQ = ∑ p ∈ range N' ×ˢ range N', term p := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [term, pow_add]
    ring
  set T := (range N' ×ˢ range N').filter (fun p => p.1 + p.2 < N')
  have htri : ∑ p ∈ T, term p = SPQ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := range N') (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k < N' := Finset.mem_range.mp hk
    have hfib : T.filter (fun p => p.1 + p.2 = k) = Finset.antidiagonal k := by
      ext ⟨i, j⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_antidiagonal]
      omega
    rw [hfib, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only [term]
    rw [Finset.mem_antidiagonal.mp hp]
  have hrem_dvd : (r : ℤ_[r]) ^ n ∣
      ∑ p ∈ (range N' ×ˢ range N').filter (fun p => ¬ p.1 + p.2 < N'), term p := by
    refine Finset.dvd_sum fun p hp => ?_
    have hge : ¬ p.1 + p.2 < N' := (Finset.mem_filter.mp hp).2
    by_cases hp1 : M ≤ p.1
    · exact ((hM₁ p.1 (le_trans hMM₁ hp1)).mul_right _).mul_right _
    · exact (((hM₂ p.2 (le_trans hMM₂ (by omega))).mul_left _).mul_right _)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (range N' ×ˢ range N')
    (fun p => p.1 + p.2 < N') term).symm
  have hdiff : SP * SQ - SPQ
      = ∑ p ∈ (range N' ×ˢ range N').filter (fun p => ¬ p.1 + p.2 < N'), term p := by
    rw [hrect, hsplit, ← htri, add_sub_cancel_left]
  have hfinal : u * v - SPQ = (u * v - SP * SQ) + (SP * SQ - SPQ) := by ring
  rw [hfinal, hdiff]
  exact dvd_add hprod_approx hrem_dvd

private theorem series_lim_pow {P : PowerSeries ℤ_[r]} {w u : ℤ_[r]} (hP : Restricted r P)
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ u - ∑ k ∈ range N', PowerSeries.coeff k P * w ^ k) (d : ℕ) :
    ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
      (r : ℤ_[r]) ^ n ∣ u ^ d - ∑ k ∈ range N', PowerSeries.coeff k (P ^ d) * w ^ k := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one PowerSeries.C]
    exact series_lim_C 1 w
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact series_lim_mul (restricted_pow hP d) hP ih hu

end PadicSeries

/-! ### 3. Uniqueness of `S = Q ^ (-1/2)` and point evaluation -/

section PointEval

variable {r : ℕ} [Fact r.Prime]

private theorem not_padic_dvd_one : ¬ ((r : ℤ_[r]) ∣ 1) := by
  rintro ⟨q, hq⟩
  have h := congrArg PadicInt.toZMod hq
  rw [map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at h
  exact one_ne_zero h

private theorem tubeS_eq_subst (h7 : 7 ≤ r) (A : ℤ) (c₂ : ℤ_[r]) (hc₂ : 2 * c₂ = -1)
    (S : PowerSeries ℤ_[r]) (hS0 : PowerSeries.constantCoeff S = 1)
    (hSQ : S ^ 2 * tubeQ r A = 1) :
    S = PowerSeries.subst (LogSeries.tubeH r A) (PowerSeries.binomialSeries ℤ_[r] c₂) := by
  obtain ⟨S₀, hS₀_def⟩ : ∃ S₀,
      S₀ = PowerSeries.subst (LogSeries.tubeH r A) (PowerSeries.binomialSeries ℤ_[r] c₂) := ⟨_, rfl⟩
  rw [← hS₀_def]
  have hs := LogSeries.hasSubst_tubeH (r := r) A
  have hS₀_decomp : S₀ = 1 + PowerSeries.C c₂ * LogSeries.tubeH r A + LogSeries.tubeH r A ^ 2
      * PowerSeries.subst (LogSeries.tubeH r A)
          (PowerSeries.mk fun i => PowerSeries.coeff (i + (1 + 1))
            (PowerSeries.binomialSeries ℤ_[r] c₂)) := by
    rw [hS₀_def, LogSeries.subst_decomp A _ 1, LogSeries.aeval_trunc_two]
  have hS₀_const : PowerSeries.constantCoeff S₀ = 1 := by
    rw [hS₀_decomp]
    simp [LogSeries.constantCoeff_tubeH]
  have hS₀_Q : S₀ ^ 2 * tubeQ r A = 1 := by
    have hQ : tubeQ r A = 1 + LogSeries.tubeH r A := by rw [LogSeries.tubeH]; ring
    have e : S₀ ^ 2 * (1 + LogSeries.tubeH r A) = PowerSeries.substAlgHom hs
        (PowerSeries.binomialSeries ℤ_[r] c₂ * PowerSeries.binomialSeries ℤ_[r] c₂
          * (1 + PowerSeries.X)) := by
      rw [map_mul, map_mul, map_add, map_one, PowerSeries.substAlgHom_X hs,
        PowerSeries.coe_substAlgHom, ← hS₀_def]
      ring
    rw [hQ, e, LogSeries.binomial_sq_mul c₂ hc₂, map_one]
  have hsq : S ^ 2 = S₀ ^ 2 := calc
    S ^ 2 = S ^ 2 * (S₀ ^ 2 * tubeQ r A) := by rw [hS₀_Q, mul_one]
    _ = (S ^ 2 * tubeQ r A) * S₀ ^ 2 := by ring
    _ = S₀ ^ 2 := by rw [hSQ, one_mul]
  have hfac : (S - S₀) * (S + S₀) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hc := congrArg PowerSeries.constantCoeff hadd
    rw [map_add, hS0, hS₀_const, map_zero] at hc
    have h1 : (1 : ℤ_[r]) = 0 := by linear_combination hc₂ - c₂ * hc
    exact one_ne_zero h1

private theorem exists_evBar_tubeValue {A : ℤ} {F : PowerSeries ℤ_[r]} {x₀ y₀ : ℤ_[r]}
    (h₀ : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) (b₀ : OInt r A ⧸ ptIdeal r A x₀ y₀)
    (hb₀ : IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀)) b₀) :
    ∃ w₀ : ℤ_[r], w₀ ^ 2 * (x₀ + (A : ℤ_[r])) = 1 ∧
      (r : ℤ_[r]) ∣ w₀ * (x₀ + (A : ℤ_[r])) ^ ((r - 1) / 2 + 1) - y₀ ∧
      ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
        (r : ℤ_[r]) ^ n ∣ evBar h₀ b₀ - ∑ k ∈ range N', PowerSeries.coeff k F * w₀ ^ k := by
  obtain ⟨w, hw, ⟨c, hwc⟩, hlim⟩ := hb₀
  have hx : evBar h₀ (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀) (OInt.x r A + (A : OInt r A)))
      = x₀ + (A : ℤ_[r]) := by
    rw [Ideal.Quotient.mkₐ_eq_mk, evBar_mk, map_add (evO h₀), evO_x, map_intCast (evO h₀) A]
  have hy : evBar h₀ (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀) (OInt.y r A)) = y₀ := by
    rw [Ideal.Quotient.mkₐ_eq_mk, evBar_mk, evO_y]
  refine ⟨evBar h₀ w, ?_, ?_, ?_⟩
  · have h1 := congrArg (evBar h₀) hw
    rwa [map_mul (evBar h₀), map_pow (evBar h₀), hx, map_one (evBar h₀)] at h1
  · have h2 := congrArg (evBar h₀) hwc
    rw [map_mul (evBar h₀), map_pow (evBar h₀), hx, map_add (evBar h₀), hy, map_mul (evBar h₀),
      map_natCast (evBar h₀)] at h2
    exact ⟨evBar h₀ c, by linear_combination h2⟩
  · intro n
    obtain ⟨N, hN⟩ := hlim n
    refine ⟨N, fun N' hN' => ?_⟩
    obtain ⟨c', hc'⟩ := hN N' hN'
    have h3 := congrArg (evBar h₀) hc'
    rw [map_sub (evBar h₀), map_sum (evBar h₀), map_mul (evBar h₀), map_pow (evBar h₀),
      map_natCast (evBar h₀)] at h3
    refine ⟨evBar h₀ c', ?_⟩
    rw [← h3]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul (evBar h₀), evBar_algebraMap, map_pow (evBar h₀)]

end PointEval

/-! ### 4. Main theorem: `LOGtie_disc_proved` -/

@[expose] public section

section Construct

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **LOG-tie (`LOGtie_disc` of the logarithm specification, proved).** For two
`ℤ_r`-points `P₀ = (x₀, y₀)` and `P = (x, y)` of `y ^ 2 = x ^ r + A` in the same residue disc
with `y₀` a unit, `(F_m(w(P)) - F_m(w(P₀))) · y₀ = (x - x₀) (x₀ ^ (m - 1) + (x - x₀) c)` for
some `c ∈ ℤ_r`. -/
theorem LOGtie_disc_proved (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) (m : ℕ)
    (hm : m ∈ Icc 1 ((r - 1) / 2)) (F : PowerSeries ℤ_[r]) (hF : IsTubePrimitive r A m F)
    (hFr : Restricted r F) (x₀ y₀ x y : ℤ_[r]) (h₀ : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]))
    (h : y ^ 2 = x ^ r + (A : ℤ_[r])) (hu : IsUnit y₀) (hx : (r : ℤ_[r]) ∣ x - x₀)
    (hy : (r : ℤ_[r]) ∣ y - y₀) (b₀ : OInt r A ⧸ ptIdeal r A x₀ y₀)
    (b : OInt r A ⧸ ptIdeal r A x y)
    (hb₀ : IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀)) b₀)
    (hb : IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x y)) b) :
    ∃ c : ℤ_[r], (Algebra.trace ℤ_[r] (OInt r A ⧸ ptIdeal r A x y) b
        - Algebra.trace ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀) b₀) * y₀
      = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c) := by
  -- Step 1: Reduce traces to `ℤ_r` via `evBar`
  rw [trace_eq_evBar h, trace_eq_evBar h₀]
  obtain ⟨w₀, hw₀, hwc₀, hlim₀⟩ := exists_evBar_tubeValue h₀ b₀ hb₀
  obtain ⟨w₁, hw₁, hwc₁, hlim₁⟩ := exists_evBar_tubeValue h b hb
  set v₀ := evBar h₀ b₀
  set v₁ := evBar h b
  set s := x - x₀
  obtain ⟨c₂, hc₂⟩ := LogSeries.exists_half (r := r) h7

  -- Step 2: Relate `w₁` and `w₀` algebraically (`w₁ - w₀ = s * (c₂ * w₀ ^ 3 + s * δ₁)`)
  have hrdw : (r : ℤ_[r]) ∣ w₁ - w₀ := by
    set g1 := (r - 1) / 2 + 1
    have hpow_dvd : (r : ℤ_[r]) ∣ (x + (A : ℤ_[r])) ^ g1 - (x₀ + (A : ℤ_[r])) ^ g1 := by
      have hsub : (x + (A : ℤ_[r])) - (x₀ + (A : ℤ_[r])) = s := by simp only [s]; ring
      exact (hsub.symm ▸ hx).trans (sub_dvd_pow_sub_pow _ _ _)
    have hdvd1 : (r : ℤ_[r]) ∣ (w₁ - w₀) * (x₀ + (A : ℤ_[r])) ^ g1 := by
      have heq : (w₁ - w₀) * (x₀ + (A : ℤ_[r])) ^ g1
          = (w₁ * (x + (A : ℤ_[r])) ^ g1 - y)
            - (w₀ * (x₀ + (A : ℤ_[r])) ^ g1 - y₀)
            + (y - y₀)
            - w₁ * ((x + (A : ℤ_[r])) ^ g1 - (x₀ + (A : ℤ_[r])) ^ g1) := by ring
      rw [heq]
      exact dvd_sub (dvd_add (dvd_sub hwc₁ hwc₀) hy) (hpow_dvd.mul_left w₁)
    have hcancel : (w₁ - w₀) * (x₀ + (A : ℤ_[r])) ^ g1 * w₀ ^ (2 * g1) = w₁ - w₀ := by
      have hunit_pow : (w₀ ^ 2 * (x₀ + (A : ℤ_[r]))) ^ g1 = 1 := by rw [hw₀, one_pow]
      calc (w₁ - w₀) * (x₀ + (A : ℤ_[r])) ^ g1 * w₀ ^ (2 * g1)
          = (w₁ - w₀) * ((w₀ ^ 2) ^ g1 * (x₀ + (A : ℤ_[r])) ^ g1) := by rw [pow_mul]; ring
        _ = (w₁ - w₀) * (w₀ ^ 2 * (x₀ + (A : ℤ_[r]))) ^ g1 := by rw [mul_pow]
        _ = w₁ - w₀ := by rw [hunit_pow, mul_one]
    rw [← hcancel]
    exact hdvd1.mul_right _
  have hu2 : IsUnit (2 : ℤ_[r]) :=
    ⟨⟨2, -c₂, by linear_combination -hc₂, by linear_combination -hc₂⟩, rfl⟩
  have huw₀ : IsUnit w₀ :=
    ⟨⟨w₀, w₀ * (x₀ + (A : ℤ_[r])), by linear_combination hw₀, by linear_combination hw₀⟩, rfl⟩
  have hux₀ : IsUnit (x₀ + (A : ℤ_[r])) :=
    ⟨⟨x₀ + (A : ℤ_[r]), w₀ ^ 2, by linear_combination hw₀, by linear_combination hw₀⟩, rfl⟩
  have hu_sum : IsUnit (w₁ + w₀) :=
    LogUnique.isUnit_of_dvd_sub (hu2.mul huw₀) (by
      show (r : ℤ_[r]) ∣ (w₁ + w₀) - 2 * w₀
      convert hrdw using 1
      ring)
  have hu_denom : IsUnit ((w₁ + w₀) * (x₀ + (A : ℤ_[r]))) := hu_sum.mul hux₀
  obtain ⟨uw, huw⟩ := hu_denom.exists_right_inv
  set δ : ℤ_[r] := -w₁ ^ 2 * uw
  have hdw_rel : (w₁ - w₀) * ((w₁ + w₀) * (x₀ + (A : ℤ_[r]))) = -s * w₁ ^ 2 := by
    have hsx : x + (A : ℤ_[r]) = (x₀ + (A : ℤ_[r])) + s := by simp only [s]; ring
    linear_combination hw₁ - hw₀ - w₁ ^ 2 * hsx
  have hdw : w₁ - w₀ = s * δ := by
    simp only [δ]
    linear_combination -(w₁ - w₀) * huw + uw * hdw_rel
  have h2δ : 2 * δ + w₀ ^ 3 = -s * δ * (2 * w₁ + w₀) * uw := by
    have hmul : (2 * δ + w₀ ^ 3) * ((w₁ + w₀) * (x₀ + (A : ℤ_[r])))
        = -(w₁ - w₀) * (2 * w₁ + w₀) := by
      simp only [δ]
      linear_combination (-2 * w₁ ^ 2) * huw + w₀ * (w₁ + w₀) * hw₀
    linear_combination -(2 * δ + w₀ ^ 3) * huw + uw * hmul - (2 * w₁ + w₀) * uw * hdw
  set δ₁ : ℤ_[r] := c₂ * δ * (2 * w₁ + w₀) * uw
  have hδ_eq : δ = c₂ * w₀ ^ 3 + s * δ₁ := by
    simp only [δ₁]
    linear_combination δ * hc₂ - c₂ * h2δ

  -- Step 3: Second-order Taylor expansion of `v₁ - v₀` in `ℤ_r`
  have hdF_res : ∀ n : ℕ, ∃ N : ℕ, ∀ j ≥ N,
      (r : ℤ_[r]) ^ n ∣ PowerSeries.coeff j (PowerSeries.derivative F) * w₀ ^ j := by
    intro n
    obtain ⟨N, hN⟩ := hFr n
    refine ⟨N, fun j hj => ?_⟩
    rw [PowerSeries.coeff_derivative]
    exact ((hN (j + 1) (by omega)).mul_right _).mul_right _
  obtain ⟨d₀, hd₀⟩ := exists_sum_lim
    (fun j => PowerSeries.coeff j (PowerSeries.derivative F) * w₀ ^ j) hdF_res
  let q₂ : ℕ → ℤ_[r] := fun k =>
    ∑ i ∈ range k, (∑ j ∈ range i, w₁ ^ j * w₀ ^ (i - 1 - j)) * w₀ ^ (k - 1 - i)
  have hE_res : ∀ n : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      (r : ℤ_[r]) ^ n ∣ PowerSeries.coeff k F * q₂ k := by
    intro n
    obtain ⟨N, hN⟩ := hFr n
    exact ⟨N, fun k hk => (hN k hk).mul_right _⟩
  obtain ⟨E, hE⟩ := exists_sum_lim (fun k => PowerSeries.coeff k F * q₂ k) hE_res
  have hv_taylor : v₁ - v₀ = (w₁ - w₀) * d₀ + (w₁ - w₀) ^ 2 * E := by
    refine sub_eq_zero.mp (InvPow.padic_haus _ fun n => ?_)
    obtain ⟨N₁, hN₁⟩ := hlim₁ n
    obtain ⟨N₀, hN₀⟩ := hlim₀ n
    obtain ⟨Nd, hNd⟩ := hd₀ n
    obtain ⟨NE, hNE⟩ := hE n
    set M := max (max N₁ N₀) (max Nd NE)
    have hM₁ : N₁ ≤ M + 1 := by
      have : N₁ ≤ M := le_trans (le_max_left N₁ N₀) (le_max_left _ _)
      omega
    have hM₀ : N₀ ≤ M + 1 := by
      have : N₀ ≤ M := le_trans (le_max_right N₁ N₀) (le_max_left _ _)
      omega
    have hMd : Nd ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hME : NE ≤ M + 1 := by
      have : NE ≤ M := le_trans (le_max_right Nd NE) (le_max_right _ _)
      omega
    have hpart := sum_taylor_partial F w₁ w₀ M
    have herr : (v₁ - v₀) - ((w₁ - w₀) * d₀ + (w₁ - w₀) ^ 2 * E)
        = (v₁ - ∑ k ∈ range (M + 1), PowerSeries.coeff k F * w₁ ^ k)
          - (v₀ - ∑ k ∈ range (M + 1), PowerSeries.coeff k F * w₀ ^ k)
          - (w₁ - w₀) * (d₀ - ∑ j ∈ range M, PowerSeries.coeff j (PowerSeries.derivative F) * w₀ ^ j)
          - (w₁ - w₀) ^ 2 * (E - ∑ k ∈ range (M + 1), PowerSeries.coeff k F * q₂ k) := by
      simp only [q₂]
      linear_combination hpart
    rw [herr]
    exact dvd_sub (dvd_sub (dvd_sub (hN₁ (M + 1) hM₁) (hN₀ (M + 1) hM₀))
      ((hNd M hMd).mul_left _)) ((hNE (M + 1) hME).mul_left _)

  -- Step 4: Identify `d₀` via `IsTubePrimitive r A m F` and `s₀ * w₀ ^ r * y₀ = 1`
  obtain ⟨-, S, hS0, hSQ, hF'⟩ := hF
  have hS_eq := tubeS_eq_subst h7 A c₂ hc₂ S hS0 hSQ
  have hSr : Restricted r S := by
    intro n
    refine ⟨2 * r * n + 1, fun k hk => ?_⟩
    rw [hS_eq]
    exact (pow_dvd_pow _ (Nat.le_succ n)).trans (LogSeries.coeff_subst_dvd h7 A _ n k (by omega))
  obtain ⟨s₀, hs₀⟩ := exists_sum_lim (fun k => PowerSeries.coeff k S * w₀ ^ k)
    (fun n => by
      obtain ⟨N, hN⟩ := hSr n
      exact ⟨N, fun k hk => (hN k hk).mul_right _⟩)
  have hs₀_mod : (r : ℤ_[r]) ∣ s₀ - 1 := by
    have hS_mod : ∀ k : ℕ, 1 ≤ k → (r : ℤ_[r]) ∣ PowerSeries.coeff k S := by
      intro k hk
      rw [hS_eq, LogSeries.subst_decomp A _ 1, LogSeries.aeval_trunc_two, map_add, map_add,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => by omega, zero_add,
        PowerSeries.coeff_C_mul]
      have hd1 : (r : ℤ_[r]) ∣ PowerSeries.coeff k (LogSeries.tubeH r A) := by
        simpa using LogSeries.tubeH_dv h7 A k
      have hd2 : (r : ℤ_[r]) ^ 2 ∣ PowerSeries.coeff k (LogSeries.tubeH r A ^ 2
          * PowerSeries.subst (LogSeries.tubeH r A)
              (PowerSeries.mk fun i => PowerSeries.coeff (i + (1 + 1))
                (PowerSeries.binomialSeries ℤ_[r] c₂))) := by
        simpa using LogSeries.dv_mul (LogSeries.dv_pow (LogSeries.tubeH_dv h7 A) 2)
          (LogSeries.dv_zero (PowerSeries.subst (LogSeries.tubeH r A)
            (PowerSeries.mk fun i => PowerSeries.coeff (i + (1 + 1))
              (PowerSeries.binomialSeries ℤ_[r] c₂)))) k
      exact dvd_add (hd1.mul_left _) ((dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hd2)
    obtain ⟨N, hN⟩ := hs₀ 1
    set K := max N 1 - 1
    have hKN : N ≤ K + 1 := by omega
    have h1 := hN (K + 1) hKN
    rw [pow_one, Finset.sum_range_succ', PowerSeries.coeff_zero_eq_constantCoeff, hS0, pow_zero,
      mul_one] at h1
    have htail : (r : ℤ_[r]) ∣ ∑ k ∈ range K, PowerSeries.coeff (k + 1) S * w₀ ^ (k + 1) :=
      Finset.dvd_sum fun k _ => (hS_mod (k + 1) (by omega)).mul_right _
    have heq : s₀ - 1 = (s₀ - (∑ k ∈ range K, PowerSeries.coeff (k + 1) S * w₀ ^ (k + 1) + 1))
        + ∑ k ∈ range K, PowerSeries.coeff (k + 1) S * w₀ ^ (k + 1) := by ring
    rw [heq]
    exact dvd_add h1 htail

  -- Evaluate `tubeQ` and `F'` at `w₀` via Cauchy products
  have hP_eq : (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2)
      = PowerSeries.C 1 - PowerSeries.C (A : ℤ_[r]) * PowerSeries.X ^ 2 := by
    rw [map_one, LogSeries.intCast_eq_C]
  have hPr : Restricted r (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) := by
    rw [hP_eq]
    exact restricted_sub (restricted_C 1)
      (restricted_mul (restricted_C _) (restricted_pow restricted_X 2))
  have hP_lim : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N, (r : ℤ_[r]) ^ n ∣
      (1 - (A : ℤ_[r]) * w₀ ^ 2) - ∑ k ∈ range N',
        PowerSeries.coeff k (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) * w₀ ^ k := by
    rw [hP_eq]
    exact series_lim_sub (series_lim_C 1 w₀)
      (series_lim_mul (restricted_C _) (restricted_pow restricted_X 2)
        (series_lim_C (A : ℤ_[r]) w₀) (series_lim_pow restricted_X (series_lim_X w₀) 2))
  have hQ_eq : tubeQ r A = (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) ^ r
      + PowerSeries.C (A : ℤ_[r]) * PowerSeries.X ^ (2 * r) := by
    unfold tubeQ
    rw [← LogSeries.intCast_eq_C]
  have hQr : Restricted r (tubeQ r A) := by
    rw [hQ_eq]
    exact restricted_add (restricted_pow hPr r)
      (restricted_mul (restricted_C _) (restricted_pow restricted_X (2 * r)))
  have hQ_lim : ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N, (r : ℤ_[r]) ^ n ∣
      ((1 - (A : ℤ_[r]) * w₀ ^ 2) ^ r + (A : ℤ_[r]) * w₀ ^ (2 * r))
        - ∑ k ∈ range N', PowerSeries.coeff k (tubeQ r A) * w₀ ^ k := by
    rw [hQ_eq]
    exact series_lim_add (series_lim_pow hPr hP_lim r)
      (series_lim_mul (restricted_C _) (restricted_pow restricted_X (2 * r))
        (series_lim_C (A : ℤ_[r]) w₀) (series_lim_pow restricted_X (series_lim_X w₀) (2 * r)))
  have hs₀_Q : s₀ ^ 2 * ((1 - (A : ℤ_[r]) * w₀ ^ 2) ^ r + (A : ℤ_[r]) * w₀ ^ (2 * r)) = 1 := by
    have hlim_lhs := series_lim_mul (restricted_pow hSr 2) hQr (series_lim_pow hSr hs₀ 2) hQ_lim
    rw [hSQ, ← map_one PowerSeries.C] at hlim_lhs
    exact sum_lim_unique hlim_lhs (series_lim_C 1 w₀)
  have h1Aw₀ : 1 - (A : ℤ_[r]) * w₀ ^ 2 = w₀ ^ 2 * x₀ := by linear_combination -hw₀
  have hs₀_wy_sq : (s₀ * w₀ ^ r * y₀) ^ 2 = 1 := by
    have hQ_val : (1 - (A : ℤ_[r]) * w₀ ^ 2) ^ r + (A : ℤ_[r]) * w₀ ^ (2 * r)
        = (w₀ ^ r * y₀) ^ 2 := by
      rw [h1Aw₀, mul_pow, ← pow_mul,
        show (A : ℤ_[r]) * w₀ ^ (2 * r) = w₀ ^ (2 * r) * (A : ℤ_[r]) by ring, ← mul_add, ← h₀]
      ring
    rw [hQ_val] at hs₀_Q
    linear_combination hs₀_Q
  have hwy_mod : (r : ℤ_[r]) ∣ w₀ ^ r * y₀ - 1 := by
    obtain ⟨t, ht⟩ := (Fact.out : Odd r)
    have hpow1 : w₀ ^ (r + 1) * (x₀ + (A : ℤ_[r])) ^ ((r - 1) / 2 + 1) = 1 := by
      rw [show r + 1 = 2 * ((r - 1) / 2 + 1) by omega, pow_mul, ← mul_pow, hw₀, one_pow]
    rw [pow_succ] at hpow1
    have heq : w₀ ^ r * y₀ - 1
        = -(w₀ ^ r * (w₀ * (x₀ + (A : ℤ_[r])) ^ ((r - 1) / 2 + 1) - y₀)) := by
      linear_combination hpow1
    rw [heq]
    exact dvd_neg.mpr (hwc₀.mul_left _)
  have hs₀_wy_eq : s₀ * w₀ ^ r * y₀ = 1 := by
    set z := s₀ * w₀ ^ r * y₀
    have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hs₀_wy_sq
    rcases mul_eq_zero.mp hfac with hz1 | hz2
    · exact sub_eq_zero.mp hz1
    · exfalso
      have hz_mod : (r : ℤ_[r]) ∣ z - 1 := by
        have heq : z - 1 = (s₀ - 1) * (w₀ ^ r * y₀) + (w₀ ^ r * y₀ - 1) := by
          simp only [z]; ring
        rw [heq]
        exact dvd_add (hs₀_mod.mul_right _) hwy_mod
      have hdvd2 : (r : ℤ_[r]) ∣ (-2 : ℤ_[r]) := by
        have hzm1 : z - 1 = -2 := by linear_combination hz2
        rwa [hzm1] at hz_mod
      have hdvd1 : (r : ℤ_[r]) ∣ (1 : ℤ_[r]) := by
        have h1 : (-2 : ℤ_[r]) * c₂ = 1 := by linear_combination -hc₂
        rw [← h1]
        exact hdvd2.mul_right c₂
      exact not_padic_dvd_one hdvd1

  -- Evaluate `d₀` from `hF'`
  have hd₀_eq : d₀ = -2 * (1 - (A : ℤ_[r]) * w₀ ^ 2) ^ (m - 1)
      * w₀ ^ (r - 1 - 2 * m) * s₀ := by
    have hm2 : (-2 : PowerSeries ℤ_[r]) = PowerSeries.C (-2 : ℤ_[r]) := by
      rw [map_neg, map_ofNat]
    have hlim_rhs := series_lim_mul
      (restricted_mul (restricted_mul (restricted_C (-2)) (restricted_pow hPr (m - 1)))
        (restricted_pow restricted_X (r - 1 - 2 * m)))
      hSr
      (series_lim_mul (restricted_mul (restricted_C (-2)) (restricted_pow hPr (m - 1)))
        (restricted_pow restricted_X (r - 1 - 2 * m))
        (series_lim_mul (restricted_C (-2)) (restricted_pow hPr (m - 1))
          (series_lim_C (-2 : ℤ_[r]) w₀) (series_lim_pow hPr hP_lim (m - 1)))
        (series_lim_pow restricted_X (series_lim_X w₀) (r - 1 - 2 * m)))
      hs₀
    rw [← hm2, ← hF'] at hlim_rhs
    exact sum_lim_unique hd₀ hlim_rhs

  -- Step 5: Assemble `(v₁ - v₀) * y₀ = s * (x₀ ^ (m - 1) + s * c)`
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  have hd₀_simp : d₀ = -2 * x₀ ^ (m - 1) * w₀ ^ (r - 3) * s₀ := by
    rw [hd₀_eq, h1Aw₀, mul_pow, ← pow_mul]
    have hw_exp : w₀ ^ (2 * (m - 1)) * w₀ ^ (r - 1 - 2 * m) = w₀ ^ (r - 3) := by
      rw [← pow_add]
      congr 1
      omega
    calc -2 * (w₀ ^ (2 * (m - 1)) * x₀ ^ (m - 1)) * w₀ ^ (r - 1 - 2 * m) * s₀
        = -2 * x₀ ^ (m - 1) * (w₀ ^ (2 * (m - 1)) * w₀ ^ (r - 1 - 2 * m)) * s₀ := by ring
      _ = -2 * x₀ ^ (m - 1) * w₀ ^ (r - 3) * s₀ := by rw [hw_exp]
  have hw3 : w₀ ^ 3 * w₀ ^ (r - 3) = w₀ ^ r := by
    rw [← pow_add, show 3 + (r - 3) = r by omega]
  have hmain_term : c₂ * w₀ ^ 3 * d₀ * y₀ = x₀ ^ (m - 1) := by
    rw [hd₀_simp]
    calc c₂ * w₀ ^ 3 * (-2 * x₀ ^ (m - 1) * w₀ ^ (r - 3) * s₀) * y₀
        = (-2 * c₂) * x₀ ^ (m - 1) * (s₀ * (w₀ ^ 3 * w₀ ^ (r - 3)) * y₀) := by ring
      _ = (-2 * c₂) * x₀ ^ (m - 1) * (s₀ * w₀ ^ r * y₀) := by rw [hw3]
      _ = (-2 * c₂) * x₀ ^ (m - 1) * 1 := by rw [hs₀_wy_eq]
      _ = x₀ ^ (m - 1) := by linear_combination -x₀ ^ (m - 1) * hc₂
  refine ⟨δ₁ * d₀ * y₀ + δ ^ 2 * E * y₀, ?_⟩
  rw [hv_taylor, hdw]
  calc (s * δ * d₀ + (s * δ) ^ 2 * E) * y₀
      = s * ((c₂ * w₀ ^ 3 + s * δ₁) * d₀ * y₀ + s * (δ ^ 2 * E * y₀)) := by
          rw [hδ_eq]; ring
    _ = s * (c₂ * w₀ ^ 3 * d₀ * y₀ + s * (δ₁ * d₀ * y₀ + δ ^ 2 * E * y₀)) := by ring
    _ = s * (x₀ ^ (m - 1) + s * (δ₁ * d₀ * y₀ + δ ^ 2 * E * y₀)) := by rw [hmain_term]

end Construct

end

end GenFermat.Bridge
