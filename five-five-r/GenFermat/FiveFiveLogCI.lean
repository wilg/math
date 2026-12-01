/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstruct
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic

/-!
# LOG-i: existence and uniqueness of `F(w)` on tube algebras

Proves `GenFermat.Bridge.LOGi_value_proved`, matching the statement `LOGi_value` of
the logarithm specification word for word without extra hypotheses.

In any commutative `ℤ_r`-algebra `B` that is finite and free as a `ℤ_r`-module
and receives `𝒪 = OInt r A` with `u₀ = e(x + A)` a unit (`r ≥ 7` prime):
1. `w₀ = e(y) · u₀⁻¹ ^ (g + 1)` satisfies `w₀ · u₀ ^ (g + 1) = e(y)` and
   `w₀ ^ 2 · u₀ ≡ 1 (mod r)` by `y ^ 2 = x ^ r + A`, the binomial congruence modulo `r`, and
   Fermat's little theorem `A ^ r ≡ A (mod r)`.
2. `r`-adic Newton iteration (`w' = w (1 - 2⁻¹ (w ^ 2 u₀ - 1))`) converges coordinate by coordinate
   along `Module.Free.chooseBasis ℤ_[r] B` (`InvPow.basis_lim` / `InvPow.basis_haus`) to a unique
   `w : B` with `w ^ 2 · u₀ = 1` and `w · u₀ ^ (g + 1) ≡ e(y) (mod r)`.
3. Because `F` is a restricted power series (`Restricted r F`), a monotone subsequence of partial
   sums `∑_{k < M_n} F_k w ^ k` converges `r`-adically to a unique `b = F(w) : B`.
-/

@[expose] public section

namespace GenFermat.Bridge

namespace LogCI

theorem add_pow_prime_sub {R : Type*} [CommRing R] {r : ℕ} (hr : r.Prime) (a b : R) :
    (r : R) ∣ (a + b) ^ r - (a ^ r + b ^ r) := by
  have hr2 := hr.two_le
  obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hsplit : (a + b) ^ r - (a ^ r + b ^ r) =
      ∑ k ∈ Finset.range q, a ^ (k + 1) * b ^ (r - (k + 1)) * (r.choose (k + 1) : R) := by
    rw [add_pow, hq, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.choose_zero_right]
    ring
  rw [hsplit]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  obtain ⟨t, ht⟩ := hr.dvd_choose_self (by omega : k + 1 ≠ 0) (by omega : k + 1 < r)
  exact ⟨a ^ (k + 1) * b ^ (r - (k + 1)) * t, by rw [ht, Nat.cast_mul]; ring⟩

theorem intCast_pow_sub_dvd {r : ℕ} [Fact r.Prime] (hodd : Odd r)
    {B : Type*} [CommRing B] [Algebra ℤ_[r] B] (A : ℤ) :
    (r : B) ∣ (A : B) ^ r - (A : B) := by
  have : Fact (Odd r) := ⟨hodd⟩
  have hd : (r : ℤ_[r]) ∣ (A : ℤ_[r]) ^ r - (A : ℤ_[r]) := by
    rw [padic_dvd_iff_toZMod, map_sub, map_pow, ZMod.pow_card, sub_self]
  simpa only [map_natCast, map_sub, map_pow, map_intCast] using map_dvd (algebraMap ℤ_[r] B) hd

theorem exists_tubeParam {r : ℕ} [Fact r.Prime] (h7 : 7 ≤ r) (A : ℤ)
    {B : Type*} [CommRing B] [Algebra ℤ_[r] B] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ_[r] B) (e : OInt r A →ₐ[ℤ_[r]] B)
    (hu : IsUnit (e (OInt.x r A + (A : OInt r A)))) (h2u : IsUnit (2 : B)) :
    ∃ w : B, w ^ 2 * e (OInt.x r A + (A : OInt r A)) = 1 ∧
      ∃ c : B, w * e (OInt.x r A + (A : OInt r A)) ^ ((r - 1) / 2 + 1) =
        e (OInt.y r A) + (r : B) * c := by
  set u₀ : B := e (OInt.x r A + (A : OInt r A))
  set xB : B := e (OInt.x r A)
  set yB : B := e (OInt.y r A)
  set g : ℕ := (r - 1) / 2
  obtain ⟨v₀, huv₀⟩ := hu.exists_right_inv
  have hv₀u : v₀ * u₀ = 1 := mul_comm u₀ v₀ ▸ huv₀
  obtain ⟨inv2, hinv2⟩ := h2u.exists_right_inv
  have hodd : Odd r := (Fact.out : r.Prime).odd_of_ne_two (by omega)
  have h2g : 2 * (g + 1) = r + 1 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hu₀_eq : u₀ = xB + (A : B) := by
    simp only [u₀, xB, map_add, map_intCast]
  have hy_o : OInt.y r A ^ 2 = OInt.x r A ^ r + (A : OInt r A) := by
    refine (OInt.y_sq r A).trans ?_
    rw [map_add (AdjoinRoot.of _), map_pow (AdjoinRoot.of _), ← OInt.x]
    rfl
  have hyB : yB ^ 2 = xB ^ r + (A : B) := by
    simpa only [yB, xB, map_pow, map_add, map_intCast] using congrArg e hy_o
  have hcong : ∃ d₀ : B, xB ^ r + (A : B) = u₀ ^ r + (r : B) * d₀ := by
    obtain ⟨d₁, hd₁⟩ := add_pow_prime_sub (Fact.out : r.Prime) xB (A : B)
    obtain ⟨d₂, hd₂⟩ := intCast_pow_sub_dvd hodd (B := B) A
    rw [← hu₀_eq] at hd₁
    exact ⟨-(d₁ + d₂), by linear_combination -hd₁ - hd₂⟩
  obtain ⟨d₀, hd₀⟩ := hcong
  set w₀ : B := yB * v₀ ^ (g + 1)
  have hw₀_lin : w₀ * u₀ ^ (g + 1) = yB := by
    simp only [w₀]
    rw [mul_assoc, ← mul_pow, hv₀u, one_pow, mul_one]
  have hw₀_sq : w₀ ^ 2 * u₀ = 1 + (r : B) ^ 1 * (d₀ * v₀ ^ r) := by
    have hv_pow : v₀ ^ (2 * (g + 1)) * u₀ = v₀ ^ r := by
      rw [h2g, pow_succ, mul_assoc, hv₀u, mul_one]
    have huv_r : u₀ ^ r * v₀ ^ r = 1 := by rw [← mul_pow, huv₀, one_pow]
    calc w₀ ^ 2 * u₀
        = yB ^ 2 * (v₀ ^ (2 * (g + 1)) * u₀) := by simp only [w₀]; ring
      _ = (u₀ ^ r + (r : B) * d₀) * v₀ ^ r := by rw [hyB, hd₀, hv_pow]
      _ = u₀ ^ r * v₀ ^ r + (r : B) ^ 1 * (d₀ * v₀ ^ r) := by ring
      _ = 1 + (r : B) ^ 1 * (d₀ * v₀ ^ r) := by rw [huv_r]
  have step : ∀ (k : ℕ) (v : B), (∃ gk : B, v ^ 2 * u₀ = 1 + (r : B) ^ (k + 1) * gk) →
      ∃ v' : B, (∃ gk' : B, v' ^ 2 * u₀ = 1 + (r : B) ^ (k + 1 + 1) * gk') ∧
        (r : B) ^ (k + 1) ∣ v' - v := by
    rintro k v ⟨gk, hgk⟩
    set z : B := (r : B) ^ (k + 1) * gk with hz_def
    refine ⟨v * (1 - inv2 * z),
      ⟨(r : B) ^ k * gk ^ 2 * (inv2 ^ 2 * (1 + z) - 1), ?_⟩,
      ⟨-(v * inv2 * gk), by simp only [hz_def]; ring⟩⟩
    have hquad : (1 + z) * (1 - inv2 * z) ^ 2 = 1 + z ^ 2 * (inv2 ^ 2 * (1 + z) - 1) := by
      linear_combination (-z * (1 + z)) * hinv2
    have hz_sq : z ^ 2 = (r : B) ^ (k + 1 + 1) * ((r : B) ^ k * gk ^ 2) := by
      rw [hz_def, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      congr 2
      omega
    calc (v * (1 - inv2 * z)) ^ 2 * u₀
        = (v ^ 2 * u₀) * (1 - inv2 * z) ^ 2 := by ring
      _ = (1 + z) * (1 - inv2 * z) ^ 2 := by rw [hgk]
      _ = 1 + z ^ 2 * (inv2 ^ 2 * (1 + z) - 1) := hquad
      _ = 1 + (r : B) ^ (k + 1 + 1) * ((r : B) ^ k * gk ^ 2 * (inv2 ^ 2 * (1 + z) - 1)) := by
          rw [hz_sq]; ring
  choose! Fn hFn hFnd using step
  let s : ℕ → B := fun n => Nat.rec w₀ (fun k v => Fn k v) n
  have hs0 : s 0 = w₀ := rfl
  have hsS : ∀ k, s (k + 1) = Fn k (s k) := fun _ => rfl
  have hP : ∀ k, ∃ gk : B, s k ^ 2 * u₀ = 1 + (r : B) ^ (k + 1) * gk := by
    intro k
    induction k with
    | zero => exact ⟨d₀ * v₀ ^ r, by rw [hs0, hw₀_sq]⟩
    | succ k ih => rw [hsS]; exact hFn k _ ih
  obtain ⟨w, hw_lim⟩ := InvPow.basis_lim b s fun n =>
    (pow_dvd_pow _ (Nat.le_succ n)).trans (by rw [hsS]; exact hFnd n _ (hP n))
  have hw_sq : w ^ 2 * u₀ = 1 := by
    rw [← sub_eq_zero]
    refine InvPow.basis_haus b _ fun n => ?_
    obtain ⟨gk, hgk⟩ := hP n
    have h1 : (r : B) ^ n ∣ w ^ 2 - s n ^ 2 :=
      (dvd_sub_comm.mp (hw_lim n)).trans (sub_dvd_pow_sub_pow _ _ 2)
    have h2 : w ^ 2 * u₀ - 1 = (w ^ 2 - s n ^ 2) * u₀ + (r : B) ^ (n + 1) * gk := by
      linear_combination hgk
    rw [h2]
    exact dvd_add (h1.mul_right _) ((pow_dvd_pow _ (Nat.le_succ n)).mul_right _)
  have hw_mod : (r : B) ∣ w - w₀ := by
    have hd0 : (r : B) ^ 1 ∣ s 1 - w₀ := by
      have := hFnd 0 (s 0) (hP 0)
      rwa [← hsS 0, hs0] at this
    have hd1 : (r : B) ^ 1 ∣ s 1 - w := hw_lim 1
    have heq : w - w₀ = (s 1 - w₀) - (s 1 - w) := by ring
    rw [heq, ← pow_one (r : B)]
    exact dvd_sub hd0 hd1
  obtain ⟨c₀, hc₀⟩ := hw_mod
  refine ⟨w, hw_sq, ⟨c₀ * u₀ ^ (g + 1), ?_⟩⟩
  linear_combination hw₀_lin + hc₀ * u₀ ^ (g + 1)

theorem tubeParam_unique {r : ℕ} [Fact r.Prime] {B : Type*} [CommRing B] [Algebra ℤ_[r] B]
    {ι : Type*} (b : Module.Basis ι ℤ_[r] B)
    {u₀ yB : B} (hu : IsUnit u₀) (h2u : IsUnit (2 : B)) {m : ℕ}
    {w₁ w₂ : B} (hw₁ : w₁ ^ 2 * u₀ = 1) (hc₁ : ∃ c : B, w₁ * u₀ ^ m = yB + (r : B) * c)
    (hw₂ : w₂ ^ 2 * u₀ = 1) (hc₂ : ∃ c : B, w₂ * u₀ ^ m = yB + (r : B) * c) :
    w₁ = w₂ := by
  obtain ⟨v₀, huv₀⟩ := hu.exists_right_inv
  obtain ⟨inv2, hinv2⟩ := h2u.exists_right_inv
  obtain ⟨c₁, hc₁⟩ := hc₁
  obtain ⟨c₂, hc₂⟩ := hc₂
  have hvm : u₀ ^ m * v₀ ^ m = 1 := by rw [← mul_pow, huv₀, one_pow]
  set δ : B := (c₁ - c₂) * v₀ ^ m
  have hδ : w₁ - w₂ = (r : B) * δ := by
    linear_combination (hc₁ - hc₂) * v₀ ^ m - (w₁ - w₂) * hvm
  have hsq : (w₁ - w₂) * (w₁ + w₂) = 0 := by
    linear_combination (hw₁ - hw₂) * v₀ - (w₁ ^ 2 - w₂ ^ 2) * huv₀
  have hprod : (w₁ - w₂) * (2 * w₂) = -(r : B) * δ * (w₁ - w₂) := by
    linear_combination hsq - (w₁ - w₂) * hδ
  have h2w_inv : (2 * w₂) * (inv2 * (w₂ * u₀)) = 1 := by
    calc (2 * w₂) * (inv2 * (w₂ * u₀))
        = (2 * inv2) * (w₂ ^ 2 * u₀) := by ring
      _ = 1 := by rw [hinv2, hw₂, mul_one]
  set q : B := -δ * inv2 * (w₂ * u₀)
  have hrec : w₁ - w₂ = (r : B) * q * (w₁ - w₂) := by
    linear_combination hprod * (inv2 * (w₂ * u₀)) - (w₁ - w₂) * h2w_inv
  have hdvd : ∀ n : ℕ, (r : B) ^ n ∣ w₁ - w₂ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      exact ⟨q * z, by rw [pow_succ]; linear_combination hrec + (r : B) * q * hz⟩
  exact sub_eq_zero.mp (InvPow.basis_haus b (w₁ - w₂) hdvd)

theorem exists_series_lim {r : ℕ} [Fact r.Prime] (F : PowerSeries ℤ_[r]) (hF : Restricted r F)
    {B : Type*} [CommRing B] [Algebra ℤ_[r] B] {ι : Type*} [Fintype ι]
    (basisB : Module.Basis ι ℤ_[r] B) (w : B) :
    ∃ b : B, ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N, ∃ c : B,
      b - ∑ k ∈ Finset.range N', PowerSeries.coeff k F • w ^ k = (r : B) ^ n * c := by
  choose N₀ hN₀ using hF
  let S : ℕ → B := fun M => ∑ k ∈ Finset.range M, PowerSeries.coeff k F • w ^ k
  have htail : ∀ {n A B' : ℕ}, N₀ n ≤ A → A ≤ B' → (r : B) ^ n ∣ S B' - S A := by
    intro n A B' hNA hAB'
    induction B', hAB' using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hstep : S (k + 1) - S A = (S k - S A) + PowerSeries.coeff k F • w ^ k := by
        simp only [S, Finset.sum_range_succ]
        ring
      rw [hstep]
      obtain ⟨d, hd⟩ := hN₀ n k (le_trans hNA hk)
      have hterm : (r : B) ^ n ∣ PowerSeries.coeff k F • w ^ k := by
        rw [hd, mul_smul, ← InvPow.natCast_pow_mul]
        exact dvd_mul_right _ _
      exact dvd_add ih hterm
  let M : ℕ → ℕ := fun n => Nat.rec (N₀ 0) (fun k m => max m (N₀ (k + 1))) n
  have hM_ge : ∀ n, N₀ n ≤ M n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hM_mono : ∀ n, M n ≤ M (n + 1) := fun n => le_max_left _ _
  obtain ⟨b, hb⟩ := InvPow.basis_lim basisB (fun n => S (M n)) fun n =>
    htail (hM_ge n) (hM_mono n)
  refine ⟨b, fun n => ⟨M n, fun N' hN' => ?_⟩⟩
  have h1 : (r : B) ^ n ∣ S N' - S (M n) := htail (hM_ge n) hN'
  have h2 : (r : B) ^ n ∣ S (M n) - b := hb n
  have heq : b - S N' = -(S (M n) - b) - (S N' - S (M n)) := by ring
  rw [heq]
  exact dvd_sub (dvd_neg.mpr h2) h1

end LogCI

section Construct

variable {r : ℕ} [Fact r.Prime]

/-- **LOG-i, proved (`GenFermat.Bridge.LOGi_value` of the logarithm specification).**
In a finite free `ℤ_r`-algebra `B` receiving `𝒪` in which `x + A` is a unit, the value `F(w)` of
a restricted power series exists and is unique. -/
theorem LOGi_value_proved (h7 : 7 ≤ r) (A : ℤ) (F : PowerSeries ℤ_[r]) (hF : Restricted r F)
    (B : Type) [CommRing B] [Algebra ℤ_[r] B] [Module.Free ℤ_[r] B] [Module.Finite ℤ_[r] B]
    (e : OInt r A →ₐ[ℤ_[r]] B) (hu : IsUnit (e (OInt.x r A + (A : OInt r A)))) :
    ∃! b : B, IsTubeValue r A F e b := by
  let basisB := Module.Free.chooseBasis ℤ_[r] B
  have h2u : IsUnit (2 : B) := by
    have h2z : IsUnit ((2 : ℤ) : ℤ_[r]) :=
      LogUnique.isUnit_intCast (r := r) (k := 2) (by
        intro hd
        have := Int.le_of_dvd (by norm_num) hd
        omega)
    simpa only [Int.cast_ofNat, map_ofNat] using h2z.map (algebraMap ℤ_[r] B)
  obtain ⟨w, hw, hwc⟩ := LogCI.exists_tubeParam h7 A basisB e hu h2u
  obtain ⟨b, hb⟩ := LogCI.exists_series_lim F hF basisB w
  refine ⟨b, ⟨w, hw, hwc, hb⟩, ?_⟩
  rintro b' ⟨w', hw', hwc', hb'⟩
  have hw_eq : w' = w := LogCI.tubeParam_unique basisB hu h2u hw' hwc' hw hwc
  subst hw_eq
  rw [← sub_eq_zero]
  refine InvPow.basis_haus basisB (b' - b) fun n => ?_
  obtain ⟨N₁, hN₁⟩ := hb' n
  obtain ⟨N₂, hN₂⟩ := hb n
  obtain ⟨c₁, hc₁⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
  obtain ⟨c₂, hc₂⟩ := hN₂ (max N₁ N₂) (le_max_right _ _)
  exact ⟨c₁ - c₂, by linear_combination hc₁ - hc₂⟩

end Construct

end GenFermat.Bridge
