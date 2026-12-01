/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogPoints
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-!
# Every `1 + r ^ 2 f` in `ℤ_r[√A]` has an inverse `r`-th root

Proves `InvPowUnr r A` (defined in `GenFermat/FiveFiveLogPoints.lean`) for every odd prime `r` and
every integer `A`, and with it the statement `LOGe1_points` of the bridge specification from the
single remaining hypothesis `PointCong r A`.

The proof is Newton's iteration made `r`-adic, with no Hensel lemma and no
series: if `v ^ r w = 1 + r ^ (k + 2) g` then `v' = v (1 - r ^ (k + 1) g)` has
`v' ^ r w ∈ 1 + r ^ (k + 3) U` and `v' ≡ v (mod r ^ (k + 1))`, because
`(1 + r ^ m y) ^ r ≡ 1 + r ^ (m + 1) y (mod r ^ (m + 2))` for `m ≥ 1`, `r ≥ 3` prime. The limit
exists and is a root because `U` has a finite `ℤ_r`-basis (`AdjoinRoot.powerBasis'`) and `ℤ_r`
is `r`-adically complete and Hausdorff (Mathlib's `IsAdicComplete` instance), coordinate by
coordinate. The hypothesis `legendreSym r A = -1` of `InvPowUnr` is not used: the statement
holds for every `A`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Polynomial IsLocalRing

namespace InvPow

variable {r : ℕ} [hr : Fact r.Prime]

theorem mem_pow_smul_top_iff (n : ℕ) (x : ℤ_[r]) :
    x ∈ ((maximalIdeal ℤ_[r]) ^ n • ⊤ : Submodule ℤ_[r] ℤ_[r]) ↔ (r : ℤ_[r]) ^ n ∣ x := by
  rw [smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

theorem padic_haus (x : ℤ_[r]) (h : ∀ n, (r : ℤ_[r]) ^ n ∣ x) : x = 0 := by
  refine IsHausdorff.haus (I := maximalIdeal ℤ_[r]) inferInstance x fun n => ?_
  rw [SModEq.sub_mem, sub_zero, mem_pow_smul_top_iff]
  exact h n

theorem padic_lim (a : ℕ → ℤ_[r]) (ha : ∀ n, (r : ℤ_[r]) ^ n ∣ a (n + 1) - a n) :
    ∃ L, ∀ n, (r : ℤ_[r]) ^ n ∣ a n - L := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → (r : ℤ_[r]) ^ m ∣ a m - a n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : a m - a (n + 1) = (a m - a n) - (a (n + 1) - a n) := by ring
      rw [this]
      exact dvd_sub ih ((pow_dvd_pow _ hmn).trans (ha n))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal ℤ_[r]) inferInstance (f := a)
    (fun {m n} hmn => by rw [SModEq.sub_mem, mem_pow_smul_top_iff]; exact hmono hmn)
  exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, mem_pow_smul_top_iff] at this⟩

variable {M : Type*} [CommRing M] [Algebra ℤ_[r] M] {ι : Type*} [Fintype ι]

theorem natCast_pow_mul (n : ℕ) (c : M) :
    (r : M) ^ n * c = ((r : ℤ_[r]) ^ n) • c := by
  rw [Algebra.smul_def, map_pow, map_natCast]

omit [Fintype ι] in
theorem basis_haus (b : Module.Basis ι ℤ_[r] M) (x : M) (h : ∀ n, (r : M) ^ n ∣ x) : x = 0 := by
  refine b.ext_elem fun i => ?_
  rw [map_zero, Finsupp.zero_apply]
  refine padic_haus _ fun n => ?_
  obtain ⟨c, hc⟩ := h n
  rw [hc, natCast_pow_mul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

theorem basis_lim (b : Module.Basis ι ℤ_[r] M) (u : ℕ → M)
    (hu : ∀ n, (r : M) ^ n ∣ u (n + 1) - u n) : ∃ L, ∀ n, (r : M) ^ n ∣ u n - L := by
  have hc : ∀ i n, (r : ℤ_[r]) ^ n ∣ b.repr (u (n + 1)) i - b.repr (u n) i := by
    intro i n
    obtain ⟨c, hc⟩ := hu n
    rw [← Finsupp.sub_apply, ← map_sub, hc, natCast_pow_mul, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
    exact dvd_mul_right _ _
  choose L hL using fun i => padic_lim (fun n => b.repr (u n) i) (hc i)
  choose d hd using hL
  refine ⟨∑ i, L i • b i, fun n => ⟨∑ i, d i n • b i, ?_⟩⟩
  conv_lhs => rw [← b.sum_repr (u n)]
  rw [← Finset.sum_sub_distrib, natCast_pow_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul, hd i n, smul_smul]

/-- `(1 + p ^ m y) ^ p = 1 + p ^ (m + 1) y + p ^ (m + 2) c` for a prime `p ≥ 3`, `m ≥ 1`. -/
theorem one_add_pow_prime {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) (y : R) :
    ∃ c : R, (1 + (p : R) ^ m * y) ^ p = 1 + (p : R) ^ (m + 1) * y + (p : R) ^ (m + 2) * c := by
  set x := (p : R) ^ m * y with hx
  have hsplit : (1 + x) ^ p = (∑ j ∈ Finset.range (p - 1), x ^ (j + 2) * (p.choose (j + 2) : R))
      + x * p + 1 := by
    rw [add_comm, add_pow]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rw [hq, show q + 2 - 1 = q + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ]
    rw [Finset.sum_range_succ]
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add,
      Nat.choose_one_right]
    ring
  have hdvd : (p : R) ^ (m + 2) ∣ ∑ j ∈ Finset.range (p - 1), x ^ (j + 2) * (p.choose (j + 2) : R) := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hx, mul_pow, ← pow_mul]
    rcases Nat.lt_or_ge (j + 2) p with hlt | hge
    · obtain ⟨t, ht⟩ := hp.dvd_choose_self (by omega : j + 2 ≠ 0) hlt
      rw [ht, Nat.cast_mul]
      have h1 : (p : R) ^ (m + 2) ∣ (p : R) ^ (m * (j + 2) + 1) := pow_dvd_pow _ (by nlinarith)
      exact h1.trans ⟨y ^ (j + 2) * t, by ring⟩
    · have : (p : R) ^ (m + 2) ∣ (p : R) ^ (m * (j + 2)) := pow_dvd_pow _ (by nlinarith)
      exact (this.mul_right _).mul_right _
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c, ?_⟩
  rw [hsplit, hc, hx]
  ring

/-- **Newton's iteration, `r`-adically.** In a commutative `ℤ_r`-algebra with a finite basis,
for a prime `r ≥ 3`, every `1 + r ^ 2 f` has an inverse `r`-th root. -/
theorem invPow_of_basis (hr3 : 3 ≤ r) (b : Module.Basis ι ℤ_[r] M) (f : M) :
    ∃ v : M, v ^ r * (1 + (r : M) ^ 2 * f) = 1 := by
  set w := 1 + (r : M) ^ 2 * f with hw
  have step : ∀ (k : ℕ) (v : M), (∃ g, v ^ r * w = 1 + (r : M) ^ (k + 2) * g) →
      ∃ v' : M, (∃ g', v' ^ r * w = 1 + (r : M) ^ (k + 1 + 2) * g') ∧
        (r : M) ^ (k + 1) ∣ v' - v := by
    rintro k v ⟨g, hg⟩
    obtain ⟨c, hc⟩ := one_add_pow_prime (R := M) hr.out hr3 (by omega : 1 ≤ k + 1) (-g)
    refine ⟨v * (1 + (r : M) ^ (k + 1) * (-g)),
      ⟨c - (r : M) ^ (k + 1) * g ^ 2 + (r : M) ^ (k + 2) * g * c, ?_⟩, ?_⟩
    · rw [mul_pow, mul_right_comm, hg, hc]; ring
    · exact ⟨-(v * g), by ring⟩
  choose! F hF hFd using step
  let s : ℕ → M := fun n => Nat.rec 1 (fun k v => F k v) n
  have hs0 : s 0 = 1 := rfl
  have hsS : ∀ k, s (k + 1) = F k (s k) := fun _ => rfl
  have hP : ∀ k, ∃ g, s k ^ r * w = 1 + (r : M) ^ (k + 2) * g := by
    intro k
    induction k with
    | zero => exact ⟨f, by rw [hs0, one_pow, one_mul]⟩
    | succ k ih => rw [hsS]; exact hF k _ ih
  obtain ⟨L, hL⟩ := basis_lim b s fun n =>
    (pow_dvd_pow _ (Nat.le_succ n)).trans (by rw [hsS]; exact hFd n _ (hP n))
  refine ⟨L, ?_⟩
  rw [← sub_eq_zero]
  refine basis_haus b _ fun n => ?_
  obtain ⟨g, hg⟩ := hP n
  have h1 : (r : M) ^ n ∣ L ^ r - s n ^ r :=
    ((dvd_sub_comm.mp (hL n))).trans (sub_dvd_pow_sub_pow _ _ _)
  have h2 : L ^ r * w - 1 = (L ^ r - s n ^ r) * w + (r : M) ^ (n + 2) * g := by
    linear_combination hg
  rw [h2]
  exact dvd_add (h1.mul_right _) ((pow_dvd_pow _ (by omega)).mul_right _)

end InvPow

open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag GenFermat.OddHyperelliptic

section

variable (r : ℕ) [Fact r.Prime]

/-- **`InvPowUnr` proved.** For every prime `r` and every integer `A`: if `A` is not a
square modulo `r`, every element `1 + r ^ 2 f` of `ℤ_r[X] / (X ^ 2 - A)` has an inverse that is
an `r`-th power. (For `r = 2` the hypothesis never holds; for odd `r` it is not used.) -/
theorem invPowUnr (A : ℤ) : InvPowUnr r A := by
  intro hA f
  rcases (Fact.out : r.Prime).eq_two_or_odd' with h2 | hodd
  · subst h2
    refine absurd hA ?_
    rw [legendreSym.eq_neg_one_iff, not_not]
    generalize (A : ZMod 2) = x
    fin_cases x
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · have hr3 : 3 ≤ r := by
      have h2 := (Fact.out : r.Prime).two_le
      obtain ⟨k, hk⟩ := hodd
      omega
    exact InvPow.invPow_of_basis hr3
      (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (A : ℤ_[r]) two_ne_zero)).basis f

end

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **LOG-e1 from `PointCong` alone.** The statement of `LOGe1_points` in
the bridge specification, word for word, with the one hypothesis `PointCong r A` added after
its own (the hypothesis `InvPowUnr r A` of `LOGe1_points_of_invPow_point` is discharged by
`invPowUnr`). -/
theorem LOGe1_points_of_point (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth (Kl r) r (A : Kl r)] (k : ℕ) (px py : Fin k → ℤ_[r]) (n : Fin k → ℤ)
    (hc : ∀ i, py i ^ 2 = px i ^ r + (A : ℤ_[r])) (hu : ∀ i, IsUnit (py i))
    (h : ∑ i, (n i : ZMod r) * Omega1 r (A : ZMod r) (gammaA r A)
        (fun m => PadicInt.toZMod (px i) ^ m * ((m : ZMod r) * PadicInt.toZMod (py i))⁻¹) = 0)
    (hP : PointCong r A) :
    ∑ i, n i • J.descent (ofPoint (ℓ := r) (A := (A : Kl r))
      (algebraMap ℚ_[r] (Kl r) (px i)) (algebraMap ℚ_[r] (Kl r) (py i))) = 0 :=
  LOGe1_points_of_invPow_point h7 A hA k px py n hc hu h (invPowUnr r A) hP

end GenFermat.Bridge
