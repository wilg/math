/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.OddHyperellipticDescent
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# The leading coefficient of the norm to `K[y]` is an `ℓ`-th power (gap C01)

Scaffolding: textbook algebra. Every proof in this file is complete.

For the curve `y ^ 2 = x ^ ℓ + A` (`ℓ` odd) over a field `K`, the coordinate ring is free over
`K[y]` with basis `1, x, …, x ^ (ℓ - 1)`. Give `y` weight `ℓ` and `x` weight `2`. Write
`h = ∑ p_j(y) x ^ j`; the weights `ℓ deg p_j + 2 j` are distinct (`ℓ` odd), so one index
`j₀` attains the maximum `d`. In the matrix of multiplication by `h` every entry `(i, j)` has
weight at most `d + 2 j - 2 i`; hence every term of the determinant has degree at most `d` in `y`, and
the only term reaching `y ^ d` is the shift `i ↦ i + j₀`, with value `lc(p_j₀) ^ ℓ` and sign
`+1` (`ℓ` odd). So `N(h)` has degree `d` and leading coefficient `lc(p_j₀) ^ ℓ`.

## Definitions

* `WeightBound m q w`: every exponent `n` occurring in `q` satisfies `m * n ≤ w`.

## Results

* `leftMulMatrix_pow_basis`: the matrix of multiplication in a power basis with `g ^ ℓ` in the
  base.
* `leadingCoeff_det_mulMatrix`: the leading coefficient of the determinant of that matrix is an
  `ℓ`-th power (`ℓ` odd).
* `leadingCoeff_normY_eq_pow`: the norm statement; `GenFermat.Bridge.C01_normLeadingCoeffPow`: the
  same with the skeleton's statement and name.
* `deltaClass_span_singleton_eq_zero`: the descent class of a principal ideal prime to `(x)` is
  trivial, with no hypothesis on the norm.

Oddness of `ℓ` enters in `weight_inj` and `sign_addRight_of_even`; for even `ℓ` the statement
is false (`h = x`, `ℓ = 2`: the norm is `-(y ^ 2 - A)`, leading coefficient `-1`); see the
checks file.
-/

@[expose] public section

open Polynomial

namespace GenFermat.OddHyperelliptic

universe u

variable {K : Type u} [Field K]

/-- **Weight bound.** `WeightBound m q w`: every exponent `n` that occurs in `q` (non-zero
coefficient) satisfies `m * n ≤ w`. Read with `m = ℓ`: the variable `y` has weight `ℓ`, and
`q` has weighted degree at most `w`. The zero polynomial satisfies it for every `w`. -/
def WeightBound (m : ℕ) (q : K[X]) (w : ℤ) : Prop :=
  ∀ n, q.coeff n ≠ 0 → (m : ℤ) * n ≤ w

variable {m : ℕ}

/-- A weight bound may be raised. -/
theorem WeightBound.mono {q : K[X]} {w w' : ℤ} (h : WeightBound m q w) (hw : w ≤ w') :
    WeightBound m q w' :=
  fun n hn => (h n hn).trans hw

/-- The zero polynomial satisfies every weight bound. -/
theorem WeightBound_zero (w : ℤ) : WeightBound m (0 : K[X]) w :=
  fun n hn => absurd (coeff_zero n) hn

/-- The constant `1` has weight `0`. -/
theorem WeightBound_one : WeightBound m (1 : K[X]) 0 := by
  intro n hn
  rw [coeff_one] at hn
  split_ifs at hn with h
  · subst h; simp
  · exact absurd rfl hn

/-- Weights add under multiplication. -/
theorem WeightBound.mul {p q : K[X]} {w₁ w₂ : ℤ} (hp : WeightBound m p w₁)
    (hq : WeightBound m q w₂) :
    WeightBound m (p * q) (w₁ + w₂) := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.mem_antidiagonal] at hab
  have ha := hp a (left_ne_zero_of_mul hne)
  have hb := hq b (right_ne_zero_of_mul hne)
  subst hab
  push_cast
  linarith

/-- A sum of polynomials with a common weight bound satisfies it. -/
theorem WeightBound_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) {w : ℤ}
    (h : ∀ i ∈ s, WeightBound m (f i) w) : WeightBound m (∑ i ∈ s, f i) w := by
  intro n hn
  rw [finsetSum_coeff] at hn
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact h i hi n hne

/-- Weights add under finite products. -/
theorem WeightBound_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K[X])
    (w : ι → ℤ) (h : ∀ i ∈ s, WeightBound m (f i) (w i)) :
    WeightBound m (∏ i ∈ s, f i) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (WeightBound_one (K := K) (m := m))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A sign (an integer unit) does not change the weight. -/
theorem WeightBound_zsmul {q : K[X]} {w : ℤ} (u : ℤˣ) (h : WeightBound m q w) :
    WeightBound m (u • q) w := by
  intro n hn
  apply h n
  intro h0
  apply hn
  rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast, coeff_C_mul, h0, mul_zero]

/-- A degree bound is a weight bound. -/
theorem WeightBound_of_natDegree {p : K[X]} {w : ℤ} (h : (m : ℤ) * p.natDegree ≤ w) :
    WeightBound m p w := by
  intro n hn
  have := le_natDegree_of_ne_zero hn
  have : (n : ℤ) ≤ p.natDegree := by exact_mod_cast this
  nlinarith

/-- Above its weight bound a polynomial has zero coefficients. -/
theorem coeff_eq_zero_of_WeightBound {q : K[X]} {w : ℤ} (h : WeightBound m q w) {e : ℕ}
    (he : w < m * e) :
    q.coeff e = 0 := by
  by_contra hne
  have := h e hne
  linarith

/-- **The top coefficient of a product.** If `p`, `q` have weights at most `m * a`, `m * b`
(`m > 0`), the coefficient of `X ^ (a + b)` in `p * q` is the product of the coefficients of
`X ^ a` and `X ^ b`. -/
theorem coeff_mul_top (hm : 0 < m) {p q : K[X]} {a b : ℕ} (hp : WeightBound m p (m * a))
    (hq : WeightBound m q (m * b)) : (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.mem_antidiagonal] at hxy
    by_cases hx : p.coeff x = 0
    · rw [hx, zero_mul]
    by_cases hy : q.coeff y = 0
    · rw [hy, mul_zero]
    exfalso
    have h1 := hp x hx
    have h2 := hq y hy
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have h1' : (x : ℤ) ≤ a := le_of_mul_le_mul_left h1 hm'
    have h2' : (y : ℤ) ≤ b := le_of_mul_le_mul_left h2 hm'
    apply hne
    simp only [Prod.mk.injEq]
    omega
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) h

/-- The top coefficient of a finite product (as `coeff_mul_top`). -/
theorem coeff_prod_top (hm : 0 < m) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K[X])
    (e : ι → ℕ) (h : ∀ i ∈ s, WeightBound m (f i) (m * e i)) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (f i).coeff (e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hrest : WeightBound m (∏ i ∈ s, f i) (m * ((∑ i ∈ s, e i : ℕ) : ℤ)) := by
      have := WeightBound_prod s f (fun i => (m : ℤ) * e i)
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
      rw [← Finset.mul_sum] at this
      push_cast
      exact this
    rw [coeff_mul_top hm (h a (Finset.mem_insert_self a s)) hrest,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- **Uniqueness of the weight.** For `ℓ` odd and `k, j < ℓ`, `ℓ a + 2 k = ℓ b + 2 j` forces
`k = j` (`2` is invertible modulo `ℓ`). Oddness of `ℓ` enters here. -/
theorem weight_inj {ℓ a b k j : ℕ} (hℓ : Odd ℓ) (hk : k < ℓ) (hj : j < ℓ)
    (h : ℓ * a + 2 * k = ℓ * b + 2 * j) : k = j := by
  obtain ⟨t, ht⟩ := hℓ
  have hz : ((ℓ : ℤ) * a + 2 * k = ℓ * b + 2 * j) := by exact_mod_cast h
  have h1 : (ℓ : ℤ) ∣ ((k : ℤ) - j) * 2 := ⟨(b : ℤ) - a, by linear_combination hz⟩
  have hc : IsCoprime (ℓ : ℤ) 2 := ⟨1, -(t : ℤ), by rw [ht]; push_cast; ring⟩
  have h2 : (ℓ : ℤ) ∣ ((k : ℤ) - j) := hc.dvd_of_dvd_mul_right h1
  have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
  omega


open Fin.NatCast in
/-- **The sign of a shift.** On `Fin (n + 1)` with `n` even (an odd number of points), every
shift `i ↦ i + j₀` is an even permutation: it is a power of the `(n + 1)`-cycle, of sign
`(-1) ^ n = 1`. Oddness of `ℓ = n + 1` enters here. -/
theorem sign_addRight_of_even (n : ℕ) (hn : Even n) (j₀ : Fin (n + 1)) :
    Equiv.Perm.sign (Equiv.addRight j₀) = 1 := by
  have h1 : Equiv.addRight (1 : Fin (n + 1)) = finRotate (n + 1) := by
    exact Equiv.ext fun i => (finRotate_apply i).symm
  have key : ∀ k : ℕ,
      (Equiv.addRight (1 : Fin (n + 1))) ^ k = Equiv.addRight (k : Fin (n + 1)) := by
    intro k
    induction k with
    | zero => ext; simp
    | succ k ih =>
      rw [pow_succ, ih]
      refine Equiv.ext fun x => ?_
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight, Nat.cast_succ]
      abel
  have h2 : Equiv.addRight j₀ = (Equiv.addRight (1 : Fin (n + 1))) ^ j₀.val := by
    rw [key, Fin.cast_val_eq_self]
  rw [h2, map_pow, h1, sign_finRotate, Nat.add_sub_cancel, hn.neg_one_pow, one_pow]

/-- **The determinant of the multiplication matrix: its leading coefficient is an `ℓ`-th
power.** For `ℓ = n + 1` odd, a polynomial `a` of weight at most `2 ℓ` (degree at most 2) with
coefficient `1` at `X ^ 2`, and `p : Fin ℓ → K[X]` not identically zero, the matrix with entry
`(i, j)` equal to `p (i - j)` (`j ≤ i`) or `a * p (i - j)` (`i < j`), subtraction in `Fin ℓ`,
has determinant whose leading coefficient is `c ^ ℓ` for a unit `c` of `K` (namely the leading
coefficient of `p j₀`, where `j₀` maximises `ℓ * deg p j + 2 j`). This is the matrix of
multiplication by `∑ p j x ^ j` in the basis `1, x, …, x ^ (ℓ - 1)` when `x ^ ℓ = a`.
Oddness of `ℓ` enters twice: the maximiser `j₀` is unique (`weight_inj`), and the one
surviving permutation, a shift, is even (`sign_addRight_of_even`). -/
theorem leadingCoeff_det_mulMatrix (n : ℕ) (hn : Even n) (a : K[X])
    (ha : WeightBound (n + 1) a ((n + 1 : ℕ) * 2))
    (ha2 : a.coeff 2 = 1) (p : Fin (n + 1) → K[X]) (hp : p ≠ 0) :
    ∃ c : Kˣ, (Matrix.of fun i j : Fin (n + 1) =>
      (if j ≤ i then 1 else a) * p (i - j)).det.leadingCoeff = (c : K) ^ (n + 1) := by
  classical
  have hodd : Odd (n + 1) := hn.add_one
  have hℓpos : 0 < n + 1 := Nat.succ_pos n
  let M := Matrix.of fun i j : Fin (n + 1) => (if j ≤ i then 1 else a) * p (i - j)
  let v : Fin (n + 1) → ℕ := fun j => (n + 1) * (p j).natDegree + 2 * j.val
  let s : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => p j ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
    exact ⟨j, by simpa [s] using hj⟩
  obtain ⟨j₀, hj₀s, hmax⟩ := s.exists_max_image v hs
  have hpj₀ : p j₀ ≠ 0 := by simpa [s] using hj₀s
  obtain ⟨D, hD⟩ : ∃ D, D = v j₀ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (p j₀).natDegree := ⟨_, rfl⟩
  have hDN : (D : ℤ) = (n + 1 : ℕ) * N + 2 * j₀.val := by
    rw [hD, hN]; push_cast [v]; ring
  have hpk : ∀ k, WeightBound (n + 1) (p k) ((D : ℤ) - 2 * k.val) := by
    intro k
    by_cases hk : p k = 0
    · rw [hk]; exact WeightBound_zero _
    · apply WeightBound_of_natDegree
      have h1 : v k ≤ D := hD ▸ hmax k (by simpa [s] using hk)
      have : (((n + 1) * (p k).natDegree + 2 * k.val : ℕ) : ℤ) ≤ D := by exact_mod_cast h1
      push_cast at this ⊢
      linarith
  have hpk' : ∀ k, k ≠ j₀ → WeightBound (n + 1) (p k) ((D : ℤ) - 2 * k.val - 1) := by
    intro k hkj
    by_cases hk : p k = 0
    · rw [hk]; exact WeightBound_zero _
    · apply WeightBound_of_natDegree
      have h1 : v k ≤ D := hD ▸ hmax k (by simpa [s] using hk)
      have h2 : v k ≠ D := fun h => hkj (Fin.ext (weight_inj hodd k.isLt j₀.isLt (h.trans hD)))
      have h3 : v k < D := lt_of_le_of_ne h1 h2
      have : (((n + 1) * (p k).natDegree + 2 * k.val : ℕ) : ℤ) < D := by exact_mod_cast h3
      push_cast at this ⊢
      linarith
  have hentry : ∀ i j : Fin (n + 1),
      WeightBound (n + 1) (M i j) ((D : ℤ) + 2 * j.val - 2 * i.val) := by
    intro i j
    simp only [M, Matrix.of_apply]
    by_cases hji : j ≤ i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hji), one_mul]
      have h := hpk (i - j)
      rw [Fin.sub_val_of_le hji] at h
      refine h.mono (le_of_eq ?_)
      have : j.val ≤ i.val := hji
      rw [Nat.cast_sub this]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hji)]
      have hlt : i < j := lt_of_not_ge hji
      have h := ha.mul (hpk (i - j))
      rw [Fin.coe_sub_iff_lt.mpr hlt] at h
      refine h.mono (le_of_eq ?_)
      have : i.val < j.val := hlt
      rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hentry' : ∀ i j : Fin (n + 1), i - j ≠ j₀ →
      WeightBound (n + 1) (M i j) ((D : ℤ) + 2 * j.val - 2 * i.val - 1) := by
    intro i j hij
    simp only [M, Matrix.of_apply]
    by_cases hji : j ≤ i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hji), one_mul]
      have h := hpk' (i - j) hij
      rw [Fin.sub_val_of_le hji] at h
      refine h.mono (le_of_eq ?_)
      have : j.val ≤ i.val := hji
      rw [Nat.cast_sub this]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hji)]
      have hlt : i < j := lt_of_not_ge hji
      have h := ha.mul (hpk' (i - j) hij)
      rw [Fin.coe_sub_iff_lt.mpr hlt] at h
      refine h.mono (le_of_eq ?_)
      have : i.val < j.val := hlt
      rw [Nat.cast_sub (by omega)]; push_cast; ring
  have htight : ∀ i j : Fin (n + 1), i - j = j₀ → ∃ e : ℕ,
      (D : ℤ) + 2 * j.val - 2 * i.val = (n + 1 : ℕ) * e ∧
        (M i j).coeff e = (p j₀).leadingCoeff := by
    intro i j hij
    simp only [M, Matrix.of_apply]
    by_cases hji : j ≤ i
    · refine ⟨N, ?_, ?_⟩
      · have h := congrArg Fin.val hij
        rw [Fin.sub_val_of_le hji] at h
        have : j.val ≤ i.val := hji
        have h' : (i.val : ℤ) - j.val = j₀.val := by rw [← h, Nat.cast_sub this]
        rw [hDN]; linarith
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hji), one_mul, hij, hN]; rfl
    · have hlt : i < j := lt_of_not_ge hji
      refine ⟨2 + N, ?_, ?_⟩
      · have h := congrArg Fin.val hij
        rw [Fin.coe_sub_iff_lt.mpr hlt] at h
        have : i.val < j.val := hlt
        have h' : ((n + 1 : ℕ) : ℤ) + i.val - j.val = j₀.val := by
          rw [← h, Nat.cast_sub (by omega)]; push_cast; ring
        rw [hDN]; push_cast at h' ⊢; linarith
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hji), hij,
          coeff_mul_top hℓpos (by simpa [mul_comm] using ha)
            (WeightBound_of_natDegree (le_of_eq (by rw [hN]))), ha2, one_mul, hN]
        rfl
  have hsum : ∀ σ : Equiv.Perm (Fin (n + 1)),
      ∑ j, ((D : ℤ) + 2 * j.val - 2 * (σ j).val) = (n + 1 : ℕ) * D := by
    intro σ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin (n + 1) => 2 * ((i.val : ℕ) : ℤ))]
    simp
  have hprod : ∀ σ : Equiv.Perm (Fin (n + 1)),
      WeightBound (n + 1) (∏ j, M (σ j) j) ((n + 1 : ℕ) * D) := by
    intro σ
    rw [← hsum σ]
    exact WeightBound_prod _ _ _ (fun j _ => hentry (σ j) j)
  let σ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.addRight j₀
  have hzero : ∀ σ : Equiv.Perm (Fin (n + 1)), σ ≠ σ₀ →
      (∏ j, M (σ j) j).coeff D = 0 := by
    intro σ hσ
    obtain ⟨j₁, hj₁⟩ : ∃ j, σ j ≠ σ₀ j := by
      by_contra h
      exact hσ (Equiv.ext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
    have hne : σ j₁ - j₁ ≠ j₀ := by
      intro h
      apply hj₁
      simp only [σ₀, Equiv.coe_addRight]
      rw [← h]
      abel
    have hW := WeightBound_prod Finset.univ (fun j => M (σ j) j)
      (fun j => ((D : ℤ) + 2 * j.val - 2 * (σ j).val) - if j = j₁ then 1 else 0)
      (fun j _ => by
        by_cases hj : j = j₁
        · subst hj; simpa using hentry' (σ j) j hne
        · simpa [hj] using hentry (σ j) j)
    rw [Finset.sum_sub_distrib, hsum σ] at hW
    refine coeff_eq_zero_of_WeightBound hW ?_
    simp
  have htop : (∏ j, M (σ₀ j) j).coeff D = (p j₀).leadingCoeff ^ (n + 1) := by
    have ht : ∀ j : Fin (n + 1), σ₀ j - j = j₀ := fun j => by
      simp [σ₀]
    choose e he1 he2 using fun j => htight (σ₀ j) j (ht j)
    have hW : ∀ j ∈ Finset.univ,
        WeightBound (n + 1) (M (σ₀ j) j) ((n + 1 : ℕ) * (e j : ℤ)) :=
      fun j _ => (he1 j) ▸ hentry (σ₀ j) j
    have hsume : ∑ j, e j = D := by
      have h1 := hsum σ₀
      rw [Finset.sum_congr rfl (fun j _ => he1 j), ← Finset.mul_sum] at h1
      have h2 : ((∑ j, e j : ℕ) : ℤ) = D := by
        push_cast
        exact mul_left_cancel₀ (by positivity) h1
      exact_mod_cast h2
    rw [← hsume, coeff_prod_top hℓpos _ _ _ hW, Finset.prod_congr rfl (fun j _ => he2 j),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcoeff : M.det.coeff D = (p j₀).leadingCoeff ^ (n + 1) := by
    rw [Matrix.det_apply, finsetSum_coeff, Finset.sum_eq_single σ₀]
    · rw [sign_addRight_of_even n hn j₀, one_smul, htop]
    · intro σ _ hσ
      rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast, coeff_C_mul, hzero σ hσ, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hWdet : WeightBound (n + 1) M.det ((n + 1 : ℕ) * D) := by
    rw [Matrix.det_apply]
    exact WeightBound_sum _ _ (fun σ _ => WeightBound_zsmul _ (hprod σ))
  have hlc : (p j₀).leadingCoeff ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (leadingCoeff_ne_zero.mpr hpj₀)
  have hdeg : M.det.natDegree = D := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      refine coeff_eq_zero_of_WeightBound hWdet ?_
      have : (D : ℤ) < k := by exact_mod_cast hk
      have : (0 : ℤ) < (n + 1 : ℕ) := by positivity
      nlinarith
    · exact le_natDegree_of_ne_zero (hcoeff ▸ hlc)
  refine ⟨Units.mk0 _ (leadingCoeff_ne_zero.mpr hpj₀), ?_⟩
  show M.det.leadingCoeff = _
  rw [leadingCoeff, hdeg, hcoeff, Units.val_mk0]


/-- **The matrix of multiplication in a power basis with `g ^ ℓ` in the base.** If the basis
`b` of `S` over `R` is `b k = g ^ k` (`k < ℓ = n + 1`) and `g ^ ℓ = a`, the entry `(i, j)` of
the matrix of multiplication by `z` is `z_(i - j)` for `j ≤ i` and `a * z_(i - j)` for `i < j`,
where `z_k` are the coordinates of `z` and `i - j` is subtraction in `Fin ℓ`. -/
theorem leftMulMatrix_pow_basis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) R S) (g : S) (hb : ∀ k, b k = g ^ (k : ℕ)) (a : R)
    (hg : g ^ (n + 1) = algebraMap R S a) (z : S) (i j : Fin (n + 1)) :
    Algebra.leftMulMatrix b z i j = (if j ≤ i then 1 else a) * b.repr z (i - j) := by
  classical
  have hpow : ∀ k j : Fin (n + 1),
      b k * b j = (if j ≤ k + j then (1 : R) else a) • b (k + j) := by
    intro k j
    rw [hb, hb, hb, ← pow_add]
    have hv := Fin.val_add k j
    by_cases hlt : k.val + j.val < n + 1
    · have h1 : (k + j).val = k.val + j.val := by rw [hv, Nat.mod_eq_of_lt hlt]
      have h2 : j ≤ k + j := by rw [Fin.le_iff_val_le_val, h1]; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2), one_smul, h1]
    · have h1 : (k + j).val = k.val + j.val - (n + 1) := by
        rw [hv, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : ¬ j ≤ k + j := by rw [Fin.le_iff_val_le_val, h1]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), h1, Algebra.smul_def, ← hg, ← pow_add]
      congr 1
      omega
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  conv_lhs => rw [← b.sum_repr z]
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc, hpow, smul_smul, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (i - j)]
  · rw [sub_add_cancel, Finsupp.single_eq_same, mul_comm]
  · intro k _ hk
    have : k + j ≠ i := fun h => hk (by rw [← h, add_sub_cancel_right])
    exact Finsupp.single_eq_of_ne (Ne.symm this)
  · simp

/-- **The leading coefficient of the norm to `K[y]` is an `ℓ`-th power** (`ℓ` odd, any field,
any non-zero element of the coordinate ring of `y ^ 2 = x ^ ℓ + A`). -/
theorem leadingCoeff_normY_eq_pow (ℓ : ℕ) [Fact (Odd ℓ)] (A : K)
    (h : CoordRing K ℓ A) (hh : h ≠ 0) :
    ∃ c : Kˣ, (normY h).leadingCoeff = (c : K) ^ ℓ := by
  classical
  have hodd : Odd ℓ := Fact.out
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel hodd.pos).symm⟩
  have hn : Even n := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t, by omega⟩
  have hm : (polyY K (n + 1) A).Monic := polyY_monic (Nat.succ_ne_zero n)
  have hdim : (AdjoinRoot.powerBasis' hm).dim = n + 1 :=
    (AdjoinRoot.powerBasis'_dim hm).trans natDegree_polyY
  let b : Module.Basis (Fin (n + 1)) K[X] (CoordRingY K (n + 1) A) :=
    (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hdim)
  have hb : ∀ k, b k = (AdjoinRoot.root (polyY K (n + 1) A)) ^ (k : ℕ) := by
    intro k
    simp [b, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  have hg : AdjoinRoot.root (polyY K (n + 1) A) ^ (n + 1) =
      algebraMap K[X] (CoordRingY K (n + 1) A) (X ^ 2 - C A) := by
    rw [rootY_pow]; rfl
  have hz : swap h ≠ 0 := by
    intro h0
    exact hh (swap.injective (h0.trans (map_zero swap).symm))
  let p : Fin (n + 1) → K[X] := fun k => b.repr (swap h) k
  have hp : p ≠ 0 := by
    intro hp0
    apply hz
    apply b.repr.injective
    exact Finsupp.ext fun k => by simpa [p] using congrFun hp0 k
  have hmat : Algebra.leftMulMatrix b (swap h) =
      Matrix.of fun i j => (if j ≤ i then 1 else (X ^ 2 - C A)) * p (i - j) := by
    ext i j
    rw [leftMulMatrix_pow_basis b _ hb _ hg]
    rfl
  have ha : WeightBound (n + 1) (X ^ 2 - C A : K[X]) ((n + 1 : ℕ) * 2) :=
    WeightBound_of_natDegree (by rw [natDegree_X_pow_sub_C]; norm_num)
  have ha2 : (X ^ 2 - C A : K[X]).coeff 2 = 1 := by
    rw [coeff_sub, coeff_X_pow_self, coeff_C]; simp
  rw [normY, Algebra.norm_eq_matrix_det b, hmat]
  exact leadingCoeff_det_mulMatrix n hn _ ha ha2 p hp

/-- **A principal ideal prime to `(x)` has trivial descent class.** `deltaClass_span_singleton`
with its hypothesis on the norm discharged by `leadingCoeff_normY_eq_pow`. -/
theorem deltaClass_span_singleton_eq_zero {ℓ : ℕ} [Fact (Odd ℓ)] {A : K} [IsSmooth K ℓ A]
    {h : CoordRing K ℓ A} (hh : Ideal.span {h} ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (h0 : h ≠ 0) : deltaClass (Ideal.span {h}) hh = 0 := by
  obtain ⟨c, hc⟩ := leadingCoeff_normY_eq_pow ℓ A h h0
  exact deltaClass_span_singleton hh c hc

end GenFermat.OddHyperelliptic

namespace GenFermat.Bridge

open Polynomial GenFermat.OddHyperelliptic

/-- **C01 (kind O; With it `deltaClass` descends to the class group `J K ℓ A`
 (`deltaClass_span_singleton`). Any field, any odd `ℓ`. Statement copied word for word from the
 bridge specification, section `Concrete`. -/
theorem C01_normLeadingCoeffPow (K : Type) [Field K] (ℓ : ℕ) [Fact (Odd ℓ)] (A : K)
    [IsSmooth K ℓ A] (h : CoordRing K ℓ A) (hh : h ≠ 0) :
    ∃ c : Kˣ, (normY h).leadingCoeff = (c : K) ^ ℓ :=
  leadingCoeff_normY_eq_pow ℓ A h hh

end GenFermat.Bridge
