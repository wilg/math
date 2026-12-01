/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveCyclotomic
public import GenFermat.FiveFiveLocal
public import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic

/-!
# The five finite tests on the exponent `r` of `x ^ 5 + y ^ 5 = z ^ r`

This file fixes the Lean meaning of "the prime `r` passes the five tests". It
proves no case of `GenFermat.Conjecture`. The definitions have **not been independently reviewed**.

## Definitions (each is decidable)

* (C1) `GenFermat.FiveFive.Test r`, from `GenFermat/FiveFiveCyclotomic.lean` (the cyclotomic `T(r)`).
* (C2) `NonResidueFive r`: `r % 5 = 2 ∨ r % 5 = 3`.
* (C3) `¬ Wieferich r`, where `Wieferich r` is `r ^ 2 ∣ 2 ^ (r - 1) - 1`.
* (C4) `BernoulliTest r`: `r` does not divide the numerator of `Bchi5 n` for even `n`,
  `2 ≤ n ≤ r - 1`; `Bchi5 n = 5 ^ (n - 1) * ∑ a ∈ {1, …, 5}, χ₅ a * B_n (a / 5)` with Mathlib's
  Bernoulli polynomials.
* (C5) `Delta r ≠ 0`, `Delta r : ZMod r` the determinant of the five-test criterion.
* `Covered r`: `r` is a prime, `7 ≤ r`, and (C1) to (C5) hold.

## Results

* `wieferich_iff_fermatQuotient`: (C3) in terms of the Fermat quotient of `GenFermat/FiveFiveLocal.lean`.
* `bernoulliTest_iff`: (C4) is equivalent to a test on computable rationals (`bernFun`,
  `bchi5With`); this is what makes (C4) decidable by evaluation. `bernoulliTest_iff_badList`:
  (C4) holds exactly when the computed list `badList r` of bad `n` is empty (`mem_badList`).
* `test_iff_testMul`: for a prime `r ≠ 5`, the cyclotomic test `Test r` is equivalent to its multiplicative
  form `TestMul r` (Lemma L of the cyclotomic test: `L` is additive and injective on `1 + r O / r ^ 2`).
* `base_theorem_test`, `base_theorem_of_known_test`: the base theorem of the cyclotomic test under `Test r`, as
  the paper states it, with the cyclotomic `u ≠ 0` as `Lmap r (expM r) ⟨1, 1, 0, 0⟩ ≠ 0`.
* `Lmap_mul`, `Lmap_add_mul`: Lemma L (b) and (e) of the cyclotomic test for the map `Lmap` of
  `GenFermat/FiveFiveCyclotomic.lean`.
* `test_of_classes`: `Test r` follows from one linear-algebra condition for each residue class
  `t₀` modulo `r` and one at infinity (cyclotomic descent: "each of the `r + 1` classes modulo
  `r` is one linear system").
-/

@[expose] public section

namespace GenFermat

namespace FiveFive

open Finset

/-! ### (C2) and (C3) -/

/-- **(C2)**: `r ≡ 2` or `3 (mod 5)`. -/
def NonResidueFive (r : ℕ) : Prop := r % 5 = 2 ∨ r % 5 = 3

instance (r : ℕ) : Decidable (NonResidueFive r) := by
  unfold NonResidueFive
  infer_instance

/-- `r` is a Wieferich number to base 2: `r ^ 2` divides `2 ^ (r - 1) - 1` (natural numbers).
**(C3)** is `¬ Wieferich r`. -/
def Wieferich (r : ℕ) : Prop := r ^ 2 ∣ 2 ^ (r - 1) - 1

instance (r : ℕ) : Decidable (Wieferich r) := by
  unfold Wieferich
  infer_instance

/-- For an odd prime `r`: `r` is Wieferich exactly when the Fermat quotient `q_r(2)` of
`GenFermat/FiveFiveLocal.lean` vanishes modulo `r`. -/
theorem wieferich_iff_fermatQuotient {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    Wieferich r ↔ ((FiveFiveLocal.fermatQuotient r 2 : ℤ) : ZMod r) = 0 := by
  have hr : r.Prime := Fact.out
  have h2 : ¬(r : ℤ) ∣ 2 := by
    intro h
    have h' : r ∣ 2 := by exact_mod_cast h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h')
  have hspec := FiveFiveLocal.fermatQuotient_spec (ℓ := r) h2
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hcast : ((2 ^ (r - 1) - 1 : ℕ) : ℤ) = (r : ℤ) * FiveFiveLocal.fermatQuotient r 2 := by
    rw [hspec, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rfl
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold Wieferich
  rw [← Int.natCast_dvd_natCast, hcast]
  push_cast
  rw [pow_two]
  exact mul_dvd_mul_iff_left hr0

/-! ### (C4): the generalized Bernoulli numbers of the quadratic character modulo 5 -/

/-- The quadratic character modulo 5 on natural numbers: `1` at `±1`, `-1` at `±2`, `0` at
multiples of 5. -/
def chi5 (a : ℕ) : ℤ :=
  if a % 5 = 1 ∨ a % 5 = 4 then 1 else if a % 5 = 2 ∨ a % 5 = 3 then -1 else 0

/-- `B_(n,χ₅) = 5 ^ (n - 1) * ∑ a ∈ {1, …, 5}, χ₅ a * B_n (a / 5)`, with `B_n` Mathlib's `n`-th
Bernoulli polynomial. -/
noncomputable def Bchi5 (n : ℕ) : ℚ :=
  (5 : ℚ) ^ ((n : ℤ) - 1) *
    ∑ a ∈ Icc 1 5, (chi5 a : ℚ) * (Polynomial.bernoulli n).eval ((a : ℚ) / 5)

/-- **(C4)**: `r` does not divide the numerator of `B_(n,χ₅)` for any even `n` with
`2 ≤ n ≤ r - 1`. -/
def BernoulliTest (r : ℕ) : Prop :=
  ∀ n, 2 ≤ n → n ≤ r - 1 → Even n → ¬(r : ℤ) ∣ (Bchi5 n).num

/-- A sum over `0 ≤ k < n` by structural recursion (so that the kernel can evaluate it). -/
def sumTo {A : Type*} [AddCommMonoid A] (f : ℕ → A) : ℕ → A
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_eq {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    sumTo f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

/-- A table of Bernoulli numbers: `bernFun m k = bernoulli k` for `k < m` (`bernFun_eq`), by the
recursion `(m + 1) B_m = [m = 0] - ∑ k < m, C(m + 1, k) B_k`. -/
def bernFun : ℕ → ℕ → ℚ
  | 0 => fun _ => 0
  | m + 1 => fun k =>
    if k = m then
      ((if m = 0 then 1 else 0) - sumTo (fun i => ((m + 1).choose i : ℚ) * bernFun m i) m) / (m + 1)
    else bernFun m k

theorem bernFun_eq : ∀ m k : ℕ, k < m → bernFun m k = bernoulli k := by
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    by_cases hkm : k = m
    · simp only [bernFun, hkm, ↓reduceIte]
      rw [sumTo_eq, Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]]
      have h := sum_bernoulli (m + 1)
      rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at h
      have hk0 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hif : (if m + 1 = 1 then (1 : ℚ) else 0) = if m = 0 then 1 else 0 := by
        by_cases h0 : m = 0 <;> simp [h0]
      rw [hif] at h
      rw [← h]
      push_cast
      field_simp
      ring
    · simp only [bernFun, hkm, ↓reduceIte]
      exact ih k (by omega)

/-- `∑ a ∈ {1, …, 5}, χ₅ a * a ^ i = 1 - 2 ^ i - 3 ^ i + 4 ^ i`. -/
def chiPowSum (i : ℕ) : ℤ := 1 - 2 ^ i - 3 ^ i + 4 ^ i

/-- `B_(n,χ₅)` from a table `b` of Bernoulli numbers:
`(∑ i ≤ n, C(n, i) * b (n - i) * 5 ^ (n - i) * (1 - 2 ^ i - 3 ^ i + 4 ^ i)) / 5`. -/
def bchi5With (b : ℕ → ℚ) (n : ℕ) : ℚ :=
  sumTo (fun i => (n.choose i : ℚ) * b (n - i) * 5 ^ (n - i) * (chiPowSum i : ℚ)) (n + 1) / 5

theorem bchi5With_eq {b : ℕ → ℚ} {n : ℕ} (hb : ∀ k ≤ n, b k = bernoulli k) :
    bchi5With b n = Bchi5 n := by
  have hI : (Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
  unfold Bchi5 bchi5With
  rw [sumTo_eq, hI]
  simp only [Polynomial.bernoulli_def, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h5 : (5 : ℚ) ^ ((n : ℤ) - 1) = 5 ^ (n - i) * 5 ^ i / 5 := by
    rw [← pow_add, Nat.sub_add_cancel hi', zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
  rw [hb _ (Nat.sub_le n i), h5]
  simp [chi5, chiPowSum, div_pow]
  field_simp
  ring

/-- (C4) on the computable table. -/
def BernoulliTestC (r : ℕ) : Prop :=
  ∀ n < r, 2 ≤ n → n % 2 = 0 → ¬(r : ℤ) ∣ (bchi5With (bernFun r) n).num

instance (r : ℕ) : Decidable (BernoulliTestC r) := by
  unfold BernoulliTestC
  infer_instance

theorem bernoulliTest_iff (r : ℕ) : BernoulliTest r ↔ BernoulliTestC r := by
  have key : ∀ n < r, bchi5With (bernFun r) n = Bchi5 n := fun n hn =>
    bchi5With_eq fun k hk => bernFun_eq r k (lt_of_le_of_lt hk hn)
  constructor
  · intro h n hn h2 he
    rw [key n hn]
    exact h n h2 (by omega) (Nat.even_iff.mpr he)
  · intro h n h2 hn he
    have hn' : n < r := by omega
    rw [← key n hn']
    exact h n hn' h2 (Nat.even_iff.mp he)

instance (r : ℕ) : Decidable (BernoulliTest r) :=
  decidable_of_iff _ (bernoulliTest_iff r).symm

theorem Bchi5_eq (n : ℕ) : Bchi5 n = bchi5With (bernFun (n + 1)) n :=
  (bchi5With_eq fun k hk => bernFun_eq (n + 1) k (by omega)).symm

/-- The even `n` with `2 ≤ n ≤ r - 1` such that `r` divides the numerator of `B_(n,χ₅)`
(`mem_badList`), computed on the table, in increasing order. -/
def badList (r : ℕ) : List ℕ :=
  (List.range r).filter fun n =>
    decide (2 ≤ n ∧ n % 2 = 0 ∧ (r : ℤ) ∣ (bchi5With (bernFun r) n).num)

theorem mem_badList {r n : ℕ} :
    n ∈ badList r ↔ 2 ≤ n ∧ n ≤ r - 1 ∧ Even n ∧ (r : ℤ) ∣ (Bchi5 n).num := by
  unfold badList
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, h2, he, hd⟩
    rw [bchi5With_eq fun k hk => bernFun_eq r k (lt_of_le_of_lt hk hn)] at hd
    exact ⟨h2, by omega, Nat.even_iff.mpr he, hd⟩
  · rintro ⟨h2, hn, he, hd⟩
    have hn' : n < r := by omega
    rw [← bchi5With_eq fun k hk => bernFun_eq r k (lt_of_le_of_lt hk hn')] at hd
    exact ⟨hn', h2, Nat.even_iff.mp he, hd⟩

/-- (C4) holds exactly when the list of bad `n` is empty. -/
theorem bernoulliTest_iff_badList (r : ℕ) : BernoulliTest r ↔ badList r = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h n hn
    obtain ⟨h2, hn', he, hd⟩ := mem_badList.mp hn
    exact h n h2 hn' he hd
  · intro h n h2 hn he hd
    exact h n (mem_badList.mpr ⟨h2, hn, he, hd⟩)

/-! ### (C5): the determinant `Δ(r)` -/

/-- `T_k(j) = ∑ i ≤ j, C(j, i) * 4 ^ i / (i + 1) ^ k` in `ZMod r`. -/
def Tsum (r k j : ℕ) : ZMod r :=
  ∑ i ∈ range (j + 1), (j.choose i : ZMod r) * 4 ^ i * (((i + 1 : ℕ) : ZMod r)⁻¹) ^ k

/-- `Δ(r) = T₂(g - 1) T₂(g - 2) - T₁(g - 1) T₃(g - 2)` in `ZMod r`, `g = (r - 1) / 2`.
**(C5)** is `Delta r ≠ 0`. (Meant for `r ≥ 7`, where `g ≥ 3`.) -/
def Delta (r : ℕ) : ZMod r :=
  Tsum r 2 ((r - 1) / 2 - 1) * Tsum r 2 ((r - 1) / 2 - 2) -
    Tsum r 1 ((r - 1) / 2 - 1) * Tsum r 3 ((r - 1) / 2 - 2)

/-! ### The five tests together -/

/-- **`r` is a covered exponent**: a prime `r ≥ 7` passing (C1) to (C5) of the five-test criterion. -/
def Covered (r : ℕ) : Prop :=
  r.Prime ∧ 7 ≤ r ∧ Test r ∧ NonResidueFive r ∧ ¬Wieferich r ∧ BernoulliTest r ∧ Delta r ≠ 0

instance (r : ℕ) : Decidable (Covered r) := by
  unfold Covered
  infer_instance

/-!
### Lemma L of the cyclotomic test: the two forms of the test `T(r)` agree
-/

section LemmaL

/-- Reduction modulo `r`, from `(ℤ/r²)[ζ]` to `(ℤ/r)[ζ]`. -/
def red (r : ℕ) : Z5 (ZMod (r ^ 2)) →+* Z5 (ZMod r) :=
  Z5.map (ZMod.castHom (dvd_pow_self r two_ne_zero) (ZMod r))

/-- `c ↦ ((c - 1) / r) mod r`, coordinate by coordinate on least residues. the cyclotomic `L(a)` is
`Lone r (a ^ M)` (`Lmap_eq`). -/
def Lone (r : ℕ) (c : Z5 (ZMod (r ^ 2))) : Z5 (ZMod r) :=
  ⟨((c - 1).c0.val / r : ℕ), ((c - 1).c1.val / r : ℕ), ((c - 1).c2.val / r : ℕ),
    ((c - 1).c3.val / r : ℕ)⟩

theorem Lmap_eq (r M : ℕ) (a : Z5 (ZMod (r ^ 2))) : Lmap r M a = Lone r (a ^ M) := by
  unfold Lmap Lone
  rw [fpow_eq]

theorem val_mul_div {r : ℕ} [NeZero r] (e : ZMod (r ^ 2)) :
    ((((r : ZMod (r ^ 2)) * e).val / r : ℕ) : ZMod r) =
      ZMod.castHom (dvd_pow_self r two_ne_zero) (ZMod r) e := by
  have : NeZero (r ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne r)⟩
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h1 : ∀ v : ℕ, r % r ^ 2 * v % r ^ 2 = r * (v % r) := fun v => by
    rw [Nat.mod_mul_mod, pow_two, Nat.mul_mod_mul_left]
  rw [ZMod.val_mul, ZMod.val_natCast, h1, Nat.mul_div_cancel_left _ hr0, ZMod.natCast_mod,
    ZMod.castHom_apply, ZMod.natCast_val]

/-- `Lone (1 + r e) = e mod r`. -/
theorem Lone_one_add {r : ℕ} [NeZero r] (e : Z5 (ZMod (r ^ 2))) :
    Lone r (1 + (r : Z5 (ZMod (r ^ 2))) * e) = red r e := by
  have hsub : (r : Z5 (ZMod (r ^ 2))) * e =
      ⟨(r : ZMod (r ^ 2)) * e.c0, r * e.c1, r * e.c2, r * e.c3⟩ := by
    ext <;> simp
  unfold Lone
  rw [add_sub_cancel_left, hsub, Z5.ext_iff]
  exact ⟨val_mul_div _, val_mul_div _, val_mul_div _, val_mul_div _⟩

theorem natCast_mul_self (r : ℕ) : (r : Z5 (ZMod (r ^ 2))) * r = 0 := by
  rw [← Nat.cast_mul, ← pow_two]
  exact CharP.cast_eq_zero _ (r ^ 2)

/-- If `e ≡ 0 (mod r)` then `r e = 0` in `(ℤ/r²)[ζ]`. -/
theorem natCast_mul_eq_zero_of_red {r : ℕ} [NeZero r] {e : Z5 (ZMod (r ^ 2))}
    (h : red r e = 0) : (r : Z5 (ZMod (r ^ 2))) * e = 0 := by
  obtain ⟨k0, hk0⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c0 h)
  obtain ⟨k1, hk1⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c1 h)
  obtain ⟨k2, hk2⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c2 h)
  obtain ⟨k3, hk3⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c3 h)
  have he : e = (r : Z5 (ZMod (r ^ 2))) * ⟨k0, k1, k2, k3⟩ := by
    ext <;> simp <;> assumption
  rw [he]
  linear_combination (⟨k0, k1, k2, k3⟩ : Z5 (ZMod (r ^ 2))) * natCast_mul_self r

/-- **Lemma L (a)**: for a unit `b` of `(ℤ/r²)[ζ]`, `b ^ M ≡ 1 (mod r)`. -/
theorem exists_pow_expM_eq {r : ℕ} [Fact r.Prime] (hr5 : ¬5 ∣ r) {b : Z5 (ZMod (r ^ 2))}
    (hb : IsUnit b) : ∃ e : Z5 (ZMod (r ^ 2)), b ^ expM r = 1 + (r : Z5 (ZMod (r ^ 2))) * e := by
  have hr : r.Prime := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  have hpos : r ^ resDeg r = expM r + 1 := by
    have := Nat.pos_of_ne_zero (pow_ne_zero (resDeg r) hr.ne_zero)
    unfold expM
    omega
  have h1 : (red r b) ^ expM r = 1 := by
    have hfrob := pow_card_pow_resDeg hr5 (red r b)
    rw [hpos, pow_succ] at hfrob
    exact (hb.map _).mul_right_cancel (by rw [hfrob, one_mul])
  have h0 : red r (b ^ expM r - 1) = 0 := by
    rw [map_sub, map_pow, h1, map_one, sub_self]
  obtain ⟨e0, he0⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c0 h0)
  obtain ⟨e1, he1⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c1 h0)
  obtain ⟨e2, he2⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c2 h0)
  obtain ⟨e3, he3⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c3 h0)
  have he : b ^ expM r - 1 = (r : Z5 (ZMod (r ^ 2))) * ⟨e0, e1, e2, e3⟩ := by
    ext <;> simp <;> assumption
  exact ⟨⟨e0, e1, e2, e3⟩, by rw [← he]; ring⟩

theorem isUnit_eta (r : ℕ) : IsUnit (⟨1, 1, 0, 0⟩ : Z5 (ZMod (r ^ 2))) :=
  IsUnit.of_mul_eq_one ⟨0, -1, 0, -1⟩ (by ext <;> simp)

/-- If `r ∤ x ^ 5 + y ^ 5` then `x + ζ y` and `x + y` are units of `(ℤ/r²)[ζ]`. -/
theorem isUnit_of_not_dvd {r : ℕ} (hr : r.Prime) {x y : ℤ} (h : ¬(r : ℤ) ∣ x ^ 5 + y ^ 5) :
    IsUnit (⟨x, y, 0, 0⟩ : Z5 (ZMod (r ^ 2))) ∧
      IsUnit (⟨(x : ZMod (r ^ 2)) + y, 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) := by
  have hrA : (((r : ℤ) : Z5 (ZMod (r ^ 2)))) ^ 2 = 0 := by
    rw [← Int.cast_pow]
    exact_mod_cast CharP.cast_eq_zero (Z5 (ZMod (r ^ 2))) (r ^ 2)
  have hu : IsUnit (((x : ℤ) : Z5 (ZMod (r ^ 2))) ^ 5 + ((y : ℤ) : Z5 (ZMod (r ^ 2))) ^ 5) := by
    have := isUnit_intCast_of_not_dvd hr h hrA
    simpa using this
  constructor
  · rw [← Z5.intCast_add_zeta_mul]
    refine isUnit_of_dvd_unit ?_ hu
    simpa using add_pow_mul_dvd Z5.zeta_cyclotomic ((x : ℤ) : Z5 (ZMod (r ^ 2)))
      ((y : ℤ) : Z5 (ZMod (r ^ 2))) (i := 1) (by norm_num)
  · have e : (⟨(x : ZMod (r ^ 2)) + y, 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) =
        ((x : ℤ) : Z5 (ZMod (r ^ 2))) + ((y : ℤ) : Z5 (ZMod (r ^ 2))) := by
      ext <;> simp
    rw [e]
    refine isUnit_of_dvd_unit ?_ hu
    simpa using add_pow_mul_dvd Z5.zeta_cyclotomic ((x : ℤ) : Z5 (ZMod (r ^ 2)))
      ((y : ℤ) : Z5 (ZMod (r ^ 2))) (i := 0) (by norm_num)

/-- **Lemma L (b), (e) of the cyclotomic test, as an equivalence**: when `x + ζ y` and `x + y` are units of
`(ℤ/r²)[ζ]`, the cyclotomic condition `λ(P) ∈ 𝔽_r · u` is the multiplicative condition
`(x + ζ y) ^ M = (x + y) ^ M ((1 + ζ) ^ M) ^ j`. -/
theorem inB1_iff_inB1Mul {r : ℕ} [Fact r.Prime] (hr5 : ¬5 ∣ r) {x y : ZMod (r ^ 2)}
    (hX : IsUnit (⟨x, y, 0, 0⟩ : Z5 (ZMod (r ^ 2))))
    (hS : IsUnit (⟨x + y, 0, 0, 0⟩ : Z5 (ZMod (r ^ 2)))) :
    InB1 r (expM r) x y ↔ InB1Mul r (expM r) x y := by
  have hr : r.Prime := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨eX, heX⟩ := exists_pow_expM_eq hr5 hX
  obtain ⟨eS, heS⟩ := exists_pow_expM_eq hr5 hS
  obtain ⟨eH, heH⟩ := exists_pow_expM_eq hr5 (isUnit_eta r)
  have hrr := natCast_mul_self r
  have hmul : ∀ j : ℕ, (1 + (r : Z5 (ZMod (r ^ 2))) * eS) * (1 + (r : Z5 (ZMod (r ^ 2))) * eH) ^ j =
      1 + (r : Z5 (ZMod (r ^ 2))) * (eS + j * eH) := fun j => by
    rw [one_add_mul_pow_of_sq_zero hrr]
    linear_combination (eS * (j * eH)) * hrr
  unfold InB1 InB1Mul
  simp only [fpow_eq, Lmap_eq, heX, heS, heH, Lone_one_add, hmul]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  constructor
  · intro h
    have h0 : red r (eX - (eS + j * eH)) = 0 := by
      rw [map_sub, map_add, map_mul, map_natCast]
      linear_combination h
    have := natCast_mul_eq_zero_of_red h0
    linear_combination this
  · intro h
    have h1 : Lone r (1 + (r : Z5 (ZMod (r ^ 2))) * eX) =
        Lone r (1 + (r : Z5 (ZMod (r ^ 2))) * (eS + j * eH)) := by rw [h]
    rw [Lone_one_add, Lone_one_add, map_add, map_mul, map_natCast] at h1
    linear_combination h1

/-- **`Test r ↔ TestMul r`** for a prime `r ≠ 5`: the cyclotomic test and its multiplicative form are the
same condition. -/
theorem test_iff_testMul {r : ℕ} (hr : r.Prime) (hr5 : ¬5 ∣ r) : Test r ↔ TestMul r := by
  have : Fact r.Prime := ⟨hr⟩
  have h1 : ∀ t : ℕ, ¬r ∣ t ^ 5 + 1 →
      (InB1 r (expM r) (t : ZMod (r ^ 2)) 1 ↔ InB1Mul r (expM r) (t : ZMod (r ^ 2)) 1) := by
    intro t ht
    have hd : ¬(r : ℤ) ∣ (t : ℤ) ^ 5 + 1 ^ 5 := by
      intro hd
      apply ht
      rw [one_pow] at hd
      exact_mod_cast hd
    obtain ⟨hX, hS⟩ := isUnit_of_not_dvd hr hd
    simp only [Int.cast_natCast, Int.cast_one] at hX hS
    exact inB1_iff_inB1Mul hr5 hX hS
  have h2 : ∀ s : ℕ, ¬r ∣ 1 + s ^ 5 →
      (InB1 r (expM r) 1 (s : ZMod (r ^ 2)) ↔ InB1Mul r (expM r) 1 (s : ZMod (r ^ 2))) := by
    intro s hs
    have hd : ¬(r : ℤ) ∣ 1 ^ 5 + (s : ℤ) ^ 5 := by
      intro hd
      apply hs
      rw [one_pow] at hd
      exact_mod_cast hd
    obtain ⟨hX, hS⟩ := isUnit_of_not_dvd hr hd
    simp only [Int.cast_natCast, Int.cast_one] at hX hS
    exact inB1_iff_inB1Mul hr5 hX hS
  unfold Test TestMul TestExp TestMulExp
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨fun t ht hd hin => ha t ht hd ((h1 t hd).mpr hin),
      fun s hs hd hin => hb s hs hd ((h2 s hd).mpr hin)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨fun t ht hd hin => ha t ht hd ((h1 t hd).mp hin),
      fun s hs hd hin => hb s hs hd ((h2 s hd).mp hin)⟩

/-- the cyclotomic `u ≠ 0` (`u = L(1 + ζ)`) implies `(1 + ζ) ^ M ≠ 1`. -/
theorem fpow_eta_ne_one_of_Lmap_ne_zero {r : ℕ}
    (h : Lmap r (expM r) ⟨1, 1, 0, 0⟩ ≠ 0) :
    fpow (⟨1, 1, 0, 0⟩ : Z5 (ZMod (r ^ 2))) (expM r) ≠ 1 := by
  intro h1
  apply h
  unfold Lmap
  rw [h1]
  ext <;> simp

end LemmaL

/-!
### The test `T(r)` as `r + 1` linear systems (cyclotomic descent)
-/

section Classes

theorem red_mk (r : ℕ) (a b c d : ZMod (r ^ 2)) :
    red r ⟨a, b, c, d⟩ = ⟨ZMod.castHom (dvd_pow_self r two_ne_zero) (ZMod r) a,
      ZMod.castHom (dvd_pow_self r two_ne_zero) (ZMod r) b,
      ZMod.castHom (dvd_pow_self r two_ne_zero) (ZMod r) c,
      ZMod.castHom (dvd_pow_self r two_ne_zero) (ZMod r) d⟩ := rfl

theorem natCast_mul_c {S : Type*} [CommRing S] (n : ℕ) (w : Z5 S) :
    (n : Z5 S) * w = ⟨n * w.c0, n * w.c1, n * w.c2, n * w.c3⟩ := by
  ext <;> simp

theorem resDeg_ne_zero (r : ℕ) : resDeg r ≠ 0 := by
  unfold resDeg
  split_ifs <;> norm_num

theorem one_le_expM {r : ℕ} (hr : r.Prime) : 1 ≤ expM r := by
  have := Nat.one_lt_pow (resDeg_ne_zero r) hr.one_lt
  unfold expM
  omega

/-- `M ≡ -1 (mod r)`. -/
theorem expM_cast {r : ℕ} (hr : r.Prime) : ((expM r : ℕ) : Z5 (ZMod r)) = -1 := by
  have hpos : r ^ resDeg r = expM r + 1 := by
    have := Nat.pos_of_ne_zero (pow_ne_zero (resDeg r) hr.ne_zero)
    unfold expM
    omega
  have h0 : ((r ^ resDeg r : ℕ) : Z5 (ZMod r)) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero (Z5 (ZMod r)) r, zero_pow (resDeg_ne_zero r)]
  rw [hpos] at h0
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- For a unit `b` of `(ℤ/r²)[ζ]`: `(b mod r) ^ M = 1`. -/
theorem red_pow_expM {r : ℕ} [Fact r.Prime] (hr5 : ¬5 ∣ r) {b : Z5 (ZMod (r ^ 2))}
    (hb : IsUnit b) : red r b ^ expM r = 1 := by
  have hr : r.Prime := Fact.out
  have hpos : r ^ resDeg r = expM r + 1 := by
    have := Nat.pos_of_ne_zero (pow_ne_zero (resDeg r) hr.ne_zero)
    unfold expM
    omega
  have hfrob := pow_card_pow_resDeg hr5 (red r b)
  rw [hpos, pow_succ] at hfrob
  exact (hb.map _).mul_right_cancel (by rw [hfrob, one_mul])

/-- **Lemma L (b)**: `L(a b) = L(a) + L(b)` for units. -/
theorem Lmap_mul {r : ℕ} [Fact r.Prime] (hr5 : ¬5 ∣ r) {a b : Z5 (ZMod (r ^ 2))}
    (ha : IsUnit a) (hb : IsUnit b) :
    Lmap r (expM r) (a * b) = Lmap r (expM r) a + Lmap r (expM r) b := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  obtain ⟨ea, hea⟩ := exists_pow_expM_eq hr5 ha
  obtain ⟨eb, heb⟩ := exists_pow_expM_eq hr5 hb
  have hab : (a * b) ^ expM r = 1 + (r : Z5 (ZMod (r ^ 2))) * (ea + eb) := by
    rw [mul_pow, hea, heb]
    linear_combination (ea * eb) * natCast_mul_self r
  rw [Lmap_eq, Lmap_eq, Lmap_eq, hab, hea, heb, Lone_one_add, Lone_one_add, Lone_one_add, map_add]

/-- **Lemma L (e), in the form used by the test**: for a unit `a`,
`L(a + r c) = L(a) - c a⁻¹ mod r`, the inverse of `a mod r` being its `(M - 1)`-th power. -/
theorem Lmap_add_mul {r : ℕ} [Fact r.Prime] (hr5 : ¬5 ∣ r) {a : Z5 (ZMod (r ^ 2))}
    (ha : IsUnit a) (c : Z5 (ZMod (r ^ 2))) :
    Lmap r (expM r) (a + (r : Z5 (ZMod (r ^ 2))) * c) =
      Lmap r (expM r) a - red r c * fpow (red r a) (expM r - 1) := by
  have hr : r.Prime := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨a', ha'⟩ := ha.exists_right_inv
  obtain ⟨ea, hea⟩ := exists_pow_expM_eq hr5 ha
  have hrr := natCast_mul_self r
  have hfac : a + (r : Z5 (ZMod (r ^ 2))) * c = a * (1 + (r : Z5 (ZMod (r ^ 2))) * (c * a')) := by
    linear_combination (-(r : Z5 (ZMod (r ^ 2))) * c) * ha'
  have hpow : (a + (r : Z5 (ZMod (r ^ 2))) * c) ^ expM r =
      1 + (r : Z5 (ZMod (r ^ 2))) * (ea + expM r * (c * a')) := by
    rw [hfac, mul_pow, hea, one_add_mul_pow_of_sq_zero hrr]
    linear_combination (ea * (expM r * (c * a'))) * hrr
  have hinv : red r a' = fpow (red r a) (expM r - 1) := by
    rw [fpow_eq]
    have h1 : red r a * red r a' = 1 := by rw [← map_mul, ha', map_one]
    have h2 : red r a * red r a ^ (expM r - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (one_le_expM hr), red_pow_expM hr5 ha]
    calc red r a' = red r a' * (red r a * red r a ^ (expM r - 1)) := by rw [h2, mul_one]
      _ = (red r a * red r a') * red r a ^ (expM r - 1) := by ring
      _ = red r a ^ (expM r - 1) := by rw [h1, one_mul]
  rw [Lmap_eq, Lmap_eq, hpow, hea, Lone_one_add, Lone_one_add, map_add, map_mul, map_mul,
    map_natCast, expM_cast hr, hinv]
  ring

/-- The determinant of the `3 × 3` matrix with columns `p`, `q`, `v`. -/
def det3 {S : Type*} [CommRing S] (p1 p2 p3 q1 q2 q3 v1 v2 v3 : S) : S :=
  v1 * (p2 * q3 - p3 * q2) - v2 * (p1 * q3 - p3 * q1) + v3 * (p1 * q2 - p2 * q1)

theorem det3_eq_zero {S : Type*} [CommRing S] {p1 p2 p3 q1 q2 q3 v1 v2 v3 σ τ : S}
    (h1 : v1 + σ * p1 = τ * q1) (h2 : v2 + σ * p2 = τ * q2) (h3 : v3 + σ * p3 = τ * q3) :
    det3 p1 p2 p3 q1 q2 q3 v1 v2 v3 = 0 := by
  unfold det3
  linear_combination (p2 * q3 - p3 * q2) * h1 - (p1 * q3 - p3 * q1) * h2 + (p1 * q2 - p2 * q1) * h3

/-- Some `2 × 2` minor of the `4 × 2` matrix with columns `p`, `q` is not zero. -/
def Indep2 {S : Type*} [CommRing S] (p q : Z5 S) : Prop :=
  p.c0 * q.c1 - p.c1 * q.c0 ≠ 0 ∨ p.c0 * q.c2 - p.c2 * q.c0 ≠ 0 ∨ p.c0 * q.c3 - p.c3 * q.c0 ≠ 0 ∨
    p.c1 * q.c2 - p.c2 * q.c1 ≠ 0 ∨ p.c1 * q.c3 - p.c3 * q.c1 ≠ 0 ∨ p.c2 * q.c3 - p.c3 * q.c2 ≠ 0

instance {S : Type*} [CommRing S] [DecidableEq S] (p q : Z5 S) : Decidable (Indep2 p q) := by
  unfold Indep2
  infer_instance

/-- Some `3 × 3` minor of the `4 × 3` matrix with columns `p`, `q`, `v` is not zero. -/
def Indep3 {S : Type*} [CommRing S] (p q v : Z5 S) : Prop :=
  det3 p.c0 p.c1 p.c2 q.c0 q.c1 q.c2 v.c0 v.c1 v.c2 ≠ 0 ∨
    det3 p.c0 p.c1 p.c3 q.c0 q.c1 q.c3 v.c0 v.c1 v.c3 ≠ 0 ∨
    det3 p.c0 p.c2 p.c3 q.c0 q.c2 q.c3 v.c0 v.c2 v.c3 ≠ 0 ∨
    det3 p.c1 p.c2 p.c3 q.c1 q.c2 q.c3 v.c1 v.c2 v.c3 ≠ 0

instance {S : Type*} [CommRing S] [DecidableEq S] (p q v : Z5 S) : Decidable (Indep3 p q v) := by
  unfold Indep3
  infer_instance

theorem not_indep3 {S : Type*} [CommRing S] {p q v : Z5 S} {m n : ℕ}
    (h : v + (m : Z5 S) * p = (n : Z5 S) * q) : ¬Indep3 p q v := by
  rw [natCast_mul_c, natCast_mul_c] at h
  obtain ⟨h0, h1, h2, h3⟩ := Z5.ext_iff.mp h
  have h0' : v.c0 + (m : S) * p.c0 = (n : S) * q.c0 := h0
  have h1' : v.c1 + (m : S) * p.c1 = (n : S) * q.c1 := h1
  have h2' : v.c2 + (m : S) * p.c2 = (n : S) * q.c2 := h2
  have h3' : v.c3 + (m : S) * p.c3 = (n : S) * q.c3 := h3
  rintro (hd | hd | hd | hd)
  · exact hd (det3_eq_zero h0' h1' h2')
  · exact hd (det3_eq_zero h0' h1' h3')
  · exact hd (det3_eq_zero h0' h2' h3')
  · exact hd (det3_eq_zero h1' h2' h3')

theorem natCast_eq_zero_of_indep2 {S : Type*} [CommRing S] [NoZeroDivisors S] {p q : Z5 S}
    {m n : ℕ} (hi : Indep2 p q) (h : (m : Z5 S) * p = (n : Z5 S) * q) : (m : S) = 0 := by
  rw [natCast_mul_c, natCast_mul_c] at h
  obtain ⟨h0, h1, h2, h3⟩ := Z5.ext_iff.mp h
  have h0' : (m : S) * p.c0 = (n : S) * q.c0 := h0
  have h1' : (m : S) * p.c1 = (n : S) * q.c1 := h1
  have h2' : (m : S) * p.c2 = (n : S) * q.c2 := h2
  have h3' : (m : S) * p.c3 = (n : S) * q.c3 := h3
  rcases hi with hd | hd | hd | hd | hd | hd
  · exact (mul_eq_zero.mp (by linear_combination q.c1 * h0' - q.c0 * h1' :
      (m : S) * (p.c0 * q.c1 - p.c1 * q.c0) = 0)).resolve_right hd
  · exact (mul_eq_zero.mp (by linear_combination q.c2 * h0' - q.c0 * h2' :
      (m : S) * (p.c0 * q.c2 - p.c2 * q.c0) = 0)).resolve_right hd
  · exact (mul_eq_zero.mp (by linear_combination q.c3 * h0' - q.c0 * h3' :
      (m : S) * (p.c0 * q.c3 - p.c3 * q.c0) = 0)).resolve_right hd
  · exact (mul_eq_zero.mp (by linear_combination q.c2 * h1' - q.c1 * h2' :
      (m : S) * (p.c1 * q.c2 - p.c2 * q.c1) = 0)).resolve_right hd
  · exact (mul_eq_zero.mp (by linear_combination q.c3 * h1' - q.c1 * h3' :
      (m : S) * (p.c1 * q.c3 - p.c3 * q.c1) = 0)).resolve_right hd
  · exact (mul_eq_zero.mp (by linear_combination q.c3 * h2' - q.c2 * h3' :
      (m : S) * (p.c2 * q.c3 - p.c3 * q.c2) = 0)).resolve_right hd

/-- the cyclotomic `u = L(1 + ζ)`. -/
def unitU (r : ℕ) : Z5 (ZMod r) := Lmap r (expM r) ⟨1, 1, 0, 0⟩

/-- the cyclotomic `λ(t₀ : 1) = L(t₀ + ζ) - L(t₀ + 1)`. -/
def classV (r t₀ : ℕ) : Z5 (ZMod r) :=
  Lmap r (expM r) ⟨t₀, 1, 0, 0⟩ - Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩

/-- the cyclotomic `w = (t₀ + 1)⁻¹ - (t₀ + ζ)⁻¹` in `(ℤ/r)[ζ]`, the inverses computed as `(M - 1)`-th
powers. -/
def classW (r t₀ : ℕ) : Z5 (ZMod r) :=
  fpow (⟨(t₀ : ZMod r) + 1, 0, 0, 0⟩ : Z5 (ZMod r)) (expM r - 1) -
    fpow (⟨(t₀ : ZMod r), 1, 0, 0⟩ : Z5 (ZMod r)) (expM r - 1)

/-- The linear system of the class `t₀` modulo `r` has only the expected solutions: for
`t₀ ≠ 0`, the vectors `w`, `u`, `λ(t₀ : 1)` have a non-zero `3 × 3` minor (so
`λ(t₀ : 1) + s w = j u` has no solution); for `t₀ = 0`, `λ(0 : 1) = 0` and `w`, `u` have a
non-zero `2 × 2` minor (so `s w = j u` forces `s = 0`). -/
def ClassOK (r t₀ : ℕ) : Prop :=
  if t₀ = 0 then classV r 0 = 0 ∧ Indep2 (classW r 0) (unitU r)
  else Indep3 (classW r t₀) (unitU r) (classV r t₀)

instance (r t₀ : ℕ) : Decidable (ClassOK r t₀) := by
  unfold ClassOK
  infer_instance

/-- The class at infinity: `1 - ζ` and `u` have a non-zero `2 × 2` minor. -/
def InftyOK (r : ℕ) : Prop := Indep2 (⟨1, -1, 0, 0⟩ : Z5 (ZMod r)) (unitU r)

instance (r : ℕ) : Decidable (InftyOK r) := by
  unfold InftyOK
  infer_instance

/-- `λ(t₀ + r s : 1) = λ(t₀ : 1) + s w` (cyclotomic descent). -/
theorem theta_chart1 {r : ℕ} [Fact r.Prime] (hr5 : ¬5 ∣ r) {t₀ : ℕ} (ht : ¬r ∣ t₀ ^ 5 + 1)
    (s : ℕ) :
    Lmap r (expM r) ⟨((t₀ + r * s : ℕ) : ZMod (r ^ 2)), 1, 0, 0⟩ -
        Lmap r (expM r) ⟨((t₀ + r * s : ℕ) : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ =
      classV r t₀ + (s : Z5 (ZMod r)) * classW r t₀ := by
  have hr : r.Prime := Fact.out
  have hd : ¬(r : ℤ) ∣ (t₀ : ℤ) ^ 5 + 1 ^ 5 := by
    intro hd
    apply ht
    rw [one_pow] at hd
    exact_mod_cast hd
  obtain ⟨hX, hS⟩ := isUnit_of_not_dvd hr hd
  simp only [Int.cast_natCast, Int.cast_one] at hX hS
  have e1 : (⟨((t₀ + r * s : ℕ) : ZMod (r ^ 2)), 1, 0, 0⟩ : Z5 (ZMod (r ^ 2))) =
      ⟨t₀, 1, 0, 0⟩ + (r : Z5 (ZMod (r ^ 2))) * ⟨s, 0, 0, 0⟩ := by
    ext <;> simp
  have e2 : (⟨((t₀ + r * s : ℕ) : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) =
      ⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ + (r : Z5 (ZMod (r ^ 2))) * ⟨s, 0, 0, 0⟩ := by
    ext <;> simp
    ring
  have r1 : red r ⟨(t₀ : ZMod (r ^ 2)), 1, 0, 0⟩ = ⟨(t₀ : ZMod r), 1, 0, 0⟩ := by
    rw [red_mk]; ext <;> simp
  have r2 : red r ⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ = ⟨(t₀ : ZMod r) + 1, 0, 0, 0⟩ := by
    rw [red_mk]; ext <;> simp
  have r3 : red r ⟨(s : ZMod (r ^ 2)), 0, 0, 0⟩ = (s : Z5 (ZMod r)) := by
    rw [red_mk]; ext <;> simp
  rw [e1, e2, Lmap_add_mul hr5 hX, Lmap_add_mul hr5 hS, r1, r2, r3]
  unfold classV classW
  ring

theorem chart1_of_classes {r : ℕ} [Fact r.Prime] (hr5 : ¬5 ∣ r)
    (hcl : ∀ t₀ < r, ¬r ∣ t₀ ^ 5 + 1 → ClassOK r t₀) :
    ∀ t < r ^ 2, ¬r ∣ t ^ 5 + 1 → InB1 r (expM r) (t : ZMod (r ^ 2)) 1 → t = 0 := by
  intro t ht
  have hr : r.Prime := Fact.out
  obtain ⟨t₀, s, rfl, ht₀, hs⟩ : ∃ t₀ s, t = t₀ + r * s ∧ t₀ < r ∧ s < r :=
    ⟨t % r, t / r, (Nat.mod_add_div t r).symm, Nat.mod_lt _ hr.pos,
      Nat.div_lt_of_lt_mul (by rwa [← pow_two])⟩
  intro hd ⟨j, hj, hjeq⟩
  have hm : (t₀ + r * s) ≡ t₀ [MOD r] := Nat.add_mul_mod_self_left t₀ r s
  have hd0 : ¬r ∣ t₀ ^ 5 + 1 := fun h =>
    hd ((((hm.pow 5).add_right 1).dvd_iff dvd_rfl).mpr h)
  rw [theta_chart1 hr5 hd0 s] at hjeq
  have hc := hcl t₀ ht₀ hd0
  rcases Nat.eq_zero_or_pos t₀ with rfl | hpos
  · simp only [ClassOK, ↓reduceIte] at hc
    obtain ⟨hv, hi⟩ := hc
    rw [hv, zero_add] at hjeq
    have hs0 : (s : ZMod r) = 0 := natCast_eq_zero_of_indep2 hi hjeq
    have : s = 0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff s r).mp hs0) hs
    rw [this, mul_zero, add_zero]
  · have hne : t₀ ≠ 0 := by omega
    simp only [ClassOK, hne, ↓reduceIte] at hc
    exact absurd hc (not_indep3 hjeq)

theorem chart2_of_classes {r : ℕ} [Fact r.Prime] (hr5 : ¬5 ∣ r) (hinf : InftyOK r)
    (h1 : ∀ t < r ^ 2, ¬r ∣ t ^ 5 + 1 → InB1 r (expM r) (t : ZMod (r ^ 2)) 1 → t = 0) :
    ∀ s < r ^ 2, ¬r ∣ 1 + s ^ 5 → InB1 r (expM r) 1 (s : ZMod (r ^ 2)) → s = 0 := by
  intro s hs hd ⟨j, hj, hjeq⟩
  have hr : r.Prime := Fact.out
  have : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  have : Fact (1 < r ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hr.one_lt⟩
  by_cases hrs : r ∣ s
  · obtain ⟨s', rfl⟩ := hrs
    have hs' : s' < r := by
      rw [pow_two] at hs
      exact Nat.lt_of_mul_lt_mul_left hs
    have e1 : (⟨1, ((r * s' : ℕ) : ZMod (r ^ 2)), 0, 0⟩ : Z5 (ZMod (r ^ 2))) =
        1 + (r : Z5 (ZMod (r ^ 2))) * ⟨0, s', 0, 0⟩ := by
      ext <;> simp
    have e2 : (⟨1 + ((r * s' : ℕ) : ZMod (r ^ 2)), 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) =
        1 + (r : Z5 (ZMod (r ^ 2))) * ⟨s', 0, 0, 0⟩ := by
      ext <;> simp
    have r1 : red r ⟨0, (s' : ZMod (r ^ 2)), 0, 0⟩ = (s' : Z5 (ZMod r)) * ⟨0, 1, 0, 0⟩ := by
      rw [red_mk]; ext <;> simp
    have r2 : red r ⟨(s' : ZMod (r ^ 2)), 0, 0, 0⟩ = (s' : Z5 (ZMod r)) := by
      rw [red_mk]; ext <;> simp
    have hone : fpow (red r 1) (expM r - 1) = 1 := by rw [fpow_eq, map_one, one_pow]
    rw [e1, e2, Lmap_add_mul hr5 isUnit_one, Lmap_add_mul hr5 isUnit_one, hone, r1, r2] at hjeq
    have e : (⟨1, -1, 0, 0⟩ : Z5 (ZMod r)) = 1 - ⟨0, 1, 0, 0⟩ := by
      ext <;> simp [sub_eq_add_neg]
    have hfin : (s' : Z5 (ZMod r)) * ⟨1, -1, 0, 0⟩ = (j : Z5 (ZMod r)) * unitU r := by
      rw [e]
      unfold unitU
      linear_combination hjeq
    have hs0 : (s' : ZMod r) = 0 := natCast_eq_zero_of_indep2 hinf hfin
    have : s' = 0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff s' r).mp hs0) hs'
    rw [this, mul_zero]
  · exfalso
    have hrR : (((r : ℤ) : ZMod (r ^ 2))) ^ 2 = 0 := by
      rw [← Int.cast_pow]
      exact_mod_cast CharP.cast_eq_zero (ZMod (r ^ 2)) (r ^ 2)
    have hsu : IsUnit (((s : ℤ)) : ZMod (r ^ 2)) :=
      isUnit_intCast_of_not_dvd hr (by exact_mod_cast hrs) hrR
    rw [Int.cast_natCast] at hsu
    obtain ⟨c, hc⟩ := hsu.exists_right_inv
    have hdz : ¬(r : ℤ) ∣ (1 : ℤ) ^ 5 + (s : ℤ) ^ 5 := by
      intro h
      apply hd
      rw [one_pow] at h
      exact_mod_cast h
    obtain ⟨hX, hS⟩ := isUnit_of_not_dvd hr hdz
    simp only [Int.cast_natCast, Int.cast_one] at hX hS
    have hCs : IsUnit (⟨(s : ZMod (r ^ 2)), 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) :=
      IsUnit.of_mul_eq_one (⟨c, 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) (by ext <;> simp [hc])
    have eX : (⟨1, (s : ZMod (r ^ 2)), 0, 0⟩ : Z5 (ZMod (r ^ 2))) = ⟨s, 0, 0, 0⟩ * ⟨c, 1, 0, 0⟩ := by
      ext <;> simp [hc]
    have eS : (⟨1 + (s : ZMod (r ^ 2)), 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) =
        ⟨s, 0, 0, 0⟩ * ⟨c + 1, 0, 0, 0⟩ := by
      ext <;> simp [mul_add, hc]
    have hX' : IsUnit (⟨c, 1, 0, 0⟩ : Z5 (ZMod (r ^ 2))) := isUnit_of_mul_isUnit_right (eX ▸ hX)
    have hS' : IsUnit (⟨c + 1, 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) :=
      isUnit_of_mul_isUnit_right (eS ▸ hS)
    rw [eX, eS, Lmap_mul hr5 hCs hX', Lmap_mul hr5 hCs hS'] at hjeq
    have hin : InB1 r (expM r) ((c.val : ℕ) : ZMod (r ^ 2)) 1 := by
      rw [ZMod.natCast_zmod_val]
      exact ⟨j, hj, by linear_combination hjeq⟩
    have hunit : IsUnit (((c.val ^ 5 + 1 : ℕ)) : ZMod (r ^ 2)) := by
      have hz : IsUnit ((((1 : ℤ) ^ 5 + (s : ℤ) ^ 5 : ℤ)) : ZMod (r ^ 2)) :=
        isUnit_intCast_of_not_dvd hr hdz hrR
      have e : ((((1 : ℤ) ^ 5 + (s : ℤ) ^ 5 : ℤ)) : ZMod (r ^ 2)) =
          (s : ZMod (r ^ 2)) ^ 5 * ((c.val ^ 5 + 1 : ℕ) : ZMod (r ^ 2)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        linear_combination (-((s : ZMod (r ^ 2)) * c) ^ 4 - ((s : ZMod (r ^ 2)) * c) ^ 3 -
          ((s : ZMod (r ^ 2)) * c) ^ 2 - (s : ZMod (r ^ 2)) * c - 1) * hc
      rw [e] at hz
      exact isUnit_of_mul_isUnit_right hz
    have h0 := h1 c.val (ZMod.val_lt c) (not_dvd_of_isUnit_natCast hr hunit) hin
    have hc0 : c = 0 := (ZMod.val_eq_zero c).mp h0
    rw [hc0, mul_zero] at hc
    exact zero_ne_one hc

/-- **The test `T(r)` from `r + 1` linear systems** (cyclotomic descent): if every residue class
`t₀` modulo `r` with `r ∤ t₀ ^ 5 + 1` satisfies `ClassOK`, and the class at infinity satisfies
`InftyOK`, then `Test r` holds. (A sufficient condition: a class whose three vectors have rank 2
and no solution is not recognised.) -/
theorem test_of_classes {r : ℕ} (hr : r.Prime) (hr5 : ¬5 ∣ r)
    (hcl : ∀ t₀ < r, ¬r ∣ t₀ ^ 5 + 1 → ClassOK r t₀) (hinf : InftyOK r) : Test r := by
  have : Fact r.Prime := ⟨hr⟩
  have h1 := chart1_of_classes hr5 hcl
  unfold Test TestExp
  exact ⟨h1, chart2_of_classes hr5 hinf h1⟩

end Classes

/-!
### The base theorem of the cyclotomic test under the test as the paper states it
-/

section BaseTheoremTest

open NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K] {ζ : K}

/-- **The base theorem of the cyclotomic test, part (A) with the conclusion of (B), under the cyclotomic test `T(r)`.**
Let `r` be an odd prime, `r ≠ 5`, such that `Test r` holds. Let `x`, `y` be coprime integers with
`x ^ 5 + y ^ 5 = z ^ r`, `5 ∤ z` and `r ∤ z`. Then `r² ∣ x` or `r² ∣ y`; and if moreover
`u = L(1 + ζ) ≠ 0`, then `x + ζ y` is an `r`-th power in the ring of integers of `ℚ(ζ₅)`. -/
theorem base_theorem_test (hζ : IsPrimitiveRoot ζ 5) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hr5 : r ≠ 5) (hT : Test r) {x y z : ℤ}
    (hxy : IsCoprime x y) (h : x ^ 5 + y ^ 5 = z ^ r) (h5 : ¬(5 : ℤ) ∣ z)
    (hrz : ¬(r : ℤ) ∣ z) :
    ((r : ℤ) ^ 2 ∣ x ∨ (r : ℤ) ^ 2 ∣ y) ∧
      (Lmap r (expM r) ⟨1, 1, 0, 0⟩ ≠ 0 →
        ∃ γ : 𝓞 K, (x : 𝓞 K) + hζ.toInteger * y = γ ^ r) := by
  have hr5' : ¬5 ∣ r := fun hd => hr5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hr).mp hd).symm
  obtain ⟨h1, h2⟩ := base_theorem hζ hr hr2 hr5 ((test_iff_testMul hr hr5').mp hT) hxy h h5 hrz
  exact ⟨h1, fun hu => h2 (fpow_eta_ne_one_of_Lmap_ne_zero hu)⟩

/-- **The base theorem of the cyclotomic test, part (B), under the cyclotomic test `T(r)`.** Assume the two published
inputs at the exponent `r`, `r` an odd prime other than `5`, and `Test r`. Then every solution of
`x ^ 5 + y ^ 5 = z ^ r` in integers with `gcd (x, y, z) = 1` and `x y z ≠ 0` has `5 ∤ z`, `r ∤ z`,
`r² ∣ x` or `r² ∣ y`; and if moreover `u = L(1 + ζ) ≠ 0`, then `x + ζ y = γ ^ r` for an integer
`γ` of `ℚ(ζ₅)`. -/
theorem base_theorem_of_known_test (hζ : IsPrimitiveRoot ζ 5) {r : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hT : Test r)
    (hK1 : Known.DahmenSiksekFiveDvdAt r) (hK2 : Known.BCDFSecondCaseAt r) {x y z : ℤ}
    (h : x ^ 5 + y ^ 5 = z ^ r) (hg : Known.GcdOne x y z) (hne : x * y * z ≠ 0) :
    ¬(5 : ℤ) ∣ z ∧ ¬(r : ℤ) ∣ z ∧ ((r : ℤ) ^ 2 ∣ x ∨ (r : ℤ) ^ 2 ∣ y) ∧
      (Lmap r (expM r) ⟨1, 1, 0, 0⟩ ≠ 0 →
        ∃ γ : 𝓞 K, (x : 𝓞 K) + hζ.toInteger * y = γ ^ r) := by
  have hr5' : ¬5 ∣ r := fun hd => hr5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hr).mp hd).symm
  obtain ⟨h1, h2, h3, h4⟩ := base_theorem_of_known hζ hr hr2 hr5
    ((test_iff_testMul hr hr5').mp hT) hK1 hK2 h hg hne
  exact ⟨h1, h2, h3, fun hu => h4 (fpow_eta_ne_one_of_Lmap_ne_zero hu)⟩

end BaseTheoremTest

end FiveFive

end GenFermat

end
