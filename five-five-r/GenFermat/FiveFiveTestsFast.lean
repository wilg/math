/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTests
public import GenFermat.FiveFiveBridgeG12
import Mathlib.Tactic

/-!
# Fast kernel-evaluatable checkers for the five tests

Provides pure-`Nat` computable checkers for all components of
`GenFermat.FiveFive.Covered r` and proves `covered_of_fastCoveredBool`, enabling Lean's kernel
(`decide +kernel`) to verify all 372 covered primes below `10,000`.

## Main definitions and equivalences

* `strictNat`: call-by-value `Nat` continuation wrapper using `Nat.rec` on `Nat.succ x` (reduces by
  `rfl` symbolically, forces `NatLit` in WHNF without continuation duplication).
* `powMod`, `powNatFast`: binary modular and integer exponentiation (`powMod_eq`, `powNatFast_eq`).
* `fastPrimeBool`: trial-division primality test (`prime_of_fastPrimeBool`).
* `fastNonResidueFiveBool`, `fastNotWieferichBool`: fast `(C2)` and `(C3)` checkers.
* `checkPrimRoot`: `O(r)` primitive-root verifier modulo `r` (`sum_Icc_eq_sum_pow_of_checkPrimRoot`,
  `forall_lt_of_checkPrimRoot`).
* `packTreeFast`, `mkBPowsUntil`, `unpackLadderRev`: balanced binary-tree Kronecker polynomial
  packing and limb extraction (`unpackLadderRev_mkBPowsUntil`, `polyEvalNat_mul_extract`).
* `fastDeltaBool`: denominator-free `O(r)` fraction recurrence for `(C5)` (`delta_ne_zero_of_fastDeltaBool`).
* `fastBernoulliBool`: Kummer-Voronoi + Bluestein Chirp-Z + 1D Kronecker checker for `(C4)`
  (`bernoulliTest_of_fastBernoulliBool`).
* `fastTestBool`: Frobenius lift + truncated logarithm + Montgomery batch inversion + Bluestein +
  2D Kronecker checker for `(C1)` (`test_of_fastTestBool`).
* `fastCoveredBool`: combined checker (`covered_of_fastCoveredBool`).
-/

@[expose] public section

namespace GenFermat.FiveFive

open Finset

/-! ## 1. Strict `Nat` evaluation, modular powers, primality, and `(C2)`, `(C3)` -/

/-- Forces `x : ℕ` to WHNF in the kernel via `Nat.rec` on `Nat.succ x`, while reducing to `f x`
by `rfl`. -/
def strictNat {α : Type} (x : ℕ) : (ℕ → α) → α :=
  @Nat.rec (fun _ => (ℕ → α) → α) (fun f => f 0) (fun n _ f => f n) (Nat.succ x)

@[simp]
theorem strictNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : strictNat x f = f x := rfl

/-- Auxiliary binary modular exponentiation `acc * a ^ e % m`. -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun _ _ acc => acc)
    (fun _ go a e acc =>
      if e == 0 then acc
      else
        strictNat ((a * a) % m) fun a2 =>
        strictNat (e / 2) fun e2 =>
        if e % 2 == 1 then
          strictNat ((acc * a) % m) fun acc' => go a2 e2 acc'
        else
          go a2 e2 acc)

theorem powModAux_zero (m a e acc : ℕ) : powModAux m 0 a e acc = acc := rfl

theorem powModAux_succ (m fuel a e acc : ℕ) :
    powModAux m (fuel + 1) a e acc =
      if e == 0 then acc
      else if e % 2 == 1 then powModAux m fuel ((a * a) % m) (e / 2) ((acc * a) % m)
      else powModAux m fuel ((a * a) % m) (e / 2) acc := rfl

theorem powModAux_eq {m : ℕ} (hm : 0 < m) :
    ∀ (fuel a e acc : ℕ), e < 2 ^ fuel → acc < m → powModAux m fuel a e acc = (acc * a ^ e) % m
  | 0, a, e, acc, he, hacc => by
    have he0 : e = 0 := by simpa using he
    subst he0
    rw [powModAux_zero, pow_zero, mul_one, Nat.mod_eq_of_lt hacc]
  | fuel + 1, a, e, acc, he, hacc => by
    rw [powModAux_succ]
    by_cases he0 : e = 0
    · subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      by_cases hodd : e % 2 = 1
      · simp only [beq_iff_eq.mpr hodd, ↓reduceIte]
        rw [powModAux_eq hm fuel ((a * a) % m) (e / 2) ((acc * a) % m) he2 (Nat.mod_lt _ hm)]
        have hexp : a ^ e = a * (a * a) ^ (e / 2) := by
          conv_lhs => rw [← Nat.div_add_mod e 2, hodd]
          rw [pow_add, pow_one, pow_mul, sq, mul_comm]
        rw [hexp, Nat.mul_mod ((acc * a) % m), Nat.mod_mod, Nat.pow_mod, Nat.mod_mod,
          ← Nat.pow_mod, ← Nat.mul_mod, mul_assoc]
      · have hmod0 : e % 2 = 0 := by omega
        simp only [beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]
        rw [powModAux_eq hm fuel ((a * a) % m) (e / 2) acc he2 hacc]
        have hexp : a ^ e = (a * a) ^ (e / 2) := by
          conv_lhs => rw [← Nat.div_add_mod e 2, hmod0, add_zero, pow_mul, sq]
        rw [hexp, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- Fast modular exponentiation `a ^ e % m` for `e < 2 ^ 64`. -/
def powMod (m a e : ℕ) : ℕ :=
  if m == 0 then 0 else
    strictNat (a % m) fun a0 =>
    strictNat (1 % m) fun acc0 =>
    powModAux m 64 a0 e acc0

theorem powMod_eq {m a e : ℕ} (hm : 0 < m) (he : e < 2 ^ 64) :
    powMod m a e = a ^ e % m := by
  unfold powMod
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  simp only [hm0, Bool.false_eq_true, ↓reduceIte, strictNat_eq]
  rw [powModAux_eq hm 64 (a % m) e (1 % m) he (Nat.mod_lt _ hm)]
  rw [Nat.mul_mod (1 % m), Nat.mod_mod, ← Nat.mul_mod, one_mul,
    Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

theorem powMod_cast_zmod {r : ℕ} [NeZero r] (a : ℕ) {e : ℕ} (he : e < 2 ^ 64) :
    ((powMod r a e : ℕ) : ZMod r) = (a : ZMod r) ^ e := by
  rw [powMod_eq (NeZero.pos r) he, ZMod.natCast_mod, Nat.cast_pow]

/-- Exact binary exponentiation `b ^ e` in `ℕ` for `e < 2 ^ 20`. -/
def powNatFastAux : ℕ → ℕ → ℕ → ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun _ _ acc => acc)
    (fun _ go b e acc =>
      if e == 0 then acc
      else
        strictNat (b * b) fun b2 =>
        strictNat (e / 2) fun e2 =>
        if e % 2 == 1 then
          strictNat (acc * b) fun acc' => go b2 e2 acc'
        else
          go b2 e2 acc)

theorem powNatFastAux_zero (b e acc : ℕ) : powNatFastAux 0 b e acc = acc := rfl

theorem powNatFastAux_succ (fuel b e acc : ℕ) :
    powNatFastAux (fuel + 1) b e acc =
      if e == 0 then acc
      else if e % 2 == 1 then powNatFastAux fuel (b * b) (e / 2) (acc * b)
      else powNatFastAux fuel (b * b) (e / 2) acc := rfl

theorem powNatFastAux_eq :
    ∀ (fuel b e acc : ℕ), e < 2 ^ fuel → powNatFastAux fuel b e acc = acc * b ^ e
  | 0, b, e, acc, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    rw [powNatFastAux_zero, pow_zero, mul_one]
  | fuel + 1, b, e, acc, he => by
    rw [powNatFastAux_succ]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      by_cases hodd : e % 2 = 1
      · simp only [beq_iff_eq.mpr hodd, ↓reduceIte]
        rw [powNatFastAux_eq fuel (b * b) (e / 2) (acc * b) he2]
        have hexp : b ^ e = b * (b * b) ^ (e / 2) := by
          conv_lhs => rw [← Nat.div_add_mod e 2, hodd]
          rw [pow_add, pow_one, pow_mul, sq, mul_comm]
        rw [hexp, mul_assoc]
      · have hmod0 : e % 2 = 0 := by omega
        simp only [beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]
        rw [powNatFastAux_eq fuel (b * b) (e / 2) acc he2]
        have hexp : b ^ e = (b * b) ^ (e / 2) := by
          conv_lhs => rw [← Nat.div_add_mod e 2, hmod0, add_zero, pow_mul, sq]
        rw [hexp]

def powNatFast (b e : ℕ) : ℕ := powNatFastAux 20 b e 1

theorem powNatFast_eq (b : ℕ) {e : ℕ} (he : e < 2 ^ 20) : powNatFast b e = b ^ e := by
  rw [powNatFast, powNatFastAux_eq 20 b e 1 he, one_mul]

/-- Trial division from `d` up to `d * d <= r`. -/
def noDivFrom (r : ℕ) : ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool)
    (fun _ => false)
    (fun _ go d =>
      if r < d * d then true
      else if r % d == 0 then false
      else strictNat (d + 1) fun d' => go d')

theorem noDivFrom_succ (r fuel d : ℕ) :
    noDivFrom r (fuel + 1) d =
      if r < d * d then true
      else if r % d == 0 then false
      else noDivFrom r fuel (d + 1) := rfl

theorem noDivFrom_spec (r : ℕ) :
    ∀ (fuel d : ℕ), noDivFrom r fuel d = true → ∀ k, d ≤ k → k * k ≤ r → r % k ≠ 0
  | 0, _, h => by cases h
  | fuel + 1, d, h => by
    rw [noDivFrom_succ] at h
    intro k hdk hkr
    by_cases hlt : r < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hrem : r % d = 0
      · simp [hrem] at h
      · simp only [beq_false_of_ne hrem, Bool.false_eq_true, ↓reduceIte] at h
        by_cases heq : k = d
        · subst heq; exact hrem
        · exact noDivFrom_spec r fuel (d + 1) h k (by omega) hkr

/-- Fast trial-division primality check. -/
def fastPrimeBool (r : ℕ) : Bool :=
  decide (2 ≤ r) && noDivFrom r r 2

theorem prime_of_fastPrimeBool {r : ℕ} (h : fastPrimeBool r = true) : r.Prime := by
  unfold fastPrimeBool at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hm_prime : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : r.minFac ∣ r := Nat.minFac_dvd r
  have hm_sq : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
  exact noDivFrom_spec r r 2 hnd r.minFac hm_prime.two_le (by rwa [← sq])
    (Nat.mod_eq_zero_of_dvd hm_dvd)

/-- Fast `(C2)` check. -/
def fastNonResidueFiveBool (r : ℕ) : Bool :=
  (r % 5 == 2) || (r % 5 == 3)

theorem nonResidueFive_of_fast {r : ℕ} (h : fastNonResidueFiveBool r = true) :
    NonResidueFive r := by
  unfold fastNonResidueFiveBool NonResidueFive at *
  simpa [Bool.or_eq_true, beq_iff_eq] using h

/-- Fast `(C3)` check. -/
def fastNotWieferichBool (r : ℕ) : Bool :=
  powMod (r ^ 2) 2 (r - 1) != 1

theorem not_wieferich_of_fast {r : ℕ} (h7 : 7 ≤ r) (hrb : r < 2 ^ 64)
    (h : fastNotWieferichBool r = true) : ¬Wieferich r := by
  unfold fastNotWieferichBool at h
  rw [bne_iff_ne] at h
  have hr2_gt1 : 1 < r ^ 2 := by nlinarith
  rw [powMod_eq (by omega) (by omega)] at h
  intro hw
  unfold Wieferich at hw
  obtain ⟨q, hq⟩ := hw
  have hpow_ge1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  have heq : 2 ^ (r - 1) = 1 + r ^ 2 * q := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr2_gt1] at h
  exact h rfl

/-! ## 2. Primitive-root checker modulo `r` -/

def checkPrimRootAux (r g : ℕ) : ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool)
    (fun _ => true)
    (fun _ go cur =>
      if cur == 1 then false
      else strictNat ((cur * g) % r) fun cur' => go cur')

theorem checkPrimRootAux_succ (r g rem cur : ℕ) :
    checkPrimRootAux r g (rem + 1) cur =
      if cur == 1 then false else checkPrimRootAux r g rem ((cur * g) % r) := rfl

theorem checkPrimRootAux_spec {r g : ℕ} (hr : 1 < r) :
    ∀ (rem cur : ℕ), cur < r → checkPrimRootAux r g rem cur = true →
      ∀ m < rem, (cur : ZMod r) * (g : ZMod r) ^ m ≠ 1
  | 0, _, _, _, m, hm => by omega
  | rem + 1, cur, hcur, h, m, hm => by
    rw [checkPrimRootAux_succ] at h
    by_cases hc1 : cur == 1
    · simp [hc1] at h
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
      have hne1 : cur ≠ 1 := by simpa [beq_iff_eq] using hc1
      have : Fact (1 < r) := ⟨hr⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [pow_zero, mul_one]
        intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_cast_of_lt hcur, ZMod.val_one] at hv
        exact hne1 hv
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have ih := checkPrimRootAux_spec hr rem ((cur * g) % r) (Nat.mod_lt _ (by omega)) h m' (by omega)
        intro heq
        apply ih
        rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc]
        simpa [pow_succ'] using heq

/-- Checks `1 ≤ g < r`, `g ^ (r - 1) % r == 1`, and `g ^ d % r != 1` for `1 ≤ d ≤ r - 2`. -/
def checkPrimRoot (r g : ℕ) : Bool :=
  decide (1 ≤ g ∧ g < r) && (powMod r g (r - 1) == 1) &&
    strictNat (g % r) fun g0 => checkPrimRootAux r g (r - 2) g0

theorem checkPrimRoot_ne_zero {r g : ℕ} [Fact r.Prime] (h : checkPrimRoot r g = true) :
    (g : ZMod r) ≠ 0 := by
  unfold checkPrimRoot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg1, hgr⟩, _⟩, _⟩ := h
  intro h0
  have hdvd : r ∣ g := (ZMod.natCast_eq_zero_iff g r).mp h0
  have := Nat.le_of_dvd hg1 hdvd
  omega

theorem checkPrimRoot_injOn {r g : ℕ} [hr : Fact r.Prime] (h : checkPrimRoot r g = true) :
    Set.InjOn (fun i : ℕ => ((g : ZMod r) ^ i).val) (range (r - 1) : Set ℕ) := by
  have hg0 : (g : ZMod r) ≠ 0 := checkPrimRoot_ne_zero h
  unfold checkPrimRoot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, strictNat_eq] at h
  obtain ⟨⟨_, _⟩, haux⟩ := h
  have hr1 : 1 < r := hr.out.one_lt
  have hpow_ne_one : ∀ d, 1 ≤ d → d ≤ r - 2 → (g : ZMod r) ^ d ≠ 1 := by
    intro d hd1 hdr
    have hspec := checkPrimRootAux_spec hr1 (r - 2) (g % r) (Nat.mod_lt _ (by omega)) haux (d - 1) (by omega)
    rw [ZMod.natCast_mod, ← pow_succ', show d - 1 + 1 = d by omega] at hspec
    exact hspec
  intro i₁ hi₁ i₂ hi₂ heq
  simp only [coe_range, Set.mem_Iio] at hi₁ hi₂
  have hz : (g : ZMod r) ^ i₁ = (g : ZMod r) ^ i₂ := ZMod.val_injective r heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exfalso
    have h1 : (g : ZMod r) ^ i₁ * 1 = (g : ZMod r) ^ i₁ * (g : ZMod r) ^ (i₂ - i₁) := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hlt.le, hz]
    have hd1 : (g : ZMod r) ^ (i₂ - i₁) = 1 :=
      (mul_left_cancel₀ (pow_ne_zero i₁ hg0) h1).symm
    exact hpow_ne_one (i₂ - i₁) (by omega) (by omega) hd1
  · rfl
  · exfalso
    have h1 : (g : ZMod r) ^ i₂ * 1 = (g : ZMod r) ^ i₂ * (g : ZMod r) ^ (i₁ - i₂) := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hgt.le, ← hz]
    have hd1 : (g : ZMod r) ^ (i₁ - i₂) = 1 :=
      (mul_left_cancel₀ (pow_ne_zero i₂ hg0) h1).symm
    exact hpow_ne_one (i₁ - i₂) (by omega) (by omega) hd1

theorem image_pow_eq_Icc_of_checkPrimRoot {r g : ℕ} [hr : Fact r.Prime]
    (h : checkPrimRoot r g = true) :
    (range (r - 1)).image (fun i : ℕ => ((g : ZMod r) ^ i).val) = Icc 1 (r - 1) := by
  have hg0 : (g : ZMod r) ≠ 0 := checkPrimRoot_ne_zero h
  have hinj := checkPrimRoot_injOn h
  have hsub : (range (r - 1)).image (fun i : ℕ => ((g : ZMod r) ^ i).val) ⊆ Icc 1 (r - 1) := by
    intro v hv
    rw [mem_image] at hv
    obtain ⟨i, _, rfl⟩ := hv
    rw [mem_Icc]
    have hne : (g : ZMod r) ^ i ≠ 0 := pow_ne_zero i hg0
    have hpos : 0 < ((g : ZMod r) ^ i).val := Nat.pos_of_ne_zero fun h0 => hne ((ZMod.val_eq_zero _).mp h0)
    have hlt : ((g : ZMod r) ^ i).val < r := ZMod.val_lt _
    omega
  apply eq_of_subset_of_card_le hsub
  rw [card_image_of_injOn hinj, card_range, Nat.card_Icc]
  have := hr.out.two_le
  omega

theorem sum_Icc_eq_sum_pow_of_checkPrimRoot {M : Type*} [AddCommMonoid M] {r g : ℕ}
    [Fact r.Prime] (h : checkPrimRoot r g = true) (F : ℕ → M) :
    ∑ a ∈ Icc 1 (r - 1), F a = ∑ i ∈ range (r - 1), F (((g : ZMod r) ^ i).val) := by
  rw [← image_pow_eq_Icc_of_checkPrimRoot h, sum_image (checkPrimRoot_injOn h)]

theorem forall_lt_of_checkPrimRoot {r g : ℕ} [Fact r.Prime] (h : checkPrimRoot r g = true)
    {P : ℕ → Prop} (h0 : P 0) (hpow : ∀ a < r - 1, P (((g : ZMod r) ^ a).val)) :
    ∀ t₀ < r, P t₀ := by
  intro t₀ ht₀
  rcases Nat.eq_zero_or_pos t₀ with rfl | hpos
  · exact h0
  · have hmem : t₀ ∈ Icc 1 (r - 1) := mem_Icc.mpr ⟨hpos, by omega⟩
    rw [← image_pow_eq_Icc_of_checkPrimRoot h, mem_image] at hmem
    obtain ⟨a, ha, rfl⟩ := hmem
    exact hpow a (mem_range.mp ha)

/-! ## 3. Balanced Kronecker polynomial packing and limb extraction -/

/-- Reference Horner evaluation of `xs : List ℕ` at base `B`. -/
def polyEvalNat (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + B * polyEvalNat B xs

/-- Total `m`-th coefficient of `xs : List ℕ` (`0` out of bounds). -/
def coeffAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, m + 1 => coeffAt xs m

theorem coeffAt_eq_zero_of_le : ∀ (xs : List ℕ) (m : ℕ), xs.length ≤ m → coeffAt xs m = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, m + 1, h => coeffAt_eq_zero_of_le xs m (by simp at h; omega)

/-- Pairwise folding of `List ℕ` driven by `Nat.rec` (no `List.brecOn`). -/
def packPairsN (B : ℕ) : ℕ → List ℕ → List ℕ :=
  @Nat.rec (fun _ => List ℕ → List ℕ)
    (fun _ => [])
    (fun _ go xs =>
      match xs with
      | [] => []
      | [x] => [x]
      | x :: y :: rest =>
        strictNat (x + B * y) fun xy => xy :: go rest)

theorem packPairsN_spec (B : ℕ) :
    ∀ (len : ℕ) (xs : List ℕ), xs.length ≤ 2 * len →
      polyEvalNat (B * B) (packPairsN B len xs) = polyEvalNat B xs ∧
        (packPairsN B len xs).length ≤ len
  | 0, xs, hlen => by
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨rfl, le_rfl⟩
  | len + 1, [], _ => ⟨rfl, Nat.zero_le _⟩
  | len + 1, [x], _ => by
    change x + B * B * 0 = x + B * (0 : ℕ) ∧ 1 ≤ len + 1
    exact ⟨by ring, by omega⟩
  | len + 1, x :: y :: rest, hlen => by
    have hrest : rest.length ≤ 2 * len := by simp at hlen; omega
    obtain ⟨heval, hle⟩ := packPairsN_spec B len rest hrest
    change (x + B * y) + (B * B) * polyEvalNat (B * B) (packPairsN B len rest) =
        x + B * (y + B * polyEvalNat B rest) ∧
      (packPairsN B len rest).length + 1 ≤ len + 1
    rw [heval]
    exact ⟨by ring, by omega⟩

/-- Balanced binary-tree evaluation of `polyEvalNat B xs` for `xs.length ≤ n ≤ 2 ^ 16`. -/
def packTreeFastLoop : ℕ → ℕ → ℕ → List ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → ℕ)
    (fun _ _ ys => ys.headD 0)
    (fun _ go len Bcur ys =>
      if len <= 1 then ys.headD 0
      else
        strictNat ((len + 1) / 2) fun len' =>
        strictNat (Bcur * Bcur) fun B2 =>
        go len' B2 (packPairsN Bcur len' ys))

theorem packTreeFastLoop_zero (len Bcur : ℕ) (ys : List ℕ) :
    packTreeFastLoop 0 len Bcur ys = ys.headD 0 := rfl

theorem packTreeFastLoop_succ (fuel len Bcur : ℕ) (ys : List ℕ) :
    packTreeFastLoop (fuel + 1) len Bcur ys =
      if len ≤ 1 then ys.headD 0
      else packTreeFastLoop fuel ((len + 1) / 2) (Bcur * Bcur) (packPairsN Bcur ((len + 1) / 2) ys) := rfl

def packTreeFast (B n : ℕ) (xs : List ℕ) : ℕ :=
  packTreeFastLoop 16 n B xs

theorem headD_eq_polyEvalNat_of_length_le_one (B : ℕ) :
    ∀ (ys : List ℕ), ys.length ≤ 1 → ys.headD 0 = polyEvalNat B ys
  | [], _ => rfl
  | [x], _ => by simp [polyEvalNat]
  | _ :: _ :: _, h => by simp at h

theorem packTreeFastLoop_eq :
    ∀ (fuel len Bcur : ℕ) (ys : List ℕ), ys.length ≤ len → len ≤ 2 ^ fuel →
      packTreeFastLoop fuel len Bcur ys = polyEvalNat Bcur ys
  | 0, len, Bcur, ys, hys, hlen => by
    rw [packTreeFastLoop_zero]
    exact headD_eq_polyEvalNat_of_length_le_one Bcur ys (by simpa using le_trans hys hlen)
  | fuel + 1, len, Bcur, ys, hys, hlen => by
    rw [packTreeFastLoop_succ]
    by_cases h1 : len ≤ 1
    · simp only [h1, ↓reduceIte]
      exact headD_eq_polyEvalNat_of_length_le_one Bcur ys (le_trans hys h1)
    · simp only [h1, ↓reduceIte]
      have h2 : ys.length ≤ 2 * ((len + 1) / 2) := by omega
      obtain ⟨heval, hlen'⟩ := packPairsN_spec Bcur ((len + 1) / 2) ys h2
      have hpow : (len + 1) / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hlen; omega
      rw [packTreeFastLoop_eq fuel ((len + 1) / 2) (Bcur * Bcur) _ hlen' hpow, heval]

theorem packTreeFast_eq {B n : ℕ} {xs : List ℕ} (hxs : xs.length ≤ n) (hn : n ≤ 2 ^ 16) :
    packTreeFast B n xs = polyEvalNat B xs :=
  packTreeFastLoop_eq 16 n B xs hxs hn

/-- Coefficientwise addition and Cauchy convolution on `List ℕ` (for Kronecker proof). -/
def addListNat : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addListNat xs ys

def mulListNat : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => addListNat (ys.map (x * ·)) (0 :: mulListNat xs ys)

theorem polyEvalNat_addListNat (B : ℕ) :
    ∀ (xs ys : List ℕ), polyEvalNat B (addListNat xs ys) = polyEvalNat B xs + polyEvalNat B ys
  | [], ys => by simp [addListNat, polyEvalNat]
  | x :: xs, [] => by simp [addListNat, polyEvalNat]
  | x :: xs, y :: ys => by
    simp only [addListNat, polyEvalNat, polyEvalNat_addListNat B xs ys]
    ring

theorem polyEvalNat_map_mul (B c : ℕ) :
    ∀ (ys : List ℕ), polyEvalNat B (ys.map (c * ·)) = c * polyEvalNat B ys
  | [] => by simp [polyEvalNat]
  | y :: ys => by
    simp only [List.map_cons, polyEvalNat, polyEvalNat_map_mul B c ys]
    ring

theorem polyEvalNat_mulListNat (B : ℕ) :
    ∀ (us vs : List ℕ), polyEvalNat B (mulListNat us vs) = polyEvalNat B us * polyEvalNat B vs
  | [], _ => by simp [mulListNat, polyEvalNat]
  | u :: us, vs => by
    simp only [mulListNat, polyEvalNat, polyEvalNat_addListNat, polyEvalNat_map_mul, zero_add,
      polyEvalNat_mulListNat B us vs]
    ring

theorem coeffAt_addListNat :
    ∀ (xs ys : List ℕ) (m : ℕ), coeffAt (addListNat xs ys) m = coeffAt xs m + coeffAt ys m
  | [], ys, m => by simp [addListNat, coeffAt]
  | x :: xs, [], m => by cases m <;> simp [addListNat, coeffAt]
  | x :: xs, y :: ys, 0 => by simp [addListNat, coeffAt]
  | x :: xs, y :: ys, m + 1 => by simp [addListNat, coeffAt, coeffAt_addListNat xs ys m]

theorem coeffAt_map_mul (c : ℕ) :
    ∀ (ys : List ℕ) (m : ℕ), coeffAt (ys.map (c * ·)) m = c * coeffAt ys m
  | [], m => by simp [coeffAt]
  | y :: ys, 0 => by simp [coeffAt]
  | y :: ys, m + 1 => by simp [coeffAt, coeffAt_map_mul c ys m]

theorem coeffAt_mulListNat :
    ∀ (us vs : List ℕ) (m : ℕ),
      coeffAt (mulListNat us vs) m =
        ∑ i ∈ range us.length, if i ≤ m then coeffAt us i * coeffAt vs (m - i) else 0
  | [], _, _ => by simp [mulListNat, coeffAt]
  | u :: us, vs, 0 => by
    rw [mulListNat, coeffAt_addListNat, coeffAt_map_mul, coeffAt, add_zero,
      List.length_cons, sum_range_succ']
    simp [coeffAt]
  | u :: us, vs, m + 1 => by
    rw [mulListNat, coeffAt_addListNat, coeffAt_map_mul, coeffAt,
      coeffAt_mulListNat us vs m, List.length_cons, sum_range_succ']
    simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, coeffAt, add_comm]

theorem forall_le_addListNat {A B : ℕ} :
    ∀ {xs ys : List ℕ}, (∀ x ∈ xs, x ≤ A) → (∀ y ∈ ys, y ≤ B) →
      ∀ z ∈ addListNat xs ys, z ≤ A + B
  | [], ys, _, hy, z, hz => le_trans (hy z hz) (Nat.le_add_left B A)
  | x :: xs, [], hx, _, z, hz => le_trans (hx z hz) (Nat.le_add_right A B)
  | x :: xs, y :: ys, hx, hy, z, hz => by
    simp only [addListNat, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Nat.add_le_add (hx x List.mem_cons_self) (hy y List.mem_cons_self)
    · exact forall_le_addListNat (fun a ha => hx a (List.mem_cons_of_mem x ha))
        (fun b hb => hy b (List.mem_cons_of_mem y hb)) z hz

theorem forall_le_mulListNat {U V : ℕ} :
    ∀ {us vs : List ℕ}, (∀ u ∈ us, u ≤ U) → (∀ v ∈ vs, v ≤ V) →
      ∀ z ∈ mulListNat us vs, z ≤ us.length * (U * V)
  | [], _, _, _, z, hz => by simp [mulListNat] at hz
  | u :: us, vs, hu, hv, z, hz => by
    have hmap : ∀ w ∈ vs.map (u * ·), w ≤ U * V := by
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨v, hv_mem, rfl⟩ := hw
      exact Nat.mul_le_mul (hu u List.mem_cons_self) (hv v hv_mem)
    have hrec : ∀ w ∈ (0 :: mulListNat us vs), w ≤ us.length * (U * V) := by
      intro w hw
      rw [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Nat.zero_le _
      · exact forall_le_mulListNat (fun a ha => hu a (List.mem_cons_of_mem u ha)) hv w hw
    have hle := forall_le_addListNat hmap hrec z hz
    simpa [List.length_cons, Nat.succ_mul, add_comm] using hle

/-- Base-`B` digit extraction from `polyEvalNat B ws` when every entry of `ws` is `< B`. -/
theorem polyEvalNat_div_pow_mod {B : ℕ} :
    ∀ (ws : List ℕ), (∀ w ∈ ws, w < B) → ∀ k : ℕ,
      (polyEvalNat B ws / B ^ k) % B = coeffAt ws k
  | [], _, k => by simp [polyEvalNat, coeffAt]
  | w :: ws, hlt, 0 => by
    have hw : w < B := hlt w List.mem_cons_self
    simp only [polyEvalNat, pow_zero, Nat.div_one, coeffAt]
    rw [mul_comm B, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
  | w :: ws, hlt, k + 1 => by
    have hw : w < B := hlt w List.mem_cons_self
    have hB : 0 < B := by omega
    simp only [polyEvalNat, coeffAt]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_comm B, Nat.add_mul_div_right _ _ hB,
      Nat.div_eq_of_lt hw, zero_add]
    exact polyEvalNat_div_pow_mod ws (fun x hx => hlt x (List.mem_cons_of_mem w hx)) k

/-- Main Kronecker extraction theorem: when all entries of `us` (`≤ U`) and `vs` (`≤ V`) satisfy
`us.length * (U * V) < B`, extracting the `(N + a)`-th base-`B` digit of
`polyEvalNat B us * polyEvalNat B vs` gives the exact Cauchy convolution at `N + a`. -/
theorem polyEvalNat_mul_extract {B U V : ℕ} {us vs : List ℕ}
    (hu : ∀ u ∈ us, u ≤ U) (hv : ∀ v ∈ vs, v ≤ V) (hB : us.length * (U * V) < B)
    (N a : ℕ) :
    (((polyEvalNat B us * polyEvalNat B vs) / B ^ N) / B ^ a) % B =
      ∑ i ∈ range us.length, if i ≤ N + a then coeffAt us i * coeffAt vs (N + a - i) else 0 := by
  rw [← polyEvalNat_mulListNat, Nat.div_div_eq_div_mul, ← pow_add]
  have hlt : ∀ z ∈ mulListNat us vs, z < B :=
    fun z hz => lt_of_le_of_lt (forall_le_mulListNat hu hv z hz) hB
  rw [polyEvalNat_div_pow_mod (mulListNat us vs) hlt (N + a), coeffAt_mulListNat]

/-- Precomputes `[(2^k, B^(2^k)), ..., (1, B^1)]` while `len < limit`. -/
def mkBPowsUntilAux (limit : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) :=
  @Nat.rec (fun _ => ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ))
    (fun _ _ acc => acc)
    (fun _ go len Bpow acc =>
      if limit <= len then acc
      else
        strictNat (len * 2) fun len2 =>
        strictNat (Bpow * Bpow) fun Bpow2 =>
        go len2 Bpow2 ((len, Bpow) :: acc))

theorem mkBPowsUntilAux_zero (limit len Bpow : ℕ) (acc : List (ℕ × ℕ)) :
    mkBPowsUntilAux limit 0 len Bpow acc = acc := rfl

theorem mkBPowsUntilAux_succ (limit fuel len Bpow : ℕ) (acc : List (ℕ × ℕ)) :
    mkBPowsUntilAux limit (fuel + 1) len Bpow acc =
      if limit ≤ len then acc
      else mkBPowsUntilAux limit fuel (len * 2) (Bpow * Bpow) ((len, Bpow) :: acc) := rfl

def mkBPowsUntil (limit len Bpow : ℕ) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  mkBPowsUntilAux limit 16 len Bpow acc

/-- Well-formedness of a binary power ladder for base `B`. -/
inductive ValidLadder (B : ℕ) : List (ℕ × ℕ) → ℕ → Prop
  | nil : ValidLadder B [] 1
  | cons {h bound : ℕ} {rest : List (ℕ × ℕ)} :
      0 < h → h ≤ bound → ValidLadder B rest bound →
      ValidLadder B ((h, B ^ h) :: rest) (2 * h)

theorem mkBPowsUntilAux_valid {B limit : ℕ} :
    ∀ (fuel len : ℕ) (acc : List (ℕ × ℕ)),
      0 < len → ValidLadder B acc len → limit ≤ len * 2 ^ fuel →
      ∃ bound, limit ≤ bound ∧ ValidLadder B (mkBPowsUntilAux limit fuel len (B ^ len) acc) bound
  | 0, len, acc, _, hval, hlim => ⟨len, by simpa using hlim, hval⟩
  | fuel + 1, len, acc, hpos, hval, hlim => by
    rw [mkBPowsUntilAux_succ]
    by_cases hle : limit ≤ len
    · simp only [hle, ↓reduceIte]
      exact ⟨len, hle, hval⟩
    · simp only [hle, ↓reduceIte]
      have hsq : B ^ len * B ^ len = B ^ (len * 2) := by rw [← pow_add, Nat.mul_two]
      rw [hsq]
      have hval' : ValidLadder B ((len, B ^ len) :: acc) (2 * len) :=
        ValidLadder.cons hpos le_rfl hval
      rw [Nat.mul_comm 2 len] at hval'
      have hlim' : limit ≤ (len * 2) * 2 ^ fuel := by rw [pow_succ'] at hlim; linarith
      exact mkBPowsUntilAux_valid fuel (len * 2) _ (by omega) hval' hlim'

/-- Balanced binary-tree limb unpacker (`ladder.length ≤ 16`). -/
def unpackLadderRev (B : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], n, P, acc =>
    if n == 0 then acc
    else strictNat (P % B) fun limb => limb :: acc
  | (half, Bhalf) :: rest, n, P, acc =>
    if n == 0 then acc
    else if n <= half then
      unpackLadderRev B rest n P acc
    else
      strictNat (P % Bhalf) fun Plo =>
      strictNat (P / Bhalf) fun Phi =>
      unpackLadderRev B rest half Plo (unpackLadderRev B rest (n - half) Phi acc)

theorem mod_pow_div_pow_mod {B half k : ℕ} (hB : 0 < B) (hk : k < half) (P : ℕ) :
    ((P % B ^ half) / B ^ k) % B = (P / B ^ k) % B := by
  have heq : B ^ half = B ^ k * (B * B ^ (half - k - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  conv_rhs => rw [← Nat.mod_add_div P (B ^ half)]
  rw [heq, mul_assoc (B ^ k), Nat.add_mul_div_left _ _ (pow_pos hB k), mul_assoc B,
    Nat.add_mul_mod_self_left]

theorem unpackLadderRev_eq {B : ℕ} (hB : 0 < B) :
    ∀ {ladder : List (ℕ × ℕ)} {bound : ℕ}, ValidLadder B ladder bound →
      ∀ (n P : ℕ) (acc : List ℕ), n ≤ bound →
        unpackLadderRev B ladder n P acc = (List.range n).map (fun k => (P / B ^ k) % B) ++ acc
  | _, _, ValidLadder.nil, n, P, acc, hn => by
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp [unpackLadderRev]
    · simp [unpackLadderRev]
  | _, _, ValidLadder.cons (h := half) (bound := bnd) (rest := rest) _ hhb hval, n, P, acc, hn => by
    by_cases hn0 : n = 0
    · subst hn0; simp [unpackLadderRev]
    · have hb0 : (n == 0) = false := beq_false_of_ne hn0
      by_cases hle : n ≤ half
      · simp only [unpackLadderRev, hb0, Bool.false_eq_true, ↓reduceIte, hle]
        exact unpackLadderRev_eq hB hval n P acc (le_trans hle hhb)
      · simp only [unpackLadderRev, hb0, Bool.false_eq_true, ↓reduceIte, hle, strictNat_eq]
        rw [unpackLadderRev_eq hB hval (n - half) (P / B ^ half) acc (by omega)]
        rw [unpackLadderRev_eq hB hval half (P % B ^ half) _ hhb]
        rw [← List.append_assoc]
        congr 1
        have hrng : n = half + (n - half) := by omega
        conv_rhs => rw [hrng, List.range_add, List.map_append, List.map_map]
        congr 1
        · refine List.map_congr_left fun k hk => ?_
          exact mod_pow_div_pow_mod hB (List.mem_range.mp hk) P
        · refine List.map_congr_left fun j _ => ?_
          simp only [Function.comp_apply, Nat.div_div_eq_div_mul, ← pow_add]

theorem unpackLadderRev_mkBPowsUntil {B limit n P : ℕ} (hB : 0 < B) (hn : n ≤ limit)
    (hlim : limit ≤ 2 ^ 16) :
    unpackLadderRev B (mkBPowsUntil limit 1 B []) n P [] =
      (List.range n).map (fun k => (P / B ^ k) % B) := by
  obtain ⟨bound, hle, hval⟩ :=
    mkBPowsUntilAux_valid (B := B) (limit := limit) 16 1 [] Nat.one_pos ValidLadder.nil (by simpa using hlim)
  rw [pow_one] at hval
  rw [mkBPowsUntil, unpackLadderRev_eq hB hval n P [] (le_trans hn hle), List.append_nil]

/-! ## 4. Fast `(C5)` checker: denominator-free fraction recurrence for `Delta r ≠ 0` -/

def fastTsumsLoop (r j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ)
    (fun n1 n2 n3 d _ _ => (n1, n2, n3, d))
    (fun rem go n1 n2 n3 d a f =>
      strictNat (j + 1 - rem) fun ip1 =>
      strictNat ((ip1 * ip1) % r) fun ip2 =>
      strictNat ((ip2 * ip1) % r) fun ip3 =>
      strictNat ((f * ip3) % r) fun b =>
      strictNat ((a * d) % r) fun ad =>
      strictNat ((n1 * b + ad * ip2) % r) fun n1' =>
      strictNat ((n2 * b + ad * ip1) % r) fun n2' =>
      strictNat ((n3 * b + ad) % r) fun n3' =>
      strictNat ((d * b) % r) fun d' =>
      strictNat (((a * 4) % r * rem) % r) fun a' =>
      strictNat ((f * ip1) % r) fun f' =>
      go n1' n2' n3' d' a' f')

def fastTsums (r j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  fastTsumsLoop r j (j + 1) 0 0 0 1 1 1

private def TsumInv (r j i : ℕ) (n1 n2 n3 d a f : ℕ) : Prop :=
  (a : ZMod r) = 4 ^ i * (j.descFactorial i : ZMod r) ∧
  (f : ZMod r) = (i.factorial : ZMod r) ∧
  (n1 : ZMod r) = (d : ZMod r) * ∑ t ∈ range i, (j.choose t : ZMod r) * 4 ^ t * (((t + 1 : ℕ) : ZMod r)⁻¹) ^ 1 ∧
  (n2 : ZMod r) = (d : ZMod r) * ∑ t ∈ range i, (j.choose t : ZMod r) * 4 ^ t * (((t + 1 : ℕ) : ZMod r)⁻¹) ^ 2 ∧
  (n3 : ZMod r) = (d : ZMod r) * ∑ t ∈ range i, (j.choose t : ZMod r) * 4 ^ t * (((t + 1 : ℕ) : ZMod r)⁻¹) ^ 3

private theorem fastTsumsLoop_inv {r j : ℕ} [Fact r.Prime] (hj : j + 1 < r) :
    ∀ (m : ℕ), m ≤ j + 1 → ∀ n1 n2 n3 d a f,
      TsumInv r j (j + 1 - m) n1 n2 n3 d a f →
      let res := fastTsumsLoop r j m n1 n2 n3 d a f
      (res.1 : ZMod r) = (res.2.2.2 : ZMod r) * Tsum r 1 j ∧
      (res.2.1 : ZMod r) = (res.2.2.2 : ZMod r) * Tsum r 2 j ∧
      (res.2.2.1 : ZMod r) = (res.2.2.2 : ZMod r) * Tsum r 3 j
  | 0, _, n1, n2, n3, d, a, f, hinv => by
    rw [Nat.sub_zero] at hinv
    obtain ⟨_, _, h1, h2, h3⟩ := hinv
    exact ⟨h1, h2, h3⟩
  | m + 1, hm, n1, n2, n3, d, a, f, hinv => by
    set i := j - m
    have hi_eq : j + 1 - (m + 1) = i := by omega
    have hip1_val : j + 1 - m = i + 1 := by omega
    have hrem_eq : m = j - i := by omega
    rw [hi_eq] at hinv
    obtain ⟨ha, hf, hn1, hn2, hn3⟩ := hinv
    set s : ZMod r := ((i + 1 : ℕ) : ZMod r) with hs_def
    have hip1_ne : s ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (i + 1) r).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hchoose : (i.factorial : ZMod r) * (j.choose i : ZMod r) = (j.descFactorial i : ZMod r) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod r) (Nat.descFactorial_eq_factorial_mul_choose j i).symm
    have ha_eq : (a : ZMod r) = (f : ZMod r) * ((j.choose i : ZMod r) * 4 ^ i) := by
      rw [ha, hf, ← hchoose]
      ring
    set ip1 := j + 1 - m
    set ip2 := (ip1 * ip1) % r
    set ip3 := (ip2 * ip1) % r
    set b := (f * ip3) % r
    set ad := (a * d) % r
    set n1' := (n1 * b + ad * ip2) % r
    set n2' := (n2 * b + ad * ip1) % r
    set n3' := (n3 * b + ad) % r
    set d' := (d * b) % r
    set a' := ((a * 4) % r * m) % r
    set f' := (f * ip1) % r
    have hinv_next : TsumInv r j (j + 1 - m) n1' n2' n3' d' a' f' := by
      change TsumInv r j ip1 n1' n2' n3' d' a' f'
      rw [hip1_val]
      have hip1_z : (ip1 : ZMod r) = s := by rw [hs_def]; congr 1
      have hip2_z : (ip2 : ZMod r) = s ^ 2 := by
        simp [ip2, ZMod.natCast_mod, hip1_z, sq]
      have hip3_z : (ip3 : ZMod r) = s ^ 3 := by
        simp [ip3, ZMod.natCast_mod, hip2_z, hip1_z, pow_succ]
      have hb_z : (b : ZMod r) = (f : ZMod r) * s ^ 3 := by
        simp [b, ZMod.natCast_mod, hip3_z]
      have had_z : (ad : ZMod r) = (a : ZMod r) * (d : ZMod r) := by simp [ad, ZMod.natCast_mod]
      have hd'_z : (d' : ZMod r) = (d : ZMod r) * (b : ZMod r) := by simp [d', ZMod.natCast_mod]
      have hinv1 : s ^ 3 * s⁻¹ ^ 1 = s ^ 2 := by
        have h1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hip1_ne
        linear_combination s ^ 2 * h1
      have hinv2 : s ^ 3 * s⁻¹ ^ 2 = s := by
        have h1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hip1_ne
        linear_combination s * (1 + s * s⁻¹) * h1
      have hinv3 : s ^ 3 * s⁻¹ ^ 3 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hip1_ne, one_pow]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [a', ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ha, hrem_eq]
        rw [Nat.descFactorial_succ]
        push_cast
        ring
      · simp only [f', ZMod.natCast_mod, Nat.cast_mul, hf, hip1_z, hs_def, Nat.factorial_succ]
        push_cast
        ring
      · rw [show (n1' : ZMod r) = (n1 : ZMod r) * (b : ZMod r) + (ad : ZMod r) * (ip2 : ZMod r) by
          simp [n1', ZMod.natCast_mod]]
        rw [hn1, had_z, hip2_z, hd'_z, hb_z, ha_eq, sum_range_succ, ← hs_def]
        linear_combination -((d : ZMod r) * (f : ZMod r) * ((j.choose i : ZMod r) * 4 ^ i)) * hinv1
      · rw [show (n2' : ZMod r) = (n2 : ZMod r) * (b : ZMod r) + (ad : ZMod r) * (ip1 : ZMod r) by
          simp [n2', ZMod.natCast_mod]]
        rw [hn2, had_z, hip1_z, hd'_z, hb_z, ha_eq, sum_range_succ, ← hs_def]
        linear_combination -((d : ZMod r) * (f : ZMod r) * ((j.choose i : ZMod r) * 4 ^ i)) * hinv2
      · rw [show (n3' : ZMod r) = (n3 : ZMod r) * (b : ZMod r) + (ad : ZMod r) by
          simp [n3', ZMod.natCast_mod]]
        rw [hn3, had_z, hd'_z, hb_z, ha_eq, sum_range_succ, ← hs_def]
        linear_combination -((d : ZMod r) * (f : ZMod r) * ((j.choose i : ZMod r) * 4 ^ i)) * hinv3
    exact fastTsumsLoop_inv hj m (by omega) n1' n2' n3' d' a' f' hinv_next

/-- Fast `(C5)` check. -/
def fastDeltaBool (r : ℕ) : Bool :=
  let g := (r - 1) / 2
  match fastTsums r (g - 1), fastTsums r (g - 2) with
  | (n1a, n2a, _, da), (_, n2b, n3b, db) =>
    (da != 0) && (db != 0) && ((n2a * n2b) % r != (n1a * n3b) % r)

theorem delta_ne_zero_of_fastDeltaBool {r : ℕ} [Fact r.Prime] (h7 : 7 ≤ r)
    (h : fastDeltaBool r = true) : Delta r ≠ 0 := by
  set g := (r - 1) / 2
  change (match fastTsums r (g - 1), fastTsums r (g - 2) with
    | (n1a, n2a, _, da), (_, n2b, n3b, db) =>
      (da != 0) && (db != 0) && ((n2a * n2b) % r != (n1a * n3b) % r)) = true at h
  rcases hta : fastTsums r (g - 1) with ⟨n1a, n2a, n3a, da⟩
  rcases htb : fastTsums r (g - 2) with ⟨n1b, n2b, n3b, db⟩
  rw [hta, htb] at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨_, hneq⟩ := h
  have hinv0 : ∀ j, TsumInv r j 0 0 0 0 1 1 1 := fun j => by simp [TsumInv]
  have specA :
      let res := fastTsums r (g - 1)
      (res.1 : ZMod r) = (res.2.2.2 : ZMod r) * Tsum r 1 (g - 1) ∧
      (res.2.1 : ZMod r) = (res.2.2.2 : ZMod r) * Tsum r 2 (g - 1) ∧
      (res.2.2.1 : ZMod r) = (res.2.2.2 : ZMod r) * Tsum r 3 (g - 1) :=
    fastTsumsLoop_inv (r := r) (j := g - 1) (by omega) (g - 1 + 1) le_rfl 0 0 0 1 1 1
      (by rw [Nat.sub_self]; exact hinv0 _)
  have specB :
      let res := fastTsums r (g - 2)
      (res.1 : ZMod r) = (res.2.2.2 : ZMod r) * Tsum r 1 (g - 2) ∧
      (res.2.1 : ZMod r) = (res.2.2.2 : ZMod r) * Tsum r 2 (g - 2) ∧
      (res.2.2.1 : ZMod r) = (res.2.2.2 : ZMod r) * Tsum r 3 (g - 2) :=
    fastTsumsLoop_inv (r := r) (j := g - 2) (by omega) (g - 2 + 1) le_rfl 0 0 0 1 1 1
      (by rw [Nat.sub_self]; exact hinv0 _)
  dsimp only at specA specB
  rw [hta] at specA
  rw [htb] at specB
  obtain ⟨hn1a, hn2a, _⟩ := specA
  obtain ⟨_, hn2b, hn3b⟩ := specB
  intro hD0
  have hmul : (da : ZMod r) * (db : ZMod r) * Delta r =
      (n2a : ZMod r) * (n2b : ZMod r) - (n1a : ZMod r) * (n3b : ZMod r) := by
    unfold Delta
    change (da : ZMod r) * (db : ZMod r) *
        (Tsum r 2 (g - 1) * Tsum r 2 (g - 2) - Tsum r 1 (g - 1) * Tsum r 3 (g - 2)) = _
    rw [hn2a, hn2b, hn1a, hn3b]
    ring
  rw [hD0, mul_zero] at hmul
  have heqZ : ((n2a * n2b : ℕ) : ZMod r) = ((n1a * n3b : ℕ) : ZMod r) := by
    push_cast
    linear_combination -hmul
  have hv := congrArg ZMod.val heqZ
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hneq hv

/-! ## 5. Fast `(C4)` checker: Kummer-Voronoi + Bluestein Chirp-Z + 1D Kronecker -/

def c5Int (rm t : ℕ) : ℤ :=
  0 * chi5 (t + 0 * rm) + 1 * chi5 (t + 1 * rm) + 2 * chi5 (t + 2 * rm) +
    3 * chi5 (t + 3 * rm) + 4 * chi5 (t + 4 * rm)

theorem c5Int_eq_sum (rm t : ℕ) :
    c5Int rm t = ∑ m ∈ range 5, (m : ℤ) * chi5 (t + m * rm) := by
  simp only [c5Int, sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_add]

def c5Mod (r rm t : ℕ) : ℕ :=
  let z := c5Int rm t
  if 0 ≤ z then z.toNat % r else (r - ((-z).toNat % r)) % r

theorem c5Mod_lt {r rm t : ℕ} (hr : 0 < r) : c5Mod r rm t < r := by
  unfold c5Mod
  dsimp only
  split_ifs <;> exact Nat.mod_lt _ hr

theorem c5Mod_cast_zmod (r rm t : ℕ) [NeZero r] :
    ((c5Mod r rm t : ℕ) : ZMod r) = (c5Int rm t : ZMod r) := by
  have hr : 0 < r := NeZero.pos r
  unfold c5Mod
  dsimp only
  set z := c5Int rm t
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, ZMod.natCast_mod]
    have hto : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
    rw [← Int.cast_natCast, hto]
  · simp only [hz, ↓reduceIte, ZMod.natCast_mod]
    have hneg : 0 ≤ -z := by omega
    have hto : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg hneg
    have hlt : (-z).toNat % r < r := Nat.mod_lt _ hr
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
      ← Int.cast_natCast, hto, Int.cast_neg, neg_neg]

private theorem sum_chi5_mod5_zero :
    ∀ rm < 5, rm ≠ 0 → ∀ t < 5, ∑ m ∈ range 5, chi5 (t + m * rm) = 0 := by
  decide

/-- Total Teichmüller map `ZMod r → ℤ_[r]` (`0 ↦ 0`, units `u ↦ teichmullerUnits r u`). -/
noncomputable def teichPadic (r : ℕ) [Fact r.Prime] (x : ZMod r) : ℤ_[r] :=
  WittVector.toPadicInt r (WittVector.teichmuller r x)

private theorem teichPadic_zero (r : ℕ) [Fact r.Prime] : teichPadic r 0 = 0 := by
  simp [teichPadic]

private theorem toZMod_teichPadic (r : ℕ) [Fact r.Prime] (x : ZMod r) :
    PadicInt.toZMod (teichPadic r x) = x := by
  rw [teichPadic, GenFermat.Bridge.toZMod_toPadicInt, WittVector.teichmuller_coeff_zero]

private theorem chi5Omega_apply_add_mul {r : ℕ} [hr : Fact r.Prime] [NeZero r] (h7 : 7 ≤ r)
    {k a m : ℕ} (hk : 1 ≤ k) (ha : a < r) (hm : m < 5) :
    GenFermat.Bridge.chi5Omega r (k : ℤ) ((a + m * r : ℕ) : ZMod (5 * r)) =
      (chi5 (a + m * r) : ℤ_[r]) * teichPadic r (a : ZMod r) ^ k := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rw [Nat.cast_zero, teichPadic_zero, zero_pow (by omega), mul_zero]
    apply MulChar.map_nonunit
    intro hu
    rw [zero_add] at hu
    have hcop : (m * r).Coprime (5 * r) := (ZMod.isUnit_iff_coprime (m * r) (5 * r)).mp hu
    have hdvd : r ∣ Nat.gcd (m * r) (5 * r) := Nat.dvd_gcd (dvd_mul_left r m) (dvd_mul_left r 5)
    rw [hcop] at hdvd
    have := Nat.le_of_dvd one_pos hdvd
    omega
  · by_cases h5 : (a + m * r) % 5 = 0
    · have hc0 : chi5 (a + m * r) = 0 := by rw [GenFermat.Bridge.chi5_mod5, h5]; rfl
      rw [hc0, Int.cast_zero, zero_mul]
      apply MulChar.map_nonunit
      intro hu
      have hcop : (a + m * r).Coprime (5 * r) := (ZMod.isUnit_iff_coprime _ _).mp hu
      have hdvd : 5 ∣ Nat.gcd (a + m * r) (5 * r) :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h5) (dvd_mul_right 5 r)
      rw [hcop] at hdvd
      omega
    · have hcop5 : (a + m * r).Coprime 5 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr
          (fun hd => h5 (Nat.mod_eq_zero_of_dvd hd))).symm
      have hcopr : (a + m * r).Coprime r := by
        refine ((Nat.Prime.coprime_iff_not_dvd hr.out).mpr (fun hd => ?_)).symm
        have hdr : r ∣ a := (Nat.dvd_add_iff_left (dvd_mul_left r m)).mpr hd
        have := Nat.le_of_dvd ha_pos hdr
        omega
      let u : (ZMod (5 * r))ˣ := ZMod.unitOfCoprime (a + m * r) (hcop5.mul_right hcopr)
      have hu_coe : (u : ZMod (5 * r)) = ((a + m * r : ℕ) : ZMod (5 * r)) :=
        ZMod.coe_unitOfCoprime _ _
      have hu_val : (u : ZMod (5 * r)).val = a + m * r := by
        rw [hu_coe, ZMod.val_cast_of_lt (by nlinarith)]
      rw [← hu_coe, GenFermat.Bridge.chi5Omega_apply_unit, hu_val]
      congr 1
      rw [zpow_natCast, map_pow, Units.val_pow_eq_pow_val]
      congr 1
      change WittVector.toPadicInt r (WittVector.teichmuller r ((ZMod.unitsMap (dvd_mul_left r 5) u : (ZMod r)ˣ) : ZMod r)) =
        teichPadic r (a : ZMod r)
      unfold teichPadic
      congr 2
      rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply, hu_coe,
        ZMod.cast_natCast (dvd_mul_left r 5), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
        mul_zero, add_zero]

private theorem sum_range_five_mul {M : Type*} [AddCommMonoid M] (r : ℕ) (hr : 0 < r)
    (G : ℕ → M) :
    ∑ j ∈ range (5 * r), G j = ∑ a ∈ range r, ∑ m ∈ range 5, G (a + m * r) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => p.1 + p.2 * r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨a, m⟩ hp
    rw [mem_product, mem_range, mem_range] at hp
    rw [mem_range]
    nlinarith
  · intro ⟨a₁, m₁⟩ hp₁ ⟨a₂, m₂⟩ hp₂ heq
    dsimp only at heq
    rw [mem_product, mem_range, mem_range] at hp₁ hp₂
    have hm : m₁ = m₂ := by
      have hdiv := congrArg (· / r) heq
      rw [Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hp₁.1, zero_add,
        Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      exact hdiv
    subst hm
    have ha : a₁ = a₂ := by linarith
    exact Prod.ext ha rfl
  · intro j hj
    rw [mem_range] at hj
    refine ⟨(j % r, j / r), ?_, ?_⟩
    · rw [mem_product, mem_range, mem_range]
      exact ⟨Nat.mod_lt j hr, Nat.div_lt_of_lt_mul (by linarith)⟩
    · dsimp only
      rw [mul_comm (j / r) r, Nat.mod_add_div]

private theorem bernoulliTest_of_mod_sum_ne_zero {r : ℕ} [hr : Fact r.Prime] [NeZero r]
    (h7 : 7 ≤ r)
    (hmod : ∀ j < (r - 1) / 2,
      ∑ a ∈ Icc 1 (r - 1), (c5Int (r % 5) (a % 5) : ZMod r) * (a : ZMod r) ^ (2 * j + 1) ≠ 0) :
    BernoulliTest r := by
  rw [GenFermat.Bridge.bernoulliTest_iff_bernoulliUnitTest h7]
  intro k hk1 hkr hk_odd
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  obtain ⟨j, rfl⟩ := hk_odd
  have hj_lt : j < (r - 1) / 2 := by omega
  have h5_ne : ¬r ∣ 5 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
  have hrm0 : r % 5 ≠ 0 := fun h0 => by
    have hd5 : 5 ∣ r := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hr.out).mp hd5
    omega
  set W : ℤ_[r] := ∑ a ∈ range r, (c5Int (r % 5) (a % 5) : ℤ_[r]) *
    teichPadic r (a : ZMod r) ^ (2 * j + 1)
  have hS : (∑ x : ZMod (5 * r), GenFermat.Bridge.chi5Omega r ((2 * j + 1 : ℕ) : ℤ) x * (x.val : ℤ_[r])) =
      (r : ℤ_[r]) * W := by
    have hrew : (∑ x : ZMod (5 * r), GenFermat.Bridge.chi5Omega r ((2 * j + 1 : ℕ) : ℤ) x * (x.val : ℤ_[r])) =
        ∑ x : ZMod (5 * r), GenFermat.Bridge.chi5Omega r ((2 * j + 1 : ℕ) : ℤ) (x.val : ZMod (5 * r)) * (x.val : ℤ_[r]) := by
      refine sum_congr rfl fun x _ => ?_
      rw [ZMod.natCast_zmod_val]
    rw [hrew, GenFermat.Bridge.sum_zmod_val (fun i =>
      GenFermat.Bridge.chi5Omega r ((2 * j + 1 : ℕ) : ℤ) (i : ZMod (5 * r)) * (i : ℤ_[r]))]
    rw [sum_range_five_mul r hr.out.pos]
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    have hinner : ∀ m ∈ range 5,
        GenFermat.Bridge.chi5Omega r ((2 * j + 1 : ℕ) : ℤ) ((a + m * r : ℕ) : ZMod (5 * r)) *
          ((a + m * r : ℕ) : ℤ_[r]) =
        teichPadic r (a : ZMod r) ^ (2 * j + 1) *
          ((a : ℤ_[r]) * (chi5 (a % 5 + m * (r % 5)) : ℤ_[r]) +
            (r : ℤ_[r]) * (((m : ℤ) * chi5 (a % 5 + m * (r % 5)) : ℤ) : ℤ_[r])) := by
      intro m hm
      rw [chi5Omega_apply_add_mul h7 (by omega) ha (mem_range.mp hm)]
      have hchi : chi5 (a + m * r) = chi5 (a % 5 + m * (r % 5)) := by
        rw [GenFermat.Bridge.chi5_mod5, Nat.add_mod, ← GenFermat.Bridge.chi5_mod5,
          GenFermat.Bridge.chi5_mod5 (a % 5 + m * (r % 5)), Nat.add_mod, Nat.mod_mod,
          Nat.mul_mod m (r % 5) 5, Nat.mod_mod, ← Nat.mul_mod, ← GenFermat.Bridge.chi5_mod5]
      rw [hchi]
      push_cast
      ring
    rw [sum_congr rfl hinner, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hzero : (∑ x ∈ range 5, (chi5 (a % 5 + x * (r % 5)) : ℤ_[r])) = 0 := by
      rw [← Int.cast_sum, sum_chi5_mod5_zero (r % 5) (Nat.mod_lt _ (by norm_num)) hrm0
        (a % 5) (Nat.mod_lt _ (by norm_num)), Int.cast_zero]
    rw [hzero, mul_zero, zero_add, ← Int.cast_sum, ← c5Int_eq_sum]
    ring
  have h5B1 : (5 : ℚ_[r]) * GenFermat.Bridge.B1 (GenFermat.Bridge.chi5Omega r ((2 * j + 1 : ℕ) : ℤ)) =
      (W : ℚ_[r]) := by
    rw [GenFermat.Bridge.B1_eq_inv_mul, hS]
    have h50 : (5 : ℚ_[r]) ≠ 0 := by norm_num
    have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
    push_cast
    field_simp
  have hW_mod : PadicInt.toZMod W ≠ 0 := by
    dsimp only [W]
    simp only [map_sum, map_mul, map_pow, map_intCast, toZMod_teichPadic]
    have hsplit : range r = insert 0 (Icc 1 (r - 1)) := by
      ext x
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hsplit, sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), mul_zero, zero_add]
    exact hmod j hj_lt
  have hW_norm : ‖(W : ℚ_[r])‖ = 1 := by
    rw [← PadicInt.norm_def]
    exact GenFermat.Bridge.norm_eq_one_of_toZMod_ne_zero hW_mod
  have h5_norm : ‖(5 : ℚ_[r])‖ = 1 := GenFermat.Bridge.norm_natCast_eq_one h5_ne
  have hmul_norm := congrArg norm h5B1
  rwa [norm_mul, h5_norm, one_mul, hW_norm] at hmul_norm

def buildUsC4 (r c0 c1 c2 c3 c4 ginv g2 : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → List ℕ → List ℕ)
    (fun _ _ _ acc => acc)
    (fun _ go gi gm2 stepG acc =>
      let t := gi % 5
      let cm := if t == 0 then c0 else if t == 1 then c1 else if t == 2 then c2 else if t == 3 then c3 else c4
      strictNat ((cm * ((gm2 * gi) % r)) % r) fun u =>
      strictNat ((gi * ginv) % r) fun gi' =>
      strictNat ((gm2 * stepG) % r) fun gm2' =>
      strictNat ((stepG * g2) % r) fun stepG' =>
      go gi' gm2' stepG' (u :: acc))

theorem buildUsC4_zero (r c0 c1 c2 c3 c4 ginv g2 gi gm2 stepG : ℕ) (acc : List ℕ) :
    buildUsC4 r c0 c1 c2 c3 c4 ginv g2 0 gi gm2 stepG acc = acc := rfl

theorem buildUsC4_succ (r c0 c1 c2 c3 c4 ginv g2 m gi gm2 stepG : ℕ) (acc : List ℕ) :
    buildUsC4 r c0 c1 c2 c3 c4 ginv g2 (m + 1) gi gm2 stepG acc =
      let t := gi % 5
      let cm := if t == 0 then c0 else if t == 1 then c1 else if t == 2 then c2 else if t == 3 then c3 else c4
      buildUsC4 r c0 c1 c2 c3 c4 ginv g2 m ((gi * ginv) % r) ((gm2 * stepG) % r)
        ((stepG * g2) % r) (((cm * ((gm2 * gi) % r)) % r) :: acc) := rfl

private theorem map_cons_range_shift (f : ℕ → ℕ) (m k : ℕ) :
    f m :: (List.range k).map (fun t => f (m + 1 + t)) =
      (List.range (k + 1)).map (fun t => f (m + t)) := by
  rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  congr 1; omega

private def uTermC4 (r g N i : ℕ) : ℕ :=
  (c5Mod r (r % 5) (((g : ZMod r) ^ i).val % 5) * (((g : ZMod r) ^ ((N - i) ^ 2 + i)).val)) % r

private theorem buildUsC4_spec {r g ginv : ℕ} [Fact r.Prime]
    (hginv : (g : ZMod r) * (ginv : ZMod r) = 1) (N : ℕ) :
    ∀ (m : ℕ), m ≤ N + 1 → ∀ (gi gm2 stepG : ℕ) (acc : List ℕ),
      (1 ≤ m → gi = ((g : ZMod r) ^ (m - 1)).val) →
      gm2 = ((g : ZMod r) ^ ((N + 1 - m) ^ 2)).val →
      stepG = ((g : ZMod r) ^ (2 * (N + 1 - m) + 1)).val →
      acc = (List.range (N + 1 - m)).map (fun t => uTermC4 r g N (m + t)) →
      buildUsC4 r (c5Mod r (r % 5) 0) (c5Mod r (r % 5) 1) (c5Mod r (r % 5) 2)
        (c5Mod r (r % 5) 3) (c5Mod r (r % 5) 4) ginv ((g * g) % r) m gi gm2 stepG acc =
        (List.range (N + 1)).map (uTermC4 r g N)
  | 0, _, _, _, _, acc, _, _, _, hacc => by
    rw [buildUsC4_zero, hacc]
    simp
  | m + 1, hm, gi, gm2, stepG, acc, hgi_prev, hgm2, hstep, hacc => by
    rw [buildUsC4_succ]
    have hgi : gi = ((g : ZMod r) ^ m).val := by simpa using hgi_prev (by omega)
    set k := N + 1 - (m + 1) with hk_def
    have hk_eq : N - m = k := by omega
    have hk_next : N + 1 - m = k + 1 := by omega
    have hcm : (let t := gi % 5;
        if t == 0 then c5Mod r (r % 5) 0 else if t == 1 then c5Mod r (r % 5) 1
        else if t == 2 then c5Mod r (r % 5) 2 else if t == 3 then c5Mod r (r % 5) 3
        else c5Mod r (r % 5) 4) = c5Mod r (r % 5) (gi % 5) := by
      have hlt5 : gi % 5 < 5 := Nat.mod_lt _ (by norm_num)
      set t := gi % 5
      interval_cases t <;> rfl
    dsimp only
    rw [hcm]
    have hmul_val : (gm2 * gi) % r = ((g : ZMod r) ^ ((N - m) ^ 2 + m)).val := by
      rw [hgm2, hgi, ← ZMod.val_mul, ← pow_add, hk_eq]
    have hu_eq : (c5Mod r (r % 5) (gi % 5) * ((gm2 * gi) % r)) % r = uTermC4 r g N m := by
      rw [hmul_val, hgi]
      rfl
    have hgi' : 1 ≤ m → (gi * ginv) % r = ((g : ZMod r) ^ (m - 1)).val := by
      intro hm1
      have h1 : (g : ZMod r) ^ m * (ginv : ZMod r) = (g : ZMod r) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_assoc, hginv, mul_one]
      have hv : ((gi * ginv : ℕ) : ZMod r) = (g : ZMod r) ^ (m - 1) := by
        rw [Nat.cast_mul, hgi, ZMod.natCast_zmod_val, h1]
      rw [← ZMod.val_natCast]
      exact congrArg ZMod.val hv
    have hgm2' : (gm2 * stepG) % r = ((g : ZMod r) ^ ((N + 1 - m) ^ 2)).val := by
      rw [hgm2, hstep, ← ZMod.val_mul, ← pow_add, hk_next]
      congr 2
      ring
    have hstep' : (stepG * ((g * g) % r)) % r = ((g : ZMod r) ^ (2 * (N + 1 - m) + 1)).val := by
      have hv : ((stepG * ((g * g) % r) : ℕ) : ZMod r) = (g : ZMod r) ^ (2 * (N + 1 - m) + 1) := by
        rw [Nat.cast_mul, hstep, ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_mul, ← sq,
          ← pow_add, hk_next]
        congr 1
      rw [← ZMod.val_natCast]
      exact congrArg ZMod.val hv
    have hacc' : uTermC4 r g N m :: acc =
        (List.range (N + 1 - m)).map (fun t => uTermC4 r g N (m + t)) := by
      rw [hacc, hk_next]
      exact map_cons_range_shift (uTermC4 r g N) m k
    exact buildUsC4_spec hginv N m (by omega) _ _ _ _ hgi' hgm2' hstep' (hu_eq ▸ hacc')

def buildVsDownC4 (r ginv2 : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun _ _ acc => acc)
    (fun _ go cur stepG acc =>
      strictNat ((cur * stepG) % r) fun cur' =>
      strictNat ((stepG * ginv2) % r) fun stepG' =>
      go cur' stepG' (cur :: acc))

theorem buildVsDownC4_zero (r ginv2 cur stepG : ℕ) (acc : List ℕ) :
    buildVsDownC4 r ginv2 0 cur stepG acc = acc := rfl

theorem buildVsDownC4_succ (r ginv2 m cur stepG : ℕ) (acc : List ℕ) :
    buildVsDownC4 r ginv2 (m + 1) cur stepG acc =
      buildVsDownC4 r ginv2 m ((cur * stepG) % r) ((stepG * ginv2) % r) (cur :: acc) := rfl

private def vTermC4 (r ginv d : ℕ) : ℕ :=
  ((ginv : ZMod r) ^ (d ^ 2)).val

private theorem buildVsDownC4_spec {r g ginv : ℕ} [Fact r.Prime]
    (hginv : (g : ZMod r) * (ginv : ZMod r) = 1) (L : ℕ) :
    ∀ (m : ℕ), m ≤ L → ∀ (cur stepG : ℕ) (acc : List ℕ),
      (1 ≤ m → cur = vTermC4 r ginv (m - 1)) →
      (2 ≤ m → (stepG : ZMod r) = (g : ZMod r) ^ (2 * (m - 1) - 1)) →
      acc = (List.range (L - m)).map (fun t => vTermC4 r ginv (m + t)) →
      buildVsDownC4 r ((ginv * ginv) % r) m cur stepG acc = (List.range L).map (vTermC4 r ginv)
  | 0, _, _, _, acc, _, _, hacc => by
    rw [buildVsDownC4_zero, hacc]
    simp
  | m + 1, hm, cur, stepG, acc, hcur_prev, hstep_prev, hacc => by
    rw [buildVsDownC4_succ]
    have hcur : cur = vTermC4 r ginv m := by simpa using hcur_prev (by omega)
    have hcur' : 1 ≤ m → (cur * stepG) % r = vTermC4 r ginv (m - 1) := by
      intro hm1
      have hst : (stepG : ZMod r) = (g : ZMod r) ^ (2 * m - 1) := by simpa using hstep_prev (by omega)
      have hexp : (m - 1) ^ 2 + (2 * m - 1) = m ^ 2 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [Nat.succ_eq_add_one]
        have hsub1 : k + 1 - 1 = k := by omega
        have hsub2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hsub1, hsub2]
        ring
      have h1 : (ginv : ZMod r) ^ (m ^ 2) * (g : ZMod r) ^ (2 * m - 1) =
          (ginv : ZMod r) ^ ((m - 1) ^ 2) := by
        rw [← hexp, pow_add, mul_assoc, ← mul_pow, mul_comm (ginv : ZMod r), hginv, one_pow, mul_one]
      have hv : ((cur * stepG : ℕ) : ZMod r) = (ginv : ZMod r) ^ ((m - 1) ^ 2) := by
        rw [Nat.cast_mul, hcur, vTermC4, ZMod.natCast_zmod_val, hst, h1]
      rw [← ZMod.val_natCast, vTermC4]
      exact congrArg ZMod.val hv
    have hstep' : 2 ≤ m → (((stepG * ((ginv * ginv) % r)) % r : ℕ) : ZMod r) =
        (g : ZMod r) ^ (2 * (m - 1) - 1) := by
      intro hm2
      have hst : (stepG : ZMod r) = (g : ZMod r) ^ (2 * m - 1) := by simpa using hstep_prev (by omega)
      have hexp : (2 * (m - 1) - 1) + 2 = 2 * m - 1 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hst, ← hexp, pow_add, sq]
      linear_combination (g : ZMod r) ^ (2 * (m - 1) - 1) * ((g : ZMod r) * (ginv : ZMod r) + 1) * hginv
    have hacc' : cur :: acc = (List.range (L - m)).map (fun t => vTermC4 r ginv (m + t)) := by
      rw [hcur, hacc, show L - m = (L - (m + 1)) + 1 by omega]
      exact map_cons_range_shift (vTermC4 r ginv) m (L - (m + 1))
    exact buildVsDownC4_spec hginv L m (by omega) _ _ _ hcur' hstep' hacc'

theorem coeffAt_map_range {f : ℕ → ℕ} {n k : ℕ} (hk : k < n) :
    coeffAt ((List.range n).map f) k = f k := by
  have hget : ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length), coeffAt xs i = xs[i] := by
    intro xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact ih i (by simp at hi; omega)
  rw [hget _ k (by simp [hk])]
  simp

/-- Fast `(C4)` checker using `unpackLadderRev` + `List.all`. -/
def fastBernoulliBool (r g : ℕ) : Bool :=
  decide (7 ≤ r ∧ r ≤ 10000) && checkPrimRoot r g &&
    (strictNat (r - 2) fun N =>
    strictNat ((r - 1) / 2) fun M =>
    strictNat (powMod r g N) fun ginv =>
    strictNat ((g * g) % r) fun g2 =>
    strictNat ((ginv * ginv) % r) fun ginv2 =>
    strictNat (r % 5) fun rm =>
    strictNat (c5Mod r rm 0) fun c0 =>
    strictNat (c5Mod r rm 1) fun c1 =>
    strictNat (c5Mod r rm 2) fun c2 =>
    strictNat (c5Mod r rm 3) fun c3 =>
    strictNat (c5Mod r rm 4) fun c4 =>
    strictNat (g % r) fun g0 =>
    let us := buildUsC4 r c0 c1 c2 c3 c4 ginv g2 (N + 1) ginv 1 g0 []
    strictNat (N + M) fun L =>
    strictNat (L - 1) fun dMax =>
    strictNat (powMod r ginv (dMax * dMax)) fun vStart =>
    strictNat (powMod r g (2 * dMax - 1)) fun stepStart =>
    let vs := buildVsDownC4 r ginv2 L vStart stepStart []
    strictNat (2 ^ 48) fun B =>
    strictNat (packTreeFast B (N + 1) us) fun P =>
    strictNat (packTreeFast B L vs) fun Q =>
    strictNat (P * Q) fun PQ =>
    strictNat (powNatFast B N) fun BN =>
    strictNat (PQ / BN) fun shifted =>
    let ladder := mkBPowsUntil M 1 B []
    (unpackLadderRev B ladder M shifted []).all (fun limb => limb % r != 0))

theorem bernoulliTest_of_fastBernoulliBool {r g : ℕ} [hr : Fact r.Prime]
    (h : fastBernoulliBool r g = true) : BernoulliTest r := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  unfold fastBernoulliBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, strictNat_eq] at h
  obtain ⟨⟨⟨h7, hr10000⟩, hprim⟩, h⟩ := h
  have hg0 : (g : ZMod r) ≠ 0 := checkPrimRoot_ne_zero hprim
  set N := r - 2
  set M := (r - 1) / 2
  set ginv := powMod r g N
  have hginv_mul : (g : ZMod r) * (ginv : ZMod r) = 1 := by
    dsimp only [ginv, N]
    rw [powMod_cast_zmod g (by omega), ← pow_succ', show r - 2 + 1 = r - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hg0
  have hus_eq : buildUsC4 r (c5Mod r (r % 5) 0) (c5Mod r (r % 5) 1) (c5Mod r (r % 5) 2)
      (c5Mod r (r % 5) 3) (c5Mod r (r % 5) 4) ginv ((g * g) % r) (N + 1) ginv 1 (g % r) [] =
      (List.range (N + 1)).map (uTermC4 r g N) := by
    refine buildUsC4_spec hginv_mul N (N + 1) le_rfl ginv 1 (g % r) [] ?_ ?_ ?_ ?_
    · intro _
      rw [Nat.add_sub_cancel]
      dsimp only [ginv]
      rw [powMod_eq hr.out.pos (by dsimp [N]; omega), ← ZMod.val_natCast, Nat.cast_pow]
    · have : Fact (1 < r) := ⟨hr.out.one_lt⟩
      simp [ZMod.val_one]
    · simp only [Nat.sub_self, mul_zero, zero_add, pow_one, ← ZMod.val_natCast]
    · simp
  set L := N + M
  set dMax := L - 1
  have hdMax_lt : dMax * dMax < 2 ^ 64 := by
    have hd : dMax ≤ 15000 := by dsimp [dMax, L, N, M]; omega
    calc dMax * dMax ≤ 15000 * 15000 := Nat.mul_le_mul hd hd
      _ < 2 ^ 64 := by norm_num
  have hvs_eq : buildVsDownC4 r ((ginv * ginv) % r) L
      (powMod r ginv (dMax * dMax)) (powMod r g (2 * dMax - 1)) [] =
      (List.range L).map (vTermC4 r ginv) := by
    refine buildVsDownC4_spec hginv_mul L L le_rfl _ _ [] ?_ ?_ ?_
    · intro _
      rw [powMod_eq hr.out.pos hdMax_lt, vTermC4, ← sq, ← ZMod.val_natCast, Nat.cast_pow]
    · intro _
      rw [powMod_cast_zmod g (by dsimp [dMax, L, N, M]; omega)]
    · simp
  set us := (List.range (N + 1)).map (uTermC4 r g N)
  set vs := (List.range L).map (vTermC4 r ginv)
  rw [hus_eq, hvs_eq] at h
  have hP : packTreeFast (2 ^ 48) (N + 1) us = polyEvalNat (2 ^ 48) us :=
    packTreeFast_eq (by simp [us]) (by dsimp [N]; omega)
  have hQ : packTreeFast (2 ^ 48) L vs = polyEvalNat (2 ^ 48) vs :=
    packTreeFast_eq (by simp [vs]) (by dsimp [L, N, M]; omega)
  have hBN : powNatFast (2 ^ 48) N = (2 ^ 48) ^ N := powNatFast_eq _ (by dsimp [N]; omega)
  rw [hP, hQ, hBN, unpackLadderRev_mkBPowsUntil (by positivity) le_rfl (by dsimp [M]; omega)] at h
  rw [List.all_eq_true] at h
  refine bernoulliTest_of_mod_sum_ne_zero h7 fun j hj => ?_
  have hj_mem : ((polyEvalNat (2 ^ 48) us * polyEvalNat (2 ^ 48) vs / (2 ^ 48) ^ N) / (2 ^ 48) ^ j) % 2 ^ 48 ∈
      (List.range M).map (fun k => ((polyEvalNat (2 ^ 48) us * polyEvalNat (2 ^ 48) vs / (2 ^ 48) ^ N) / (2 ^ 48) ^ k) % 2 ^ 48) :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hlimb_ne : (((polyEvalNat (2 ^ 48) us * polyEvalNat (2 ^ 48) vs / (2 ^ 48) ^ N) / (2 ^ 48) ^ j) % 2 ^ 48) % r ≠ 0 := by
    simpa [bne_iff_ne] using h _ hj_mem
  have hu_le : ∀ u ∈ us, u ≤ r := by
    intro u hu
    rw [List.mem_map] at hu
    obtain ⟨i, _, rfl⟩ := hu
    exact (Nat.mod_lt _ hr.out.pos).le
  have hv_le : ∀ v ∈ vs, v ≤ r := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨d, _, rfl⟩ := hv
    exact (ZMod.val_lt _).le
  have hbound : us.length * (r * r) < 2 ^ 48 := by
    have hlen : us.length = r - 1 := by simp [us, N]; omega
    rw [hlen]
    calc (r - 1) * (r * r) ≤ 10000 * (10000 * 10000) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hr10000 hr10000)
      _ < 2 ^ 48 := by norm_num
  rw [polyEvalNat_mul_extract hu_le hv_le hbound N j] at hlimb_ne
  have hconv_ne : ((∑ i ∈ range us.length,
      if i ≤ N + j then coeffAt us i * coeffAt vs (N + j - i) else 0 : ℕ) : ZMod r) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact hlimb_ne hv
  rw [sum_Icc_eq_sum_pow_of_checkPrimRoot hprim]
  have hlen_us : us.length = r - 1 := by simp [us, N]; omega
  have hsum_eq : ∑ i ∈ range (r - 1),
      (c5Int (r % 5) (((g : ZMod r) ^ i).val % 5) : ZMod r) *
        (((g : ZMod r) ^ i).val : ZMod r) ^ (2 * j + 1) =
      (g : ZMod r) ^ (j ^ 2 + 2 * N * j) *
        ((∑ i ∈ range us.length,
          if i ≤ N + j then coeffAt us i * coeffAt vs (N + j - i) else 0 : ℕ) : ZMod r) := by
    rw [hlen_us, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hiN : i ≤ N := by dsimp [N] at *; omega
    have hiNj : i ≤ N + j := by omega
    have hdL : N + j - i < L := by dsimp [L, M] at *; omega
    simp only [hiNj, ↓reduceIte, Nat.cast_mul]
    have hus_i : coeffAt us i = uTermC4 r g N i := coeffAt_map_range (by dsimp [N]; omega)
    have hvs_d : coeffAt vs (N + j - i) = vTermC4 r ginv (N + j - i) := coeffAt_map_range hdL
    rw [hus_i, hvs_d]
    unfold uTermC4 vTermC4
    rw [ZMod.natCast_mod, Nat.cast_mul, c5Mod_cast_zmod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    have hexp_nat : (N + j - i) ^ 2 + (2 * j + 1) * i =
        ((N - i) ^ 2 + i) + (j ^ 2 + 2 * N * j) := by
      set e := N - i
      have hei : N + j - i = e + j := by omega
      have hesum : e + i = N := by omega
      rw [hei, ← hesum]
      ring
    have hg_pow : ((g : ZMod r) ^ i) ^ (2 * j + 1) =
        (g : ZMod r) ^ (j ^ 2 + 2 * N * j) *
          ((g : ZMod r) ^ ((N - i) ^ 2 + i) * (ginv : ZMod r) ^ ((N + j - i) ^ 2)) := by
      rw [← pow_mul, mul_comm i (2 * j + 1)]
      have h1 : (g : ZMod r) ^ ((N + j - i) ^ 2 + (2 * j + 1) * i) *
          (ginv : ZMod r) ^ ((N + j - i) ^ 2) = (g : ZMod r) ^ ((2 * j + 1) * i) := by
        rw [pow_add, mul_right_comm, ← mul_pow, hginv_mul, one_pow, one_mul]
      rw [← h1, hexp_nat, pow_add]
      ring
    rw [hg_pow]
    ring
  rw [hsum_eq]
  exact mul_ne_zero (pow_ne_zero _ hg0) hconv_ne

/-! ## 6. Fast `(C1)` checker: Frobenius lift, truncated logarithm, and 2D Kronecker -/

/-- Raw-`Nat` 4-tuple model of `Z5 (ZMod m)`. -/
structure Z5Nat where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
deriving DecidableEq

def strictZ5 {α : Type} (a : Z5Nat) (k : Z5Nat → α) : α :=
  strictNat a.c0 fun c0 =>
  strictNat a.c1 fun c1 =>
  strictNat a.c2 fun c2 =>
  strictNat a.c3 fun c3 =>
  k ⟨c0, c1, c2, c3⟩

@[simp]
theorem strictZ5_eq {α : Type} (a : Z5Nat) (k : Z5Nat → α) : strictZ5 a k = k a := by
  cases a; rfl

def toZ5 (m : ℕ) (a : Z5Nat) : Z5 (ZMod m) :=
  ⟨a.c0, a.c1, a.c2, a.c3⟩

def z5Lt (m : ℕ) (a : Z5Nat) : Prop :=
  a.c0 < m ∧ a.c1 < m ∧ a.c2 < m ∧ a.c3 < m

private theorem natCast_mod_sub {m x : ℕ} (hm : 0 < m) :
    ((m - x % m : ℕ) : ZMod m) = -((x : ℕ) : ZMod m) := by
  have hlt : x % m < m := Nat.mod_lt x hm
  rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

def z5MulMod (m : ℕ) (a b : Z5Nat) : Z5Nat :=
  strictNat ((a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) % m) fun s =>
  strictNat ((a.c2 * b.c3 + a.c3 * b.c2) % m) fun t =>
  strictNat (m - s) fun ms =>
  ⟨(a.c0 * b.c0 + ms + t) % m,
   (a.c0 * b.c1 + a.c1 * b.c0 + ms + a.c3 * b.c3) % m,
   (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + ms) % m,
   (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + ms) % m⟩

theorem z5MulMod_lt {m : ℕ} (hm : 0 < m) (a b : Z5Nat) : z5Lt m (z5MulMod m a b) := by
  simp only [z5MulMod, strictNat_eq, z5Lt]
  exact ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

theorem toZ5_z5MulMod {m : ℕ} (hm : 0 < m) (a b : Z5Nat) :
    toZ5 m (z5MulMod m a b) = toZ5 m a * toZ5 m b := by
  unfold z5MulMod toZ5
  simp only [strictNat_eq]
  ext <;> simp only [Z5.mul_c0, Z5.mul_c1, Z5.mul_c2, Z5.mul_c3, ZMod.natCast_mod,
    Nat.cast_add, Nat.cast_mul, natCast_mod_sub hm] <;> ring

def z5PowModAux (m : ℕ) : ℕ → Z5Nat → ℕ → Z5Nat → Z5Nat :=
  @Nat.rec (fun _ => Z5Nat → ℕ → Z5Nat → Z5Nat)
    (fun _ _ acc => acc)
    (fun _ go a e acc =>
      if e == 0 then acc
      else
        strictZ5 (z5MulMod m a a) fun a2 =>
        strictNat (e / 2) fun e2 =>
        if e % 2 == 1 then
          strictZ5 (z5MulMod m acc a) fun acc' => go a2 e2 acc'
        else
          go a2 e2 acc)

theorem z5PowModAux_zero (m : ℕ) (a : Z5Nat) (e : ℕ) (acc : Z5Nat) :
    z5PowModAux m 0 a e acc = acc := rfl

theorem z5PowModAux_succ (m fuel : ℕ) (a : Z5Nat) (e : ℕ) (acc : Z5Nat) :
    z5PowModAux m (fuel + 1) a e acc =
      if e == 0 then acc
      else if e % 2 == 1 then z5PowModAux m fuel (z5MulMod m a a) (e / 2) (z5MulMod m acc a)
      else z5PowModAux m fuel (z5MulMod m a a) (e / 2) acc := rfl

theorem z5PowModAux_spec {m : ℕ} (hm : 0 < m) :
    ∀ (fuel : ℕ) (a : Z5Nat) (e : ℕ) (acc : Z5Nat),
      e < 2 ^ fuel → z5Lt m acc →
      toZ5 m (z5PowModAux m fuel a e acc) = toZ5 m acc * (toZ5 m a) ^ e ∧
        z5Lt m (z5PowModAux m fuel a e acc)
  | 0, a, e, acc, he, hacc => by
    have he0 : e = 0 := by simpa using he
    subst he0
    rw [z5PowModAux_zero, pow_zero, mul_one]
    exact ⟨rfl, hacc⟩
  | fuel + 1, a, e, acc, he, hacc => by
    rw [z5PowModAux_succ]
    by_cases he0 : e = 0
    · subst he0
      simp [hacc]
    · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
      have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      by_cases hodd : e % 2 = 1
      · simp only [beq_iff_eq.mpr hodd, ↓reduceIte]
        obtain ⟨h1, hlt⟩ := z5PowModAux_spec hm fuel (z5MulMod m a a) (e / 2)
          (z5MulMod m acc a) he2 (z5MulMod_lt hm acc a)
        refine ⟨?_, hlt⟩
        rw [h1, toZ5_z5MulMod hm, toZ5_z5MulMod hm]
        have hexp : (toZ5 m a) ^ e = toZ5 m a * (toZ5 m a * toZ5 m a) ^ (e / 2) := by
          conv_lhs => rw [← Nat.div_add_mod e 2, hodd]
          rw [pow_add, pow_one, pow_mul, sq, mul_comm]
        rw [hexp, mul_assoc]
      · have hmod0 : e % 2 = 0 := by omega
        simp only [beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, hlt⟩ := z5PowModAux_spec hm fuel (z5MulMod m a a) (e / 2) acc he2 hacc
        refine ⟨?_, hlt⟩
        rw [h1, toZ5_z5MulMod hm]
        have hexp : (toZ5 m a) ^ e = (toZ5 m a * toZ5 m a) ^ (e / 2) := by
          conv_lhs => rw [← Nat.div_add_mod e 2, hmod0, add_zero, pow_mul, sq]
        rw [hexp]

def z5PowMod (m : ℕ) (a : Z5Nat) (e : ℕ) : Z5Nat :=
  strictZ5 a fun a0 =>
  strictNat (1 % m) fun oneM =>
  z5PowModAux m 64 a0 e ⟨oneM, 0, 0, 0⟩

theorem z5PowMod_spec {m : ℕ} (hm : 0 < m) (a : Z5Nat) {e : ℕ} (he : e < 2 ^ 64) :
    toZ5 m (z5PowMod m a e) = (toZ5 m a) ^ e ∧ z5Lt m (z5PowMod m a e) := by
  unfold z5PowMod
  simp only [strictZ5_eq, strictNat_eq]
  have hacc : z5Lt m ⟨1 % m, 0, 0, 0⟩ := ⟨Nat.mod_lt _ hm, hm, hm, hm⟩
  obtain ⟨h1, hlt⟩ := z5PowModAux_spec hm 64 a e ⟨1 % m, 0, 0, 0⟩ he hacc
  have hone : toZ5 m ⟨1 % m, 0, 0, 0⟩ = 1 := by
    ext <;> simp [toZ5, ZMod.natCast_mod]
  rw [hone, one_mul] at h1
  exact ⟨h1, hlt⟩

private theorem val_sub_one_eq_mod {m p0 : ℕ} (hm : 1 < m) (hp : p0 < m) :
    ((p0 : ZMod m) - 1).val = (p0 + m - 1) % m := by
  have : Fact (1 < m) := ⟨hm⟩
  rcases Nat.eq_zero_or_pos p0 with rfl | hpos
  · have hneg1 : ((0 : ℕ) : ZMod m) - 1 = ((m - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_zero, Nat.cast_one]
    rw [hneg1, ZMod.val_cast_of_lt (by omega), zero_add, Nat.mod_eq_of_lt (by omega)]
  · have hsub : (p0 : ZMod m) - 1 = ((p0 - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hsub, ZMod.val_cast_of_lt (by omega), show p0 + m - 1 = (p0 - 1) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def fastLmap (r r2 M : ℕ) (a : Z5Nat) : Z5Nat :=
  strictZ5 (z5PowMod r2 a M) fun p =>
  ⟨(((p.c0 + r2 - 1) % r2) / r) % r,
   (p.c1 / r) % r,
   (p.c2 / r) % r,
   (p.c3 / r) % r⟩

theorem toZ5_fastLmap {r M : ℕ} (hr : 1 < r) (hM : M < 2 ^ 64) (a : Z5Nat) :
    toZ5 r (fastLmap r (r ^ 2) M a) = Lmap r M (toZ5 (r ^ 2) a) := by
  have hr2 : 1 < r ^ 2 := by nlinarith
  obtain ⟨hp_eq, hp0, hp1, hp2, hp3⟩ := z5PowMod_spec (by omega : 0 < r ^ 2) a hM
  unfold fastLmap Lmap
  simp only [strictZ5_eq, fpow_eq, ← hp_eq]
  set p := z5PowMod (r ^ 2) a M
  have hc0 : (toZ5 (r ^ 2) p - 1).c0.val = (p.c0 + r ^ 2 - 1) % r ^ 2 := by
    have hsub : (toZ5 (r ^ 2) p - 1).c0 = (p.c0 : ZMod (r ^ 2)) - 1 := by
      simp [toZ5, sub_eq_add_neg]
    rw [hsub]
    exact val_sub_one_eq_mod hr2 hp0
  have hc1 : (toZ5 (r ^ 2) p - 1).c1.val = p.c1 := by
    have hsub : (toZ5 (r ^ 2) p - 1).c1 = (p.c1 : ZMod (r ^ 2)) := by simp [toZ5, sub_eq_add_neg]
    rw [hsub, ZMod.val_cast_of_lt hp1]
  have hc2 : (toZ5 (r ^ 2) p - 1).c2.val = p.c2 := by
    have hsub : (toZ5 (r ^ 2) p - 1).c2 = (p.c2 : ZMod (r ^ 2)) := by simp [toZ5, sub_eq_add_neg]
    rw [hsub, ZMod.val_cast_of_lt hp2]
  have hc3 : (toZ5 (r ^ 2) p - 1).c3.val = p.c3 := by
    have hsub : (toZ5 (r ^ 2) p - 1).c3 = (p.c3 : ZMod (r ^ 2)) := by simp [toZ5, sub_eq_add_neg]
    rw [hsub, ZMod.val_cast_of_lt hp3]
  ext
  · change (((((p.c0 + r ^ 2 - 1) % r ^ 2) / r) % r : ℕ) : ZMod r) =
      (((toZ5 (r ^ 2) p - 1).c0.val / r : ℕ) : ZMod r)
    rw [hc0, ZMod.natCast_mod]
  · change (((p.c1 / r) % r : ℕ) : ZMod r) = (((toZ5 (r ^ 2) p - 1).c1.val / r : ℕ) : ZMod r)
    rw [hc1, ZMod.natCast_mod]
  · change (((p.c2 / r) % r : ℕ) : ZMod r) = (((toZ5 (r ^ 2) p - 1).c2.val / r : ℕ) : ZMod r)
    rw [hc2, ZMod.natCast_mod]
  · change (((p.c3 / r) % r : ℕ) : ZMod r) = (((toZ5 (r ^ 2) p - 1).c3.val / r : ℕ) : ZMod r)
    rw [hc3, ZMod.natCast_mod]

def fastLmapScalar0 (r r2 M a0 : ℕ) : ℕ :=
  strictNat (powMod r2 a0 M) fun p0 =>
  (((p0 + r2 - 1) % r2) / r) % r

theorem fastLmapScalar0_spec {r M a0 : ℕ} (hr : 1 < r) (hM : M < 2 ^ 64) :
    Lmap r M ⟨(a0 : ZMod (r ^ 2)), 0, 0, 0⟩ =
      ⟨(fastLmapScalar0 r (r ^ 2) M a0 : ZMod r), 0, 0, 0⟩ := by
  have hr2 : 1 < r ^ 2 := by nlinarith
  have hpow : fpow (⟨(a0 : ZMod (r ^ 2)), 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) M =
      ⟨((powMod (r ^ 2) a0 M : ℕ) : ZMod (r ^ 2)), 0, 0, 0⟩ := by
    rw [fpow_eq]
    have hC : (⟨(a0 : ZMod (r ^ 2)), 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) = Z5.C (a0 : ZMod (r ^ 2)) := rfl
    rw [hC, ← map_pow, powMod_eq (by omega) hM, ZMod.natCast_mod, Nat.cast_pow]
    rfl
  unfold Lmap fastLmapScalar0
  rw [hpow]
  simp only [strictNat_eq]
  set p0 := powMod (r ^ 2) a0 M
  have hp0 : p0 < r ^ 2 := by
    dsimp only [p0]
    rw [powMod_eq (by omega) hM]
    exact Nat.mod_lt _ (by omega)
  have hc0 : (⟨(p0 : ZMod (r ^ 2)), 0, 0, 0⟩ - (1 : Z5 (ZMod (r ^ 2)))).c0.val =
      (p0 + r ^ 2 - 1) % r ^ 2 := by
    have hsub : (⟨(p0 : ZMod (r ^ 2)), 0, 0, 0⟩ - (1 : Z5 (ZMod (r ^ 2)))).c0 =
        (p0 : ZMod (r ^ 2)) - 1 := by simp [sub_eq_add_neg]
    rw [hsub]
    exact val_sub_one_eq_mod hr2 hp0
  have hc1 : (⟨(p0 : ZMod (r ^ 2)), 0, 0, 0⟩ - (1 : Z5 (ZMod (r ^ 2)))).c1 = 0 := by
    simp [sub_eq_add_neg]
  have hc2 : (⟨(p0 : ZMod (r ^ 2)), 0, 0, 0⟩ - (1 : Z5 (ZMod (r ^ 2)))).c2 = 0 := by
    simp [sub_eq_add_neg]
  have hc3 : (⟨(p0 : ZMod (r ^ 2)), 0, 0, 0⟩ - (1 : Z5 (ZMod (r ^ 2)))).c3 = 0 := by
    simp [sub_eq_add_neg]
  ext
  · change (((⟨(p0 : ZMod (r ^ 2)), 0, 0, 0⟩ - (1 : Z5 (ZMod (r ^ 2)))).c0.val / r : ℕ) : ZMod r) =
      (((((p0 + r ^ 2 - 1) % r ^ 2) / r) % r : ℕ) : ZMod r)
    rw [hc0, ZMod.natCast_mod]
  · change (((⟨(p0 : ZMod (r ^ 2)), 0, 0, 0⟩ - (1 : Z5 (ZMod (r ^ 2)))).c1.val / r : ℕ) : ZMod r) = 0
    rw [hc1, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
  · change (((⟨(p0 : ZMod (r ^ 2)), 0, 0, 0⟩ - (1 : Z5 (ZMod (r ^ 2)))).c2.val / r : ℕ) : ZMod r) = 0
    rw [hc2, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
  · change (((⟨(p0 : ZMod (r ^ 2)), 0, 0, 0⟩ - (1 : Z5 (ZMod (r ^ 2)))).c3.val / r : ℕ) : ZMod r) = 0
    rw [hc3, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]

def det2Mod (r a b c d : ℕ) : Bool :=
  (a * d) % r != (b * c) % r

def fastIndep2 (r : ℕ) (p q : Z5Nat) : Bool :=
  det2Mod r p.c0 p.c1 q.c0 q.c1 ||
  det2Mod r p.c0 p.c2 q.c0 q.c2 ||
  det2Mod r p.c0 p.c3 q.c0 q.c3 ||
  det2Mod r p.c1 p.c2 q.c1 q.c2 ||
  det2Mod r p.c1 p.c3 q.c1 q.c3 ||
  det2Mod r p.c2 p.c3 q.c2 q.c3

private theorem det2Mod_spec {r a b c d : ℕ} [NeZero r] (h : det2Mod r a b c d = true) :
    (a : ZMod r) * (d : ZMod r) - (b : ZMod r) * (c : ZMod r) ≠ 0 := by
  unfold det2Mod at h
  rw [bne_iff_ne] at h
  intro h0
  have heq : ((a * d : ℕ) : ZMod r) = ((b * c : ℕ) : ZMod r) := by
    push_cast
    exact sub_eq_zero.mp h0
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact h hv

theorem indep2_of_fastIndep2 {r : ℕ} [NeZero r] {p q : Z5Nat} (h : fastIndep2 r p q = true) :
    Indep2 (toZ5 r p) (toZ5 r q) := by
  unfold fastIndep2 at h
  simp only [Bool.or_eq_true] at h
  unfold Indep2 toZ5
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact Or.inl (det2Mod_spec h)
  · exact Or.inr (Or.inl (det2Mod_spec h))
  · exact Or.inr (Or.inr (Or.inl (det2Mod_spec h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (det2Mod_spec h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (det2Mod_spec h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (det2Mod_spec h)))))

def det3ModNeZero (r p1 p2 p3 q1 q2 q3 v1 v2 v3 : ℕ) : Bool :=
  strictNat ((p2 * q3 + r - (p3 * q2) % r) % r) fun m1 =>
  strictNat ((p1 * q3 + r - (p3 * q1) % r) % r) fun m2 =>
  strictNat ((p1 * q2 + r - (p2 * q1) % r) % r) fun m3 =>
  (v1 * m1 + r - (v2 * m2) % r + v3 * m3) % r != 0

private theorem det3ModNeZero_spec {r p1 p2 p3 q1 q2 q3 v1 v2 v3 : ℕ} [NeZero r]
    (h : det3ModNeZero r p1 p2 p3 q1 q2 q3 v1 v2 v3 = true) :
    det3 (p1 : ZMod r) p2 p3 q1 q2 q3 v1 v2 v3 ≠ 0 := by
  have hr : 0 < r := NeZero.pos r
  unfold det3ModNeZero at h
  simp only [strictNat_eq, bne_iff_ne] at h
  intro h0
  set m1 := (p2 * q3 + r - (p3 * q2) % r) % r
  set m2 := (p1 * q3 + r - (p3 * q1) % r) % r
  set m3 := (p1 * q2 + r - (p2 * q1) % r) % r
  have hm1 : (m1 : ZMod r) = (p2 : ZMod r) * q3 - (p3 : ZMod r) * q2 := by
    have : p2 * q3 + r - (p3 * q2) % r = p2 * q3 + (r - (p3 * q2) % r) :=
      Nat.add_sub_assoc (Nat.mod_lt _ hr).le _
    simp only [m1, this, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, natCast_mod_sub hr]
    ring
  have hm2 : (m2 : ZMod r) = (p1 : ZMod r) * q3 - (p3 : ZMod r) * q1 := by
    have : p1 * q3 + r - (p3 * q1) % r = p1 * q3 + (r - (p3 * q1) % r) :=
      Nat.add_sub_assoc (Nat.mod_lt _ hr).le _
    simp only [m2, this, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, natCast_mod_sub hr]
    ring
  have hm3 : (m3 : ZMod r) = (p1 : ZMod r) * q2 - (p2 : ZMod r) * q1 := by
    have : p1 * q2 + r - (p2 * q1) % r = p1 * q2 + (r - (p2 * q1) % r) :=
      Nat.add_sub_assoc (Nat.mod_lt _ hr).le _
    simp only [m3, this, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, natCast_mod_sub hr]
    ring
  have hval : (((v1 * m1 + r - (v2 * m2) % r + v3 * m3 : ℕ) : ZMod r)) =
      det3 (p1 : ZMod r) p2 p3 q1 q2 q3 v1 v2 v3 := by
    have hsub : v1 * m1 + r - (v2 * m2) % r = v1 * m1 + (r - (v2 * m2) % r) :=
      Nat.add_sub_assoc (Nat.mod_lt _ hr).le _
    simp only [hsub, Nat.cast_add, Nat.cast_mul, natCast_mod_sub hr, hm1, hm2, hm3, det3]
    ring
  rw [h0] at hval
  have hv := congrArg ZMod.val hval
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  exact h hv

def fastIndep3 (r : ℕ) (p q v : Z5Nat) : Bool :=
  det3ModNeZero r p.c0 p.c1 p.c2 q.c0 q.c1 q.c2 v.c0 v.c1 v.c2 ||
  det3ModNeZero r p.c0 p.c1 p.c3 q.c0 q.c1 q.c3 v.c0 v.c1 v.c3 ||
  det3ModNeZero r p.c0 p.c2 p.c3 q.c0 q.c2 q.c3 v.c0 v.c2 v.c3 ||
  det3ModNeZero r p.c1 p.c2 p.c3 q.c1 q.c2 q.c3 v.c1 v.c2 v.c3

theorem indep3_of_fastIndep3 {r : ℕ} [NeZero r] {p q v : Z5Nat} (h : fastIndep3 r p q v = true) :
    Indep3 (toZ5 r p) (toZ5 r q) (toZ5 r v) := by
  unfold fastIndep3 at h
  simp only [Bool.or_eq_true] at h
  unfold Indep3 toZ5
  rcases h with ((h | h) | h) | h
  · exact Or.inl (det3ModNeZero_spec h)
  · exact Or.inr (Or.inl (det3ModNeZero_spec h))
  · exact Or.inr (Or.inr (Or.inl (det3ModNeZero_spec h)))
  · exact Or.inr (Or.inr (Or.inr (det3ModNeZero_spec h)))

/-! ### Algebraic reduction of `ClassOK` via Frobenius lift and truncated logarithm -/

private theorem choose_pred_cast_zmod {r : ℕ} [hr : Fact r.Prime] :
    ∀ (m : ℕ), m < r → (((r - 1).choose m : ℕ) : ZMod r) = (-1 : ZMod r) ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    have hr_pos : 0 < r := hr.out.pos
    have ih := choose_pred_cast_zmod m (Nat.lt_of_succ_lt hm)
    have hnat := Nat.choose_succ_right_eq (r - 1) m
    have hz := congrArg (Nat.cast : ℕ → ZMod r) hnat
    push_cast at hz
    have hsub : ((r - 1 - m : ℕ) : ZMod r) = -((m : ZMod r) + 1) := by
      have heq : (r - 1 - m) + (m + 1) = r := by omega
      have h0 : (((r - 1 - m) + (m + 1) : ℕ) : ZMod r) = 0 := by
        rw [heq, ZMod.natCast_self]
      push_cast at h0
      linear_combination h0
    rw [hsub, ih] at hz
    have hm1_ne : ((m : ZMod r) + 1) ≠ 0 := by
      intro h0
      have h0' : ((m + 1 : ℕ) : ZMod r) = 0 := by push_cast; exact h0
      have hdvd := (ZMod.natCast_eq_zero_iff (m + 1) r).mp h0'
      have := Nat.le_of_dvd (Nat.succ_pos m) hdvd
      omega
    have hcancel : (((r - 1).choose (m + 1) : ℕ) : ZMod r) * ((m : ZMod r) + 1) =
        ((-1 : ZMod r) ^ (m + 1)) * ((m : ZMod r) + 1) := by
      rw [hz, pow_succ]
      ring
    exact mul_right_cancel₀ hm1_ne hcancel

private theorem prime_dvd_choose_of_lt {r i : ℕ} (hr : r.Prime) (hi1 : 1 ≤ i) (hir : i ≤ r - 1) :
    r ∣ r.choose i := by
  have h1 := Nat.add_one_mul_choose_eq (r - 1) (i - 1)
  have hr1 : r - 1 + 1 = r := by have := hr.pos; omega
  have hi1' : i - 1 + 1 = i := by omega
  rw [hr1, hi1'] at h1
  have hdvd_prod : r ∣ r.choose i * i := ⟨(r - 1).choose (i - 1), h1.symm⟩
  rcases (Nat.Prime.dvd_mul hr).mp hdvd_prod with h | h
  · exact h
  · exfalso
    have := Nat.le_of_dvd hi1 h
    omega

private theorem choose_div_prime_cast_zmod {r i : ℕ} [hr : Fact r.Prime]
    (hi1 : 1 ≤ i) (hir : i ≤ r - 1) :
    ((r.choose i / r : ℕ) : ZMod r) = (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ := by
  have hdvd : r ∣ r.choose i := prime_dvd_choose_of_lt hr.out hi1 hir
  have hmul : i * (r.choose i / r) = (r - 1).choose (i - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (r - 1) (i - 1)
    have hr1 : r - 1 + 1 = r := by have := hr.out.pos; omega
    have hi1' : i - 1 + 1 = i := by omega
    rw [hr1, hi1', mul_comm (r.choose i) i] at h1
    rw [← Nat.mul_div_assoc i hdvd, ← h1, Nat.mul_div_cancel_left _ hr.out.pos]
  have hz := congrArg (Nat.cast : ℕ → ZMod r) hmul
  rw [Nat.cast_mul, choose_pred_cast_zmod (i - 1) (by omega)] at hz
  have hi_ne : ((i : ℕ) : ZMod r) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd hi1 ((ZMod.natCast_eq_zero_iff i r).mp h0)
    omega
  calc ((r.choose i / r : ℕ) : ZMod r)
      = ((i : ℕ) : ZMod r)⁻¹ * (((i : ℕ) : ZMod r) * ((r.choose i / r : ℕ) : ZMod r)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hi_ne, one_mul]
    _ = (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ := by rw [hz, mul_comm]

private theorem pow_prime_eq_of_red_eq {r : ℕ} [hr : Fact r.Prime]
    {a b : Z5 (ZMod (r ^ 2))} (hred : red r a = red r b) (hb : IsUnit b) :
    a ^ r = b ^ r := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have h0 : red r (a - b) = 0 := by rw [map_sub, hred, sub_self]
  obtain ⟨e0, he0⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c0 h0)
  obtain ⟨e1, he1⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c1 h0)
  obtain ⟨e2, he2⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c2 h0)
  obtain ⟨e3, he3⟩ := exists_eq_mul_of_castHom_eq_zero _ (congrArg Z5.c3 h0)
  have he : a - b = (r : Z5 (ZMod (r ^ 2))) * ⟨e0, e1, e2, e3⟩ := by
    ext <;> simp <;> assumption
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  have hfac : a = b * (1 + (r : Z5 (ZMod (r ^ 2))) * (b' * ⟨e0, e1, e2, e3⟩)) := by
    linear_combination he - ((r : Z5 (ZMod (r ^ 2))) * ⟨e0, e1, e2, e3⟩) * hb'
  rw [hfac, mul_pow, one_add_mul_pow_of_sq_zero (natCast_mul_self r)]
  linear_combination (b ^ r * (b' * ⟨e0, e1, e2, e3⟩)) * natCast_mul_self r

private theorem isUnit_add_zeta_pow {r t₀ : ℕ} (hr : r.Prime) (ht : ¬r ∣ t₀ ^ 5 + 1)
    {j : ℕ} (hj : j < 5) :
    IsUnit ((t₀ : Z5 (ZMod (r ^ 2))) + (Z5.zeta : Z5 (ZMod (r ^ 2))) ^ j) := by
  have hrA : (((r : ℤ) : Z5 (ZMod (r ^ 2)))) ^ 2 = 0 := by
    rw [← Int.cast_pow]
    exact_mod_cast CharP.cast_eq_zero (Z5 (ZMod (r ^ 2))) (r ^ 2)
  have hdz : ¬(r : ℤ) ∣ (t₀ : ℤ) ^ 5 + 1 ^ 5 := by
    intro hd; apply ht; rw [one_pow] at hd; exact_mod_cast hd
  have hu : IsUnit (((t₀ : ℤ) : Z5 (ZMod (r ^ 2))) ^ 5 + (1 : Z5 (ZMod (r ^ 2))) ^ 5) := by
    simpa using isUnit_intCast_of_not_dvd hr hdz hrA
  refine isUnit_of_dvd_unit ?_ hu
  simpa using add_pow_mul_dvd Z5.zeta_cyclotomic (t₀ : Z5 (ZMod (r ^ 2))) 1 hj

private theorem red_zeta_eq (r : ℕ) :
    red r (Z5.zeta : Z5 (ZMod (r ^ 2))) = (Z5.zeta : Z5 (ZMod r)) := by
  rw [Z5.zeta, red_mk]
  ext <;> simp [Z5.zeta]

private theorem red_pow_r_add_zeta_pow {r t₀ j : ℕ} [Fact r.Prime] :
    red r (((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ j) ^ r) =
      red r ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ ((j * r) % 5)) := by
  rw [map_pow, map_add, map_add, map_natCast, add_pow_char, map_pow, map_pow, red_zeta_eq]
  have ht : ((t₀ : Z5 (ZMod r))) ^ r = (t₀ : Z5 (ZMod r)) := by
    have hC : (t₀ : Z5 (ZMod r)) = Z5.C (t₀ : ZMod r) := by ext <;> simp [Z5.C]
    rw [hC, ← map_pow, ZMod.pow_card]
  have hz : (((Z5.zeta : Z5 (ZMod r)) ^ j) ^ r) = (Z5.zeta : Z5 (ZMod r)) ^ ((j * r) % 5) := by
    rw [← pow_mul, pow_eq_pow_mod (j * r) (pow_five_eq_one Z5.zeta_cyclotomic)]
  rw [ht, hz]

/-- Inverse of `r mod 5` (`e5Of r * r ≡ 1 (mod 5)` for `5 ∤ r`). -/
def e5Of (r : ℕ) : ℕ :=
  if r % 5 = 1 then 1 else if r % 5 = 2 then 3 else if r % 5 = 3 then 2 else 4

private theorem e5Of_lt_five (r : ℕ) : e5Of r < 5 := by
  unfold e5Of; split_ifs <;> norm_num

private theorem e5Of_mul_mod_five {r : ℕ} (hr5 : ¬5 ∣ r) : (e5Of r * r) % 5 = 1 := by
  have h : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  rw [Nat.mul_mod]
  unfold e5Of
  rcases h with h | h | h | h <;> simp [h]

private theorem pow_resDeg_zeta_eq {r t₀ : ℕ} [hr : Fact r.Prime] (hr5 : ¬5 ∣ r)
    (ht : ¬r ∣ t₀ ^ 5 + 1) :
    (⟨(t₀ : ZMod (r ^ 2)), 1, 0, 0⟩ : Z5 (ZMod (r ^ 2))) ^ (r ^ resDeg r) =
      ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ e5Of r) ^ r := by
  have hX : (⟨(t₀ : ZMod (r ^ 2)), 1, 0, 0⟩ : Z5 (ZMod (r ^ 2))) =
      (t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1 := by ext <;> simp [Z5.zeta]
  rw [hX]
  have hmod : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hf : resDeg r = 1 := by simp [resDeg, hm]
    have he : e5Of r = 1 := by simp [e5Of, hm]
    rw [hf, he, pow_one r]
  · have hf : resDeg r = 4 := by simp [resDeg, hm]
    have he : e5Of r = 3 := by simp [e5Of, hm]
    rw [hf, he]
    have s1 : (((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1) ^ r) ^ r =
        ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 2) ^ r :=
      pow_prime_eq_of_red_eq (by rw [red_pow_r_add_zeta_pow, show (1 * r) % 5 = 2 by omega])
        (isUnit_add_zeta_pow hr.out ht (by norm_num))
    have s2 : (((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 2) ^ r) ^ r =
        ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 4) ^ r :=
      pow_prime_eq_of_red_eq (by rw [red_pow_r_add_zeta_pow, show (2 * r) % 5 = 4 by omega])
        (isUnit_add_zeta_pow hr.out ht (by norm_num))
    have s3 : (((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 4) ^ r) ^ r =
        ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 3) ^ r :=
      pow_prime_eq_of_red_eq (by rw [red_pow_r_add_zeta_pow, show (4 * r) % 5 = 3 by omega])
        (isUnit_add_zeta_pow hr.out ht (by norm_num))
    calc ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1) ^ (r ^ 4)
        = (((((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1) ^ r) ^ r) ^ r) ^ r := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ = ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 3) ^ r := by rw [s1, s2, s3]
  · have hf : resDeg r = 4 := by simp [resDeg, hm]
    have he : e5Of r = 2 := by simp [e5Of, hm]
    rw [hf, he]
    have s1 : (((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1) ^ r) ^ r =
        ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 3) ^ r :=
      pow_prime_eq_of_red_eq (by rw [red_pow_r_add_zeta_pow, show (1 * r) % 5 = 3 by omega])
        (isUnit_add_zeta_pow hr.out ht (by norm_num))
    have s2 : (((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 3) ^ r) ^ r =
        ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 4) ^ r :=
      pow_prime_eq_of_red_eq (by rw [red_pow_r_add_zeta_pow, show (3 * r) % 5 = 4 by omega])
        (isUnit_add_zeta_pow hr.out ht (by norm_num))
    have s3 : (((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 4) ^ r) ^ r =
        ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 2) ^ r :=
      pow_prime_eq_of_red_eq (by rw [red_pow_r_add_zeta_pow, show (4 * r) % 5 = 2 by omega])
        (isUnit_add_zeta_pow hr.out ht (by norm_num))
    calc ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1) ^ (r ^ 4)
        = (((((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1) ^ r) ^ r) ^ r) ^ r := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ = ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 2) ^ r := by rw [s1, s2, s3]
  · have hf : resDeg r = 2 := by simp [resDeg, hm]
    have he : e5Of r = 4 := by simp [e5Of, hm]
    rw [hf, he]
    calc ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1) ^ (r ^ 2)
        = (((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1) ^ r) ^ r := by rw [sq, pow_mul]
      _ = ((t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 4) ^ r :=
        pow_prime_eq_of_red_eq (by rw [red_pow_r_add_zeta_pow, show (1 * r) % 5 = 4 by omega])
          (isUnit_add_zeta_pow hr.out ht (by norm_num))

private theorem pow_resDeg_one_eq {r t₀ : ℕ} [hr : Fact r.Prime] (ht : ¬r ∣ t₀ ^ 5 + 1) :
    (⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) ^ (r ^ resDeg r) =
      ((t₀ : Z5 (ZMod (r ^ 2))) + 1) ^ r := by
  have hS : (⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ : Z5 (ZMod (r ^ 2))) =
      (t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 0 := by ext <;> simp
  rw [hS, pow_zero]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((t₀ : Z5 (ZMod (r ^ 2))) + 1) ^ (r ^ k) = ((t₀ : Z5 (ZMod (r ^ 2))) + 1) ^ r := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [pow_one r]
      · rw [pow_succ r k, pow_mul, ih hk_pos]
        exact pow_prime_eq_of_red_eq
          (by simpa using red_pow_r_add_zeta_pow (r := r) (t₀ := t₀) (j := 0))
          (by simpa using isUnit_add_zeta_pow hr.out ht (j := 0) (by norm_num))
  exact hstep (resDeg r) (Nat.pos_of_ne_zero (resDeg_ne_zero r))

private theorem add_pow_r_decomp {r t₀ : ℕ} [hr : Fact r.Prime] (ω : Z5 (ZMod (r ^ 2))) :
    ((t₀ : Z5 (ZMod (r ^ 2))) + ω) ^ r =
      ((t₀ : Z5 (ZMod (r ^ 2))) + ω ^ r) +
        (r : Z5 (ZMod (r ^ 2))) *
          ((((t₀ ^ r - t₀) / r : ℕ) : Z5 (ZMod (r ^ 2))) +
            ∑ i ∈ Icc 1 (r - 1),
              ((r.choose i / r : ℕ) : Z5 (ZMod (r ^ 2))) * (t₀ : Z5 (ZMod (r ^ 2))) ^ i *
                ω ^ (r - i)) := by
  rw [add_pow]
  have hr_ge2 : 2 ≤ r := hr.out.two_le
  have hsplit : range (r + 1) = insert 0 (insert r (Icc 1 (r - 1))) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hsplit, sum_insert (by simp; omega), sum_insert (by simp; omega)]
  simp only [pow_zero, Nat.sub_zero, Nat.sub_self, one_mul, mul_one, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one]
  have ht_le : t₀ ≤ t₀ ^ r := Nat.le_self_pow hr.out.ne_zero t₀
  have ht_dvd : r ∣ t₀ ^ r - t₀ := by
    have hz : ((t₀ ^ r - t₀ : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub ht_le, Nat.cast_pow, ZMod.pow_card, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ r).mp hz
  have ht_eq : (t₀ : Z5 (ZMod (r ^ 2))) ^ r =
      (t₀ : Z5 (ZMod (r ^ 2))) + (r : Z5 (ZMod (r ^ 2))) * ((t₀ ^ r - t₀) / r : ℕ) := by
    have hnat : t₀ ^ r = t₀ + r * ((t₀ ^ r - t₀) / r) := by
      rw [Nat.mul_div_cancel' ht_dvd]
      omega
    exact_mod_cast congrArg (Nat.cast : ℕ → Z5 (ZMod (r ^ 2))) hnat
  have hsum_eq : (∑ m ∈ Icc 1 (r - 1),
      (t₀ : Z5 (ZMod (r ^ 2))) ^ m * ω ^ (r - m) * (r.choose m : Z5 (ZMod (r ^ 2)))) =
      (r : Z5 (ZMod (r ^ 2))) * ∑ i ∈ Icc 1 (r - 1),
        ((r.choose i / r : ℕ) : Z5 (ZMod (r ^ 2))) * (t₀ : Z5 (ZMod (r ^ 2))) ^ i * ω ^ (r - i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    have hdvd : r ∣ r.choose i := prime_dvd_choose_of_lt hr.out hi.1 hi.2
    have hch : (r.choose i : Z5 (ZMod (r ^ 2))) =
        (r : Z5 (ZMod (r ^ 2))) * ((r.choose i / r : ℕ) : Z5 (ZMod (r ^ 2))) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → Z5 (ZMod (r ^ 2))) (Nat.mul_div_cancel' hdvd).symm
    rw [hch]
    ring
  rw [ht_eq, hsum_eq]
  ring

private noncomputable def HsumZ (r t₀ : ℕ) : ZMod r :=
  ∑ i ∈ Icc 1 (r - 1), (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * (t₀ : ZMod r) ^ i

private theorem mul_Lmap_zeta_eq {r t₀ : ℕ} [hr : Fact r.Prime] (hr5 : ¬5 ∣ r)
    (ht : ¬r ∣ t₀ ^ 5 + 1) :
    (⟨(t₀ : ZMod r), 1, 0, 0⟩ : Z5 (ZMod r)) *
        Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)), 1, 0, 0⟩ =
      ⟨(((t₀ ^ r - t₀) / r : ℕ) : ZMod r), 0, 0, 0⟩ +
        ∑ i ∈ Icc 1 (r - 1),
          Z5.C ((-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * (t₀ : ZMod r) ^ i) *
            (Z5.zeta : Z5 (ZMod r)) ^ ((e5Of r * (r - i)) % 5) := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  set X : Z5 (ZMod (r ^ 2)) := ⟨(t₀ : ZMod (r ^ 2)), 1, 0, 0⟩
  have hXu : IsUnit X := by
    have : X = (t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 1 := by ext <;> simp [X, Z5.zeta]
    rw [this]
    exact isUnit_add_zeta_pow hr.out ht (by norm_num)
  obtain ⟨eX, heX⟩ := exists_pow_expM_eq hr5 hXu
  have hL : Lmap r (expM r) X = red r eX := by rw [Lmap_eq, heX, Lone_one_add]
  have hpos : r ^ resDeg r = expM r + 1 := by
    have := Nat.pos_of_ne_zero (pow_ne_zero (resDeg r) hr.out.ne_zero)
    unfold expM; omega
  have hlhs_pow : X ^ (r ^ resDeg r) = X + (r : Z5 (ZMod (r ^ 2))) * (X * eX) := by
    have hp : X ^ (r ^ resDeg r) = X ^ (expM r + 1) := congrArg (HPow.hPow X) hpos
    rw [hp, pow_succ' X (expM r), heX]
    ring
  set ω : Z5 (ZMod (r ^ 2)) := Z5.zeta ^ e5Of r
  have hω_r : ω ^ r = Z5.zeta := by
    dsimp only [ω]
    rw [← pow_mul, pow_eq_pow_mod _ (pow_five_eq_one Z5.zeta_cyclotomic), e5Of_mul_mod_five hr5,
      pow_one]
  have hX_eq : (t₀ : Z5 (ZMod (r ^ 2))) + ω ^ r = X := by
    rw [hω_r]; ext <;> simp [X, Z5.zeta]
  have hrhs_pow := add_pow_r_decomp (r := r) (t₀ := t₀) ω
  rw [hX_eq, ← pow_resDeg_zeta_eq hr5 ht, hlhs_pow] at hrhs_pow
  have hdiff : (r : Z5 (ZMod (r ^ 2))) * (X * eX) =
      (r : Z5 (ZMod (r ^ 2))) * ((((t₀ ^ r - t₀) / r : ℕ) : Z5 (ZMod (r ^ 2))) +
        ∑ i ∈ Icc 1 (r - 1),
          ((r.choose i / r : ℕ) : Z5 (ZMod (r ^ 2))) * (t₀ : Z5 (ZMod (r ^ 2))) ^ i *
            ω ^ (r - i)) := by
    linear_combination hrhs_pow
  have hLone := congrArg (fun z => Lone r (1 + z)) hdiff
  rw [Lone_one_add, Lone_one_add, map_mul, ← hL] at hLone
  have hredX : red r X = ⟨(t₀ : ZMod r), 1, 0, 0⟩ := by rw [red_mk]; ext <;> simp
  rw [hredX] at hLone
  rw [hLone, map_add, map_natCast, map_sum]
  refine congrArg₂ (· + ·) (by ext <;> simp) ?_
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  rw [map_mul, map_mul, map_natCast, map_pow, map_natCast]
  have hω_red : red r (ω ^ (r - i)) = (Z5.zeta : Z5 (ZMod r)) ^ ((e5Of r * (r - i)) % 5) := by
    dsimp only [ω]
    rw [map_pow, map_pow, red_zeta_eq, ← pow_mul, pow_eq_pow_mod _ (pow_five_eq_one Z5.zeta_cyclotomic)]
  have hC : ((r.choose i / r : ℕ) : Z5 (ZMod r)) * (t₀ : Z5 (ZMod r)) ^ i =
      Z5.C ((-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * (t₀ : ZMod r) ^ i) := by
    have h1 : ((r.choose i / r : ℕ) : Z5 (ZMod r)) = Z5.C ((r.choose i / r : ℕ) : ZMod r) := by
      ext <;> simp [Z5.C]
    have h2 : (t₀ : Z5 (ZMod r)) = Z5.C (t₀ : ZMod r) := by ext <;> simp [Z5.C]
    rw [h1, h2, ← map_pow, ← map_mul, choose_div_prime_cast_zmod hi.1 hi.2]
  rw [hC, hω_red]

private theorem mul_Lmap_one_eq {r t₀ : ℕ} [hr : Fact r.Prime] (hr5 : ¬5 ∣ r)
    (ht : ¬r ∣ t₀ ^ 5 + 1) :
    (⟨(t₀ : ZMod r) + 1, 0, 0, 0⟩ : Z5 (ZMod r)) *
        Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ =
      ⟨(((t₀ ^ r - t₀) / r : ℕ) : ZMod r) + HsumZ r t₀, 0, 0, 0⟩ := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  set S : Z5 (ZMod (r ^ 2)) := ⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩
  have hSu : IsUnit S := by
    have : S = (t₀ : Z5 (ZMod (r ^ 2))) + Z5.zeta ^ 0 := by ext <;> simp [S]
    rw [this]
    exact isUnit_add_zeta_pow hr.out ht (by norm_num)
  obtain ⟨eS, heS⟩ := exists_pow_expM_eq hr5 hSu
  have hL : Lmap r (expM r) S = red r eS := by rw [Lmap_eq, heS, Lone_one_add]
  have hpos : r ^ resDeg r = expM r + 1 := by
    have := Nat.pos_of_ne_zero (pow_ne_zero (resDeg r) hr.out.ne_zero)
    unfold expM; omega
  have hlhs_pow : S ^ (r ^ resDeg r) = S + (r : Z5 (ZMod (r ^ 2))) * (S * eS) := by
    have hp : S ^ (r ^ resDeg r) = S ^ (expM r + 1) := congrArg (HPow.hPow S) hpos
    rw [hp, pow_succ' S (expM r), heS]
    ring
  have hS_eq : (t₀ : Z5 (ZMod (r ^ 2))) + (1 : Z5 (ZMod (r ^ 2))) ^ r = S := by
    rw [one_pow]; ext <;> simp [S]
  have hrhs_pow := add_pow_r_decomp (r := r) (t₀ := t₀) 1
  rw [hS_eq, ← pow_resDeg_one_eq ht, hlhs_pow] at hrhs_pow
  have hdiff : (r : Z5 (ZMod (r ^ 2))) * (S * eS) =
      (r : Z5 (ZMod (r ^ 2))) * ((((t₀ ^ r - t₀) / r : ℕ) : Z5 (ZMod (r ^ 2))) +
        ∑ i ∈ Icc 1 (r - 1),
          ((r.choose i / r : ℕ) : Z5 (ZMod (r ^ 2))) * (t₀ : Z5 (ZMod (r ^ 2))) ^ i *
            (1 : Z5 (ZMod (r ^ 2))) ^ (r - i)) := by
    linear_combination hrhs_pow
  have hLone := congrArg (fun z => Lone r (1 + z)) hdiff
  rw [Lone_one_add, Lone_one_add, map_mul, ← hL] at hLone
  have hredS : red r S = ⟨(t₀ : ZMod r) + 1, 0, 0, 0⟩ := by rw [red_mk]; ext <;> simp
  rw [hredS] at hLone
  rw [hLone, map_add, map_natCast, map_sum]
  have hsumC : (∑ x ∈ Icc 1 (r - 1),
      red r (((r.choose x / r : ℕ) : Z5 (ZMod (r ^ 2))) * (t₀ : Z5 (ZMod (r ^ 2))) ^ x *
        1 ^ (r - x))) = Z5.C (HsumZ r t₀) := by
    unfold HsumZ
    rw [map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    rw [one_pow, mul_one, map_mul, map_natCast, map_pow, map_natCast]
    have h1 : ((r.choose i / r : ℕ) : Z5 (ZMod r)) = Z5.C ((r.choose i / r : ℕ) : ZMod r) := by
      ext <;> simp [Z5.C]
    have h2 : (t₀ : Z5 (ZMod r)) = Z5.C (t₀ : ZMod r) := by ext <;> simp [Z5.C]
    rw [h1, h2, ← map_pow, ← map_mul, choose_div_prime_cast_zmod hi.1 hi.2]
  rw [hsumC]
  ext <;> simp [Z5.C]

private theorem fpow_expM_sub_one_eq_inv {r : ℕ} [hr : Fact r.Prime] (hr5 : ¬5 ∣ r)
    {a b : Z5 (ZMod r)} (hab : a * b = 1) :
    fpow a (expM r - 1) = b := by
  rw [fpow_eq]
  have hu : IsUnit a := IsUnit.of_mul_eq_one b hab
  have hpos : r ^ resDeg r = expM r + 1 := by
    have := Nat.pos_of_ne_zero (pow_ne_zero (resDeg r) hr.out.ne_zero)
    unfold expM; omega
  have hfrob := pow_card_pow_resDeg hr5 a
  rw [hpos, pow_succ] at hfrob
  have haM : a ^ expM r = 1 := hu.mul_right_cancel (by rw [hfrob, one_mul])
  have haM1 : a * a ^ (expM r - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (one_le_expM hr.out), haM]
  calc a ^ (expM r - 1) = (b * a) * a ^ (expM r - 1) := by rw [mul_comm b a, hab, one_mul]
    _ = b * (a * a ^ (expM r - 1)) := by ring
    _ = b := by rw [haM1, mul_one]

private def wRawZ (r t₀ : ℕ) : Z5 (ZMod r) :=
  let t : ZMod r := (t₀ : ZMod r)
  ⟨2 - t + t ^ 2 - t ^ 3, 1 + t ^ 3, 1 - t ^ 2, 1 + t⟩

private noncomputable def vRawZ (r t₀ : ℕ) : Z5 (ZMod r) :=
  let t : ZMod r := (t₀ : ZMod r)
  let Hvec := ∑ i ∈ Icc 1 (r - 1),
    Z5.C ((-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * t ^ i) *
      (Z5.zeta : Z5 (ZMod r)) ^ ((e5Of r * (r - i)) % 5)
  ⟨t ^ 4 - 1, -t ^ 3 - 1, t ^ 2 - 1, -t - 1⟩ * Hvec -
    ⟨(t ^ 4 - t ^ 3 + t ^ 2 - t + 1) * HsumZ r t₀, 0, 0, 0⟩

private theorem classOK_of_indep3_raw {r t₀ : ℕ} [hr : Fact r.Prime] (hr5 : ¬5 ∣ r)
    (ht0_ne : t₀ ≠ 0) (ht : ¬r ∣ t₀ ^ 5 + 1)
    (hind : Indep3 (wRawZ r t₀) (unitU r) (vRawZ r t₀)) : ClassOK r t₀ := by
  simp only [ClassOK, ht0_ne, ↓reduceIte]
  set t : ZMod r := (t₀ : ZMod r)
  set d : ZMod r := t ^ 5 + 1
  have hd_ne : d ≠ 0 := by
    intro h0
    apply ht
    have hcast : (((t₀ ^ 5 + 1 : ℕ) : ZMod r)) = 0 := by push_cast; exact h0
    exact (ZMod.natCast_eq_zero_iff _ r).mp hcast
  have hd_inv : d * d⁻¹ = 1 := mul_inv_cancel₀ hd_ne
  set inv1 : Z5 (ZMod r) := ⟨d⁻¹ * (t ^ 4 - t ^ 3 + t ^ 2 - t + 1), 0, 0, 0⟩
  set invZ : Z5 (ZMod r) := Z5.C d⁻¹ * ⟨t ^ 4 - 1, -t ^ 3 - 1, t ^ 2 - 1, -t - 1⟩
  have hmul1 : (⟨t + 1, 0, 0, 0⟩ : Z5 (ZMod r)) * inv1 = 1 := by
    ext
    · simp only [inv1, Z5.mul_c0, mul_zero, add_zero, sub_zero, Z5.one_c0]
      have : (t + 1) * (d⁻¹ * (t ^ 4 - t ^ 3 + t ^ 2 - t + 1)) = d * d⁻¹ := by
        dsimp [d]; ring
      rw [this, hd_inv]
    · simp [inv1]
    · simp [inv1]
    · simp [inv1]
  have hmulZ : (⟨t, 1, 0, 0⟩ : Z5 (ZMod r)) * invZ = 1 := by
    ext
    · simp [invZ, Z5.C]
      have : t * (d⁻¹ * (t ^ 4 - 1)) - d⁻¹ * (-t - 1) = d * d⁻¹ := by dsimp [d]; ring
      rw [this, hd_inv]
    · simp [invZ, Z5.C]; ring
    · simp [invZ, Z5.C]; ring
    · simp [invZ, Z5.C]; ring
  have hw_eq : classW r t₀ = Z5.C d⁻¹ * wRawZ r t₀ := by
    unfold classW
    rw [fpow_expM_sub_one_eq_inv hr5 hmul1, fpow_expM_sub_one_eq_inv hr5 hmulZ]
    ext <;> simp [sub_eq_add_neg, inv1, invZ, Z5.C, wRawZ, t] <;> ring
  set q : ZMod r := (((t₀ ^ r - t₀) / r : ℕ) : ZMod r)
  have hL1 : Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)), 1, 0, 0⟩ =
      invZ * (⟨q, 0, 0, 0⟩ + ∑ i ∈ Icc 1 (r - 1),
        Z5.C ((-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * t ^ i) *
          (Z5.zeta : Z5 (ZMod r)) ^ ((e5Of r * (r - i)) % 5)) := by
    have hm := mul_Lmap_zeta_eq hr5 ht
    calc Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)), 1, 0, 0⟩
        = (invZ * ⟨t, 1, 0, 0⟩) * Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)), 1, 0, 0⟩ := by
          rw [mul_comm invZ, hmulZ, one_mul]
      _ = invZ * (⟨t, 1, 0, 0⟩ * Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)), 1, 0, 0⟩) := by ring
      _ = _ := by rw [hm]
  have hL2 : Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ =
      inv1 * ⟨q + HsumZ r t₀, 0, 0, 0⟩ := by
    have hm := mul_Lmap_one_eq hr5 ht
    calc Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩
        = (inv1 * ⟨t + 1, 0, 0, 0⟩) * Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ := by
          rw [mul_comm inv1, hmul1, one_mul]
      _ = inv1 * (⟨t + 1, 0, 0, 0⟩ * Lmap r (expM r) ⟨(t₀ : ZMod (r ^ 2)) + 1, 0, 0, 0⟩) := by ring
      _ = _ := by rw [hm]
  have hv_eq : classV r t₀ = -Z5.C q * classW r t₀ + Z5.C d⁻¹ * vRawZ r t₀ := by
    unfold classV vRawZ
    rw [hL1, hL2, hw_eq]
    dsimp only [invZ, inv1]
    have hsplit : (⟨q + HsumZ r t₀, 0, 0, 0⟩ : Z5 (ZMod r)) =
        Z5.C q + ⟨HsumZ r t₀, 0, 0, 0⟩ := by ext <;> simp [Z5.C]
    have hqC : (⟨q, 0, 0, 0⟩ : Z5 (ZMod r)) = Z5.C q := rfl
    rw [hsplit, hqC]
    ext <;> simp [sub_eq_add_neg, Z5.C, wRawZ, t] <;> ring
  have hdet_scale : ∀ (p1 p2 p3 q1 q2 q3 vr1 vr2 vr3 : ZMod r),
      det3 (d⁻¹ * p1) (d⁻¹ * p2) (d⁻¹ * p3) q1 q2 q3
        (-q * (d⁻¹ * p1) + d⁻¹ * vr1) (-q * (d⁻¹ * p2) + d⁻¹ * vr2)
        (-q * (d⁻¹ * p3) + d⁻¹ * vr3) =
      (d⁻¹) ^ 2 * det3 p1 p2 p3 q1 q2 q3 vr1 vr2 vr3 := by
    intros; unfold det3; ring
  have hd_inv2_ne : (d⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hd_ne)
  rw [hv_eq, hw_eq]
  have hW_c : ∀ x : Z5 (ZMod r), (Z5.C d⁻¹ * x).c0 = d⁻¹ * x.c0 ∧
      (Z5.C d⁻¹ * x).c1 = d⁻¹ * x.c1 ∧ (Z5.C d⁻¹ * x).c2 = d⁻¹ * x.c2 ∧
      (Z5.C d⁻¹ * x).c3 = d⁻¹ * x.c3 := fun x => by simp [Z5.C]
  have hV_c : ∀ (w vr : Z5 (ZMod r)),
      (-Z5.C q * (Z5.C d⁻¹ * w) + Z5.C d⁻¹ * vr).c0 = -q * (d⁻¹ * w.c0) + d⁻¹ * vr.c0 ∧
      (-Z5.C q * (Z5.C d⁻¹ * w) + Z5.C d⁻¹ * vr).c1 = -q * (d⁻¹ * w.c1) + d⁻¹ * vr.c1 ∧
      (-Z5.C q * (Z5.C d⁻¹ * w) + Z5.C d⁻¹ * vr).c2 = -q * (d⁻¹ * w.c2) + d⁻¹ * vr.c2 ∧
      (-Z5.C q * (Z5.C d⁻¹ * w) + Z5.C d⁻¹ * vr).c3 = -q * (d⁻¹ * w.c3) + d⁻¹ * vr.c3 :=
    fun w vr => by simp [Z5.C]
  obtain ⟨wc0, wc1, wc2, wc3⟩ := hW_c (wRawZ r t₀)
  obtain ⟨vc0, vc1, vc2, vc3⟩ := hV_c (wRawZ r t₀) (vRawZ r t₀)
  unfold Indep3 at hind ⊢
  rw [wc0, wc1, wc2, wc3, vc0, vc1, vc2, vc3, hdet_scale, hdet_scale, hdet_scale, hdet_scale]
  rcases hind with h | h | h | h
  · exact Or.inl (mul_ne_zero hd_inv2_ne h)
  · exact Or.inr (Or.inl (mul_ne_zero hd_inv2_ne h))
  · exact Or.inr (Or.inr (Or.inl (mul_ne_zero hd_inv2_ne h)))
  · exact Or.inr (Or.inr (Or.inr (mul_ne_zero hd_inv2_ne h)))

/-! ### 2D Kronecker + Montgomery batch inversion + Bluestein checker for `(C1)` -/

/-- Triangular number `n * (n + 1) / 2`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private theorem two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  apply Nat.mul_left_cancel two_pos
  rw [mul_add, two_mul_tri, two_mul_tri]
  ring

private theorem tri_bluestein {N i a : ℕ} (hi : i ≤ N) :
    tri (N + a - i) + i * a = tri (N - i) + (tri a + N * a) := by
  apply Nat.mul_left_cancel two_pos
  simp only [mul_add, two_mul_tri]
  set e := N - i
  have hei : N + a - i = e + a := by omega
  have heN : e + i = N := by omega
  rw [hei, ← heN]
  ring

def buildFactsRev (r : ℕ) : ℕ → ℕ → ℕ → List ℕ → (ℕ × List ℕ) :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → (ℕ × List ℕ))
    (fun _ cur acc => (cur, acc))
    (fun _ go k cur acc =>
      strictNat ((cur * k) % r) fun cur' =>
      strictNat (k + 1) fun kp1 =>
      go kp1 cur' (cur :: acc))

theorem buildFactsRev_zero (r k cur : ℕ) (acc : List ℕ) :
    buildFactsRev r 0 k cur acc = (cur, acc) := rfl

theorem buildFactsRev_succ (r m k cur : ℕ) (acc : List ℕ) :
    buildFactsRev r (m + 1) k cur acc =
      buildFactsRev r m (k + 1) ((cur * k) % r) (cur :: acc) := rfl

private theorem buildFactsRev_spec (r : ℕ) :
    ∀ (m k : ℕ), 1 ≤ k →
      buildFactsRev r m k ((k - 1).factorial % r)
        ((List.range (k - 1)).reverse.map (fun t => t.factorial % r)) =
      ((k + m - 1).factorial % r,
        (List.range (k + m - 1)).reverse.map (fun t => t.factorial % r))
  | 0, k, _ => by
    rw [buildFactsRev_zero, Nat.add_zero]
  | m + 1, k, hk => by
    rw [buildFactsRev_succ]
    have hcur : (((k - 1).factorial % r) * k) % r = k.factorial % r := by
      have hk_eq : k * (k - 1).factorial = k.factorial := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        rw [show (k - 1) + 1 = k by omega]
      rw [Nat.mod_mul_mod, mul_comm, hk_eq]
    have hacc : ((k - 1).factorial % r) ::
        (List.range (k - 1)).reverse.map (fun t => t.factorial % r) =
        (List.range k).reverse.map (fun t => t.factorial % r) := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, List.range_succ, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons]
    rw [hcur, hacc]
    have ih := buildFactsRev_spec r m (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    rw [ih, show k + 1 + m - 1 = k + (m + 1) - 1 by omega]

def buildUsC1 (r g e5 s1 s2 s3 s4 : ℕ) (factsRev : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ)
    (fun _ _ _ _ acc => 0 :: acc)
    (fun prevFact _ go i invFact gTri stepG acc =>
      strictNat ((invFact * prevFact) % r) fun invI =>
      strictNat ((invFact * i) % r) fun invFact' =>
      let ci := if i % 2 == 1 then invI else r - invI
      strictNat ((ci * gTri) % r) fun uVal =>
      let e := (e5 * (r - i)) % 5
      let shift := if e == 0 then 1 else if e == 1 then s1 else if e == 2 then s2 else if e == 3 then s3 else s4
      strictNat (uVal * shift) fun Ui =>
      strictNat ((gTri * stepG) % r) fun gTri' =>
      strictNat ((stepG * g) % r) fun stepG' =>
      strictNat (i - 1) fun im1 =>
      go im1 invFact' gTri' stepG' (Ui :: acc))
    factsRev

private def cModNat (r i : ℕ) : ℕ :=
  if i % 2 == 1 then (((i : ℕ) : ZMod r)⁻¹).val else r - (((i : ℕ) : ZMod r)⁻¹).val

private theorem cModNat_cast_zmod {r i : ℕ} [NeZero r] (hi1 : 1 ≤ i) :
    ((cModNat r i : ℕ) : ZMod r) = (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ := by
  unfold cModNat
  by_cases hodd : i % 2 = 1
  · simp only [beq_iff_eq.mpr hodd, ↓reduceIte, ZMod.natCast_zmod_val]
    have heven : Even (i - 1) := Nat.even_iff.mpr (by omega)
    rw [heven.neg_one_pow, one_mul]
  · simp only [beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]
    have hlt : (((i : ℕ) : ZMod r)⁻¹).val < r := ZMod.val_lt _
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    have hodd_sub : Odd (i - 1) := Nat.odd_iff.mpr (by omega)
    rw [hodd_sub.neg_one_pow, neg_one_mul]

private def uSubC1 (r g i e : ℕ) : ℕ :=
  if i = 0 then 0
  else if (e5Of r * (r - i)) % 5 = e then
    (cModNat r i * (((g : ZMod r) ^ tri (r - 1 - i)).val)) % r
  else 0

private theorem uSubC1_lt {r g i e : ℕ} (hr : 0 < r) : uSubC1 r g i e < r := by
  unfold uSubC1
  split_ifs
  · exact hr
  · exact Nat.mod_lt _ hr
  · exact hr

private def uTermC1 (r g i : ℕ) : ℕ :=
  polyEvalNat (2 ^ 40)
    [uSubC1 r g i 0, uSubC1 r g i 1, uSubC1 r g i 2, uSubC1 r g i 3, uSubC1 r g i 4]

private theorem uTermC1_zero (r g : ℕ) : uTermC1 r g 0 = 0 := rfl

private theorem uTermC1_le {r g i : ℕ} (hr : 0 < r) :
    uTermC1 r g i ≤ r * (2 ^ 40) ^ 4 := by
  by_cases hi0 : i = 0
  · subst hi0; rw [uTermC1_zero]; exact Nat.zero_le _
  · have huVal : (cModNat r i * (((g : ZMod r) ^ tri (r - 1 - i)).val)) % r ≤ r :=
      (Nat.mod_lt _ hr).le
    have he_lt : (e5Of r * (r - i)) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    unfold uTermC1 uSubC1
    simp only [hi0, ↓reduceIte]
    set e := (e5Of r * (r - i)) % 5
    interval_cases e <;> simp [polyEvalNat] <;> omega

private theorem buildUsC1_spec {r g : ℕ} [hr : Fact r.Prime] :
    ∀ (m : ℕ), m ≤ r - 1 → ∀ (invFact gTri stepG : ℕ) (acc : List ℕ),
      (invFact : ZMod r) * (m.factorial : ZMod r) = 1 →
      gTri = ((g : ZMod r) ^ tri (r - 1 - m)).val →
      stepG = ((g : ZMod r) ^ (r - m)).val →
      acc = (List.range (r - 1 - m)).map (fun t => uTermC1 r g (m + 1 + t)) →
      let s1 := 2 ^ 40
      buildUsC1 r g (e5Of r) s1 (s1 * s1) (s1 * s1 * s1) ((s1 * s1) * (s1 * s1))
        ((List.range m).reverse.map (fun t => t.factorial % r))
        m invFact gTri stepG acc =
        (List.range r).map (uTermC1 r g)
  | 0, _, _, _, _, acc, _, _, _, hacc => by
    dsimp only
    change 0 :: acc = (List.range r).map (uTermC1 r g)
    rw [hacc, Nat.sub_zero]
    have hcons := map_cons_range_shift (uTermC1 r g) 0 (r - 1)
    rw [uTermC1_zero, show (r - 1) + 1 = r by have := hr.out.pos; omega] at hcons
    simpa only [zero_add] using hcons
  | m + 1, hm, invFact, gTri, stepG, acc, hinvF, hgTri, hstepG, hacc => by
    have hlist : (List.range (m + 1)).reverse.map (fun t => t.factorial % r) =
        (m.factorial % r) :: (List.range m).reverse.map (fun t => t.factorial % r) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
    dsimp only
    rw [hlist]
    set s1 := 2 ^ 40
    set prevFact := m.factorial % r
    set invI := (invFact * prevFact) % r
    set invFact' := (invFact * (m + 1)) % r
    set ci := if (m + 1) % 2 == 1 then invI else r - invI
    set uVal := (ci * gTri) % r
    set e := (e5Of r * (r - (m + 1))) % 5
    set shift := if e == 0 then 1 else if e == 1 then s1 else if e == 2 then s1 * s1
      else if e == 3 then s1 * s1 * s1 else (s1 * s1) * (s1 * s1)
    set Ui := uVal * shift
    set gTri' := (gTri * stepG) % r
    set stepG' := (stepG * g) % r
    change buildUsC1 r g (e5Of r) s1 (s1 * s1) (s1 * s1 * s1) ((s1 * s1) * (s1 * s1))
        ((List.range m).reverse.map (fun t => t.factorial % r))
        m invFact' gTri' stepG' (Ui :: acc) = _
    have hm1_ne : (((m + 1 : ℕ) : ZMod r)) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (Nat.succ_pos m) ((ZMod.natCast_eq_zero_iff (m + 1) r).mp h0)
      omega
    have hinvI_eq : invI = (((m + 1 : ℕ) : ZMod r)⁻¹).val := by
      have hmul1 : (invI : ZMod r) * ((m + 1 : ℕ) : ZMod r) = 1 := by
        simp only [invI, prevFact, ZMod.natCast_mod, Nat.cast_mul]
        calc (invFact : ZMod r) * (m.factorial : ZMod r) * ((m + 1 : ℕ) : ZMod r)
            = (invFact : ZMod r) * (((m + 1 : ℕ) * m.factorial : ℕ) : ZMod r) := by push_cast; ring
          _ = 1 := by rw [← Nat.factorial_succ, hinvF]
      have hz : (invI : ZMod r) = ((m + 1 : ℕ) : ZMod r)⁻¹ := by
        calc (invI : ZMod r) = (invI : ZMod r) * (((m + 1 : ℕ) : ZMod r) * ((m + 1 : ℕ) : ZMod r)⁻¹) := by
              rw [mul_inv_cancel₀ hm1_ne, mul_one]
          _ = ((m + 1 : ℕ) : ZMod r)⁻¹ := by rw [← mul_assoc, hmul1, one_mul]
      have hlt : invI < r := Nat.mod_lt _ hr.out.pos
      rw [← hz, ZMod.val_cast_of_lt hlt]
    have hci_eq : ci = cModNat r (m + 1) := by simp [ci, cModNat, hinvI_eq]
    have hUi_eq : Ui = uTermC1 r g (m + 1) := by
      dsimp only [Ui, shift, uVal]
      rw [hci_eq, hgTri]
      unfold uTermC1 uSubC1
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have he_lt : e < 5 := Nat.mod_lt _ (by norm_num)
      change _ = polyEvalNat s1 [if e = 0 then _ else 0, if e = 1 then _ else 0,
        if e = 2 then _ else 0, if e = 3 then _ else 0, if e = 4 then _ else 0]
      interval_cases e <;> simp [polyEvalNat] <;> ring
    have hinvF' : (invFact' : ZMod r) * (m.factorial : ZMod r) = 1 := by
      simp only [invFact', ZMod.natCast_mod, Nat.cast_mul]
      calc (invFact : ZMod r) * ((m + 1 : ℕ) : ZMod r) * (m.factorial : ZMod r)
          = (invFact : ZMod r) * (((m + 1) * m.factorial : ℕ) : ZMod r) := by push_cast; ring
        _ = 1 := by rw [← Nat.factorial_succ, hinvF]
    have hgTri' : gTri' = ((g : ZMod r) ^ tri (r - 1 - m)).val := by
      have hexp : tri (r - 1 - (m + 1)) + (r - (m + 1)) = tri (r - 1 - m) := by
        have h1 : r - 1 - m = (r - 1 - (m + 1)) + 1 := by omega
        have h2 : r - (m + 1) = (r - 1 - (m + 1)) + 1 := by omega
        rw [h1, h2, tri_succ]
      rw [ ← hexp, pow_add, ZMod.val_mul, ← hgTri, ← hstepG]
    have hstepG' : stepG' = ((g : ZMod r) ^ (r - m)).val := by
      have hexp : (r - (m + 1)) + 1 = r - m := by omega
      have hv : ((stepG * g : ℕ) : ZMod r) = (g : ZMod r) ^ (r - m) := by
        rw [Nat.cast_mul, hstepG, ZMod.natCast_zmod_val, ← pow_succ, hexp]
      dsimp only [stepG']
      rw [← ZMod.val_natCast]
      exact congrArg ZMod.val hv
    have hacc' : Ui :: acc =
        (List.range (r - 1 - m)).map (fun t => uTermC1 r g (m + 1 + t)) := by
      rw [hUi_eq, hacc, show r - 1 - m = (r - 1 - (m + 1)) + 1 by omega]
      exact map_cons_range_shift (uTermC1 r g) (m + 1) (r - 1 - (m + 1))
    exact buildUsC1_spec m (by omega) invFact' gTri' stepG' (Ui :: acc) hinvF' hgTri' hstepG' hacc'

def buildVsDownC1 (r ginv : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun _ _ acc => acc)
    (fun _ go cur stepG acc =>
      strictNat ((cur * stepG) % r) fun cur' =>
      strictNat ((stepG * ginv) % r) fun stepG' =>
      go cur' stepG' (cur :: acc))

theorem buildVsDownC1_zero (r ginv cur stepG : ℕ) (acc : List ℕ) :
    buildVsDownC1 r ginv 0 cur stepG acc = acc := rfl

theorem buildVsDownC1_succ (r ginv m cur stepG : ℕ) (acc : List ℕ) :
    buildVsDownC1 r ginv (m + 1) cur stepG acc =
      buildVsDownC1 r ginv m ((cur * stepG) % r) ((stepG * ginv) % r) (cur :: acc) := rfl

private def vTermC1 (r ginv d : ℕ) : ℕ :=
  ((ginv : ZMod r) ^ tri d).val

private theorem buildVsDownC1_spec {r g ginv : ℕ} [Fact r.Prime]
    (hginv : (g : ZMod r) * (ginv : ZMod r) = 1) (L : ℕ) :
    ∀ (m : ℕ), m ≤ L → ∀ (cur stepG : ℕ) (acc : List ℕ),
      (1 ≤ m → cur = vTermC1 r ginv (m - 1)) →
      (1 ≤ m → (stepG : ZMod r) = (g : ZMod r) ^ (m - 1)) →
      acc = (List.range (L - m)).map (fun t => vTermC1 r ginv (m + t)) →
      buildVsDownC1 r ginv m cur stepG acc = (List.range L).map (vTermC1 r ginv)
  | 0, _, _, _, acc, _, _, hacc => by rw [buildVsDownC1_zero, hacc]; simp
  | m + 1, hm, cur, stepG, acc, hcur_prev, hstep_prev, hacc => by
    rw [buildVsDownC1_succ]
    have hcur : cur = vTermC1 r ginv m := by simpa using hcur_prev (by omega)
    have hst : (stepG : ZMod r) = (g : ZMod r) ^ m := by simpa using hstep_prev (by omega)
    have hcur' : 1 ≤ m → (cur * stepG) % r = vTermC1 r ginv (m - 1) := by
      intro hm1
      have hexp : tri (m - 1) + m = tri m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, tri_succ]
        omega
      have h1 : (ginv : ZMod r) ^ tri m * (g : ZMod r) ^ m = (ginv : ZMod r) ^ tri (m - 1) := by
        rw [← hexp, pow_add, mul_assoc, ← mul_pow, mul_comm (ginv : ZMod r), hginv, one_pow, mul_one]
      have hv : ((cur * stepG : ℕ) : ZMod r) = (ginv : ZMod r) ^ tri (m - 1) := by
        rw [Nat.cast_mul, hcur, vTermC1, ZMod.natCast_zmod_val, hst, h1]
      rw [← ZMod.val_natCast, vTermC1]
      exact congrArg ZMod.val hv
    have hstep' : 1 ≤ m → (((stepG * ginv) % r : ℕ) : ZMod r) = (g : ZMod r) ^ (m - 1) := by
      intro hm1
      rw [ZMod.natCast_mod, Nat.cast_mul, hst]
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_assoc, hginv, mul_one]
    have hacc' : cur :: acc = (List.range (L - m)).map (fun t => vTermC1 r ginv (m + t)) := by
      rw [hcur, hacc, show L - m = (L - (m + 1)) + 1 by omega]
      exact map_cons_range_shift (vTermC1 r ginv) m (L - (m + 1))
    exact buildVsDownC1_spec hginv L m (by omega) _ _ _ hcur' hstep' hacc'

/-- Product of a 5-element `polyEvalNat B` evaluation by a scalar `v`. -/
private theorem polyEvalNat_five_mul (B a0 a1 a2 a3 a4 v : ℕ) :
    polyEvalNat B [a0, a1, a2, a3, a4] * v =
      polyEvalNat B [a0 * v, a1 * v, a2 * v, a3 * v, a4 * v] := by
  simp only [polyEvalNat]
  ring

/-- Sum of 5-element `polyEvalNat Binner` evaluations over a finset. -/
private theorem sum_polyEvalNat_five {ι : Type*} (B : ℕ) (s : Finset ι)
    (f0 f1 f2 f3 f4 : ι → ℕ) :
    ∑ i ∈ s, polyEvalNat B [f0 i, f1 i, f2 i, f3 i, f4 i] =
      polyEvalNat B [∑ i ∈ s, f0 i, ∑ i ∈ s, f1 i, ∑ i ∈ s, f2 i, ∑ i ∈ s, f3 i, ∑ i ∈ s, f4 i] := by
  simp only [polyEvalNat, mul_zero, add_zero, sum_add_distrib, ← mul_sum]

/-- Check a single unpacked `200`-bit limb at `t0 = g ^ a % r` when `r ∤ t0 ^ 5 + 1`. -/
def checkOneLimbC1 (r Binner : ℕ) (u : Z5Nat) (limb t0 t2 t3 t4 gScale : ℕ) : Bool :=
  strictNat (limb / Binner) fun q1 =>
  strictNat (q1 / Binner) fun q2 =>
  strictNat (q2 / Binner) fun q3 =>
  strictNat ((gScale * ((limb % Binner) % r)) % r) fun h0 =>
  strictNat ((gScale * ((q1 % Binner) % r)) % r) fun h1 =>
  strictNat ((gScale * ((q2 % Binner) % r)) % r) fun h2 =>
  strictNat ((gScale * ((q3 % Binner) % r)) % r) fun h3 =>
  strictNat ((gScale * (((q3 / Binner) % Binner) % r)) % r) fun h4 =>
  let Hvec : Z5Nat := ⟨(h0 + r - h4) % r, (h1 + r - h4) % r, (h2 + r - h4) % r, (h3 + r - h4) % r⟩
  let adjZ : Z5Nat := ⟨(t4 + r - 1) % r, (2 * r - t3 - 1) % r, (t2 + r - 1) % r, (2 * r - t0 - 1) % r⟩
  strictZ5 (z5MulMod r adjZ Hvec) fun prod =>
  let Hsum := (h0 + h1 + h2 + h3 + h4) % r
  let adj1 := (t4 + t2 + 1 + 2 * r - t3 - t0) % r
  strictNat ((prod.c0 + r - (adj1 * Hsum) % r) % r) fun vc0 =>
  let Vraw : Z5Nat := ⟨vc0, prod.c1, prod.c2, prod.c3⟩
  strictNat ((2 + t2 + 2 * r - t0 - t3) % r) fun wc0 =>
  strictNat ((1 + t3) % r) fun wc1 =>
  strictNat ((1 + r - t2) % r) fun wc2 =>
  strictNat ((1 + t0) % r) fun wc3 =>
  fastIndep3 r ⟨wc0, wc1, wc2, wc3⟩ u Vraw

/-- Check all `r - 1` unpacked `200`-bit limbs (`a = 0 .. r - 2`, `t0 = g ^ a % r`). -/
def checkLimbsC1 (r g Binner : ℕ) (u : Z5Nat) (limbs : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => true)
    (fun limb _ go t0 gScale stepScale =>
      strictNat ((t0 * t0) % r) fun t2 =>
      strictNat ((t2 * t0) % r) fun t3 =>
      strictNat ((t2 * t2) % r) fun t4 =>
      strictNat ((t0 * g) % r) fun t0' =>
      strictNat ((gScale * stepScale) % r) fun gScale' =>
      strictNat ((stepScale * g) % r) fun stepScale' =>
      if ((t4 * t0) % r + 1) % r == 0 then
        go t0' gScale' stepScale'
      else if checkOneLimbC1 r Binner u limb t0 t2 t3 t4 gScale then
        go t0' gScale' stepScale'
      else false)
    limbs

theorem checkLimbsC1_cons (r g Binner : ℕ) (u : Z5Nat) (limb : ℕ) (limbs : List ℕ)
    (t0 gScale stepScale : ℕ) :
    checkLimbsC1 r g Binner u (limb :: limbs) t0 gScale stepScale =
      let t2 := (t0 * t0) % r
      let t3 := (t2 * t0) % r
      let t4 := (t2 * t2) % r
      let t0' := (t0 * g) % r
      let gScale' := (gScale * stepScale) % r
      let stepScale' := (stepScale * g) % r
      if ((t4 * t0) % r + 1) % r == 0 then
        checkLimbsC1 r g Binner u limbs t0' gScale' stepScale'
      else if checkOneLimbC1 r Binner u limb t0 t2 t3 t4 gScale then
        checkLimbsC1 r g Binner u limbs t0' gScale' stepScale'
      else false := rfl

private theorem z5_finset_sum {R : Type*} [CommRing R] (s : Finset ℕ)
    (A0 A1 A2 A3 : ℕ → R) :
    (∑ i ∈ s, (⟨A0 i, A1 i, A2 i, A3 i⟩ : Z5 R)) =
      ⟨∑ i ∈ s, A0 i, ∑ i ∈ s, A1 i, ∑ i ∈ s, A2 i, ∑ i ∈ s, A3 i⟩ := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s' ha ih =>
    rw [sum_insert ha, ih]
    ext <;> simp [sum_insert ha]

private theorem sum_zeta_pow_five {R : Type*} [CommRing R] (s : Finset ℕ)
    (F : ℕ → R) (eOf : ℕ → ℕ) (he : ∀ i ∈ s, eOf i < 5) :
    ((∑ i ∈ s, Z5.C (F i) * (Z5.zeta : Z5 R) ^ eOf i) =
      ⟨(∑ i ∈ s, if eOf i = 0 then F i else 0) - (∑ i ∈ s, if eOf i = 4 then F i else 0),
       (∑ i ∈ s, if eOf i = 1 then F i else 0) - (∑ i ∈ s, if eOf i = 4 then F i else 0),
       (∑ i ∈ s, if eOf i = 2 then F i else 0) - (∑ i ∈ s, if eOf i = 4 then F i else 0),
       (∑ i ∈ s, if eOf i = 3 then F i else 0) - (∑ i ∈ s, if eOf i = 4 then F i else 0)⟩) ∧
    ((∑ i ∈ s, F i) =
      (∑ i ∈ s, if eOf i = 0 then F i else 0) +
      (∑ i ∈ s, if eOf i = 1 then F i else 0) +
      (∑ i ∈ s, if eOf i = 2 then F i else 0) +
      (∑ i ∈ s, if eOf i = 3 then F i else 0) +
      (∑ i ∈ s, if eOf i = 4 then F i else 0)) := by
  have h1 : ∀ i ∈ s, Z5.C (F i) * (Z5.zeta : Z5 R) ^ eOf i =
      ⟨(if eOf i = 0 then F i else 0) - (if eOf i = 4 then F i else 0),
       (if eOf i = 1 then F i else 0) - (if eOf i = 4 then F i else 0),
       (if eOf i = 2 then F i else 0) - (if eOf i = 4 then F i else 0),
       (if eOf i = 3 then F i else 0) - (if eOf i = 4 then F i else 0)⟩ := by
    intro i hi
    have hlt := he i hi
    set e := eOf i
    interval_cases e <;> ext <;> simp [Z5.C, Z5.zeta, pow_succ]
  have h2 : ∀ i ∈ s, F i =
      (if eOf i = 0 then F i else 0) + (if eOf i = 1 then F i else 0) +
      (if eOf i = 2 then F i else 0) + (if eOf i = 3 then F i else 0) +
      (if eOf i = 4 then F i else 0) := by
    intro i hi
    have hlt := he i hi
    set e := eOf i
    interval_cases e <;> simp
  constructor
  · rw [sum_congr rfl h1, z5_finset_sum]
    simp only [sum_sub_distrib]
  · conv_lhs => rw [sum_congr rfl h2]
    simp only [sum_add_distrib]

private theorem checkOneLimbC1_eq (r Binner : ℕ) (u : Z5Nat) (limb t0 t2 t3 t4 gScale : ℕ) :
    checkOneLimbC1 r Binner u limb t0 t2 t3 t4 gScale =
      let q1 := limb / Binner
      let q2 := q1 / Binner
      let q3 := q2 / Binner
      let h0 := (gScale * ((limb % Binner) % r)) % r
      let h1 := (gScale * ((q1 % Binner) % r)) % r
      let h2 := (gScale * ((q2 % Binner) % r)) % r
      let h3 := (gScale * ((q3 % Binner) % r)) % r
      let h4 := (gScale * (((q3 / Binner) % Binner) % r)) % r
      let Hvec : Z5Nat := ⟨(h0 + r - h4) % r, (h1 + r - h4) % r, (h2 + r - h4) % r, (h3 + r - h4) % r⟩
      let adjZ : Z5Nat := ⟨(t4 + r - 1) % r, (2 * r - t3 - 1) % r, (t2 + r - 1) % r, (2 * r - t0 - 1) % r⟩
      let prod := z5MulMod r adjZ Hvec
      let Hsum := (h0 + h1 + h2 + h3 + h4) % r
      let adj1 := (t4 + t2 + 1 + 2 * r - t3 - t0) % r
      let vc0 := (prod.c0 + r - (adj1 * Hsum) % r) % r
      let Vraw : Z5Nat := ⟨vc0, prod.c1, prod.c2, prod.c3⟩
      let wc0 := (2 + t2 + 2 * r - t0 - t3) % r
      let wc1 := (1 + t3) % r
      let wc2 := (1 + r - t2) % r
      let wc3 := (1 + t0) % r
      fastIndep3 r ⟨wc0, wc1, wc2, wc3⟩ u Vraw := by
  unfold checkOneLimbC1
  simp only [strictNat_eq, strictZ5_eq]

private theorem checkOneLimbC1_spec {r g Binner : ℕ} [hr : Fact r.Prime] (hr5 : ¬5 ∣ r)
    (hg0 : (g : ZMod r) ≠ 0) {u : Z5Nat} (hu : toZ5 r u = unitU r)
    {a limb t0 gScale : ℕ} (_ha_lt : a < r - 1)
    (ht0 : t0 = ((g : ZMod r) ^ a).val)
    (hgS : (gScale : ZMod r) = (g : ZMod r) ^ (tri a + (r - 1) * a))
    (hLimb_a : ∀ e < 5,
      ((((limb / Binner ^ e) % Binner : ℕ) : ZMod r)) *
        (g : ZMod r) ^ (tri a + (r - 1) * a) =
      ∑ i ∈ Icc 1 (r - 1),
        if (e5Of r * (r - i)) % 5 = e then
          (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * (((g : ZMod r) ^ a).val : ZMod r) ^ i
        else 0)
    (hndvd : ¬r ∣ t0 ^ 5 + 1)
    (hind_bool : checkOneLimbC1 r Binner u limb t0 ((t0 * t0) % r)
      (((t0 * t0) % r * t0) % r) (((t0 * t0) % r * ((t0 * t0) % r)) % r) gScale = true) :
    ClassOK r t0 := by
  have hr_pos : 0 < r := hr.out.pos
  have : NeZero r := ⟨hr.out.ne_zero⟩
  set t2 := (t0 * t0) % r
  set t3 := (t2 * t0) % r
  set t4 := (t2 * t2) % r
  have ht0_lt : t0 < r := by rw [ht0]; exact ZMod.val_lt _
  have ht2_lt : t2 < r := Nat.mod_lt _ hr_pos
  have ht3_lt : t3 < r := Nat.mod_lt _ hr_pos
  have ht0_ne : t0 ≠ 0 := by
    intro h0
    rw [h0] at ht0
    exact pow_ne_zero a hg0 ((ZMod.val_eq_zero _).mp ht0.symm)
  set tZ : ZMod r := (t0 : ZMod r)
  have ht2Z : (t2 : ZMod r) = tZ ^ 2 := by simp [t2, tZ, ZMod.natCast_mod, sq]
  have ht3Z : (t3 : ZMod r) = tZ ^ 3 := by simp [t3, tZ, ZMod.natCast_mod, ht2Z, pow_succ]
  have ht4Z : (t4 : ZMod r) = tZ ^ 4 := by simp [t4, tZ, ZMod.natCast_mod, ht2Z]; ring
  set q1 := limb / Binner
  set q2 := q1 / Binner
  set q3 := q2 / Binner
  set h0 := (gScale * ((limb % Binner) % r)) % r
  set h1 := (gScale * ((q1 % Binner) % r)) % r
  set h2 := (gScale * ((q2 % Binner) % r)) % r
  set h3 := (gScale * ((q3 % Binner) % r)) % r
  set h4 := (gScale * (((q3 / Binner) % Binner) % r)) % r
  set Hvec : Z5Nat := ⟨(h0 + r - h4) % r, (h1 + r - h4) % r, (h2 + r - h4) % r, (h3 + r - h4) % r⟩
  set adjZ : Z5Nat := ⟨(t4 + r - 1) % r, (2 * r - t3 - 1) % r, (t2 + r - 1) % r, (2 * r - t0 - 1) % r⟩
  set prod := z5MulMod r adjZ Hvec
  set Hsum := (h0 + h1 + h2 + h3 + h4) % r
  set adj1 := (t4 + t2 + 1 + 2 * r - t3 - t0) % r
  set vc0 := (prod.c0 + r - (adj1 * Hsum) % r) % r
  set Vraw : Z5Nat := ⟨vc0, prod.c1, prod.c2, prod.c3⟩
  set wc0 := (2 + t2 + 2 * r - t0 - t3) % r
  set wc1 := (1 + t3) % r
  set wc2 := (1 + r - t2) % r
  set wc3 := (1 + t0) % r
  have hind_fast : fastIndep3 r ⟨wc0, wc1, wc2, wc3⟩ u Vraw = true := by
    rwa [checkOneLimbC1_eq] at hind_bool
  have hq0_eq : limb % Binner = (limb / Binner ^ 0) % Binner := by simp
  have hq1_eq : q1 % Binner = (limb / Binner ^ 1) % Binner := by simp [q1]
  have hq2_eq : q2 % Binner = (limb / Binner ^ 2) % Binner := by
    simp [q2, q1, Nat.div_div_eq_div_mul, sq]
  have hq3_eq : q3 % Binner = (limb / Binner ^ 3) % Binner := by
    have h3_eq : Binner * (Binner * Binner) = Binner ^ 3 := by ring
    simp [q3, q2, q1, Nat.div_div_eq_div_mul, h3_eq]
  have hq4_eq : (q3 / Binner) % Binner = (limb / Binner ^ 4) % Binner := by
    have h4_eq : Binner * (Binner * Binner) * Binner = Binner ^ 4 := by ring
    simp [q3, q2, q1, Nat.div_div_eq_div_mul, h4_eq]
  set He : ℕ → ZMod r := fun e =>
    ∑ i ∈ Icc 1 (r - 1),
      if (e5Of r * (r - i)) % 5 = e then
        (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * tZ ^ i
      else 0
  have hh0 : (h0 : ZMod r) = He 0 := by
    simp only [h0, hq0_eq, ZMod.natCast_mod, Nat.cast_mul, hgS, mul_comm ((g : ZMod r) ^ _)]
    simpa [He, tZ, ht0] using hLimb_a 0 (by norm_num)
  have hh1 : (h1 : ZMod r) = He 1 := by
    simp only [h1, hq1_eq, ZMod.natCast_mod, Nat.cast_mul, hgS, mul_comm ((g : ZMod r) ^ _)]
    simpa [He, tZ, ht0] using hLimb_a 1 (by norm_num)
  have hh2 : (h2 : ZMod r) = He 2 := by
    simp only [h2, hq2_eq, ZMod.natCast_mod, Nat.cast_mul, hgS, mul_comm ((g : ZMod r) ^ _)]
    simpa [He, tZ, ht0] using hLimb_a 2 (by norm_num)
  have hh3 : (h3 : ZMod r) = He 3 := by
    simp only [h3, hq3_eq, ZMod.natCast_mod, Nat.cast_mul, hgS, mul_comm ((g : ZMod r) ^ _)]
    simpa [He, tZ, ht0] using hLimb_a 3 (by norm_num)
  have hh4 : (h4 : ZMod r) = He 4 := by
    simp only [h4, hq4_eq, ZMod.natCast_mod, Nat.cast_mul, hgS, mul_comm ((g : ZMod r) ^ _)]
    simpa [He, tZ, ht0] using hLimb_a 4 (by norm_num)
  have hh4_lt : h4 < r := Nat.mod_lt _ hr_pos
  obtain ⟨hHvec_sum, hHsum_eq⟩ := sum_zeta_pow_five (Icc 1 (r - 1))
    (fun i => (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * tZ ^ i)
    (fun i => (e5Of r * (r - i)) % 5)
    (fun _ _ => Nat.mod_lt _ (by norm_num))
  have hHvec_z : toZ5 r Hvec = ∑ i ∈ Icc 1 (r - 1),
      Z5.C ((-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * tZ ^ i) *
        (Z5.zeta : Z5 (ZMod r)) ^ ((e5Of r * (r - i)) % 5) := by
    rw [hHvec_sum]
    have hsub : ∀ x : ℕ, (((x + r - h4) % r : ℕ) : ZMod r) = (x : ZMod r) - (h4 : ZMod r) := by
      intro x
      rw [ZMod.natCast_mod, Nat.add_sub_assoc hh4_lt.le x, Nat.cast_add,
        Nat.cast_sub hh4_lt.le, ZMod.natCast_self, zero_sub, sub_eq_add_neg]
    ext <;> simp only [toZ5, Hvec, hsub, hh0, hh1, hh2, hh3, hh4, He]
  have hadjZ_z : toZ5 r adjZ = ⟨tZ ^ 4 - 1, -tZ ^ 3 - 1, tZ ^ 2 - 1, -tZ - 1⟩ := by
    have hr1 : 1 ≤ r := hr.out.one_lt.le
    have hs1 : ∀ x : ℕ, (((x + r - 1) % r : ℕ) : ZMod r) = (x : ZMod r) - 1 := fun x => by
      rw [ZMod.natCast_mod, Nat.add_sub_assoc hr1 x, Nat.cast_add, Nat.cast_sub hr1,
        ZMod.natCast_self, Nat.cast_one, zero_sub, sub_eq_add_neg]
    have hs2 : ∀ x : ℕ, x < r → (((2 * r - x - 1) % r : ℕ) : ZMod r) = -(x : ZMod r) - 1 := by
      intro x hx
      have hle : x + 1 ≤ 2 * r := by omega
      rw [ZMod.natCast_mod, Nat.sub_sub, Nat.cast_sub hle]
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_sub]
      ring
    ext <;> simp only [toZ5, adjZ, hs1, hs2 t3 ht3_lt, hs2 t0 ht0_lt, ht4Z, ht3Z, ht2Z, tZ]
  have hVraw_z : toZ5 r Vraw = vRawZ r t0 := by
    have hprod_z : toZ5 r prod = toZ5 r adjZ * toZ5 r Hvec := toZ5_z5MulMod hr_pos adjZ Hvec
    have hHsum_z : (Hsum : ZMod r) = HsumZ r t0 := by
      unfold HsumZ
      rw [show (t0 : ZMod r) = tZ from rfl, hHsum_eq]
      simp only [Hsum, ZMod.natCast_mod, Nat.cast_add, hh0, hh1, hh2, hh3, hh4, He]
    have hadj1_z : (adj1 : ZMod r) = tZ ^ 4 - tZ ^ 3 + tZ ^ 2 - tZ + 1 := by
      have hle : t3 + t0 ≤ 2 * r := by omega
      have heq : t4 + t2 + 1 + 2 * r - t3 - t0 = (t4 + t2 + 1) + (2 * r - (t3 + t0)) := by omega
      simp only [adj1, heq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle]
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_sub, ht4Z, ht3Z, ht2Z]
      ring
    have hvc0_z : (vc0 : ZMod r) =
        (toZ5 r prod).c0 - (adj1 : ZMod r) * (Hsum : ZMod r) := by
      have hlt_m : (adj1 * Hsum) % r < r := Nat.mod_lt _ hr_pos
      simp only [vc0, toZ5, ZMod.natCast_mod, Nat.add_sub_assoc hlt_m.le, Nat.cast_add,
        natCast_mod_sub hr_pos, Nat.cast_mul, sub_eq_add_neg]
    unfold vRawZ
    dsimp only
    rw [← hHvec_z, ← hadjZ_z, ← hprod_z, ← hHsum_z, ← hadj1_z]
    ext
    · simp [toZ5, Vraw, sub_eq_add_neg, hvc0_z]
    · simp [toZ5, Vraw, sub_eq_add_neg]
    · simp [toZ5, Vraw, sub_eq_add_neg]
    · simp [toZ5, Vraw, sub_eq_add_neg]
  have hWraw_z : toZ5 r ⟨wc0, wc1, wc2, wc3⟩ = wRawZ r t0 := by
    have hw0 : (wc0 : ZMod r) = 2 - tZ + tZ ^ 2 - tZ ^ 3 := by
      have hle : t0 + t3 ≤ 2 * r := by omega
      have heq : 2 + t2 + 2 * r - t0 - t3 = (2 + t2) + (2 * r - (t0 + t3)) := by omega
      simp only [wc0, heq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle]
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_sub, ht2Z, ht3Z]
      ring
    have hw2 : (wc2 : ZMod r) = 1 - tZ ^ 2 := by
      have heq : 1 + r - t2 = 1 + (r - t2) := Nat.add_sub_assoc ht2_lt.le 1
      simp only [wc2, heq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub ht2_lt.le,
        ZMod.natCast_self, zero_sub, ht2Z]
      ring
    ext
    · simp [toZ5, wRawZ, hw0, tZ]
    · simp [toZ5, wRawZ, wc1, ZMod.natCast_mod, ht3Z, tZ]
    · simp [toZ5, wRawZ, hw2, tZ]
    · simp [toZ5, wRawZ, wc3, ZMod.natCast_mod]
  have hindZ := indep3_of_fastIndep3 (r := r) hind_fast
  rw [hWraw_z, hu, hVraw_z] at hindZ
  exact classOK_of_indep3_raw hr5 ht0_ne hndvd hindZ

private theorem checkLimbsC1_spec {r g Binner : ℕ} [hr : Fact r.Prime] (hr5 : ¬5 ∣ r)
    (hg0 : (g : ZMod r) ≠ 0) {u : Z5Nat} (hu : toZ5 r u = unitU r) (fLimb : ℕ → ℕ)
    (hLimb : ∀ a < r - 1, ∀ e < 5,
      ((((fLimb a / Binner ^ e) % Binner : ℕ) : ZMod r)) *
        (g : ZMod r) ^ (tri a + (r - 1) * a) =
      ∑ i ∈ Icc 1 (r - 1),
        if (e5Of r * (r - i)) % 5 = e then
          (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * (((g : ZMod r) ^ a).val : ZMod r) ^ i
        else 0) :
    ∀ (k a : ℕ), a + k ≤ r - 1 →
      ∀ (t0 gScale stepScale : ℕ),
        t0 = ((g : ZMod r) ^ a).val →
        (gScale : ZMod r) = (g : ZMod r) ^ (tri a + (r - 1) * a) →
        (stepScale : ZMod r) = (g : ZMod r) ^ ((a + 1) + (r - 1)) →
        checkLimbsC1 r g Binner u ((List.range k).map (fun j => fLimb (a + j)))
          t0 gScale stepScale = true →
        ∀ j < k, ¬r ∣ (((g : ZMod r) ^ (a + j)).val) ^ 5 + 1 →
          ClassOK r (((g : ZMod r) ^ (a + j)).val)
  | 0, _, _, _, _, _, _, _, _, _, j, hj, _ => by omega
  | k + 1, a, hak, t0, gScale, stepScale, ht0, hgS, hstepS, hchk, j, hj, hndvd => by
    have : NeZero r := ⟨hr.out.ne_zero⟩
    rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map] at hchk
    have hmap_eq : List.map ((fun j => fLimb (a + j)) ∘ (· + 1)) (List.range k) =
        (List.range k).map (fun j => fLimb ((a + 1) + j)) := by
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]
      congr 1; omega
    rw [hmap_eq, checkLimbsC1_cons] at hchk
    set t2 := (t0 * t0) % r
    set t3 := (t2 * t0) % r
    set t4 := (t2 * t2) % r
    set t0' := (t0 * g) % r
    set gScale' := (gScale * stepScale) % r
    set stepScale' := (stepScale * g) % r
    have ht0' : t0' = ((g : ZMod r) ^ (a + 1)).val := by
      have hv : ((t0 * g : ℕ) : ZMod r) = (g : ZMod r) ^ (a + 1) := by
        rw [Nat.cast_mul, ht0, ZMod.natCast_zmod_val, pow_succ]
      dsimp only [t0']
      rw [← ZMod.val_natCast]
      exact congrArg ZMod.val hv
    have hgS' : (gScale' : ZMod r) = (g : ZMod r) ^ (tri (a + 1) + (r - 1) * (a + 1)) := by
      simp only [gScale', ZMod.natCast_mod, Nat.cast_mul, hgS, hstepS, ← pow_add]
      congr 1
      rw [tri_succ]
      ring
    have hstepS' : (stepScale' : ZMod r) = (g : ZMod r) ^ ((a + 1 + 1) + (r - 1)) := by
      simp only [stepScale', ZMod.natCast_mod, Nat.cast_mul, hstepS, ← pow_succ]
      congr 1; omega
    change (if (((t4 * t0) % r + 1) % r == 0) = true then
        checkLimbsC1 r g Binner u ((List.range k).map (fun j => fLimb ((a + 1) + j))) t0' gScale' stepScale'
      else if checkOneLimbC1 r Binner u (fLimb a) t0 t2 t3 t4 gScale = true then
        checkLimbsC1 r g Binner u ((List.range k).map (fun j => fLimb ((a + 1) + j))) t0' gScale' stepScale'
      else false) = true at hchk
    by_cases hdiv5 : (((t4 * t0) % r + 1) % r == 0) = true
    · simp only [hdiv5, ↓reduceIte] at hchk
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · exfalso
        apply hndvd
        rw [add_zero, ← ht0]
        have hz5 : (((t0 ^ 5 + 1 : ℕ) : ZMod r)) = 0 := by
          have hmod0 : ((t4 * t0) % r + 1) % r = 0 := beq_iff_eq.mp hdiv5
          have hz0 : ((((t4 * t0) % r + 1 : ℕ) : ZMod r)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ r).mpr (Nat.dvd_of_mod_eq_zero hmod0)
          simp only [t4, t2, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_one] at hz0 ⊢
          linear_combination hz0
        exact (ZMod.natCast_eq_zero_iff _ r).mp hz5
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
        have ih := checkLimbsC1_spec hr5 hg0 hu fLimb hLimb k (a + 1) (by omega) t0' gScale' stepScale'
          ht0' hgS' hstepS' hchk j' (by omega)
        have hidx : a + j'.succ = (a + 1) + j' := by omega
        rw [hidx] at hndvd ⊢
        exact ih hndvd
    · simp only [eq_false hdiv5, ↓reduceIte] at hchk
      by_cases hind_bool : checkOneLimbC1 r Binner u (fLimb a) t0 t2 t3 t4 gScale = true
      · simp only [hind_bool, ↓reduceIte] at hchk
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · rw [add_zero, ← ht0] at hndvd ⊢
          exact checkOneLimbC1_spec hr5 hg0 hu (by omega) ht0 hgS (hLimb a (by omega)) hndvd hind_bool
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
          have ih := checkLimbsC1_spec hr5 hg0 hu fLimb hLimb k (a + 1) (by omega) t0' gScale' stepScale'
            ht0' hgS' hstepS' hchk j' (by omega)
          have hidx : a + j'.succ = (a + 1) + j' := by omega
          rw [hidx] at hndvd ⊢
          exact ih hndvd
      · simp only [eq_false hind_bool, ↓reduceIte] at hchk
        exact absurd hchk (by decide)

/-- Core tail loop for `fastTestTailBool`, parameterized by the inner and outer Kronecker bases. -/
def fastTestTailBoolWith (r g s1 s2 s3 s4 Bouter : ℕ) (u : Z5Nat) : Bool :=
  strictNat (r - 1) fun N =>
  strictNat (powMod r g (r - 2)) fun ginv =>
  let e5 := e5Of r
  match buildFactsRev r N 1 1 [] with
  | (factN, factsRev) =>
    strictNat (powMod r factN (r - 2)) fun invFactN =>
    let us := buildUsC1 r g e5 s1 s2 s3 s4 factsRev N invFactN 1 (g % r) []
    strictNat (N + N) fun L =>
    strictNat (L - 1) fun dMax =>
    strictNat (tri dMax) fun triMax =>
    strictNat (powMod r ginv triMax) fun vStart =>
    strictNat (powMod r g dMax) fun stepStart =>
    let vs := buildVsDownC1 r ginv L vStart stepStart []
    strictNat (packTreeFast Bouter r us) fun P =>
    strictNat (packTreeFast Bouter L vs) fun Q =>
    strictNat (P * Q) fun PQ =>
    strictNat (powNatFast Bouter N) fun BN =>
    strictNat (PQ / BN) fun shifted =>
    let ladder := mkBPowsUntil N 1 Bouter []
    let limbs := unpackLadderRev Bouter ladder N shifted []
    strictNat (powMod r g (1 + N)) fun stepScale0 =>
    checkLimbsC1 r g s1 u limbs 1 1 stepScale0

/-- Non-zero residue classes part of `fastTestBool`, separated so proof terms stay shallow. -/
def fastTestTailBool (r g : ℕ) (u : Z5Nat) : Bool :=
  strictNat (2 ^ 40) fun s1 =>
  strictNat (s1 * s1) fun s2 =>
  strictNat (s2 * s1) fun s3 =>
  strictNat (s2 * s2) fun s4 =>
  strictNat (s4 * s1) fun Bouter =>
  fastTestTailBoolWith r g s1 s2 s3 s4 Bouter u

/-- Fast `(C1)` checker (`Test r`) via 2D Kronecker (`2^200 / 2^40`) + Montgomery + Bluestein. -/
def fastTestBool (r g : ℕ) : Bool :=
  decide (7 ≤ r ∧ r ≤ 10000 ∧ r % 5 ≠ 0) && checkPrimRoot r g &&
    (strictNat (r ^ 2) fun r2 =>
    strictNat (expM r) fun M =>
    strictZ5 (fastLmap r r2 M ⟨1, 1, 0, 0⟩) fun u =>
    fastIndep2 r ⟨1, r - 1, 0, 0⟩ u &&
      (strictZ5 (fastLmap r r2 M ⟨0, 1, 0, 0⟩) fun L10 =>
      strictNat (fastLmapScalar0 r r2 M 1) fun l20 =>
      ((L10.c0 + r - l20) % r == 0) && (L10.c1 == 0) && (L10.c2 == 0) && (L10.c3 == 0) &&
        fastIndep2 r ⟨2 % r, 1 % r, 1 % r, 1 % r⟩ u &&
        fastTestTailBool r g u))

private theorem fastTestBool_eq (r g : ℕ) :
    fastTestBool r g =
      (decide (7 ≤ r ∧ r ≤ 10000 ∧ r % 5 ≠ 0) && checkPrimRoot r g &&
        (let u := fastLmap r (r ^ 2) (expM r) ⟨1, 1, 0, 0⟩
        fastIndep2 r ⟨1, r - 1, 0, 0⟩ u &&
          (let L10 := fastLmap r (r ^ 2) (expM r) ⟨0, 1, 0, 0⟩
          let l20 := fastLmapScalar0 r (r ^ 2) (expM r) 1
          ((L10.c0 + r - l20) % r == 0) && (L10.c1 == 0) && (L10.c2 == 0) && (L10.c3 == 0) &&
            fastIndep2 r ⟨2 % r, 1 % r, 1 % r, 1 % r⟩ u &&
            fastTestTailBool r g u))) := by
  unfold fastTestBool
  simp only [strictNat_eq, strictZ5_eq]

private theorem fastTestTailBool_eq_with (r g : ℕ) (u : Z5Nat) :
    fastTestTailBool r g u =
      fastTestTailBoolWith r g (2 ^ 40) (2 ^ 40 * 2 ^ 40) ((2 ^ 40 * 2 ^ 40) * 2 ^ 40)
        ((2 ^ 40 * 2 ^ 40) * (2 ^ 40 * 2 ^ 40))
        (((2 ^ 40 * 2 ^ 40) * (2 ^ 40 * 2 ^ 40)) * 2 ^ 40) u := by
  unfold fastTestTailBool
  rw [strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq]

private theorem fastTestTailBoolWith_eq (r g s1 s2 s3 s4 Bouter : ℕ) (u : Z5Nat) :
    fastTestTailBoolWith r g s1 s2 s3 s4 Bouter u =
      checkLimbsC1 r g s1 u
        (unpackLadderRev Bouter
          (mkBPowsUntil (r - 1) 1 Bouter [])
          (r - 1)
          ((packTreeFast Bouter r
              (buildUsC1 r g (e5Of r) s1 s2 s3 s4
                (buildFactsRev r (r - 1) 1 1 []).2 (r - 1)
                (powMod r (buildFactsRev r (r - 1) 1 1 []).1 (r - 2)) 1 (g % r) []) *
            packTreeFast Bouter ((r - 1) + (r - 1))
              (buildVsDownC1 r (powMod r g (r - 2)) ((r - 1) + (r - 1))
                (powMod r (powMod r g (r - 2)) (tri (((r - 1) + (r - 1)) - 1)))
                (powMod r g (((r - 1) + (r - 1)) - 1)) [])) /
            powNatFast Bouter (r - 1))
          [])
        1 1 (powMod r g (1 + (r - 1))) := by
  unfold fastTestTailBoolWith
  simp only [strictNat_eq]

private theorem fastTest_infty_ok {r : ℕ} [hr : Fact r.Prime] (hM_lt : expM r < 2 ^ 64)
    (hinf_b : fastIndep2 r ⟨1, r - 1, 0, 0⟩ (fastLmap r (r ^ 2) (expM r) ⟨1, 1, 0, 0⟩) = true) :
    InftyOK r := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have hr_gt1 : 1 < r := hr.out.one_lt
  set M := expM r
  set u := fastLmap r (r ^ 2) M ⟨1, 1, 0, 0⟩
  have hu_z : toZ5 r u = unitU r := by
    dsimp only [u, unitU, M]
    rw [toZ5_fastLmap hr_gt1 hM_lt]
    congr 1
    ext <;> simp [toZ5]
  unfold InftyOK
  have hp_z : toZ5 r ⟨1, r - 1, 0, 0⟩ = ⟨1, -1, 0, 0⟩ := by
    have : ((r - 1 : ℕ) : ZMod r) = -1 := by
      rw [Nat.cast_sub hr_gt1.le, ZMod.natCast_self, zero_sub, Nat.cast_one]
    ext <;> simp [toZ5, this]
  rw [← hp_z, ← hu_z]
  exact indep2_of_fastIndep2 hinf_b

private theorem fastTest_class0_ok {r : ℕ} [hr : Fact r.Prime] (hr5 : ¬5 ∣ r)
    (hM_lt : expM r < 2 ^ 64)
    (hv0_c0 : ((fastLmap r (r ^ 2) (expM r) ⟨0, 1, 0, 0⟩).c0 + r -
      fastLmapScalar0 r (r ^ 2) (expM r) 1) % r == 0)
    (hv0_c1 : (fastLmap r (r ^ 2) (expM r) ⟨0, 1, 0, 0⟩).c1 == 0)
    (hv0_c2 : (fastLmap r (r ^ 2) (expM r) ⟨0, 1, 0, 0⟩).c2 == 0)
    (hv0_c3 : (fastLmap r (r ^ 2) (expM r) ⟨0, 1, 0, 0⟩).c3 == 0)
    (hc0_ind : fastIndep2 r ⟨2 % r, 1 % r, 1 % r, 1 % r⟩
      (fastLmap r (r ^ 2) (expM r) ⟨1, 1, 0, 0⟩) = true) :
    ClassOK r 0 := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have hr_pos : 0 < r := hr.out.pos
  have hr_gt1 : 1 < r := hr.out.one_lt
  set M := expM r
  set u := fastLmap r (r ^ 2) M ⟨1, 1, 0, 0⟩
  have hu_z : toZ5 r u = unitU r := by
    dsimp only [u, unitU, M]
    rw [toZ5_fastLmap hr_gt1 hM_lt]
    congr 1
    ext <;> simp [toZ5]
  simp only [ClassOK, ↓reduceIte]
  set L10 := fastLmap r (r ^ 2) M ⟨0, 1, 0, 0⟩
  set l20 := fastLmapScalar0 r (r ^ 2) M 1
  have hL10_z : toZ5 r L10 = Lmap r M ⟨0, 1, 0, 0⟩ := by
    dsimp only [L10]
    rw [toZ5_fastLmap hr_gt1 hM_lt]
    congr 1
    ext <;> simp [toZ5]
  have hl20_z : Lmap r M ⟨(0 : ZMod (r ^ 2)) + 1, 0, 0, 0⟩ = ⟨(l20 : ZMod r), 0, 0, 0⟩ := by
    rw [zero_add]
    simpa using fastLmapScalar0_spec (r := r) (M := M) (a0 := 1) hr_gt1 hM_lt
  have hv0 : classV r 0 = 0 := by
    unfold classV
    rw [Nat.cast_zero, ← hL10_z, hl20_z]
    have hc0_0 : (L10.c0 : ZMod r) - (l20 : ZMod r) = 0 := by
      have hl20_lt : l20 < r := Nat.mod_lt _ hr_pos
      have hmod0 : (L10.c0 + r - l20) % r = 0 := beq_iff_eq.mp hv0_c0
      have hz0 : ((((L10.c0 + r - l20) % r : ℕ) : ZMod r)) = 0 := by simp [hmod0]
      rw [ZMod.natCast_mod, Nat.add_sub_assoc hl20_lt.le, Nat.cast_add,
        Nat.cast_sub hl20_lt.le, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg] at hz0
      exact hz0
    have hc1_0 : L10.c1 = 0 := beq_iff_eq.mp hv0_c1
    have hc2_0 : L10.c2 = 0 := beq_iff_eq.mp hv0_c2
    have hc3_0 : L10.c3 = 0 := beq_iff_eq.mp hv0_c3
    ext
    · simpa [toZ5, sub_eq_add_neg] using hc0_0
    · simp [toZ5, sub_eq_add_neg, hc1_0]
    · simp [toZ5, sub_eq_add_neg, hc2_0]
    · simp [toZ5, sub_eq_add_neg, hc3_0]
  have hw0_eq : classW r 0 = toZ5 r ⟨2 % r, 1 % r, 1 % r, 1 % r⟩ := by
    unfold classW
    have hm1 : (⟨(0 : ZMod r) + 1, 0, 0, 0⟩ : Z5 (ZMod r)) * ⟨1, 0, 0, 0⟩ = 1 := by
      ext <;> simp
    have hmZ : (⟨(0 : ZMod r), 1, 0, 0⟩ : Z5 (ZMod r)) * ⟨-1, -1, -1, -1⟩ = 1 := by
      ext <;> simp
    rw [Nat.cast_zero, fpow_expM_sub_one_eq_inv hr5 hm1, fpow_expM_sub_one_eq_inv hr5 hmZ]
    ext <;> simp [toZ5, sub_eq_add_neg, ZMod.natCast_mod]; ring
  refine ⟨hv0, ?_⟩
  rw [hw0_eq, ← hu_z]
  exact indep2_of_fastIndep2 hc0_ind

private theorem fastTest_hLimb_spec {r g ginv Bouter : ℕ} [hr : Fact r.Prime]
    (hr10000 : r ≤ 10000) (hginv_mul : (g : ZMod r) * (ginv : ZMod r) = 1)
    (hBouter : Bouter = (2 ^ 40) ^ 5)
    (a : ℕ) (ha : a < r - 1) (e : ℕ) (he : e < 5) :
    let N := r - 1
    let L := N + N
    let us := (List.range r).map (uTermC1 r g)
    let vs := (List.range L).map (vTermC1 r ginv)
    let fLimb := (((polyEvalNat Bouter us * polyEvalNat Bouter vs) / Bouter ^ N) / Bouter ^ a) % Bouter
    ((((fLimb / (2 ^ 40) ^ e) % 2 ^ 40 : ℕ) : ZMod r)) *
      (g : ZMod r) ^ (tri a + (r - 1) * a) =
    ∑ i ∈ Icc 1 (r - 1),
      if (e5Of r * (r - i)) % 5 = e then
        (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * (((g : ZMod r) ^ a).val : ZMod r) ^ i
      else 0 := by
  dsimp only
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have hr_pos : 0 < r := hr.out.pos
  set N := r - 1
  set L := N + N
  set us := (List.range r).map (uTermC1 r g)
  set vs := (List.range L).map (vTermC1 r ginv)
  set fLimb := (((polyEvalNat Bouter us * polyEvalNat Bouter vs) / Bouter ^ N) / Bouter ^ a) % Bouter
  have hu_le : ∀ u_el ∈ us, u_el ≤ r * (2 ^ 40) ^ 4 := by
    intro u_el hu_mem
    rw [List.mem_map] at hu_mem
    obtain ⟨i, _, rfl⟩ := hu_mem
    exact uTermC1_le hr_pos
  have hv_le : ∀ v_el ∈ vs, v_el ≤ r := by
    intro v_el hv_mem
    rw [List.mem_map] at hv_mem
    obtain ⟨d, _, rfl⟩ := hv_mem
    exact (ZMod.val_lt _).le
  have hbound : us.length * ((r * (2 ^ 40) ^ 4) * r) < Bouter := by
    have hlen : us.length = r := by simp [us]
    rw [hlen, hBouter, show (2 ^ 40) ^ 5 = (2 ^ 40) * (2 ^ 40) ^ 4 by ring]
    calc r * ((r * (2 ^ 40) ^ 4) * r)
        = (r * r * r) * (2 ^ 40) ^ 4 := by ring
      _ ≤ (10000 * 10000 * 10000) * (2 ^ 40) ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hr10000 hr10000) hr10000)
      _ < (2 ^ 40) * (2 ^ 40) ^ 4 :=
        Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have hf_a : fLimb = ∑ i ∈ range r,
      if i ≤ N + a then coeffAt us i * coeffAt vs (N + a - i) else 0 := by
    have hex := polyEvalNat_mul_extract hu_le hv_le hbound N a
    have hlen : us.length = r := by simp [us]
    rwa [hlen] at hex
  set S_slot : ℕ → ℕ := fun c =>
    ∑ i ∈ range r, uSubC1 r g i c * vTermC1 r ginv (N + a - i)
  have hf_poly : fLimb = polyEvalNat (2 ^ 40)
      [S_slot 0, S_slot 1, S_slot 2, S_slot 3, S_slot 4] := by
    rw [hf_a]
    have hterm : ∀ i ∈ range r,
        (if i ≤ N + a then coeffAt us i * coeffAt vs (N + a - i) else 0) =
        polyEvalNat (2 ^ 40)
          [uSubC1 r g i 0 * vTermC1 r ginv (N + a - i),
           uSubC1 r g i 1 * vTermC1 r ginv (N + a - i),
           uSubC1 r g i 2 * vTermC1 r ginv (N + a - i),
           uSubC1 r g i 3 * vTermC1 r ginv (N + a - i),
           uSubC1 r g i 4 * vTermC1 r ginv (N + a - i)] := by
      intro i hi
      rw [mem_range] at hi
      have hiNa : i ≤ N + a := by dsimp [N]; omega
      have hdL : N + a - i < L := by dsimp [L, N]; omega
      simp only [hiNa, ↓reduceIte]
      dsimp only [us, vs]
      rw [coeffAt_map_range hi, coeffAt_map_range hdL, uTermC1, polyEvalNat_five_mul]
    rw [sum_congr rfl hterm, sum_polyEvalNat_five]
  have hS_lt : ∀ w ∈ [S_slot 0, S_slot 1, S_slot 2, S_slot 3, S_slot 4], w < 2 ^ 40 := by
    intro w hw
    have hc : ∃ c < 5, w = S_slot c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
      · exact ⟨2, by norm_num, rfl⟩
      · exact ⟨3, by norm_num, rfl⟩
      · exact ⟨4, by norm_num, rfl⟩
    obtain ⟨c, _, rfl⟩ := hc
    have hle_sum : S_slot c ≤ ∑ _i ∈ range r, r * r := by
      refine sum_le_sum fun i _ => ?_
      exact Nat.mul_le_mul (uSubC1_lt hr_pos).le (ZMod.val_lt _).le
    rw [sum_const, card_range, smul_eq_mul] at hle_sum
    calc S_slot c ≤ r * (r * r) := hle_sum
      _ ≤ 10000 * (10000 * 10000) := Nat.mul_le_mul hr10000 (Nat.mul_le_mul hr10000 hr10000)
      _ < 2 ^ 40 := by norm_num
  have hdig := polyEvalNat_div_pow_mod _ hS_lt e
  rw [← hf_poly] at hdig
  have hcoeff_e : coeffAt [S_slot 0, S_slot 1, S_slot 2, S_slot 3, S_slot 4] e = S_slot e := by
    interval_cases e <;> rfl
  rw [hdig, hcoeff_e]
  dsimp only [S_slot]
  have hsplit : range r = insert 0 (Icc 1 (r - 1)) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, sum_insert (by simp), uSubC1]
  simp only [↓reduceIte, zero_mul, zero_add, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  have hi0 : i ≠ 0 := by omega
  unfold uSubC1 vTermC1
  simp only [hi0, ↓reduceIte]
  by_cases he_match : (e5Of r * (r - i)) % 5 = e
  · simp only [he_match, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, cModNat_cast_zmod hi.1,
      ZMod.natCast_zmod_val]
    have hexp := tri_bluestein (N := r - 1) (i := i) (a := a) hi.2
    have hpow_i : ((g : ZMod r) ^ a) ^ i =
        (g : ZMod r) ^ tri (r - 1 - i) * (ginv : ZMod r) ^ tri (r - 1 + a - i) *
          (g : ZMod r) ^ (tri a + (r - 1) * a) := by
      rw [← pow_mul, mul_comm a i]
      have h1 : (g : ZMod r) ^ (tri (r - 1 + a - i) + i * a) *
          (ginv : ZMod r) ^ tri (r - 1 + a - i) = (g : ZMod r) ^ (i * a) := by
        rw [pow_add, mul_right_comm, ← mul_pow, hginv_mul, one_pow, one_mul]
      rw [← h1, hexp, pow_add]
      ring
    dsimp only [N]
    rw [hpow_i]
    ring
  · simp [he_match]

private theorem fastTest_tail_spec {r g s1 s2 s3 s4 Bouter : ℕ} [hr : Fact r.Prime]
    (_hr7 : 7 ≤ r) (hr10000 : r ≤ 10000) (hr5 : ¬5 ∣ r)
    (_hprim : checkPrimRoot r g = true) (hg0 : (g : ZMod r) ≠ 0)
    {u : Z5Nat} (hu_z : toZ5 r u = unitU r)
    (hs1 : s1 = 2 ^ 40) (hs2 : s2 = s1 * s1) (hs3 : s3 = s2 * s1)
    (hs4 : s4 = s2 * s2) (hBouter : Bouter = (2 ^ 40) ^ 5)
    (hrest : fastTestTailBoolWith r g s1 s2 s3 s4 Bouter u = true) :
    ∀ a < r - 1, ¬r ∣ (((g : ZMod r) ^ a).val) ^ 5 + 1 →
      ClassOK r (((g : ZMod r) ^ a).val) := by
  subst hs1 hs2 hs3 hs4
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have hr_pos : 0 < r := hr.out.pos
  have hr_gt1 : 1 < r := hr.out.one_lt
  rw [fastTestTailBoolWith_eq] at hrest
  set N := r - 1
  set ginv := powMod r g (r - 2)
  set L := N + N
  set dMax := L - 1
  have hginv_mul : (g : ZMod r) * (ginv : ZMod r) = 1 := by
    dsimp only [ginv]
    rw [powMod_cast_zmod g (by omega), ← pow_succ', show r - 2 + 1 = r - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hg0
  have hfacts : buildFactsRev r N 1 1 [] =
      (N.factorial % r, (List.range N).reverse.map (fun t => t.factorial % r)) := by
    simpa [Nat.mod_eq_of_lt hr_gt1] using buildFactsRev_spec r N 1 le_rfl
  set factN := N.factorial % r
  set factsRev := (List.range N).reverse.map (fun t => t.factorial % r)
  have hf1 : (buildFactsRev r N 1 1 []).1 = factN := congrArg Prod.fst hfacts
  have hf2 : (buildFactsRev r N 1 1 []).2 = factsRev := congrArg Prod.snd hfacts
  rw [hf1, hf2] at hrest
  set invFactN := powMod r factN (r - 2)
  have hfact_lt_ne : ∀ m < r, (m.factorial : ZMod r) ≠ 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Nat.factorial_succ, Nat.cast_mul]
      refine mul_ne_zero ?_ (ih (by omega))
      intro h0
      have := Nat.le_of_dvd (Nat.succ_pos m) ((ZMod.natCast_eq_zero_iff _ r).mp h0)
      omega
  have hfactN_ne : (N.factorial : ZMod r) ≠ 0 := hfact_lt_ne N (by dsimp [N]; omega)
  have hinvFactN_mul : (invFactN : ZMod r) * (N.factorial : ZMod r) = 1 := by
    dsimp only [invFactN, factN]
    rw [powMod_cast_zmod _ (by omega), ZMod.natCast_mod, mul_comm]
    have h1 := ZMod.pow_card_sub_one_eq_one hfactN_ne
    rwa [← pow_succ', show r - 2 + 1 = r - 1 by omega]
  have hus_eq : buildUsC1 r g (e5Of r) (2 ^ 40) (2 ^ 40 * 2 ^ 40) ((2 ^ 40 * 2 ^ 40) * 2 ^ 40)
      ((2 ^ 40 * 2 ^ 40) * (2 ^ 40 * 2 ^ 40)) factsRev N invFactN 1 (g % r) [] =
      (List.range r).map (uTermC1 r g) := by
    refine buildUsC1_spec N le_rfl invFactN 1 (g % r) [] hinvFactN_mul ?_ ?_ ?_
    · have : Fact (1 < r) := ⟨hr_gt1⟩
      dsimp only [N]
      rw [Nat.sub_self, tri, Nat.zero_mul, Nat.zero_div, pow_zero, ZMod.val_one]
    · have hrN : r - N = 1 := by dsimp [N]; omega
      simp [hrN, ← ZMod.val_natCast]
    · dsimp [N]
      simp
  have htri_lt : tri dMax < 2 ^ 64 := by
    have hd : dMax ≤ 20000 := by dsimp [dMax, L, N]; omega
    have h2 : tri dMax ≤ dMax * (dMax + 1) := Nat.div_le_self _ 2
    calc tri dMax ≤ 20000 * 20001 := le_trans h2 (Nat.mul_le_mul hd (by omega))
      _ < 2 ^ 64 := by norm_num
  have hvs_eq : buildVsDownC1 r ginv L (powMod r ginv (tri dMax)) (powMod r g dMax) [] =
      (List.range L).map (vTermC1 r ginv) := by
    refine buildVsDownC1_spec hginv_mul L L le_rfl _ _ [] ?_ ?_ ?_
    · intro _
      rw [powMod_eq hr_pos htri_lt, vTermC1, ← ZMod.val_natCast, Nat.cast_pow]
    · intro _
      rw [powMod_cast_zmod g (by dsimp [dMax, L, N]; omega)]
    · simp
  set us := (List.range r).map (uTermC1 r g)
  set vs := (List.range L).map (vTermC1 r ginv)
  rw [hus_eq, hvs_eq] at hrest
  have hP : packTreeFast Bouter r us = polyEvalNat Bouter us :=
    packTreeFast_eq (by simp [us]) (by omega)
  have hQ : packTreeFast Bouter L vs = polyEvalNat Bouter vs :=
    packTreeFast_eq (by simp [vs]) (by dsimp [L, N]; omega)
  have hBN : powNatFast Bouter N = Bouter ^ N := powNatFast_eq _ (by dsimp [N]; omega)
  have hBouter_pos : 0 < Bouter := by rw [hBouter]; positivity
  rw [hP, hQ, hBN, unpackLadderRev_mkBPowsUntil hBouter_pos le_rfl (by dsimp [N]; omega)] at hrest
  set fLimb : ℕ → ℕ := fun k =>
    (((polyEvalNat Bouter us * polyEvalNat Bouter vs) / Bouter ^ N) / Bouter ^ k) % Bouter
  have hLimb_spec : ∀ a < r - 1, ∀ e < 5,
      ((((fLimb a / (2 ^ 40) ^ e) % 2 ^ 40 : ℕ) : ZMod r)) *
        (g : ZMod r) ^ (tri a + (r - 1) * a) =
      ∑ i ∈ Icc 1 (r - 1),
        if (e5Of r * (r - i)) % 5 = e then
          (-1 : ZMod r) ^ (i - 1) * ((i : ℕ) : ZMod r)⁻¹ * (((g : ZMod r) ^ a).val : ZMod r) ^ i
        else 0 := fun a ha e he => fastTest_hLimb_spec hr10000 hginv_mul hBouter a ha e he
  have hstep0 : ((powMod r g (1 + N) : ℕ) : ZMod r) = (g : ZMod r) ^ ((0 + 1) + (r - 1)) := by
    rw [powMod_cast_zmod g (by dsimp [N]; omega), zero_add]
  have hrest0 : checkLimbsC1 r g (2 ^ 40) u
      ((List.range N).map (fun j => fLimb (0 + j))) 1 1 (powMod r g (1 + N)) = true := by
    have hmap0 : (List.range N).map (fun j => fLimb (0 + j)) = (List.range N).map fLimb :=
      List.map_congr_left fun j _ => by rw [zero_add]
    rw [hmap0]
    exact hrest
  intro a ha hndvd
  have hchk_a := checkLimbsC1_spec hr5 hg0 hu_z fLimb hLimb_spec N 0 (by dsimp [N]; omega)
    1 1 (powMod r g (1 + N))
    (by have : Fact (1 < r) := ⟨hr_gt1⟩; simp [ZMod.val_one])
    (by simp [tri])
    hstep0
    hrest0
    a ha
  rw [zero_add] at hchk_a
  exact hchk_a hndvd

theorem test_of_fastTestBool {r g : ℕ} [hr : Fact r.Prime]
    (h : fastTestBool r g = true) : Test r := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have hr_pos : 0 < r := hr.out.pos
  have hr_gt1 : 1 < r := hr.out.one_lt
  rw [fastTestBool_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h7, hr10000, hrm5⟩, hprim⟩, hinf_b,
    ⟨⟨⟨⟨⟨hv0_c0, hv0_c1⟩, hv0_c2⟩, hv0_c3⟩, hc0_ind⟩, hrest⟩⟩ := h
  rw [fastTestTailBool_eq_with] at hrest
  have hr5 : ¬5 ∣ r := fun hd => hrm5 (Nat.mod_eq_zero_of_dvd hd)
  have hg0 : (g : ZMod r) ≠ 0 := checkPrimRoot_ne_zero hprim
  have hM_lt : expM r < 2 ^ 64 := by
    have hf_le : resDeg r ≤ 4 := by unfold resDeg; split_ifs <;> norm_num
    have hpow_le : r ^ resDeg r ≤ 10000 ^ 4 :=
      le_trans (Nat.pow_le_pow_right hr_pos hf_le) (Nat.pow_le_pow_left hr10000 4)
    unfold expM
    calc r ^ resDeg r - 1 ≤ 10000 ^ 4 := by omega
      _ < 2 ^ 64 := by norm_num
  set M := expM r
  set u := fastLmap r (r ^ 2) M ⟨1, 1, 0, 0⟩
  have hu_z : toZ5 r u = unitU r := by
    dsimp only [u, unitU, M]
    rw [toZ5_fastLmap hr_gt1 hM_lt]
    congr 1
    ext <;> simp [toZ5]
  have hinf : InftyOK r := fastTest_infty_ok hM_lt hinf_b
  have hclass0 : ClassOK r 0 :=
    fastTest_class0_ok hr5 hM_lt hv0_c0 hv0_c1 hv0_c2 hv0_c3 hc0_ind
  have hall_pow : ∀ a < r - 1, ¬r ∣ (((g : ZMod r) ^ a).val) ^ 5 + 1 →
      ClassOK r (((g : ZMod r) ^ a).val) :=
    fastTest_tail_spec h7 hr10000 hr5 hprim hg0 hu_z rfl rfl rfl rfl (by ring) hrest
  exact test_of_classes hr.out hr5
    (forall_lt_of_checkPrimRoot hprim (fun _ => hclass0) hall_pow) hinf

/-! ## 7. Combined fast checker for `Covered r` -/

/-- Combined pure-kernel checker for `Covered r` (`7 ≤ r ≤ 10000`, `g` a primitive root mod `r`). -/
def fastCoveredBool (r g : ℕ) : Bool :=
  fastPrimeBool r && decide (7 ≤ r ∧ r ≤ 10000) && fastNonResidueFiveBool r &&
    fastNotWieferichBool r && fastDeltaBool r && fastBernoulliBool r g && fastTestBool r g

/-- **Main soundness theorem for fast pure-kernel verification**: if `fastCoveredBool r g = true`,
then `Covered r` holds. -/
theorem covered_of_fastCoveredBool {r g : ℕ} (h : fastCoveredBool r g = true) : Covered r := by
  unfold fastCoveredBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, h7, hr10000⟩, hc2⟩, hc3⟩, hc5⟩, hc4⟩, hc1⟩ := h
  have hr : r.Prime := prime_of_fastPrimeBool hp
  have : Fact r.Prime := ⟨hr⟩
  exact ⟨hr, h7, test_of_fastTestBool hc1, nonResidueFive_of_fast hc2,
    not_wieferich_of_fast h7 (by omega) hc3, bernoulliTest_of_fastBernoulliBool hc4,
    delta_ne_zero_of_fastDeltaBool h7 hc5⟩

end GenFermat.FiveFive

end
