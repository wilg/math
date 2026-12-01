/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLocal
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-!
# 's Theorem A as algebra over an interface

**Nothing here proves any case of `GenFermat.Conjecture`, and the theorem is proved over an
interface, not for the real filtration:** the logarithm lattice, the trace and formula (H) are
not in Lean. What is assumed about them is the structure `LogLatticeModel` (built from
`TubeDatum`); Every proof is complete.

* `FlagSpace ℓ A q δ n`: the right-hand side of Theorem A.
* `tube_coeff_structure`, `tubeVec_mem_FlagSpace`: the algebra for one generator.
* `the two-level argument` section C explains why the original form holds only modulo `u^ℓ`).
* `TubeDatum`, `LogLatticeModel`: the interface. `LogLatticeModel.theoremA`: Theorem A.
* `LogLatticeModel.fil_two_killed`: with Theorem B, the second step of the filtration is killed
  by `Ω₁` and `Ω₂`.
-/

@[expose] public section

namespace GenFermat.FiveFiveFlag

open Finset Polynomial
open scoped Nat
open GenFermat.FiveFiveLocal

variable {ℓ : ℕ}

/-! ### The right-hand side of Theorem A -/

/-- the term `k = 0` of the sum is written as the `1`. -/
def Rq (ℓ : ℕ) (q : ZMod ℓ) (m : ℕ) : ZMod ℓ :=
  (m : ZMod ℓ)⁻¹ * (1 + ∑ k ∈ Icc 1 ((ℓ - 1) / 2), pochHalf ℓ k * ((q * m)⁻¹) ^ k)

/-- Auxiliary declaration. -/
def FlagSpace (ℓ : ℕ) (A q δ : ZMod ℓ) (n : ℕ) : Set (ℕ → ZMod ℓ) :=
  {v | ∃ w ∈ PSpace ℓ A ((((ℓ - 1) / 2 : ℕ) : ℤ) - n - 2), ∃ t : ZMod ℓ,
    ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = (m : ZMod ℓ) ^ n * w m + t * sVec ℓ A q δ m}

theorem zero_mem_PSpace (A : ZMod ℓ) (d : ℤ) : (fun _ => 0) ∈ PSpace ℓ A d :=
  ⟨0, fun _ _ => coeff_zero _, fun _ _ => by simp⟩

theorem add_mem_PSpace {A : ZMod ℓ} {d : ℤ} {v w : ℕ → ZMod ℓ} (hv : v ∈ PSpace ℓ A d)
    (hw : w ∈ PSpace ℓ A d) : (fun m => v m + w m) ∈ PSpace ℓ A d := by
  obtain ⟨p, hp, hvp⟩ := hv
  obtain ⟨p', hp', hwp⟩ := hw
  refine ⟨p + p', fun n hn => by rw [coeff_add, hp n hn, hp' n hn, add_zero], fun m hm => ?_⟩
  show v m + w m = _
  rw [hvp m hm, hwp m hm, eval_add, mul_add]

theorem zero_mem_FlagSpace (A q δ : ZMod ℓ) (n : ℕ) : (fun _ => 0) ∈ FlagSpace ℓ A q δ n :=
  ⟨fun _ => 0, zero_mem_PSpace A _, 0, fun _ _ => by simp⟩

theorem add_mem_FlagSpace {A q δ : ZMod ℓ} {n : ℕ} {v w : ℕ → ZMod ℓ}
    (hv : v ∈ FlagSpace ℓ A q δ n) (hw : w ∈ FlagSpace ℓ A q δ n) :
    (fun m => v m + w m) ∈ FlagSpace ℓ A q δ n := by
  obtain ⟨v', hv', t, hvt⟩ := hv
  obtain ⟨w', hw', t', hwt⟩ := hw
  refine ⟨_, add_mem_PSpace hv' hw', t + t', fun m hm => ?_⟩
  show v m + w m = _
  rw [hvt m hm, hwt m hm]; ring

/-- Membership in `FlagSpace` depends only on the coordinates `1, …, g`. -/
theorem mem_FlagSpace_of_eqOn {A q δ : ZMod ℓ} {n : ℕ} {v w : ℕ → ZMod ℓ}
    (hw : w ∈ FlagSpace ℓ A q δ n) (h : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = w m) :
    v ∈ FlagSpace ℓ A q δ n := by
  obtain ⟨w', hw', t, hwt⟩ := hw
  exact ⟨w', hw', t, fun m hm => by rw [h m hm, hwt m hm]⟩

theorem list_sum_mem_FlagSpace {A q δ : ZMod ℓ} {n : ℕ} {α : Type*} (f : α → ℕ → ZMod ℓ)
    (L : List α) (h : ∀ x ∈ L, f x ∈ FlagSpace ℓ A q δ n) :
    (fun m => (L.map fun x => f x m).sum) ∈ FlagSpace ℓ A q δ n := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact zero_mem_FlagSpace A q δ n
  | cons x L ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    exact add_mem_FlagSpace h1 h2

/-! ### Composition with Theorem B -/

theorem Omega1_congr (A γ : ZMod ℓ) {v w : ℕ → ZMod ℓ}
    (h : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = w m) : Omega1 ℓ A γ v = Omega1 ℓ A γ w := by
  unfold Omega1; exact sum_congr rfl fun m hm => by rw [h m hm]

theorem Omega2_congr (A γ : ZMod ℓ) {v w : ℕ → ZMod ℓ}
    (h : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = w m) : Omega2 ℓ A γ v = Omega2 ℓ A γ w := by
  unfold Omega2; exact sum_congr rfl fun m hm => by rw [h m hm]

theorem Omega1_add_mul (A γ : ZMod ℓ) (v s : ℕ → ZMod ℓ) (t : ZMod ℓ) :
    Omega1 ℓ A γ (fun m => v m + t * s m) = Omega1 ℓ A γ v + t * Omega1 ℓ A γ s := by
  unfold Omega1; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring

theorem Omega2_add_mul (A γ : ZMod ℓ) (v s : ℕ → ZMod ℓ) (t : ZMod ℓ) :
    Omega2 ℓ A γ (fun m => v m + t * s m) = Omega2 ℓ A γ v + t * Omega2 ℓ A γ s := by
  unfold Omega2; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring

/-- Auxiliary declaration. -/
theorem Omega1_eq_zero_of_mem_FlagSpace_one [Fact ℓ.Prime] (hℓ7 : 7 ≤ ℓ) (A : ℤ)
    (hA : legendreSym ℓ A = -1) (hq : (fermatQuotient ℓ A : ZMod ℓ) ≠ 0) {v : ℕ → ZMod ℓ}
    (hv : v ∈ FlagSpace ℓ (A : ZMod ℓ) (fermatQuotient ℓ A : ZMod ℓ) (deltaA ℓ A : ZMod ℓ) 1) :
    Omega1 ℓ A (gammaA ℓ A) v = 0 := by
  obtain ⟨hs1, -, hP, -⟩ := theoremB hℓ7 A hA hq
  obtain ⟨w, hw, t, hvw⟩ := hv
  have e : (((ℓ - 1) / 2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - 2 = (((ℓ - 1) / 2 : ℕ) : ℤ) - 3 := by
    push_cast; ring
  rw [e] at hw
  have hv' : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = Mop ℓ w m +
      t * sVec ℓ (A : ZMod ℓ) (fermatQuotient ℓ A : ZMod ℓ) (deltaA ℓ A : ZMod ℓ) m :=
    fun m hm => by rw [hvw m hm]; simp only [Mop]; ring
  rw [Omega1_congr _ _ hv', Omega1_add_mul, hP w hw, hs1, mul_zero, add_zero]

/-- Auxiliary declaration. -/
theorem Omega_eq_zero_of_mem_FlagSpace_two [Fact ℓ.Prime] (hℓ7 : 7 ≤ ℓ) (A : ℤ)
    (hA : legendreSym ℓ A = -1) (hq : (fermatQuotient ℓ A : ZMod ℓ) ≠ 0) {v : ℕ → ZMod ℓ}
    (hv : v ∈ FlagSpace ℓ (A : ZMod ℓ) (fermatQuotient ℓ A : ZMod ℓ) (deltaA ℓ A : ZMod ℓ) 2) :
    Omega1 ℓ A (gammaA ℓ A) v = 0 ∧ Omega2 ℓ A (gammaA ℓ A) v = 0 := by
  obtain ⟨hs1, hs2, -, hP⟩ := theoremB hℓ7 A hA hq
  obtain ⟨w, hw, t, hvw⟩ := hv
  have e : (((ℓ - 1) / 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) - 2 = (((ℓ - 1) / 2 : ℕ) : ℤ) - 4 := by
    push_cast; ring
  rw [e] at hw
  have hv' : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = Mop ℓ (Mop ℓ w) m +
      t * sVec ℓ (A : ZMod ℓ) (fermatQuotient ℓ A : ZMod ℓ) (deltaA ℓ A : ZMod ℓ) m :=
    fun m hm => by rw [hvw m hm]; simp only [Mop]; ring
  obtain ⟨h1, h2⟩ := hP w hw
  exact ⟨by rw [Omega1_congr _ _ hv', Omega1_add_mul, h1, hs1, mul_zero, add_zero],
    by rw [Omega2_congr _ _ hv', Omega2_add_mul, h2, hs2, mul_zero, add_zero]⟩

/-! ### Small facts about `ZMod ℓ` and linear forms -/

theorem natCast_ne_zero' [Fact ℓ.Prime] {N : ℕ} (h1 : 1 ≤ N) (h2 : N < ℓ) :
    (N : ZMod ℓ) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ZMod ℓ) ℓ N]
  exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)

theorem factorial_ne_zero' [Fact ℓ.Prime] {d : ℕ} (h : d < ℓ) : ((d ! : ℕ) : ZMod ℓ) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ZMod ℓ) ℓ, Nat.Prime.dvd_factorial (Fact.out : ℓ.Prime)]
  omega

/-- `𝔰^δ_m = (-A)^m (m^g R_m(q) - (1 + δ) m^(g-1))`. -/
theorem sVec_eq_Rq [Fact ℓ.Prime] (A q δ : ZMod ℓ) {m : ℕ} (hm : m ∈ Icc 1 ((ℓ - 1) / 2)) :
    sVec ℓ A q δ m = (-A) ^ m * ((m : ZMod ℓ) ^ ((ℓ - 1) / 2) * Rq ℓ q m -
      (1 + δ) * (m : ZMod ℓ) ^ ((ℓ - 1) / 2 - 1)) := by
  obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
  have hℓ := (Fact.out : ℓ.Prime).two_le
  have hm0 : (m : ZMod ℓ) ≠ 0 := natCast_ne_zero' hm1 (by omega)
  obtain ⟨g', hg'⟩ : ∃ g', (ℓ - 1) / 2 = g' + 1 := ⟨(ℓ - 1) / 2 - 1, by omega⟩
  unfold sVec Rq
  rw [hg', Nat.add_sub_cancel, pow_succ]
  generalize (∑ k ∈ Icc 1 (g' + 1), pochHalf ℓ k * ((q * (m : ZMod ℓ))⁻¹) ^ k) = S
  have h := mul_inv_cancel₀ hm0
  linear_combination (-((-A) ^ m * (m : ZMod ℓ) ^ g' * (1 + S))) * h

section Core

variable {k : Type*} [CommRing k] [Algebra (ZMod ℓ) k]

theorem map_mul_natCast_pow (T : k →ₗ[ZMod ℓ] ZMod ℓ) (x : k) (m i : ℕ) :
    T (x * (m : k) ^ i) = T x * (m : ZMod ℓ) ^ i := by
  have h : x * (m : k) ^ i = ((m : ZMod ℓ) ^ i) • x := by
    rw [Algebra.smul_def, map_pow, map_natCast, mul_comm]
  rw [h, map_smul, smul_eq_mul, mul_comm]

theorem map_natCast_mul' (T : k →ₗ[ZMod ℓ] ZMod ℓ) (N : ℕ) (x : k) :
    T ((N : k) * x) = (N : ZMod ℓ) * T x := by
  rw [← map_natCast (algebraMap (ZMod ℓ) k), ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem map_mul_algebraMap (T : k →ₗ[ZMod ℓ] ZMod ℓ) (x : k) (s : ZMod ℓ) :
    T (x * algebraMap (ZMod ℓ) k s) = T x * s := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The image of a polynomial over `k` under an `𝔽_ℓ`-linear form, coefficient by coefficient. -/
noncomputable def mapLin (T : k →ₗ[ZMod ℓ] ZMod ℓ) (P : k[X]) : (ZMod ℓ)[X] :=
  ∑ i ∈ range (P.natDegree + 1), C (T (P.coeff i)) * X ^ i

theorem coeff_mapLin (T : k →ₗ[ZMod ℓ] ZMod ℓ) (P : k[X]) (i : ℕ) :
    (mapLin T P).coeff i = T (P.coeff i) := by
  unfold mapLin
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at h; omega), map_zero]

theorem eval_mapLin (T : k →ₗ[ZMod ℓ] ZMod ℓ) (P : k[X]) (m : ℕ) :
    (mapLin T P).eval (m : ZMod ℓ) = T (P.eval (m : k)) := by
  unfold mapLin
  rw [eval_finsetSum, eval_eq_sum_range, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, map_mul_natCast_pow]

/-- **The shape of the coefficients.**
If `Φ m d` (`d ≤ g`) satisfies `Φ m 0 = R_m(q)` and
`(d + 1) Φ m (d + 1) = m a Φ m d + U_d(m)` with `U_d` a polynomial of degree at most `d` whose
top coefficient is `e₁^d (e₁ - a) / d!`, then
`d! Φ m d = a^d m^d R_m(q) + (e₁^d - a^d) m^(d-1) + L(m)` with `L` a polynomial of degree at
most `d - 2`. (Stated after multiplication by `m`, to avoid the exponent `d - 1`.) -/
theorem tube_coeff_structure (q : ZMod ℓ) (a e₁ : k) (Φ : ℕ → ℕ → k) (U : ℕ → k[X])
    (hUdeg : ∀ d < (ℓ - 1) / 2, (U d).natDegree ≤ d)
    (hUtop : ∀ d < (ℓ - 1) / 2, (d ! : k) * (U d).coeff d = e₁ ^ d * (e₁ - a))
    (h0 : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), Φ m 0 = algebraMap (ZMod ℓ) k (Rq ℓ q m))
    (h1 : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), ∀ d < (ℓ - 1) / 2,
      ((d + 1 : ℕ) : k) * Φ m (d + 1) = (m : k) * a * Φ m d + (U d).eval (m : k))
    (d : ℕ) (hd : d ≤ (ℓ - 1) / 2) :
    ∃ L : k[X], (∀ i, d < i + 2 → L.coeff i = 0) ∧ ∀ m ∈ Icc 1 ((ℓ - 1) / 2),
      (m : k) * ((d ! : k) * Φ m d) =
        a ^ d * (m : k) ^ (d + 1) * algebraMap (ZMod ℓ) k (Rq ℓ q m)
          + (e₁ ^ d - a ^ d) * (m : k) ^ d + (m : k) * L.eval (m : k) := by
  induction d with
  | zero =>
    refine ⟨0, fun _ _ => coeff_zero _, fun m hm => ?_⟩
    rw [h0 m hm]; simp
  | succ d ih =>
    obtain ⟨L, hL, hLv⟩ := ih (by omega)
    have hd' : d < (ℓ - 1) / 2 := by omega
    refine ⟨C a * X * L + (C (d ! : k) * U d - C (e₁ ^ d * (e₁ - a)) * X ^ d),
      fun i hi => ?_, fun m hm => ?_⟩
    · have hi' : d ≤ i := by omega
      rw [coeff_add, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
      have e1 : (X * L).coeff i = 0 := by
        rcases i with _ | j
        · exact coeff_X_mul_zero L
        · rw [coeff_X_mul]; exact hL j (by omega)
      rw [e1, mul_zero, zero_add]
      rcases Nat.eq_or_lt_of_le hi' with h | h
      · rw [← h]
        simp only [↓reduceIte]
        rw [hUtop d hd']; ring
      · have hne : i ≠ d := by omega
        simp only [hne, ↓reduceIte]
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hUdeg d hd') h)]; ring
    · have e := h1 m hm d hd'
      have e' := hLv m hm
      rw [Nat.factorial_succ, Nat.cast_mul]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
      linear_combination (m : k) * (d ! : k) * e + (m : k) * a * e'

/-- The vector attached to a family of coefficients `Φ m d`, a sequence `c` and a linear form `T`:
 its coordinate `m` is `(-A)^m · T(∑_{r=0}^{g} c_r m^r Φ m (g - r))`. -/
def tubeVec (ℓ : ℕ) {k : Type*} [CommRing k] [Algebra (ZMod ℓ) k] (A : ZMod ℓ)
    (T : k →ₗ[ZMod ℓ] ZMod ℓ) (c : ℕ → ZMod ℓ) (Φ : ℕ → ℕ → k) (m : ℕ) : ZMod ℓ :=
  (-A) ^ m * T (∑ r ∈ range ((ℓ - 1) / 2 + 1), c r • ((m : k) ^ r * Φ m ((ℓ - 1) / 2 - r)))

private theorem perR_aux {F : Type*} [Field F] (m D τ cr Ta R' δ TLm : F) (n r g' : ℕ)
    (hnr : n ≤ r) (hm0 : m ≠ 0) (hD0 : D ≠ 0)
    (h2 : m * (D * τ) = Ta * R' * m ^ (g' + 1 + 1) + (-δ * Ta - Ta) * m ^ (g' + 1)
      + TLm * m ^ (r + 1)) :
    cr * τ = m ^ n * (cr * D⁻¹ * m ^ (r - n) * TLm)
      + cr * D⁻¹ * Ta * (m ^ (g' + 1) * R' - (1 + δ) * m ^ g') := by
  have h3 : D * τ = Ta * R' * m ^ (g' + 1) + (-δ * Ta - Ta) * m ^ g' + TLm * m ^ r :=
    mul_left_cancel₀ hm0 (by linear_combination h2)
  have hpow : m ^ n * m ^ (r - n) = m ^ r := by rw [← pow_add, Nat.add_sub_cancel' hnr]
  have hDinv := mul_inv_cancel₀ hD0
  linear_combination (cr * D⁻¹) * h3 - (cr * τ) * hDinv - (cr * D⁻¹ * TLm) * hpow

/-- Auxiliary declaration. -/
theorem tubeVec_mem_FlagSpace [Fact ℓ.Prime] (A q δ : ZMod ℓ) (T : k →ₗ[ZMod ℓ] ZMod ℓ)
    (a e₁ : k) (hT : ∀ d, T (e₁ ^ d) = -δ * T (a ^ d)) (n : ℕ) (c : ℕ → ZMod ℓ)
    (hc : ∀ r < n, c r = 0) (Φ : ℕ → ℕ → k) (U : ℕ → k[X])
    (hUdeg : ∀ d < (ℓ - 1) / 2, (U d).natDegree ≤ d)
    (hUtop : ∀ d < (ℓ - 1) / 2, (d ! : k) * (U d).coeff d = e₁ ^ d * (e₁ - a))
    (h0 : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), Φ m 0 = algebraMap (ZMod ℓ) k (Rq ℓ q m))
    (h1 : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), ∀ d < (ℓ - 1) / 2,
      ((d + 1 : ℕ) : k) * Φ m (d + 1) = (m : k) * a * Φ m d + (U d).eval (m : k)) :
    tubeVec ℓ A T c Φ ∈ FlagSpace ℓ A q δ n := by
  have hℓ := (Fact.out : ℓ.Prime).two_le
  have key : ∀ d, ∃ L : k[X], d ≤ (ℓ - 1) / 2 → ((∀ i, d < i + 2 → L.coeff i = 0) ∧
      ∀ m ∈ Icc 1 ((ℓ - 1) / 2), (m : k) * ((d ! : k) * Φ m d) =
        a ^ d * (m : k) ^ (d + 1) * algebraMap (ZMod ℓ) k (Rq ℓ q m)
          + (e₁ ^ d - a ^ d) * (m : k) ^ d + (m : k) * L.eval (m : k)) := fun d => by
    by_cases hd : d ≤ (ℓ - 1) / 2
    · obtain ⟨L, h⟩ := tube_coeff_structure q a e₁ Φ U hUdeg hUtop h0 h1 d hd
      exact ⟨L, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose L hL using key
  refine ⟨fun m => (-A) ^ m * (∑ r ∈ range ((ℓ - 1) / 2 + 1),
      C (c r * ((((ℓ - 1) / 2 - r) ! : ℕ) : ZMod ℓ)⁻¹) * X ^ (r - n) *
        mapLin T (L ((ℓ - 1) / 2 - r))).eval (m : ZMod ℓ), ⟨_, ?_, fun m _ => rfl⟩,
    ∑ r ∈ range ((ℓ - 1) / 2 + 1),
      c r * ((((ℓ - 1) / 2 - r) ! : ℕ) : ZMod ℓ)⁻¹ * T (a ^ ((ℓ - 1) / 2 - r)),
    fun m hm => ?_⟩
  · intro i hi
    rw [finsetSum_coeff]
    refine sum_eq_zero fun r hr => ?_
    have hr' : r ≤ (ℓ - 1) / 2 := by have := mem_range.1 hr; omega
    by_cases hrn : r < n
    · simp [hc r hrn]
    · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      split_ifs with h
      · rw [coeff_mapLin, (hL ((ℓ - 1) / 2 - r) (by omega)).1 _ (by omega), map_zero, mul_zero]
      · rw [mul_zero]
  · obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
    have hm0 : (m : ZMod ℓ) ≠ 0 := natCast_ne_zero' hm1 (by omega)
    obtain ⟨g', hg'⟩ : ∃ g', (ℓ - 1) / 2 = g' + 1 := ⟨(ℓ - 1) / 2 - 1, by omega⟩
    have perR : ∀ r ∈ range ((ℓ - 1) / 2 + 1),
        T (c r • ((m : k) ^ r * Φ m ((ℓ - 1) / 2 - r))) =
          (m : ZMod ℓ) ^ n * (C (c r * ((((ℓ - 1) / 2 - r) ! : ℕ) : ZMod ℓ)⁻¹) * X ^ (r - n) *
            mapLin T (L ((ℓ - 1) / 2 - r))).eval (m : ZMod ℓ)
          + c r * ((((ℓ - 1) / 2 - r) ! : ℕ) : ZMod ℓ)⁻¹ * T (a ^ ((ℓ - 1) / 2 - r)) *
            ((m : ZMod ℓ) ^ ((ℓ - 1) / 2) * Rq ℓ q m -
              (1 + δ) * (m : ZMod ℓ) ^ ((ℓ - 1) / 2 - 1)) := by
      intro r hr
      have hr' : r ≤ (ℓ - 1) / 2 := by have := mem_range.1 hr; omega
      by_cases hrn : r < n
      · simp [hc r hrn]
      have hLv := (hL ((ℓ - 1) / 2 - r) (Nat.sub_le _ _)).2 m hm
      obtain ⟨d, hd⟩ : ∃ d, (ℓ - 1) / 2 - r = d := ⟨_, rfl⟩
      rw [hd] at hLv ⊢
      have hrd : r + d = g' + 1 := by omega
      rw [hg', Nat.add_sub_cancel]
      have e1 : (m : k) ^ r * (m : k) ^ (d + 1) = (m : k) ^ (g' + 1 + 1) := by
        rw [← pow_add, ← add_assoc, hrd]
      have e2 : (m : k) ^ r * (m : k) ^ d = (m : k) ^ (g' + 1) := by rw [← pow_add, hrd]
      have hk : (m : k) * ((d ! : k) * ((m : k) ^ r * Φ m d)) =
          a ^ d * algebraMap (ZMod ℓ) k (Rq ℓ q m) * (m : k) ^ (g' + 1 + 1)
            + (e₁ ^ d - a ^ d) * (m : k) ^ (g' + 1) + (L d).eval (m : k) * (m : k) ^ (r + 1) := by
        linear_combination (m : k) ^ r * hLv
          + (a ^ d * algebraMap (ZMod ℓ) k (Rq ℓ q m)) * e1 + (e₁ ^ d - a ^ d) * e2
      have h2 := congrArg T hk
      rw [map_natCast_mul', map_natCast_mul', map_add, map_add, map_mul_natCast_pow,
        map_mul_natCast_pow, map_mul_natCast_pow, map_mul_algebraMap, map_sub, hT,
        ← eval_mapLin] at h2
      rw [map_smul, smul_eq_mul, eval_mul, eval_mul, eval_C, eval_pow, eval_X]
      exact perR_aux _ _ _ _ _ _ _ _ n r g' (by omega) hm0 (factorial_ne_zero' (by omega)) h2
    beta_reduce
    unfold tubeVec
    rw [map_sum, sum_congr rfl perR, sum_add_distrib, ← mul_sum, ← sum_mul, eval_finsetSum,
      sVec_eq_Rq A q δ hm]
    ring

end Core

/-!
### Lemma 9, in the form that is consumed: a differential identity

What section 5 consumes is the first-order equation satisfied by `Φ_m = e^(mη) · w · ∑_{k=0}^{g}
(1/2)_k m^(-k-1) Y^(-k)` (`w² Y = q`, `Y = q + η - aπ`): `Φ_m' = m a Φ_m + e^(mη) w (η' - a)`.
Here it is proved as an identity in any commutative `𝔽_ℓ`-algebra `B` (in the application: power
series modulo `π^g`) between elements standing for the series and their derivatives. It is the
place where `2g + 1 = ℓ ≡ 0` is used.
-/

section Lemma9

variable {B : Type*} [CommRing B] [Algebra (ZMod ℓ) B]

/-- `s_k = (1/2)_k · m^(-k-1)`: the coefficient of `Y^(-k)` in `R_m(Y) · (Y/q)^(1/2)`. -/
def sCoeff (ℓ : ℕ) (m k : ℕ) : ZMod ℓ := pochHalf ℓ k * ((m : ZMod ℓ)⁻¹) ^ (k + 1)

theorem two_ne_zero' [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : (2 : ZMod ℓ) ≠ 0 := by
  have h := (Fact.out : ℓ.Prime).two_le
  have := natCast_ne_zero' (ℓ := ℓ) (N := 2) (by norm_num) (by omega)
  exact_mod_cast this

theorem sCoeff_succ [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {m : ℕ} (hm : (m : ZMod ℓ) ≠ 0) (k : ℕ) :
    (2 * (k : ZMod ℓ) + 1) * sCoeff ℓ m k = 2 * (m : ZMod ℓ) * sCoeff ℓ m (k + 1) := by
  have h2 := mul_inv_cancel₀ (two_ne_zero' hℓ)
  have hmi := mul_inv_cancel₀ hm
  unfold sCoeff pochHalf
  rw [prod_Icc_succ_top (by omega)]
  push_cast
  linear_combination
    ((∏ i ∈ Icc 1 k, ((i : ZMod ℓ) - 2⁻¹)) * ((m : ZMod ℓ)⁻¹) ^ (k + 1)) * h2
    - (2 * (∏ i ∈ Icc 1 k, ((i : ZMod ℓ) - 2⁻¹)) * ((m : ZMod ℓ)⁻¹) ^ (k + 1)
        * ((k : ZMod ℓ) + 1 - 2⁻¹)) * hmi

/-- The telescoping sum behind Lemma 9: `∑_{k=0}^{g} (2k+1) s_k v^(k+1) = 2m ∑_{k=0}^{g} s_k v^k - 2`.
The top term vanishes because `2g + 1 = ℓ`. -/
theorem sum_sCoeff [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {m : ℕ} (hm : (m : ZMod ℓ) ≠ 0) (v : B) :
    ∑ k ∈ range ((ℓ - 1) / 2 + 1),
        algebraMap (ZMod ℓ) B ((2 * (k : ZMod ℓ) + 1) * sCoeff ℓ m k) * v ^ (k + 1)
      = algebraMap (ZMod ℓ) B (2 * (m : ZMod ℓ)) *
          ∑ k ∈ range ((ℓ - 1) / 2 + 1), algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * v ^ k - 2 := by
  have hp := (Fact.out : ℓ.Prime).two_le
  have hodd : 2 * ((ℓ - 1) / 2) + 1 = ℓ := by
    have := Nat.Prime.eq_two_or_odd (Fact.out : ℓ.Prime); omega
  have htop : 2 * (((ℓ - 1) / 2 : ℕ) : ZMod ℓ) + 1 = 0 := by
    have h : ((2 * ((ℓ - 1) / 2) + 1 : ℕ) : ZMod ℓ) = 0 := by rw [hodd]; exact ZMod.natCast_self ℓ
    push_cast at h; exact h
  have h0 : algebraMap (ZMod ℓ) B (2 * (m : ZMod ℓ)) *
      (algebraMap (ZMod ℓ) B (sCoeff ℓ m 0) * v ^ 0) = 2 := by
    have e : 2 * (m : ZMod ℓ) * sCoeff ℓ m 0 = 2 := by
      have hmi := mul_inv_cancel₀ hm
      simp only [sCoeff, pochHalf, Icc_eq_empty_of_lt Nat.zero_lt_one, prod_empty, zero_add,
        pow_one, one_mul]
      linear_combination 2 * hmi
    rw [pow_zero, mul_one, ← map_mul, e, map_ofNat]
  rw [sum_range_succ, htop, zero_mul, map_zero, zero_mul, add_zero, sum_range_succ', mul_add, h0,
    add_sub_cancel_right, mul_sum]
  exact sum_congr rfl fun k _ => by rw [sCoeff_succ hℓ hm k, map_mul]; ring

/-- Assume the relations obtained by differentiating `v y = 1` (`r3`), `w² y = q` (`r4`) and `E =
 e^(mη)` (`r6`), and that `w` is invertible (`r5`). Then the derivative of `Φ = E · w · S`, `S =
 ∑_{k=0}^{g} s_k v^k`, namely `dE·w·S + E·dw·S + E·w·(S₁·dv)` with `S₁ = ∑ s_k · k · v^(k-1)`,
 equals `m·a·Φ + E·w·(dη - a)`. -/
theorem lemma9_differential [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {m : ℕ} (hm : (m : ZMod ℓ) ≠ 0)
    (E dE w dw wi v dv y dη a : B)
    (r1 : v * y = 1) (r3 : dv * y + v * (dη - a) = 0)
    (r4 : 2 * w * dw * y + w * w * (dη - a) = 0) (r5 : w * wi = 1)
    (r6 : dE = (m : B) * dη * E) :
    dE * w * (∑ k ∈ range ((ℓ - 1) / 2 + 1), algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * v ^ k)
      + E * dw * (∑ k ∈ range ((ℓ - 1) / 2 + 1), algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * v ^ k)
      + E * w * ((∑ k ∈ range ((ℓ - 1) / 2 + 1),
          algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * ((k : B) * v ^ (k - 1))) * dv)
    = (m : B) * a *
        (E * w * (∑ k ∈ range ((ℓ - 1) / 2 + 1), algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * v ^ k))
      + E * w * (dη - a) := by
  have hS1 : (∑ k ∈ range ((ℓ - 1) / 2 + 1),
      algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * ((k : B) * v ^ (k - 1))) * (v * v) =
      ∑ k ∈ range ((ℓ - 1) / 2 + 1), algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * ((k : B) * v ^ (k + 1)) := by
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    cases k with
    | zero => simp
    | succ j => simp only [Nat.add_sub_cancel]; ring
  have hT := sum_sCoeff (B := B) hℓ hm v
  have hT' : v * (∑ k ∈ range ((ℓ - 1) / 2 + 1), algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * v ^ k)
      + 2 * ((∑ k ∈ range ((ℓ - 1) / 2 + 1),
          algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * ((k : B) * v ^ (k - 1))) * (v * v))
      = 2 * (m : B) * (∑ k ∈ range ((ℓ - 1) / 2 + 1), algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * v ^ k)
        - 2 := by
    rw [hS1, show (2 : B) * (m : B) = algebraMap (ZMod ℓ) B (2 * (m : ZMod ℓ)) by
      rw [map_mul, map_ofNat, map_natCast], ← hT, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_mul, map_ofNat, map_natCast, map_one]; ring
  have h2 : (2 : B) * algebraMap (ZMod ℓ) B 2⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap (ZMod ℓ) B) 2, ← map_mul, mul_inv_cancel₀ (two_ne_zero' hℓ),
      map_one]
  have hdv : dv = -(v * v * (dη - a)) := by linear_combination v * r3 - dv * r1
  have hdw : 2 * dw + w * v * (dη - a) = 0 := by
    linear_combination (v * wi) * r4 - (2 * dw * y * v + w * v * (dη - a)) * r5 - (2 * dw) * r1
  generalize (∑ k ∈ range ((ℓ - 1) / 2 + 1), algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * v ^ k) = S
    at hT' ⊢
  generalize (∑ k ∈ range ((ℓ - 1) / 2 + 1),
    algebraMap (ZMod ℓ) B (sCoeff ℓ m k) * ((k : B) * v ^ (k - 1))) = S₁ at hT' ⊢
  rw [r6, hdv]
  linear_combination (algebraMap (ZMod ℓ) B 2⁻¹ * E * S) * hdw
    - (algebraMap (ZMod ℓ) B 2⁻¹ * E * w * (dη - a)) * hT'
    - ((m : B) * dη * E * w * S + E * dw * S + E * w * (S₁ * -(v * v * (dη - a)))
        - ((m : B) * a * (E * w * S) + E * w * (dη - a))) * h2

end Lemma9

/-! ### The interface and Theorem A -/

/-- the coefficient of `s`), elements `a` and `e₁`, the coefficients `c_r` of `(1 - e^t)ⁿ p(e^t)`,
 and the coefficients `Φ m d` of `π^d` in the image of the `m`-th coordinate of the logarithm. -/
structure TubeDatum (ℓ : ℕ) (q δ : ZMod ℓ) (n : ℕ) where
  /-- the residue ring of the field of definition of the point -/
  k : Type
  [commRing : CommRing k]
  [algebra : Algebra (ZMod ℓ) k]
  /-- Auxiliary declaration. -/
  T : k →ₗ[ZMod ℓ] ZMod ℓ
  /-- Auxiliary declaration. -/
  a : k
  /-- Auxiliary declaration. -/
  e₁ : k
  /-- the coefficients of `(1 - e^t)ⁿ p(e^t)` -/
  c : ℕ → ZMod ℓ
  /-- `Φ m d`: the coefficient of `π^d` of `e^(mη) R_m(q + η - aπ)` -/
  Φ : ℕ → ℕ → k
  /-- `U d` evaluated at `m`: the coefficient of `π^d` of `e^(mη) (Y/q)^(-1/2) (η' - a)` -/
  U : ℕ → k[X]
  T_pow : ∀ d, T (e₁ ^ d) = -δ * T (a ^ d)
  c_zero : ∀ r < n, c r = 0
  U_natDegree : ∀ d < (ℓ - 1) / 2, (U d).natDegree ≤ d
  U_coeff : ∀ d < (ℓ - 1) / 2, (d ! : k) * (U d).coeff d = e₁ ^ d * (e₁ - a)
  Φ_zero : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), Φ m 0 = algebraMap (ZMod ℓ) k (Rq ℓ q m)
  Φ_succ : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), ∀ d < (ℓ - 1) / 2,
    ((d + 1 : ℕ) : k) * Φ m (d + 1) = (m : k) * a * Φ m d + (U d).eval (m : k)

attribute [instance] TubeDatum.commRing TubeDatum.algebra

/-- The vector of `𝔽_ℓ^g` attached to a `TubeDatum`. -/
def TubeDatum.vec {q δ : ZMod ℓ} {n : ℕ} (D : TubeDatum ℓ q δ n) (A : ZMod ℓ) : ℕ → ZMod ℓ :=
  tubeVec ℓ A D.T D.c D.Φ

theorem TubeDatum.vec_mem_FlagSpace [Fact ℓ.Prime] {q δ : ZMod ℓ} {n : ℕ}
    (D : TubeDatum ℓ q δ n) (A : ZMod ℓ) : D.vec A ∈ FlagSpace ℓ A q δ n :=
  tubeVec_mem_FlagSpace A q δ D.T D.a D.e₁ D.T_pow n D.c D.c_zero D.Φ D.U D.U_natDegree
    D.U_coeff D.Φ_zero D.Φ_succ

/-- Auxiliary declaration. -/
structure LogLatticeModel (ℓ : ℕ) (A q δ : ZMod ℓ) where
  /-- the steps of the filtration, modulo `ℓ` -/
  Fil : ℕ → Set (ℕ → ZMod ℓ)
  trace_description : ∀ n, 1 ≤ n → ∀ v ∈ Fil n, ∃ Ds : List (TubeDatum ℓ q δ n),
    ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = (Ds.map fun D => D.vec A m).sum

/-- Auxiliary declaration. -/
theorem LogLatticeModel.theoremA [Fact ℓ.Prime] {A q δ : ZMod ℓ}
    (Λ : LogLatticeModel ℓ A q δ) {n : ℕ} (hn : 1 ≤ n) {v : ℕ → ZMod ℓ} (hv : v ∈ Λ.Fil n) :
    v ∈ FlagSpace ℓ A q δ n := by
  obtain ⟨Ds, h⟩ := Λ.trace_description n hn v hv
  exact mem_FlagSpace_of_eqOn
    (list_sum_mem_FlagSpace (fun D => D.vec A) Ds fun D _ => D.vec_mem_FlagSpace A) h

/-- Auxiliary declaration. -/
theorem LogLatticeModel.fil_two_killed [Fact ℓ.Prime] (hℓ7 : 7 ≤ ℓ) (A : ℤ)
    (hA : legendreSym ℓ A = -1) (hq : (fermatQuotient ℓ A : ZMod ℓ) ≠ 0)
    (Λ : LogLatticeModel ℓ (A : ZMod ℓ) (fermatQuotient ℓ A : ZMod ℓ) (deltaA ℓ A : ZMod ℓ))
    {v : ℕ → ZMod ℓ} (hv : v ∈ Λ.Fil 2) :
    Omega1 ℓ A (gammaA ℓ A) v = 0 ∧ Omega2 ℓ A (gammaA ℓ A) v = 0 :=
  Omega_eq_zero_of_mem_FlagSpace_two hℓ7 A hA hq (Λ.theoremA (by norm_num) hv)

/-- The first step of the filtration is killed by `Ω₁`. -/
theorem LogLatticeModel.fil_one_killed [Fact ℓ.Prime] (hℓ7 : 7 ≤ ℓ) (A : ℤ)
    (hA : legendreSym ℓ A = -1) (hq : (fermatQuotient ℓ A : ZMod ℓ) ≠ 0)
    (Λ : LogLatticeModel ℓ (A : ZMod ℓ) (fermatQuotient ℓ A : ZMod ℓ) (deltaA ℓ A : ZMod ℓ))
    {v : ℕ → ZMod ℓ} (hv : v ∈ Λ.Fil 1) : Omega1 ℓ A (gammaA ℓ A) v = 0 :=
  Omega1_eq_zero_of_mem_FlagSpace_one hℓ7 A hA hq (Λ.theoremA le_rfl hv)

end GenFermat.FiveFiveFlag
