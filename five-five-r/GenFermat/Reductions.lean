/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Statement
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic

/-!
# The conjecture: standard reductions

Kernel-checked versions of the classical reductions. None of this is new mathematics. Its job is
to fix, once and without ambiguity, exactly which statements remain to be proved.

## Main definitions

* `GenFermat.IsPrimitiveSolution p q r A B C`: positive, pairwise coprime `A`, `B`, `C` with
  `A ^ p + B ^ q = C ^ r`. The signature is `(p, q; r)`, the semicolon marking the right side.
* `GenFermat.IsReducedExponent n`: `n` is `4` or an odd prime.
* `GenFermat.OffDiagonal`: no primitive solution has a reduced signature other than `(p, p; p)`.

## Main results

* `GenFermat.IsSolution.isPrimitiveSolution`: with coefficients `1`, no common prime factor forces
  pairwise coprimality.
* `GenFermat.conjecture_iff_forall_reduced`: the conjecture is the nonexistence of primitive solutions
  with all three exponents in `{4} ∪ {odd primes}`.
* `GenFermat.not_isPrimitiveSolution_diagonal`: Fermat's Last Theorem for `n` excludes `(n, n; n)`;
  `GenFermat.not_isPrimitiveSolution_three` and `GenFermat.not_isPrimitiveSolution_four` are unconditional.
* `GenFermat.conjecture_iff`: **the conjecture is equivalent to Fermat's Last Theorem for primes
  `p ≥ 5` together with `GenFermat.OffDiagonal`.** Since the former is a theorem (Wiles, Taylor–Wiles),
  `GenFermat.OffDiagonal` is exactly what is open.
* `GenFermat.IsPrimitiveSolution.parity`: exactly one of the three bases is even.
* `GenFermat.IsSolution.one_lt_of_catalan`: Mihăilescu's theorem forces all bases to exceed `1`.
-/

@[expose] public section

namespace GenFermat

/-! ### Primitive solutions -/

/-- A primitive solution of signature `(p, q; r)`: positive, pairwise coprime `A`, `B`, `C` with
`A ^ p + B ^ q = C ^ r`. No condition is placed on the exponents here. -/
structure IsPrimitiveSolution (p q r A B C : ℕ) : Prop where
  A_pos : 0 < A
  B_pos : 0 < B
  C_pos : 0 < C
  eq : A ^ p + B ^ q = C ^ r
  coprime_AB : A.Coprime B
  coprime_AC : A.Coprime C
  coprime_BC : B.Coprime C

/-- Interchanging the two summands. There is no such symmetry moving the right-hand side. -/
theorem IsPrimitiveSolution.symm {p q r A B C : ℕ} (h : IsPrimitiveSolution p q r A B C) :
    IsPrimitiveSolution q p r B A C :=
  ⟨h.B_pos, h.A_pos, h.C_pos, by rw [add_comm]; exact h.eq, h.coprime_AB.symm, h.coprime_BC,
    h.coprime_AC⟩

/-- With coefficients `1`, a prime dividing two of the bases divides the third. So bases with no
common prime factor are pairwise coprime. -/
theorem pairwise_coprime_of_eq {A B C x y z : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (heq : A ^ x + B ^ y = C ^ z) (h : ¬HaveCommonPrimeFactor A B C) :
    A.Coprime B ∧ A.Coprime C ∧ B.Coprime C := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    obtain ⟨p, hp, hA, hB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hC : p ∣ C ^ z := heq ▸ dvd_add (dvd_pow hA hx) (dvd_pow hB hy)
    exact h ⟨p, hp, hA, hB, hp.dvd_of_dvd_pow hC⟩
  · by_contra hc
    obtain ⟨p, hp, hA, hC⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hB : p ∣ B ^ y := (Nat.dvd_add_right (dvd_pow hA hx)).mp (heq ▸ dvd_pow hC hz)
    exact h ⟨p, hp, hA, hp.dvd_of_dvd_pow hB, hC⟩
  · by_contra hc
    obtain ⟨p, hp, hB, hC⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hA : p ∣ A ^ x := (Nat.dvd_add_left (dvd_pow hB hy)).mp (heq ▸ dvd_pow hC hz)
    exact h ⟨p, hp, hp.dvd_of_dvd_pow hA, hB, hC⟩

/-- A counterexample is a primitive solution with its own exponents. -/
theorem IsSolution.isPrimitiveSolution {A B C x y z : ℕ} (hs : IsSolution A B C x y z)
    (h : ¬HaveCommonPrimeFactor A B C) : IsPrimitiveSolution x y z A B C := by
  obtain ⟨hAB, hAC, hBC⟩ := pairwise_coprime_of_eq (by have := hs.two_lt_x; omega)
    (by have := hs.two_lt_y; omega) (by have := hs.two_lt_z; omega) hs.eq h
  exact ⟨hs.A_pos, hs.B_pos, hs.C_pos, hs.eq, hAB, hAC, hBC⟩

/-- Coprime positive bases have no common prime factor. -/
theorem IsPrimitiveSolution.not_haveCommonPrimeFactor {p q r A B C : ℕ}
    (h : IsPrimitiveSolution p q r A B C) : ¬HaveCommonPrimeFactor A B C := by
  rintro ⟨ℓ, hℓ, hA, hB, -⟩
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨ℓ, hℓ, hA, hB⟩ h.coprime_AB

/-- Replacing each base by a power of itself divides the exponents accordingly: a primitive
solution of signature `(s * a, t * b; u * c)` gives one of signature `(s, t; u)`. -/
theorem IsPrimitiveSolution.of_mul {s t u a b c A B C : ℕ}
    (h : IsPrimitiveSolution (s * a) (t * b) (u * c) A B C) :
    IsPrimitiveSolution s t u (A ^ a) (B ^ b) (C ^ c) := by
  refine ⟨pow_pos h.A_pos _, pow_pos h.B_pos _, pow_pos h.C_pos _, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm a s, mul_comm b t, mul_comm c u]
    exact h.eq
  · exact Nat.Coprime.pow _ _ h.coprime_AB
  · exact Nat.Coprime.pow _ _ h.coprime_AC
  · exact Nat.Coprime.pow _ _ h.coprime_BC

/-! ### Reduced exponents -/

/-- The reduced exponents: `4` and the odd primes. -/
def IsReducedExponent (n : ℕ) : Prop :=
  n = 4 ∨ (n.Prime ∧ n ≠ 2)

theorem IsReducedExponent.two_lt {n : ℕ} (h : IsReducedExponent n) : 2 < n := by
  rcases h with rfl | ⟨hp, h2⟩
  · norm_num
  · have := hp.two_le
    omega

/-- Every integer greater than `2` is divisible by `4` or by an odd prime. -/
theorem exists_isReducedExponent_dvd {n : ℕ} (hn : 2 < n) :
    ∃ s : ℕ, IsReducedExponent s ∧ s ∣ n := by
  by_cases h4 : 4 ∣ n
  · exact ⟨4, Or.inl rfl, h4⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hn h4
    have hk : 2 ≤ k := by
      by_contra hk
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp at hn
    exact h4 (pow_dvd_pow 2 hk)
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  refine ⟨p, Or.inr ⟨hp, ?_⟩, hpm.trans (dvd_mul_left _ _)⟩
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)

/-- **Reduction to exponents in `{4} ∪ {odd primes}`.** `GenFermat.Conjecture` holds iff there is no
primitive solution all of whose exponents are `4` or odd primes. -/
theorem conjecture_iff_forall_reduced :
    Conjecture ↔ ∀ p q r : ℕ, IsReducedExponent p → IsReducedExponent q → IsReducedExponent r →
      ∀ A B C : ℕ, ¬IsPrimitiveSolution p q r A B C := by
  constructor
  · intro h p q r hp hq hr A B C hsol
    exact hsol.not_haveCommonPrimeFactor
      (h A B C p q r ⟨hsol.A_pos, hsol.B_pos, hsol.C_pos, hp.two_lt, hq.two_lt, hr.two_lt, hsol.eq⟩)
  · intro h A B C x y z hs
    by_contra hn
    obtain ⟨s, hs', a, rfl⟩ := exists_isReducedExponent_dvd hs.two_lt_x
    obtain ⟨t, ht', b, rfl⟩ := exists_isReducedExponent_dvd hs.two_lt_y
    obtain ⟨u, hu', c, rfl⟩ := exists_isReducedExponent_dvd hs.two_lt_z
    exact h s t u hs' ht' hu' _ _ _ (hs.isPrimitiveSolution hn).of_mul

/-! ### The diagonal: Fermat's Last Theorem -/

/-- Fermat's Last Theorem for `n` excludes every positive solution of `A ^ x + B ^ y = C ^ z`
whose three exponents are all multiples of `n`, coprime or not. -/
theorem ne_of_fermatLastTheoremFor {n a b c A B C : ℕ} (hn : FermatLastTheoremFor n)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    A ^ (n * a) + B ^ (n * b) ≠ C ^ (n * c) := by
  rw [mul_comm n a, mul_comm n b, mul_comm n c, pow_mul, pow_mul, pow_mul]
  exact hn _ _ _ (pow_pos hA _).ne' (pow_pos hB _).ne' (pow_pos hC _).ne'

/-- Fermat's Last Theorem for `n` excludes the diagonal signature `(n, n; n)`. -/
theorem not_isPrimitiveSolution_diagonal {n A B C : ℕ} (hn : FermatLastTheoremFor n) :
    ¬IsPrimitiveSolution n n n A B C := fun h =>
  hn A B C h.A_pos.ne' h.B_pos.ne' h.C_pos.ne' h.eq

/-- There is no primitive solution of signature `(3, 3; 3)` (Euler; Mathlib's
`fermatLastTheoremThree`). -/
theorem not_isPrimitiveSolution_three {A B C : ℕ} : ¬IsPrimitiveSolution 3 3 3 A B C :=
  not_isPrimitiveSolution_diagonal fermatLastTheoremThree

/-- There is no primitive solution of signature `(4, 4; 4)` (Fermat; Mathlib's
`fermatLastTheoremFour`). -/
theorem not_isPrimitiveSolution_four {A B C : ℕ} : ¬IsPrimitiveSolution 4 4 4 A B C :=
  not_isPrimitiveSolution_diagonal fermatLastTheoremFour

/-- `GenFermat.Conjecture` implies Fermat's Last Theorem for every exponent greater than `2`. -/
theorem Conjecture.fermatLastTheoremFor (h : Conjecture) {n : ℕ} (hn : 2 < n) :
    FermatLastTheoremFor n := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b c ha hb hc heq
    obtain ⟨p, hp, ⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := h a b c n n n
      ⟨Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb, Nat.pos_of_ne_zero hc, hn, hn, hn, heq⟩
    have ha' : a' ≠ 0 := by rintro rfl; simp at ha
    have hb' : b' ≠ 0 := by rintro rfl; simp at hb
    have hc' : c' ≠ 0 := by rintro rfl; simp at hc
    have hlt : a' < p * a' := by
      have := hp.two_le
      have := Nat.pos_of_ne_zero ha'
      nlinarith
    refine ih a' hlt b' c' ha' hb' hc' ?_
    have hpn : 0 < p ^ n := pow_pos hp.pos n
    rw [mul_pow, mul_pow, mul_pow, ← mul_add] at heq
    exact Nat.eq_of_mul_eq_mul_left hpn heq

/-- `GenFermat.Conjecture` implies Fermat's Last Theorem. -/
theorem Conjecture.fermatLastTheorem (h : Conjecture) : FermatLastTheorem :=
  fun _ hn => h.fermatLastTheoremFor hn

/-! ### What is open -/

/-- **The open part of `GenFermat.Conjecture`**: no primitive solution has a signature `(p, q; r)`
with all exponents in `{4} ∪ {odd primes}` and not all three equal. -/
def OffDiagonal : Prop :=
  ∀ p q r : ℕ, IsReducedExponent p → IsReducedExponent q → IsReducedExponent r →
    ¬(p = q ∧ q = r) → ∀ A B C : ℕ, ¬IsPrimitiveSolution p q r A B C

/-- **`GenFermat.Conjecture` is Fermat's Last Theorem for primes `p ≥ 5` together with
`GenFermat.OffDiagonal`.** Exponents `3` and `4` need no hypothesis: Mathlib proves those cases. -/
theorem conjecture_iff :
    Conjecture ↔ (∀ p : ℕ, p.Prime → 5 ≤ p → FermatLastTheoremFor p) ∧ OffDiagonal := by
  constructor
  · intro h
    refine ⟨fun p _ hp5 => h.fermatLastTheoremFor (by omega), ?_⟩
    intro p q r hp hq hr _ A B C
    exact conjecture_iff_forall_reduced.mp h p q r hp hq hr A B C
  · rintro ⟨hflt, hoff⟩
    rw [conjecture_iff_forall_reduced]
    intro p q r hp hq hr A B C hsol
    by_cases hdiag : p = q ∧ q = r
    · obtain ⟨rfl, rfl⟩ := hdiag
      rcases hp with rfl | ⟨hprime, h2⟩
      · exact not_isPrimitiveSolution_four hsol
      · by_cases h3 : p = 3
        · subst h3
          exact not_isPrimitiveSolution_three hsol
        · have h5 : 5 ≤ p := by
            have h2' := hprime.two_le
            have h4 : p ≠ 4 := by rintro rfl; norm_num at hprime
            omega
          exact not_isPrimitiveSolution_diagonal (hflt p hprime h5) hsol
    · exact hoff p q r hp hq hr hdiag A B C hsol

/-- Given Fermat's Last Theorem, `GenFermat.Conjecture` is exactly `GenFermat.OffDiagonal`. -/
theorem conjecture_iff_offDiagonal (hflt : FermatLastTheorem) : Conjecture ↔ OffDiagonal :=
  ⟨fun h => (conjecture_iff.mp h).2,
    fun h => conjecture_iff.mpr ⟨fun p _ hp5 => hflt p (by omega), h⟩⟩

/-! ### Parity -/

/-- In a primitive solution with nonzero exponents, exactly one of the three bases is even. -/
theorem IsPrimitiveSolution.parity {p q r A B C : ℕ} (h : IsPrimitiveSolution p q r A B C)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    (Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C) := by
  have hcop : ∀ {m n : ℕ}, m.Coprime n → ¬(Even m ∧ Even n) := by
    rintro m n hmn ⟨hm, hn⟩
    have h2 : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (even_iff_two_dvd.mp hm) (even_iff_two_dvd.mp hn)
    rw [Nat.Coprime.gcd_eq_one hmn] at h2
    omega
  have hAB := hcop h.coprime_AB
  have hAC := hcop h.coprime_AC
  have hBC := hcop h.coprime_BC
  have key : Even (C ^ r) ↔ (Even (A ^ p) ↔ Even (B ^ q)) := by rw [← h.eq, Nat.even_add]
  simp only [Nat.even_pow, hp, hq, hr, ne_eq, not_false_eq_true, and_true] at key
  simp only [← Nat.not_even_iff_odd]
  tauto

/-! ### Unit bases -/

/-- **Mihăilescu's theorem** (Catalan's conjecture), as a proposition: the only consecutive
perfect powers are `8` and `9`. It is a theorem (Mihăilescu 2004) not yet available in Lean, so
results depending on it take it as an explicit hypothesis, never as an axiom. -/
def CatalanMihailescu : Prop :=
  ∀ x y m n : ℕ, 0 < x → 0 < y → 1 < m → 1 < n → x ^ m = y ^ n + 1 →
    x = 3 ∧ m = 2 ∧ y = 2 ∧ n = 3

/-- Given Mihăilescu's theorem, every base of a solution exceeds `1`, with no coprimality
assumption. The exception `1 + 2 ^ 3 = 3 ^ 2` has an exponent `2`. -/
theorem IsSolution.one_lt_of_catalan {A B C x y z : ℕ} (hcat : CatalanMihailescu)
    (hs : IsSolution A B C x y z) : 1 < A ∧ 1 < B ∧ 1 < C := by
  have hx := hs.two_lt_x
  have hy := hs.two_lt_y
  have hz := hs.two_lt_z
  have hApow : 1 ≤ A ^ x := Nat.one_le_pow _ _ hs.A_pos
  have hBpow : 1 ≤ B ^ y := Nat.one_le_pow _ _ hs.B_pos
  refine ⟨?_, ?_, ?_⟩
  · by_contra hA
    have hA1 : A = 1 := by have := hs.A_pos; omega
    have heq := hs.eq
    rw [hA1, one_pow, add_comm] at heq
    have := (hcat C B z y hs.C_pos hs.B_pos (by omega) (by omega) heq.symm).2.1
    omega
  · by_contra hB
    have hB1 : B = 1 := by have := hs.B_pos; omega
    have heq := hs.eq
    rw [hB1, one_pow] at heq
    have := (hcat C A z x hs.C_pos hs.A_pos (by omega) (by omega) heq.symm).2.1
    omega
  · by_contra hC
    have hC1 : C = 1 := by have := hs.C_pos; omega
    have heq := hs.eq
    rw [hC1, one_pow] at heq
    omega

end GenFermat

end
