/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeKnown
import Mathlib.Tactic

/-!
# The congruence H5 (KN-D3) at `n = 2`, its reduction for every even `n`, KN-D4 and KN-D5

* `KN_D3_two`: for a prime `r ≥ 7` and a Dirichlet character `χ` modulo `5r` with values in
  `ℤ_r` and `χ(a) ≡ χ₅(a) ā ^ (-1) (mod r)` on units (the residue of `χ₅ ω⁻¹`),
  `B_{1,χ⁻¹} ≡ B_{2,χ₅} / 2 (mod r)`. `hB_of_chi5_omega_inv`: `B_{1,χ⁻¹}` is an `r`-adic unit,
  the hypothesis `hB` of `not_clNonzeroStd_of_mazurWiles` at `ν = -1`.
* `KN_D3_of_reduced`: the same congruence for every even `n ≥ 2`, from `H5Reduced r n`, a
  statement about one rational number (`H5Reduced_two` proves it at `n = 2`).
* Method: the multiplier identity `S = ψ(b) (b S - 5 r T)` (`sum_mul_val_eq`) for
  `S = ∑ ψ(a) a`, `T = ∑ ψ(a) ⌊b a / 5r⌋`; at `b = 2` the sum `T` is read modulo `r` from the
  exact identity `∑_{5r/2 < i < 5r} χ₅(i) i = 1` (`H5Eint_two_two`). No Teichmüller character
  is used: only the residue of the character modulo `r`.
* `KN_D4`: `[F : ℚ] = 2 (r - 1)`; `hdeg_of_KN_D4`: `r ∤ [F : ℚ]`.
* `not_clNonzeroStd_neg_one_of_mazurWiles`: the deduction at `ν = -1` without `hB`, `hdeg`.
* `KN_D5_comm`, `KN_D5_zeta_hom`, `KN_D5_sign_hom`: the automorphism group of `ℚ(ζ_r, √A)` is
  abelian, and `f ↦ k(f)` (`f ζ = ζ ^ k(f)`) and `f ↦ ε(f)` (`f √A = ε(f) √A`) are
  homomorphisms. `KN_D5_eigen`: with `Φ(f) = ε(f) k(f) ^ ν`, `ClNonzeroStd r A ν` holds exactly
  when the `Φ`-part of `Cl(F)[r]` is non-zero.
-/

@[expose] public section

open Finset GenFermat.FiveFive

namespace GenFermat.Bridge


/-! ## 1. The quadratic character modulo 5 on blocks -/

theorem chi5_mod5 (a : ℕ) : chi5 a = chi5 (a % 5) := by simp [chi5]

theorem chi5_five_mul_add (q j : ℕ) : chi5 (5 * q + j) = chi5 j := by
  rw [chi5_mod5, Nat.mul_add_mod, ← chi5_mod5]

/-- `∑_{5k+3 ≤ i < 5(2k+1)} χ₅(i) i = 1`. -/
theorem sum_Ico_chi5_mul (k : ℕ) :
    ∑ i ∈ Ico (5 * k + 3) (5 * (2 * k + 1)), chi5 i * (i : ℤ) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 := sum_Ico_consecutive (fun i => chi5 i * (i : ℤ))
      (show 5 * k + 3 ≤ 5 * (k + 1) + 3 by omega)
      (show 5 * (k + 1) + 3 ≤ 5 * (2 * (k + 1) + 1) by omega)
    have h2 := sum_Ico_consecutive (fun i => chi5 i * (i : ℤ))
      (show 5 * k + 3 ≤ 5 * (2 * k + 1) by omega)
      (show 5 * (2 * k + 1) ≤ 5 * (2 * (k + 1) + 1) by omega)
    have hA : ∑ i ∈ Ico (5 * k + 3) (5 * (k + 1) + 3), chi5 i * (i : ℤ) = 0 := by
      rw [sum_Ico_eq_sum_range, show 5 * (k + 1) + 3 - (5 * k + 3) = 5 by omega]
      simp only [sum_range_succ, sum_range_zero, add_assoc, chi5_five_mul_add]
      simp [chi5]
      ring
    have hB : ∑ i ∈ Ico (5 * (2 * k + 1)) (5 * (2 * (k + 1) + 1)), chi5 i * (i : ℤ) = 0 := by
      rw [sum_Ico_eq_sum_range, show 5 * (2 * (k + 1) + 1) - 5 * (2 * k + 1) = 10 by omega]
      simp only [sum_range_succ, sum_range_zero, chi5_five_mul_add]
      simp [chi5]
      ring
    linarith

/-! ## 2. The integer side -/

/-- The integer `E(r, n, b) = ∑_{0 ≤ i < 5r} χ₅(i) · i ^ (n - 1) · ⌊b i / (5 r)⌋`. -/
def H5Eint (r n b : ℕ) : ℤ :=
  ∑ i ∈ range (5 * r), chi5 i * (i : ℤ) ^ (n - 1) * ((b * i / (5 * r) : ℕ) : ℤ)

/-- `E(r, 2, 2) = 1` for every odd `r`. -/
theorem H5Eint_two_two {r : ℕ} (hr : Odd r) : H5Eint r 2 2 = 1 := by
  obtain ⟨k, rfl⟩ := hr
  have hN : 5 * (2 * k + 1) = 5 * (2 * k + 1) := rfl
  unfold H5Eint
  rw [← sum_range_add_sum_Ico _ (show 5 * k + 3 ≤ 5 * (2 * k + 1) by omega)]
  have h0 : ∑ i ∈ range (5 * k + 3), chi5 i * (i : ℤ) ^ (2 - 1) *
      ((2 * i / (5 * (2 * k + 1)) : ℕ) : ℤ) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [Nat.div_eq_of_lt (by omega)]
    simp
  rw [h0, zero_add, ← sum_Ico_chi5_mul k]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Ico] at hi
  have h1 : 2 * i / (5 * (2 * k + 1)) = 1 := by
    apply le_antisymm
    · rw [Nat.lt_succ_iff.symm, Nat.div_lt_iff_lt_mul (by omega)]; omega
    · rw [Nat.le_div_iff_mul_le (by omega)]; omega
  rw [h1]
  simp

/-! ## 3. Residues and norms in `ℤ_[r]` -/

section Padic

variable {r : ℕ} [hr : Fact r.Prime]

theorem norm_lt_one_of_toZMod_eq_zero {x : ℤ_[r]} (h : PadicInt.toZMod x = 0) : ‖x‖ < 1 := by
  have hx : x ∈ RingHom.ker (PadicInt.toZMod (p := r)) := h
  rw [PadicInt.ker_toZMod] at hx
  exact PadicInt.mem_nonunits.1 hx

theorem toZMod_eq_zero_of_norm_lt_one {x : ℤ_[r]} (h : ‖x‖ < 1) : PadicInt.toZMod x = 0 := by
  have hx : x ∈ IsLocalRing.maximalIdeal ℤ_[r] := PadicInt.mem_nonunits.2 h
  rw [← PadicInt.ker_toZMod] at hx
  exact hx

theorem norm_eq_one_of_toZMod_ne_zero {x : ℤ_[r]} (h : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one x) (not_lt.1 fun h' => h (toZMod_eq_zero_of_norm_lt_one h'))

/-- A sum over `ZMod N` of a function of the representative is a sum over `0 ≤ i < N`. -/
theorem sum_zmod_val {M : Type*} [AddCommMonoid M] {N : ℕ} [NeZero N] (F : ℕ → M) :
    ∑ a : ZMod N, F a.val = ∑ i ∈ range N, F i := by
  refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.2 (ZMod.val_lt a))
    (fun a _ b _ h => ZMod.val_injective N h) (fun i hi => ⟨(i : ZMod N), mem_univ _,
      ZMod.val_cast_of_lt (mem_range.1 hi)⟩) (fun _ _ => rfl)

variable [NeZero r]

/-- The residue of `ψ` everywhere, from its residue on units, for `n ≥ 2`. -/
theorem toZMod_apply_of_units {n : ℕ} (hn : 2 ≤ n) (ψ : DirichletCharacter ℤ_[r] (5 * r))
    (hψ : ∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (ψ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) * (((a : ZMod (5 * r)).val : ℕ) : ZMod r) ^ (n - 1))
    (a : ZMod (5 * r)) :
    PadicInt.toZMod (ψ a) = (chi5 a.val : ZMod r) * ((a.val : ℕ) : ZMod r) ^ (n - 1) := by
  by_cases ha : IsUnit a
  · exact hψ ha.unit
  · rw [MulChar.map_nonunit ψ ha, map_zero]
    have hc : ¬ Nat.Coprime a.val (5 * r) := by
      intro h
      apply ha
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.isUnit_iff_coprime _ _).2 h
    rw [Nat.coprime_mul_iff_right, not_and_or] at hc
    rcases hc with h5 | hrr
    · have h5' : 5 ∣ a.val := by
        by_contra h
        exact h5 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h).symm
      have : chi5 a.val = 0 := by
        rw [chi5_mod5, Nat.mod_eq_zero_of_dvd h5']; rfl
      rw [this]; simp
    · have hd : r ∣ a.val := by
        by_contra h
        exact hrr ((Nat.Prime.coprime_iff_not_dvd hr.out).2 h).symm
      rw [(ZMod.natCast_eq_zero_iff _ _).2 hd, zero_pow (by omega), mul_zero]

/-- **The multiplier identity.** For `b` a unit modulo `5r`, with `S = ∑_a ψ(a) a` and
`T = ∑_a ψ(a) ⌊b a / (5r)⌋`: `S = ψ(b) (b S - 5 r T)`. -/
theorem sum_mul_val_eq (ψ : DirichletCharacter ℤ_[r] (5 * r)) {b : ℕ}
    (hbu : IsUnit (b : ZMod (5 * r))) (hbN : b < 5 * r) :
    ∑ a : ZMod (5 * r), ψ a * (a.val : ℤ_[r]) = ψ b * ((b : ℤ_[r]) *
      ∑ a : ZMod (5 * r), ψ a * (a.val : ℤ_[r]) - ((5 * r : ℕ) : ℤ_[r]) *
      ∑ a : ZMod (5 * r), ψ a * ((b * a.val / (5 * r) : ℕ) : ℤ_[r])) := by
  have hperm := Equiv.sum_comp (Units.mulLeft hbu.unit) (fun a => ψ a * (a.val : ℤ_[r]))
  conv_lhs => rw [← hperm]
  rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hval : (Units.mulLeft hbu.unit a).val = b * a.val % (5 * r) := by
    rw [Units.mulLeft_apply, IsUnit.unit_spec, ZMod.val_mul, ZMod.val_cast_of_lt hbN]
  have hmod := congrArg (Nat.cast : ℕ → ℤ_[r]) (Nat.mod_add_div (b * a.val) (5 * r))
  push_cast at hmod
  rw [hval, Units.mulLeft_apply, IsUnit.unit_spec, map_mul]
  push_cast
  linear_combination (ψ (b : ZMod (5 * r)) * ψ a) * hmod

/-- `B1 ψ = (5r)⁻¹ S`, the sum read in `ℚ_r`. -/
theorem B1_eq_inv_mul (ψ : DirichletCharacter ℤ_[r] (5 * r)) :
    B1 ψ = ((5 * r : ℕ) : ℚ_[r])⁻¹ *
      ((∑ a : ZMod (5 * r), ψ a * (a.val : ℤ_[r]) : ℤ_[r]) : ℚ_[r]) := by
  unfold B1
  rw [PadicInt.coe_sum]
  push_cast
  rfl

/-- **The reduced form of H5** (a statement about one rational number): there is a multiplier
`0 < b < 5r` prime to `5r` with `χ₅(b) b ^ n ≢ 1 (mod r)`, the number `β = B_{n,χ₅} / n` is
`r`-integral, and `χ₅(b) b ^ (n - 1) E(r, n, b) + β (1 - χ₅(b) b ^ n) ≡ 0 (mod r)`. -/
def H5Reduced (r n : ℕ) [Fact r.Prime] : Prop :=
  ∃ b : ℕ, b < 5 * r ∧ Nat.Coprime b (5 * r) ∧ ¬(r : ℤ) ∣ chi5 b * (b : ℤ) ^ n - 1 ∧
    ‖((Bchi5 n / n : ℚ) : ℚ_[r])‖ ≤ 1 ∧
    ‖((((chi5 b * (b : ℤ) ^ (n - 1) * H5Eint r n b : ℤ) : ℚ) +
        Bchi5 n / n * ((1 - chi5 b * (b : ℤ) ^ n : ℤ) : ℚ) : ℚ) : ℚ_[r])‖ < 1

/-- **H5 from its reduced form**, for a character `ψ` modulo `5r` with
`ψ(a) ≡ χ₅(a) a ^ (n - 1) (mod r)` on units. -/
theorem B1_sub_lt_one_of_reduced {n : ℕ} (hn : 2 ≤ n) (ψ : DirichletCharacter ℤ_[r] (5 * r))
    (hψ : ∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (ψ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) * (((a : ZMod (5 * r)).val : ℕ) : ZMod r) ^ (n - 1))
    (h : H5Reduced r n) : ‖B1 ψ - ((Bchi5 n / n : ℚ) : ℚ_[r])‖ < 1 := by
  obtain ⟨b, hbN, hcop, hbr, hβ, hX⟩ := h
  have hbu : IsUnit (b : ZMod (5 * r)) := (ZMod.isUnit_iff_coprime b (5 * r)).2 hcop
  have hid := sum_mul_val_eq ψ hbu hbN
  have hψb : PadicInt.toZMod (ψ b) = ((chi5 b * (b : ℤ) ^ (n - 1) : ℤ) : ZMod r) := by
    rw [toZMod_apply_of_units hn ψ hψ, ZMod.val_cast_of_lt hbN]
    push_cast; rfl
  have hT : PadicInt.toZMod (∑ a : ZMod (5 * r), ψ a * ((b * a.val / (5 * r) : ℕ) : ℤ_[r]))
      = ((H5Eint r n b : ℤ) : ZMod r) := by
    simp only [map_sum, map_mul, map_natCast, toZMod_apply_of_units hn ψ hψ]
    rw [sum_zmod_val (fun i => (chi5 i : ZMod r) * ((i : ℕ) : ZMod r) ^ (n - 1) *
      ((b * i / (5 * r) : ℕ) : ZMod r)), H5Eint, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast]
  rw [B1_eq_inv_mul]
  generalize (∑ a : ZMod (5 * r), ψ a * (a.val : ℤ_[r])) = S at hid ⊢
  generalize (∑ a : ZMod (5 * r), ψ a * ((b * a.val / (5 * r) : ℕ) : ℤ_[r])) = T at hid hT ⊢
  generalize ψ b = w at hid hψb ⊢
  generalize hc : chi5 b * (b : ℤ) ^ (n - 1) = c at hψb hX
  generalize hE : H5Eint r n b = E at hT hX
  generalize hβdef : Bchi5 n / n = β at hβ hX ⊢
  have hpow : ∀ {R : Type} [CommRing R] (x : R), x ^ n = x * x ^ (n - 1) := fun x => by
    rw [← pow_succ']; congr 1; omega
  set D : ℤ_[r] := 1 - (b : ℤ_[r]) * w with hDdef
  have hD : PadicInt.toZMod D = -((chi5 b * (b : ℤ) ^ n - 1 : ℤ) : ZMod r) := by
    rw [hDdef, map_sub, map_one, map_mul, map_natCast, hψb, ← hc]
    push_cast
    linear_combination (chi5 b : ZMod r) * hpow (b : ZMod r)
  have hDne : PadicInt.toZMod D ≠ 0 := by
    rw [hD, neg_ne_zero, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hbr
  have hDn : ‖(D : ℚ_[r])‖ = 1 := by
    rw [← PadicInt.norm_def]; exact norm_eq_one_of_toZMod_ne_zero hDne
  have hDq : (D : ℚ_[r]) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hDn; exact zero_ne_one hDn
  have hN : ((5 * r : ℕ) : ℚ_[r]) ≠ 0 := by
    have : 5 * r ≠ 0 := NeZero.ne _
    exact_mod_cast this
  have hSD : S * D = -(((5 * r : ℕ) : ℤ_[r]) * w * T) := by
    rw [hDdef]; linear_combination hid
  have hSDq : (S : ℚ_[r]) * (D : ℚ_[r]) = -(((5 * r : ℕ) : ℚ_[r]) * (w : ℚ_[r]) * (T : ℚ_[r])) := by
    have := congrArg (fun x : ℤ_[r] => (x : ℚ_[r])) hSD
    push_cast at this ⊢
    exact this
  -- the three small pieces
  set X : ℚ_[r] := ((((c * E : ℤ) : ℚ) + β * ((1 - chi5 b * (b : ℤ) ^ n : ℤ) : ℚ) : ℚ) : ℚ_[r])
    with hXdef
  set Y : ℤ_[r] := (c : ℤ_[r]) * (E : ℤ_[r]) - w * T with hYdef
  have hY : ‖(Y : ℚ_[r])‖ < 1 := by
    rw [← PadicInt.norm_def]
    apply norm_lt_one_of_toZMod_eq_zero
    rw [hYdef, map_sub, map_mul, map_mul, map_intCast, map_intCast, hψb, hT, sub_self]
  set Z : ℤ_[r] := w - (c : ℤ_[r]) with hZdef
  have hZ : ‖(Z : ℚ_[r])‖ < 1 := by
    rw [← PadicInt.norm_def]
    apply norm_lt_one_of_toZMod_eq_zero
    rw [hZdef, map_sub, map_intCast, hψb, sub_self]
  have hbn : ‖((b : ℤ_[r]) : ℚ_[r])‖ ≤ 1 := by rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  have hW : ‖(β : ℚ_[r]) * ((b : ℤ_[r]) : ℚ_[r]) * (Z : ℚ_[r])‖ < 1 := by
    rw [norm_mul, norm_mul]
    calc ‖(β : ℚ_[r])‖ * ‖((b : ℤ_[r]) : ℚ_[r])‖ * ‖(Z : ℚ_[r])‖
        ≤ 1 * 1 * ‖(Z : ℚ_[r])‖ := by gcongr
      _ < 1 := by rw [one_mul, one_mul]; exact hZ
  -- the identity
  have hkey : ((((5 * r : ℕ) : ℚ_[r])⁻¹ * (S : ℚ_[r]) - (β : ℚ_[r])) * (D : ℚ_[r]))
      = -X + (Y : ℚ_[r]) + (β : ℚ_[r]) * ((b : ℤ_[r]) : ℚ_[r]) * (Z : ℚ_[r]) := by
    have hinv : ((5 : ℚ_[r]) * r)⁻¹ * (5 * r) = 1 := inv_mul_cancel₀ (by exact_mod_cast hN)
    have hc' : (chi5 b : ℚ_[r]) * (b : ℚ_[r]) ^ (n - 1) = (c : ℚ_[r]) := by
      rw [← hc]; push_cast; rfl
    have hSDq' := hSDq
    rw [hDdef] at hSDq'
    rw [hXdef, hYdef, hZdef, hDdef]
    push_cast at hSDq' ⊢
    linear_combination ((5 : ℚ_[r]) * r)⁻¹ * hSDq' + (-((w : ℚ_[r]) * (T : ℚ_[r]))) * hinv
      + (-(β : ℚ_[r]) * (chi5 b : ℚ_[r])) * hpow (b : ℚ_[r]) + (-(β : ℚ_[r]) * (b : ℚ_[r])) * hc'
  have hnorm := congrArg norm hkey
  rw [norm_mul, hDn, mul_one] at hnorm
  rw [hnorm]
  calc ‖-X + (Y : ℚ_[r]) + (β : ℚ_[r]) * ((b : ℤ_[r]) : ℚ_[r]) * (Z : ℚ_[r])‖
      ≤ max (max ‖-X‖ ‖(Y : ℚ_[r])‖) ‖(β : ℚ_[r]) * ((b : ℤ_[r]) : ℚ_[r]) * (Z : ℚ_[r])‖ :=
        (Padic.nonarchimedean _ _).trans (max_le_max_right _ (Padic.nonarchimedean _ _))
    _ < 1 := by
        rw [norm_neg]
        exact max_lt (max_lt hX hY) hW

omit [NeZero r] in
/-- `‖(m : ℚ_[r])‖ = 1` for a natural number `m` that `r` does not divide. -/
theorem norm_natCast_eq_one {m : ℕ} (hm : ¬ r ∣ m) : ‖(m : ℚ_[r])‖ = 1 := by
  have h := norm_eq_one_of_toZMod_ne_zero (r := r) (x := (m : ℤ_[r])) (by
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hm)
  rwa [PadicInt.norm_def, PadicInt.coe_natCast] at h

omit [NeZero r] in
/-- **The reduced form holds at `n = 2`** for every prime `r ≥ 7`, with the multiplier `b = 2`. -/
theorem H5Reduced_two (h7 : 7 ≤ r) : H5Reduced r 2 := by
  have hB2 : Bchi5 2 = 4 / 5 := by rw [Bchi5_eq]; decide +kernel
  have hodd : Odd r := hr.out.odd_of_ne_two (by omega)
  have h2 : ¬ r ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h5 : ¬ r ∣ 5 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hchi2 : chi5 2 = -1 := by decide
  refine ⟨2, by omega, ?_, ?_, ?_, ?_⟩
  · exact Nat.Coprime.mul_right (by norm_num)
      ((Nat.coprime_primes Nat.prime_two hr.out).2 (by omega))
  · rw [hchi2]
    intro h
    have : (r : ℤ) ∣ 5 := by
      have := dvd_neg.2 h; norm_num at this; exact this
    exact h5 (by exact_mod_cast this)
  · rw [hB2]
    have : (((4 / 5 / ((2 : ℕ) : ℚ)) : ℚ) : ℚ_[r]) = ((2 : ℕ) : ℚ_[r]) / ((5 : ℕ) : ℚ_[r]) := by
      push_cast; norm_num
    rw [this, norm_div, norm_natCast_eq_one h5, div_one, norm_natCast_eq_one h2]
  · rw [hB2, H5Eint_two_two hodd, hchi2]
    norm_num

/-- From the the literature audit form of the residue (`χ(a) ≡ χ₅(a) ā ^ (1 - n)`) to the residue of `χ⁻¹`. -/
theorem toZMod_inv_apply {n : ℕ} (hn : 1 ≤ n) (χ : DirichletCharacter ℤ_[r] (5 * r))
    (hχ : ∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (χ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
        (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ ((1 : ℤ) - n) : (ZMod r)ˣ) : ZMod r))
    (a : (ZMod (5 * r))ˣ) :
    PadicInt.toZMod (χ⁻¹ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) * (((a : ZMod (5 * r)).val : ℕ) : ZMod r) ^ (n - 1) := by
  set k : (ZMod r)ˣ := ZMod.unitsMap (dvd_mul_left r 5) a with hk
  have hkv : ((k : ZMod r)) = (((a : ZMod (5 * r)).val : ℕ) : ZMod r) := by
    rw [hk, ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
      ZMod.cast_eq_val]
  have h1 : χ⁻¹ (a : ZMod (5 * r)) * χ (a : ZMod (5 * r)) = 1 := by
    have := congrArg (fun f : DirichletCharacter ℤ_[r] (5 * r) => f (a : ZMod (5 * r)))
      (MulChar.inv_mul χ)
    simp only [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply_coe] at this
    exact this
  have h1' := congrArg PadicInt.toZMod h1
  rw [map_mul, map_one, hχ a, ← hk] at h1'
  have hs : (chi5 (a : ZMod (5 * r)).val : ZMod r) * (chi5 (a : ZMod (5 * r)).val : ZMod r) = 1 := by
    rcases chi5_unit a with h | h <;> rw [h] <;> simp
  have hK : (((k ^ ((1 : ℤ) - n) : (ZMod r)ˣ)) : ZMod r) * (k : ZMod r) ^ (n - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    have : (1 : ℤ) - n + ((n - 1 : ℕ) : ℤ) = 0 := by omega
    rw [this, zpow_zero, Units.val_one]
  rw [← hkv]
  set t := PadicInt.toZMod (χ⁻¹ (a : ZMod (5 * r)))
  set s := (chi5 (a : ZMod (5 * r)).val : ZMod r)
  set K := (((k ^ ((1 : ℤ) - n) : (ZMod r)ˣ)) : ZMod r)
  linear_combination (s * (k : ZMod r) ^ (n - 1)) * h1' + (-t * K * (k : ZMod r) ^ (n - 1)) * hs
    + (-t) * hK

/-- **KN-D3 (H5) from its reduced form, in the normalisation**: for `χ` a Dirichlet character
modulo `5r` with values in `ℤ_r` and `χ(a) ≡ χ₅(a) ā ^ (1 - n) (mod r)` on units (so `χ` is
`χ₅ ω ^ (1 - n)` reduced modulo `r`), `B_{1, χ⁻¹} ≡ B_{n,χ₅} / n (mod r)`. -/
theorem KN_D3_of_reduced {n : ℕ} (hn : 2 ≤ n) (χ : DirichletCharacter ℤ_[r] (5 * r))
    (hχ : ∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (χ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
        (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ ((1 : ℤ) - n) : (ZMod r)ˣ) : ZMod r))
    (h : H5Reduced r n) : ‖B1 χ⁻¹ - ((Bchi5 n / n : ℚ) : ℚ_[r])‖ < 1 :=
  B1_sub_lt_one_of_reduced hn χ⁻¹ (toZMod_inv_apply (by omega) χ hχ) h

/-- **KN-D3 (H5) at `n = 2`, proved**, with the hypothesis in the form of `hχ` of
`not_clNonzeroStd_of_mazurWiles` at `ν = -1`: `B_{1, χ⁻¹} ≡ B_{2,χ₅} / 2 = 2/5 (mod r)`. -/
theorem KN_D3_two (h7 : 7 ≤ r) (χ : DirichletCharacter ℤ_[r] (5 * r))
    (hχ : ∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (χ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
        (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ (-1 : ℤ) : (ZMod r)ˣ) : ZMod r)) :
    ‖B1 χ⁻¹ - ((Bchi5 2 / 2 : ℚ) : ℚ_[r])‖ < 1 := by
  have h := KN_D3_of_reduced (n := 2) le_rfl χ (by
    intro a
    have e : ((1 : ℤ) - ((2 : ℕ) : ℤ)) = -1 := by norm_num
    rw [e]; exact hχ a) (H5Reduced_two h7)
  simpa using h

/-- **The hypothesis `hB` of `not_clNonzeroStd_of_mazurWiles` at `ν = -1`**: `B_{1, χ⁻¹}` is an
`r`-adic unit. -/
theorem hB_of_chi5_omega_inv (h7 : 7 ≤ r) (χ : DirichletCharacter ℤ_[r] (5 * r))
    (hχ : ∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (χ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
        (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ (-1 : ℤ) : (ZMod r)ˣ) : ZMod r)) :
    ‖B1 χ⁻¹‖ = 1 := by
  have hc := KN_D3_two h7 χ hχ
  have hB2 : Bchi5 2 = 4 / 5 := by rw [Bchi5_eq]; decide +kernel
  have h2 : ¬ r ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h5 : ¬ r ∣ 5 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hβ : ‖((Bchi5 2 / 2 : ℚ) : ℚ_[r])‖ = 1 := by
    have : (((Bchi5 2 / 2 : ℚ)) : ℚ_[r]) = ((2 : ℕ) : ℚ_[r]) / ((5 : ℕ) : ℚ_[r]) := by
      rw [hB2]; push_cast; norm_num
    rw [this, norm_div, norm_natCast_eq_one h5, norm_natCast_eq_one h2, div_one]
  set β := ((Bchi5 2 / 2 : ℚ) : ℚ_[r])
  apply le_antisymm
  · calc ‖B1 χ⁻¹‖ = ‖(B1 χ⁻¹ - β) + β‖ := by rw [sub_add_cancel]
      _ ≤ max ‖B1 χ⁻¹ - β‖ ‖β‖ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le hc.le hβ.le
  · by_contra hlt
    push Not at hlt
    have : ‖β‖ < 1 := calc ‖β‖ = ‖B1 χ⁻¹ + -(B1 χ⁻¹ - β)‖ := by ring_nf
      _ ≤ max ‖B1 χ⁻¹‖ ‖-(B1 χ⁻¹ - β)‖ := Padic.nonarchimedean _ _
      _ < 1 := by rw [norm_neg]; exact max_lt hlt hc
    rw [hβ] at this; exact lt_irrefl _ this

end Padic

/-! ## 4. KN-D4 and the assembled G11 input -/

section Deg

open Polynomial NumberField

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r]

/-- **KN-D4**: `[F : ℚ] = 2 (r - 1)` for `F = ℚ(ζ_r, √A_r)`. -/
theorem KN_D4 [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] :
    Module.finrank ℚ (Fg r (Ar r)) = 2 * (r - 1) := by
  rw [← Module.finrank_mul_finrank ℚ (Kg r) (Fg r (Ar r)), finrank_Kg, finrank_Fg]; ring

/-- The hypothesis `hdeg` of `not_clNonzeroStd_of_mazurWiles`: `r ∤ [F : ℚ]` for `r ≥ 3`. -/
theorem hdeg_of_KN_D4 (h3 : 3 ≤ r) [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] :
    ¬ r ∣ Module.finrank ℚ (Fg r (Ar r)) := by
  rw [KN_D4]
  rintro ⟨m, hm⟩
  have hm2 : m < 2 := by
    by_contra h
    push Not at h
    have : r * 2 ≤ r * m := Nat.mul_le_mul_left r h
    omega
  interval_cases m <;> omega

end Deg

/-! ## 5. G11's standard statement from Mazur–Wiles, without `hB` and `hdeg` -/

section MW2

open Polynomial NumberField GenFermat.OddHyperelliptic

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r]

/-- **`not_clNonzeroStd_of_mazurWiles` at `ν = -1` with `hB` and `hdeg` discharged** (by
`hB_of_chi5_omega_inv`, which is H5 at `n = 2`, and by `hdeg_of_KN_D4`): the data KN-D1 and
KN-D2 (`M`, `ξ`, `ι`, `ρ`, `χ` and their properties) remain hypotheses. -/
theorem not_clNonzeroStd_neg_one_of_mazurWiles (hMW : Known.MazurWilesUnit) (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
    (M : Type) [Field M] [CharZero M] [IsCyclotomicExtension {5 * r} ℚ M]
    (ξ : M) (hξ : IsPrimitiveRoot ξ (5 * r))
    (ι : Fg r (Ar r) →+* M) (ρ : (ZMod (5 * r))ˣ → (Fg r (Ar r) ≃+* Fg r (Ar r)))
    (hρ : ∀ (a : (ZMod (5 * r))ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod (5 * r)).val →
      ∀ x, ι (ρ a x) = τ (ι x))
    (hρζ : ∀ (a : (ZMod (5 * r))ˣ) (ζ : Kg r), IsPrimitiveRoot ζ r →
      ρ a (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^
        ((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) : ZMod r).val)
    (hρs : ∀ a : (ZMod (5 * r))ˣ, ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
      = (chi5 (a : ZMod (5 * r)).val : Fg r (Ar r)) * sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
    (χ : DirichletCharacter ℤ_[r] (5 * r)) (hprim : χ.IsPrimitive) (hodd : χ.Odd)
    (hfac : ∀ a b : (ZMod (5 * r))ˣ, ρ a = ρ b → χ (a : ZMod (5 * r)) = χ (b : ZMod (5 * r)))
    (hχ : ∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (χ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
        (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ (-1 : ℤ) : (ZMod r)ˣ) : ZMod r))
    (hω : ∃ a : (ZMod (5 * r))ˣ,
      PadicInt.toZMod (χ (a : ZMod (5 * r))) ≠ (((a : ZMod (5 * r)).val : ℕ) : ZMod r)) :
    ¬ClNonzeroStd r (Ar r) (-1) :=
  not_clNonzeroStd_of_mazurWiles hMW h7 M ξ hξ ι ρ hρ hρζ hρs (-1) χ hprim hodd hfac hχ hω
    (hB_of_chi5_omega_inv h7 χ hχ) (hdeg_of_KN_D4 (by omega))
end MW2

/-! ## 6. KN-D5: the automorphisms of `F = ℚ(ζ_r, √A)` -/

section D5

open Polynomial GenFermat.OddHyperelliptic

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] {A : ℤ}
  [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]

omit hr in
theorem isPrimitiveRoot_of_Fg {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r) :
    IsPrimitiveRoot (AdjoinRoot.of (X ^ 2 - C (A : Kg r)) ζ) r :=
  hζ.map_of_injective (AdjoinRoot.of (X ^ 2 - C (A : Kg r))).injective

/-- Every ring automorphism of `F` sends `ζ` to `ζ ^ k` for a unit `k` modulo `r`. -/
theorem aut_zeta_pow (f : Fg r A ≃+* Fg r A) {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r) :
    ∃ k : (ZMod r)ˣ, f (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ (k : ZMod r).val := by
  have hζF := isPrimitiveRoot_of_Fg (A := A) hζ
  have hf : IsPrimitiveRoot (f (AdjoinRoot.of _ ζ)) r := hζF.map_of_injective f.injective
  obtain ⟨i, hi, hfi⟩ := hζF.eq_pow_of_pow_eq_one hf.pow_eq_one
  have hcop : i.Coprime r := (hζF.pow_iff_coprime (NeZero.pos r) i).1 (hfi ▸ hf)
  refine ⟨ZMod.unitOfCoprime i hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hi, hfi]

omit hr in
/-- Every ring automorphism of `F` sends `√A` to `±√A`. -/
theorem aut_sqrtA (f : Fg r A ≃+* Fg r A) :
    f (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kg r) (A : Kg r) ∨
      f (sqrtA (Kg r) (A : Kg r)) = -sqrtA (Kg r) (A : Kg r) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  have h : AdjoinRoot.of (X ^ 2 - C (A : Kg r)) (A : Kg r) = (A : Fg r A) := map_intCast _ _
  rw [← map_pow, sqrtA_sq, h, map_intCast]

omit hr in
theorem sqrtA_ne_zero : sqrtA (Kg r) (A : Kg r) ≠ 0 := by
  intro h0
  have h := sqrtA_sq (K := Kg r) (A := (A : Kg r))
  rw [h0, zero_pow two_ne_zero, eq_comm] at h
  have hA : ((A : ℤ) : Kg r) = 0 :=
    (map_eq_zero_iff _ (AdjoinRoot.of (X ^ 2 - C (A : Kg r))).injective).1 h
  have hirr := (Fact.out : Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))
  rw [hA, map_zero, sub_zero] at hirr
  have := Polynomial.degree_eq_one_of_irreducible_of_root hirr (x := 0) (by simp)
  rw [degree_X_pow] at this
  exact absurd this (by decide)

omit hr in
/-- Two ring endomorphisms of `F` that agree on `ζ` and `√A` are equal. -/
theorem ringHom_ext_Fg {φ ψ : Fg r A →+* Fg r A} {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r)
    (h1 : φ (AdjoinRoot.of _ ζ) = ψ (AdjoinRoot.of _ ζ))
    (h2 : φ (sqrtA (Kg r) (A : Kg r)) = ψ (sqrtA (Kg r) (A : Kg r))) : φ = ψ := by
  apply AdjoinRoot.ringHom_ext _ h2
  have : (φ.comp (AdjoinRoot.of _)).toRatAlgHom = (ψ.comp (AdjoinRoot.of _)).toRatAlgHom :=
    PowerBasis.algHom_ext (hζ.powerBasis ℚ) (by rw [IsPrimitiveRoot.powerBasis_gen]; exact h1)
  ext x
  exact congrArg (fun g => g x) this

/-- **KN-D5, first half**: the automorphism group of `F = ℚ(ζ_r, √A)` is abelian. -/
theorem KN_D5_comm (f g : Fg r A ≃+* Fg r A) : f * g = g * f := by
  have hζ := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  obtain ⟨a, ha⟩ := aut_zeta_pow f hζ
  obtain ⟨b, hb⟩ := aut_zeta_pow g hζ
  have hh : ((f * g : Fg r A ≃+* Fg r A) : Fg r A →+* Fg r A) = ((g * f : Fg r A ≃+* Fg r A) :
      Fg r A →+* Fg r A) := by
    refine ringHom_ext_Fg hζ ?_ ?_
    · show f (g _) = g (f _)
      rw [hb, map_pow, ha, map_pow, hb, ← pow_mul, ← pow_mul, mul_comm]
    · show f (g _) = g (f _)
      rcases aut_sqrtA (r := r) (A := A) f with h | h <;>
        rcases aut_sqrtA (r := r) (A := A) g with h' | h' <;>
        simp [h, h', map_neg]
  exact RingEquiv.ext fun x => congrArg (fun φ : Fg r A →+* Fg r A => φ x) hh

/-- **KN-D5, the cyclotomic character**: `f ↦ k(f)` with `f ζ = ζ ^ k(f)` is a homomorphism. -/
theorem KN_D5_zeta_hom {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r) :
    ∃ ω : (Fg r A ≃+* Fg r A) →* (ZMod r)ˣ, ∀ f : Fg r A ≃+* Fg r A,
      f (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ (ω f : ZMod r).val := by
  have hζF := isPrimitiveRoot_of_Fg (A := A) hζ
  choose k hk using fun f : Fg r A ≃+* Fg r A => aut_zeta_pow f hζ
  refine ⟨MonoidHom.mk' k (fun f g => ?_), hk⟩
  have h1 : AdjoinRoot.of (X ^ 2 - C (A : Kg r)) ζ ^ (k (f * g) : ZMod r).val
      = AdjoinRoot.of (X ^ 2 - C (A : Kg r)) ζ ^ ((k f * k g : (ZMod r)ˣ) : ZMod r).val := by
    rw [← hk (f * g)]
    show f (g _) = _
    rw [hk g, map_pow, hk f, ← pow_mul, Units.val_mul, ZMod.val_mul]
    conv_lhs => rw [← Nat.mod_add_div ((k f : ZMod r).val * (k g : ZMod r).val) r]
    rw [pow_add, pow_mul, hζF.pow_eq_one, one_pow, mul_one]
  exact Units.ext (ZMod.val_injective _ (hζF.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h1))

omit hr in
/-- **KN-D5, the sign character**: `f ↦ ε(f)` with `f √A = ε(f) √A` is a homomorphism. -/
theorem KN_D5_sign_hom :
    ∃ ε : (Fg r A ≃+* Fg r A) →* ℤˣ, ∀ f : Fg r A ≃+* Fg r A,
      f (sqrtA (Kg r) (A : Kg r)) = ((ε f : ℤ) : Fg r A) * sqrtA (Kg r) (A : Kg r) := by
  have hs := sqrtA_ne_zero (r := r) (A := A)
  have hex : ∀ f : Fg r A ≃+* Fg r A, ∃ e : ℤˣ,
      f (sqrtA (Kg r) (A : Kg r)) = ((e : ℤ) : Fg r A) * sqrtA (Kg r) (A : Kg r) := fun f => by
    rcases aut_sqrtA f with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨-1, by rw [h]; simp⟩
  choose e he using hex
  refine ⟨MonoidHom.mk' e (fun f g => ?_), he⟩
  have h1 : ((e (f * g) : ℤ) : Fg r A) * sqrtA (Kg r) (A : Kg r)
      = ((e f * e g : ℤˣ) : ℤ) * sqrtA (Kg r) (A : Kg r) := by
    rw [← he (f * g)]
    show f (g _) = _
    rw [he g, map_mul, he f]
    simp only [map_intCast, Units.val_mul, Int.cast_mul]
    ring
  have h2 := mul_right_cancel₀ hs h1
  have : CharZero (Fg r A) := charZero_of_injective_algebraMap (algebraMap ℚ (Fg r A)).injective
  exact Units.ext (Int.cast_injective h2)

end D5


/-! ## 7. KN-D5: `ClNonzeroStd ν` as the `Φ`-part, `Φ = ε · k ^ ν` -/

section Eigen

open Polynomial NumberField GenFermat.OddHyperelliptic

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] {A : ℤ}
  [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]

/-- An automorphism's exponent on one primitive root is its exponent on every primitive root. -/
theorem aut_exp_unique (f : Fg r A ≃+* Fg r A) {ζ ζ' : Kg r} (hζ : IsPrimitiveRoot ζ r)
    (hζ' : IsPrimitiveRoot ζ' r) {k k' : (ZMod r)ˣ}
    (hk : f (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ (k : ZMod r).val)
    (hk' : f (AdjoinRoot.of _ ζ') = AdjoinRoot.of _ ζ' ^ (k' : ZMod r).val) : k = k' := by
  obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hζ'.pow_eq_one
  have hζF' := isPrimitiveRoot_of_Fg (A := A) hζ'
  have h : AdjoinRoot.of (X ^ 2 - C (A : Kg r)) (ζ ^ j) ^ (k : ZMod r).val
      = AdjoinRoot.of (X ^ 2 - C (A : Kg r)) (ζ ^ j) ^ (k' : ZMod r).val := by
    rw [← hk', map_pow, map_pow, hk, ← pow_mul, ← pow_mul, mul_comm]
  exact Units.ext (ZMod.val_injective _ (hζF'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))

omit [NeZero r] in
theorem pow_val_neg_mul {G : Type*} [Group G] {c : G} (hc : c ^ r = 1) (x : (ZMod r)ˣ) :
    c ^ ((-x : (ZMod r)ˣ) : ZMod r).val = (c ^ (x : ZMod r).val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]
  have h0 : ((((-x : (ZMod r)ˣ) : ZMod r).val + (x : ZMod r).val : ℕ) : ZMod r) = ((0 : ℕ) : ZMod r) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_neg, Nat.cast_zero,
      neg_add_cancel]
  rw [pow_eq_pow_of_natCast_eq hc h0, pow_zero]

/-- **KN-D5, the eigenpart**: with `Φ(f) = ε(f) k(f) ^ ν`, `ClNonzeroStd ν` says that the
`Φ`-part of `Cl(F)[r]` is non-zero. -/
theorem KN_D5_eigen [NumberField (Fg r A)] {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r)
    (ω : (Fg r A ≃+* Fg r A) →* (ZMod r)ˣ)
    (hω : ∀ f : Fg r A ≃+* Fg r A, f (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ (ω f : ZMod r).val)
    (ε : (Fg r A ≃+* Fg r A) →* ℤˣ)
    (hε : ∀ f : Fg r A ≃+* Fg r A,
      f (sqrtA (Kg r) (A : Kg r)) = ((ε f : ℤ) : Fg r A) * sqrtA (Kg r) (A : Kg r)) (ν : ℤ) :
    ClNonzeroStd r A ν ↔ ∃ c : ClassGroup (𝓞 (Fg r A)), c ≠ 1 ∧ c ^ r = 1 ∧
      ∀ f : Fg r A ≃+* Fg r A, ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
        = c ^ ((Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r) (ε f) * ω f ^ ν :
            (ZMod r)ˣ) : ZMod r).val := by
  have hs := sqrtA_ne_zero (r := r) (A := A)
  have : CharZero (Fg r A) := charZero_of_injective_algebraMap (algebraMap ℚ (Fg r A)).injective
  have h2 : (2 : Fg r A) ≠ 0 := two_ne_zero
  -- `ε f = 1` iff `f` fixes `√A`, `ε f = -1` iff it negates it
  have hεs : ∀ f : Fg r A ≃+* Fg r A,
      (f (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kg r) (A : Kg r) → ε f = 1) ∧
      (f (sqrtA (Kg r) (A : Kg r)) = -sqrtA (Kg r) (A : Kg r) → ε f = -1) := by
    intro f
    rcases Int.units_eq_one_or (ε f) with h | h
    · refine ⟨fun _ => h, fun hf => ?_⟩
      rw [hε f, h] at hf
      exfalso; apply hs
      have : (2 : Fg r A) * sqrtA (Kg r) (A : Kg r) = 0 := by
        push_cast at hf; linear_combination hf
      exact (mul_eq_zero.1 this).resolve_left h2
    · refine ⟨fun hf => ?_, fun _ => h⟩
      rw [hε f, h] at hf
      exfalso; apply hs
      have : (2 : Fg r A) * sqrtA (Kg r) (A : Kg r) = 0 := by
        push_cast at hf; linear_combination -hf
      exact (mul_eq_zero.1 this).resolve_left h2
  have hm : Units.map (Int.castRingHom (ZMod r) : ℤ →* ZMod r) (-1) = -1 := Units.ext (by simp)
  constructor
  · rintro ⟨c, hc1, hcr, hact⟩
    refine ⟨c, hc1, hcr, fun f => ?_⟩
    have key := hact f (ω f) ζ hζ (hω f)
    rcases aut_sqrtA (r := r) (A := A) f with h | h
    · rw [key.1 h, (hεs f).1 h, map_one, one_mul]
    · rw [key.2 h, (hεs f).2 h, hm, neg_one_mul, pow_val_neg_mul hcr]
  · rintro ⟨c, hc1, hcr, hact⟩
    refine ⟨c, hc1, hcr, fun f k ζ' hζ' hk => ?_⟩
    have hkω : k = ω f := aut_exp_unique f hζ' hζ hk (hω f)
    subst hkω
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hact f, (hεs f).1 h, map_one, one_mul]
    · rw [hact f, (hεs f).2 h, hm, neg_one_mul, pow_val_neg_mul hcr]

end Eigen

end GenFermat.Bridge

end
