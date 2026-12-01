/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeLogData
public import GenFermat.FiveFiveBridgeLogTangent
public import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-!
# Three small statements of the logarithm of the fifth-powers bridge

Skeleton the bridge specification;

Every proof in this file is complete. Each theorem carries the skeleton's name
and its statement word for word:

* `LOGa0_fixed`: under an anchor, "fixed by `G`" in `S.JL` is "fixed" in the standard module.
* `LOGb_D01`: a `LogData` gives an anchored `Setting` with a tied logarithm (`theSetting` with
  `logZ := D.L`).
* `LOGe3_span`: with `A` a non-residue, every fixed element of the standard module is an integer
  combination of classes of `ℤ_r`-points with unit `y`, plus `r` times a fixed element.

Nothing here constructs a logarithm: `LogData` is the open statement `D01L`.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false

open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-! ### LOG-a0 -/

/-- `autL τ` raises every primitive `r`-th root of unity of `K_λ` to the power `τ`. -/
theorem autL_prim (τ : (ZMod r)ˣ) {ζ : Kl r} (hζ : IsPrimitiveRoot ζ r) :
    autL r τ ζ = ζ ^ (τ : ZMod r).val := by
  obtain ⟨i, -, hi⟩ := (zetaL_prim r).eq_pow_of_pow_eq_one hζ.pow_eq_one
  rw [← hi, map_pow, autL_zeta, ← pow_mul, ← pow_mul, mul_comm]

/-- Under an anchor, the action of `σ` on `S.JL` is the standard action of `gal σ`. -/
theorem anchor_eL_sL {A : ℤ} (S : Setting r A) (a : S.Anchor) (σ : S.G) (x : S.JL) :
    a.eL (S.sL σ x) = sLs r A (a.gal σ) (a.eL x) :=
  a.eL_sL σ (autL r (a.gal σ) : Kl r →ₐ[ℚ_[r]] Kl r) (autL_prim (a.gal σ) a.ζL_prim) x

/-- **LOG-a0 (kind O, assembly, small).** Under an anchor, "fixed by `G`" in `S.JL` is "fixed" in
the standard module. From `eL_sL` at `f = autL (gal σ)` (`a.ζL` is a power of `zetaL r`). Depends
on: the anchor only. -/
theorem LOGa0_fixed {A : ℤ} (S : Setting r A) (a : S.Anchor) (x : S.JL) :
    (∀ σ, S.sL σ x = x) ↔ FixedL r A (a.eL x) := by
  constructor
  · intro h τ
    have := anchor_eL_sL S a (a.gal.symm τ) x
    rw [h, Equiv.apply_symm_apply] at this
    exact this.symm
  · intro h σ
    apply a.eL.injective
    rw [anchor_eL_sL]
    exact h _

/-! ### LOG-b -/

theorem FixedL.add {A : ℤ} {x y : JLs r A} (hx : FixedL r A x) (hy : FixedL r A y) :
    FixedL r A (x + y) := fun σ => by rw [map_add, hx σ, hy σ]

theorem FixedL.zero (A : ℤ) : FixedL r A (0 : JLs r A) := fun σ => map_zero _

theorem FixedL.zsmul {A : ℤ} (n : ℤ) {x : JLs r A} (hx : FixedL r A x) :
    FixedL r A (n • x) := fun σ => by rw [map_zsmul, hx σ]

theorem FixedL.nsmul {A : ℤ} (n : ℕ) {x : JLs r A} (hx : FixedL r A x) :
    FixedL r A (n • x) := fun σ => by rw [map_nsmul, hx σ]

theorem FixedL.sub {A : ℤ} {x y : JLs r A} (hx : FixedL r A x) (hy : FixedL r A y) :
    FixedL r A (x - y) := fun σ => by rw [map_sub, hx σ, hy σ]

theorem FixedL.sum {A : ℤ} {ι : Type*} (s : Finset ι) (f : ι → JLs r A)
    (hf : ∀ i ∈ s, FixedL r A (f i)) : FixedL r A (∑ i ∈ s, f i) := fun σ => by
  rw [map_sum]; exact Finset.sum_congr rfl fun i hi => hf i hi σ

theorem LogAdd.zero {A : ℤ} {L : JLs r A → ℕ → ℤ_[r]} (h : LogAdd r A L) (m : ℕ) :
    L 0 m = 0 := by
  have := h 0 0 (FixedL.zero A) (FixedL.zero A) m
  rw [add_zero] at this
  exact add_eq_left.mp this.symm

theorem LogAdd.nsmul {A : ℤ} {L : JLs r A → ℕ → ℤ_[r]} (h : LogAdd r A L) (n : ℕ)
    {x : JLs r A} (hx : FixedL r A x) (m : ℕ) : L (n • x) m = (n : ℤ_[r]) * L x m := by
  induction n with
  | zero => rw [zero_smul, h.zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [succ_nsmul, h _ _ (hx.nsmul n) hx, ih]; push_cast; ring

theorem LogAdd.sub {A : ℤ} {L : JLs r A → ℕ → ℤ_[r]} (h : LogAdd r A L) {x y : JLs r A}
    (hx : FixedL r A x) (hy : FixedL r A y) (m : ℕ) : L (x - y) m = L x m - L y m := by
  have := h (x - y) y (hx.sub hy) hy m
  rw [sub_add_cancel] at this
  linear_combination -this

theorem LogAdd.zsmul {A : ℤ} {L : JLs r A → ℕ → ℤ_[r]} (h : LogAdd r A L) (n : ℤ)
    {x : JLs r A} (hx : FixedL r A x) (m : ℕ) : L (n • x) m = (n : ℤ_[r]) * L x m := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [natCast_zsmul, h.nsmul k hx]; push_cast; ring
  · have := h.sub (FixedL.zero A) (hx.nsmul k) m
    rw [zero_sub, h.zero, h.nsmul k hx] at this
    rw [neg_smul, natCast_zsmul, this]; push_cast; ring

theorem LogAdd.sum {A : ℤ} {L : JLs r A → ℕ → ℤ_[r]} (h : LogAdd r A L) {ι : Type*}
    (s : Finset ι) (f : ι → JLs r A) (hf : ∀ i ∈ s, FixedL r A (f i)) (m : ℕ) :
    L (∑ i ∈ s, f i) m = ∑ i ∈ s, L (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, h.zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi,
      h _ _ (hf i (mem_insert_self i s)) (FixedL.sum s f fun j hj => hf j (mem_insert_of_mem hj)),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

/-- `theSetting` with the logarithm `D.L`. -/
noncomputable def logSetting (h3 : 3 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) :
    Setting r A :=
  { theSetting r h3 A hA0 with
    logZ := D.L
    logZ_add := fun x y hx hy m => D.2.1 x y hx hy m
    logZ_natCast_smul := fun n x hx m => by
      rw [Nat.cast_smul_eq_nsmul]
      exact D.2.1.nsmul n hx m }

/-- The anchor of `theSetting`, for `logSetting`. -/
noncomputable def logAnchor (h3 : 3 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) :
    (logSetting h3 A hA0 D).Anchor :=
  { theAnchor r h3 A hA0 with }

/-- **LOG-b (kind O, assembly).** D01 from the data: `theSetting` with `logZ := D.L`. Depends on:
D01a (proved, `GenFermat/FiveFiveBridgeModules.lean`). -/
theorem LOGb_D01 (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) :
    ∃ (S : Setting r A) (a : S.Anchor), a.LogTie := by
  have h3 : 3 ≤ r := by omega
  refine ⟨logSetting h3 A hA0 D, logAnchor h3 A hA0 D, ?_⟩
  intro _ x₀ y₀ x y h₀ h hu hx hy m hm
  exact D.2.2.2.2.1 x₀ y₀ x y h₀ h hu hx hy m hm

/-! ### LOG-e3 -/

section Span

open Polynomial

/-- `r ∣ z` in `ℤ_r` iff `z ≡ 0 (mod r)`. -/
theorem padic_dvd_iff_toZMod (z : ℤ_[r]) : (r : ℤ_[r]) ∣ z ↔ PadicInt.toZMod z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

/-- A unit of `ℤ_r` is an element that is not `0` modulo `r`. -/
theorem padic_isUnit_iff_toZMod (z : ℤ_[r]) : IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]

/-- Hensel for square roots: a unit square modulo `r` (`r` odd) is a square in `ℤ_r`, with a
root of the given residue. -/
theorem exists_padic_sqrt (h2 : (2 : ZMod r) ≠ 0) (c : ℤ_[r]) (k : ZMod r) (hk : k ≠ 0)
    (hc : PadicInt.toZMod c = k ^ 2) :
    ∃ y : ℤ_[r], y ^ 2 = c ∧ PadicInt.toZMod y = k := by
  set a : ℤ_[r] := ((k.val : ℕ) : ℤ_[r]) with ha
  have hak : PadicInt.toZMod a = k := by rw [ha, map_natCast, ZMod.natCast_zmod_val]
  have hder : ‖(Polynomial.derivative (X ^ 2 - C c : ℤ_[r][X])).aeval a‖ = 1 := by
    rw [← PadicInt.isUnit_iff, padic_isUnit_iff_toZMod]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C,
      aeval_X_pow, Nat.cast_ofNat]
    simp only [map_ofNat, Algebra.algebraMap_self, RingHom.id_apply, map_mul, Nat.reduceSub,
      pow_one, map_pow, hak]
    exact mul_ne_zero h2 hk
  have hnorm : ‖(X ^ 2 - C c : ℤ_[r][X]).aeval a‖ <
      ‖(Polynomial.derivative (X ^ 2 - C c : ℤ_[r][X])).aeval a‖ ^ 2 := by
    rw [hder, one_pow, PadicInt.norm_lt_one_iff_dvd, padic_dvd_iff_toZMod]
    simp [hak, hc]
  obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simpa [sub_eq_zero] using hz
  · rw [hder, PadicInt.norm_lt_one_iff_dvd, padic_dvd_iff_toZMod, map_sub, sub_eq_zero,
      hak] at hza
    exact hza

open GenFermat.OddHyperelliptic in
/-- The class of a `ℤ_r`-point is fixed by the Galois group. -/
theorem ptLs_fixed (A : ℤ) [IsSmooth (Kl r) r (A : Kl r)] (x y : ℤ_[r]) :
    FixedL r A (ptLs r A x y) := fun σ => by
  have hc : ∀ z : ℚ_[r], ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r)
      (algebraMap ℚ_[r] (Kl r) z) = algebraMap ℚ_[r] (Kl r) z := fun z => (autL r σ).commutes z
  unfold sLs ptLs
  rw [Compl.map_of_apply, JmapInt_ofPoint_eq, hc, hc]

open GenFermat.OddHyperelliptic in
/-- **LOG-e3 (kind O, small; the spanning step of Lemma 7.6).** Every fixed element is a
 combination of classes of `ℤ_r`-points with unit `y`, plus `r` times a fixed element. From
 `LogSurj`, `LogInj`, `LogPts` and a Vandermonde determinant; uses `(A/r) = -1`. Depends on:
 `LogData` only; `0` at `r = 11` shows `(A/r) = -1` is needed).

Proof: the points `P_k = (k ^ 2 - A, y_k)`, `1 ≤ k ≤ g`, `y_k ≡ k` by Hensel; their point values
`x_k ^ m / (m k)` modulo `r` form an invertible matrix (a Vandermonde matrix in the distinct
non-zero residues `k ^ 2 - A`; non-zero because `A` is not a square); solve modulo `r`, then the
remainder has logarithm divisible by `r` and is `r Q` by `LogSurj` and `LogInj`. -/
theorem LOGe3_span (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth (Kl r) r (A : Kl r)] (D : LogData r A) (E : JLs r A) (hE : FixedL r A E) :
    ∃ (k : ℕ) (px py : Fin k → ℤ_[r]) (n : Fin k → ℤ) (E' : JLs r A),
      (∀ i, py i ^ 2 = px i ^ r + (A : ℤ_[r])) ∧ (∀ i, IsUnit (py i)) ∧ FixedL r A E' ∧
      E = ∑ i, n i • ptLs r A (px i) (py i) + (r : ℤ) • E' := by
  have hD : IsLog r A D.L := D.2
  obtain ⟨hadd, hsurj, hinj, -, hpts⟩ := hD
  set g := (r - 1) / 2 with hg
  have hgr : 2 * g < r := by omega
  have hcast_ne : ∀ n : ℕ, 0 < n → n < r → ((n : ZMod r)) ≠ 0 := fun n h0 h1 h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  set kk : Fin g → ZMod r := fun i => (((i : ℕ) + 1 : ℕ) : ZMod r) with hkk_def
  have hkk : ∀ i, kk i ≠ 0 := fun i => hcast_ne _ (by omega) (by omega)
  set px : Fin g → ℤ_[r] := fun i => (((((i : ℕ) + 1 : ℕ) : ℤ) ^ 2 - A : ℤ) : ℤ_[r]) with hpx_def
  have hpx : ∀ i, PadicInt.toZMod (px i) = kk i ^ 2 - (A : ZMod r) := by
    intro i; simp only [hpx_def, hkk_def, map_intCast]; push_cast; rfl
  have h2 : (2 : ZMod r) ≠ 0 := by exact_mod_cast hcast_ne 2 (by omega) (by omega)
  have hsq : ∀ i, ∃ y : ℤ_[r], y ^ 2 = px i ^ r + (A : ℤ_[r]) ∧ PadicInt.toZMod y = kk i := by
    intro i
    apply exists_padic_sqrt h2 _ _ (hkk i)
    rw [map_add, map_pow, hpx, ZMod.pow_card, map_intCast]; ring
  choose py hpy hpyk using hsq
  have hunit : ∀ i, IsUnit (py i) := fun i =>
    (padic_isUnit_iff_toZMod _).2 (by rw [hpyk]; exact hkk i)
  set xb : Fin g → ZMod r := fun i => kk i ^ 2 - (A : ZMod r) with hxb_def
  have hA' : ¬ IsSquare (A : ZMod r) := (legendreSym.eq_neg_one_iff r).1 hA
  have hxb : ∀ i, xb i ≠ 0 := fun i h => hA' ⟨kk i, by
    rw [hxb_def, sub_eq_zero] at h; rw [← h, sq]⟩
  have hkinj : Function.Injective xb := by
    intro i j h
    have h' : (kk i - kk j) * (kk i + kk j) = 0 := by
      simp only [hxb_def] at h; linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · rw [sub_eq_zero, hkk_def, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h1
      exact Fin.ext (by omega)
    · exfalso
      have he : kk i + kk j = (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℕ) : ZMod r) := by
        simp only [hkk_def]; push_cast; ring
      exact hcast_ne _ (by omega) (by omega) (he ▸ h1)
  set M : Matrix (Fin g) (Fin g) (ZMod r) := fun j i =>
    xb i ^ ((j : ℕ) + 1) * ((((j : ℕ) + 1 : ℕ) : ZMod r) * kk i)⁻¹ with hM_def
  have hval : ∀ (j i : Fin g),
      PadicInt.toZMod (D.L (ptLs r A (px i) (py i)) ((j : ℕ) + 1)) = M j i := by
    intro j i
    have h := hpts (px i) (py i) (hpy i) (hunit i) ((j : ℕ) + 1)
      (by rw [Finset.mem_Icc]; omega)
    rw [padic_dvd_iff_toZMod, map_sub, sub_eq_zero, map_mul, map_mul, map_pow, hpx, hpyk,
      map_natCast] at h
    rw [hM_def]
    exact (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero (hcast_ne _ (by omega) (by omega)) (hkk i))).2 h
  have hM : M = Matrix.diagonal (fun j : Fin g => ((((j : ℕ) + 1 : ℕ) : ZMod r))⁻¹) *
      (Matrix.vandermonde xb).transpose * Matrix.diagonal (fun i => xb i * (kk i)⁻¹) := by
    ext j i
    simp only [hM_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.vandermonde_apply, mul_inv]
    ring
  have hdet : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hM, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_transpose]
    refine mul_ne_zero (mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.2 hkinj)) ?_
    · exact Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hcast_ne _ (by omega) (by omega))
    · exact Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hxb i) (inv_ne_zero (hkk i))
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hdet
    (fun j : Fin g => PadicInt.toZMod (D.L E ((j : ℕ) + 1)))
  set n : Fin g → ℤ := fun i => ((c i).val : ℤ) with hn_def
  set P : Fin g → JLs r A := fun i => ptLs r A (px i) (py i) with hP_def
  have hPf : ∀ i, FixedL r A (P i) := fun i => ptLs_fixed A _ _
  set S := ∑ i, n i • P i with hS
  have hSf : FixedL r A S := FixedL.sum _ _ fun i _ => (hPf i).zsmul _
  set Δ := E - S with hΔ_def
  have hΔf : FixedL r A Δ := hE.sub hSf
  have hΔ : ∀ m ∈ Icc 1 g, (r : ℤ_[r]) ∣ D.L Δ m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨j, rfl⟩ : ∃ j : Fin g, (j : ℕ) + 1 = m := ⟨⟨m - 1, by omega⟩, by simp; omega⟩
    rw [padic_dvd_iff_toZMod, hΔ_def, hadd.sub hE hSf, hS,
      hadd.sum _ _ (fun i _ => (hPf i).zsmul _),
      Finset.sum_congr rfl fun i _ => hadd.zsmul (n i) (hPf i) _, map_sub, map_sum]
    have hj := congrFun hc j
    simp only [Matrix.mulVec, dotProduct] at hj
    rw [← hj, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast, hn_def]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hP_def]
    simp only
    rw [hval j i, mul_comm]
  choose! w hw using hΔ
  obtain ⟨Q, hQf, hQ⟩ := hsurj w
  have hrQ : Δ = (r : ℤ) • Q := hinj _ _ hΔf (hQf.zsmul _) fun m hm => by
    rw [hadd.zsmul _ hQf, hQ m hm, hw m hm]; push_cast; ring
  refine ⟨g, px, py, n, Q, hpy, hunit, hQf, ?_⟩
  rw [← hrQ, hΔ_def]
  exact (add_sub_cancel S E).symm

end Span

end GenFermat.Bridge

end
