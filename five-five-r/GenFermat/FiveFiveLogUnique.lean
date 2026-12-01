/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeLogData
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# The tie determines the logarithm

Skeleton the bridge specification, statement `LOGa_unique`;

Complete proof.

The argument. On the fixed part `H` of the standard local module, `D.L` (coordinates `1, …, g`)
is an additive bijection onto `ℤ_r ^ g`, and `ψ = logZ ∘ eL⁻¹` is additive. Take the `g` points
`x_i = (i + 1) ^ 2 - A` (`i < g`): `x_i ^ r + A ≡ (i + 1) ^ 2` is a non-zero square mod `r`, so
Hensel gives `y_i` with `y_i ^ 2 = x_i ^ r + A`. Moving `x_i` by `r ^ (k + 1)` (Hensel again)
and comparing the two ties shows that `ψ - D.L` vanishes on the element whose logarithm is
`(x_i ^ (m - 1) / y_i)_m` (`pinch`). These `g` vectors span `ℤ_r ^ g` (a Vandermonde matrix with
unit determinant, `span_vandermonde`), and approximating `ℤ_r`-coefficients by integers
(`assemble`) gives `ψ = D.L` on all of `H`.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

namespace LogUnique

section Padic

variable {r : ℕ} [hr : Fact r.Prime]

theorem natCast_ne_zero : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero

/-- An element of `ℤ_r` divisible by every power of `r` is `0`. -/
theorem eq_zero_of_forall_dvd (z : ℤ_[r]) (h : ∀ k : ℕ, (r : ℤ_[r]) ^ k ∣ z) : z = 0 := by
  by_contra hz
  have hspec := PadicInt.unitCoeff_spec hz
  obtain ⟨c, hc⟩ := h (z.valuation + 1)
  generalize z.valuation = v at hspec hc
  have hu : ((PadicInt.unitCoeff hz : ℤ_[r]ˣ) : ℤ_[r]) = r * c := by
    have hpv : (r : ℤ_[r]) ^ v ≠ 0 := pow_ne_zero _ natCast_ne_zero
    apply mul_right_cancel₀ hpv
    rw [← hspec, hc, pow_succ]
    ring
  have h1 := PadicInt.isUnit_iff.mp (PadicInt.unitCoeff hz).isUnit
  have h2 : ‖((PadicInt.unitCoeff hz : ℤ_[r]ˣ) : ℤ_[r])‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨c, hu⟩
  linarith

/-- An integer prime to `r` is a unit of `ℤ_r`. -/
theorem isUnit_intCast {k : ℤ} (h : ¬ (r : ℤ) ∣ k) : IsUnit (k : ℤ_[r]) := by
  apply PadicInt.isUnit_iff.mpr
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => h ?_)
  exact (PadicInt.norm_int_lt_one_iff_dvd k).mp hlt

/-- Congruent to a unit modulo `r` is a unit. -/
theorem isUnit_of_dvd_sub {b z : ℤ_[r]} (hb : IsUnit b) (h : (r : ℤ_[r]) ∣ z - b) : IsUnit z := by
  apply PadicInt.isUnit_iff.mpr
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
  have hz := (PadicInt.norm_lt_one_iff_dvd z).mp hlt
  have hb' : (r : ℤ_[r]) ∣ b := by
    have := dvd_sub hz h
    rwa [sub_sub_cancel] at this
  have := PadicInt.isUnit_iff.mp hb
  have := (PadicInt.norm_lt_one_iff_dvd b).mpr hb'
  linarith

/-- **Hensel for a square root.** `r` odd, `b` a unit, `c ≡ b ^ 2 (mod r)`: `c = z ^ 2` with
`z ≡ b (mod r)`. -/
theorem exists_sqrt (hr2 : r ≠ 2) {b c : ℤ_[r]} (hb : IsUnit b) (hc : (r : ℤ_[r]) ∣ c - b ^ 2) :
    ∃ z : ℤ_[r], z ^ 2 = c ∧ (r : ℤ_[r]) ∣ z - b := by
  have h2 : IsUnit (2 : ℤ_[r]) := by
    have := isUnit_intCast (r := r) (k := 2) (by
      intro hd
      have := Int.le_of_dvd (by norm_num) hd
      have := hr.out.two_le
      omega)
    simpa using this
  have hder : ‖(Polynomial.derivative (X ^ 2 - C c : ℤ_[r][X])).aeval b‖ = 1 := by
    have : (Polynomial.derivative (X ^ 2 - C c : ℤ_[r][X])).aeval b = 2 * b := by
      simp
      norm_num
    rw [this]
    exact PadicInt.isUnit_iff.mp (h2.mul hb)
  have hval : ‖(X ^ 2 - C c : ℤ_[r][X]).aeval b‖ < 1 := by
    have : (X ^ 2 - C c : ℤ_[r][X]).aeval b = -(c - b ^ 2) := by simp
    rw [this, PadicInt.norm_lt_one_iff_dvd]
    exact (dvd_neg).mpr hc
  obtain ⟨z, hz, hzb, -, -⟩ := hensels_lemma (F := (X ^ 2 - C c : ℤ_[r][X])) (a := b)
    (by rw [hder]; simpa using hval)
  refine ⟨z, ?_, ?_⟩
  · have : (X ^ 2 - C c : ℤ_[r][X]).aeval z = z ^ 2 - c := by simp
    rw [this] at hz
    exact sub_eq_zero.mp hz
  · rw [hder] at hzb
    exact (PadicInt.norm_lt_one_iff_dvd _).mp hzb

end Padic

section Abstract

variable {r : ℕ} [hr : Fact r.Prime]

/-- **The pinch.** `φ`, `ψ` additive on a group `H`, `φ` a bijection onto `ℤ_r ^ g` in the
coordinates `1, …, g`. If for every `k` some `D` has both `ψ D · y₀` and `φ D · y₀` of the form
`s (e + s c)`, `s = r ^ (k + 1)`, then `ψ = φ` on the element `Q` with `φ Q · y₀ = e`. -/
theorem pinch {H : Type*} [AddCommGroup H] (φ ψ : H →+ (ℕ → ℤ_[r])) (g : ℕ)
    (hsurj : ∀ w : ℕ → ℤ_[r], ∃ h : H, ∀ m ∈ Icc 1 g, φ h m = w m)
    (hinj : ∀ h h' : H, (∀ m ∈ Icc 1 g, φ h m = φ h' m) → h = h')
    (e : ℕ → ℤ_[r]) (y₀ : ℤ_[r]ˣ) (Q : H) (hQ : ∀ m ∈ Icc 1 g, φ Q m * y₀ = e m)
    (hD : ∀ k : ℕ, ∃ D : H, ∀ m ∈ Icc 1 g,
      (∃ c, ψ D m * y₀ = (r : ℤ_[r]) ^ (k + 1) * (e m + (r : ℤ_[r]) ^ (k + 1) * c)) ∧
      (∃ c, φ D m * y₀ = (r : ℤ_[r]) ^ (k + 1) * (e m + (r : ℤ_[r]) ^ (k + 1) * c))) :
    ∀ m ∈ Icc 1 g, ψ Q m = φ Q m := by
  intro m hm
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_dvd
  intro k
  refine (pow_dvd_pow _ (Nat.le_succ k)).trans ?_
  obtain ⟨D, hDk⟩ := hD k
  have hDk1 := fun m hm => (hDk m hm).1
  have hDk2 := fun m hm => (hDk m hm).2
  choose c hc using hDk1
  choose c' hc' using hDk2
  obtain ⟨R, hR⟩ := hsurj (fun n => if hn : n ∈ Icc 1 g then c' n hn * ↑y₀⁻¹ else 0)
  set s : ℤ_[r] := (r : ℤ_[r]) ^ (k + 1) with hs_def
  have hs : s ≠ 0 := pow_ne_zero _ natCast_ne_zero
  have hinv : (↑y₀⁻¹ : ℤ_[r]) * y₀ = 1 := Units.inv_mul y₀
  have hcast : ((r ^ (k + 1) : ℕ) : ℤ_[r]) = s := by push_cast; rfl
  have hcast2 : ((r ^ (k + 1) * r ^ (k + 1) : ℕ) : ℤ_[r]) = s * s := by push_cast; rfl
  have hDeq : D = (r ^ (k + 1) : ℕ) • Q + (r ^ (k + 1) * r ^ (k + 1) : ℕ) • R := by
    apply hinj
    intro n hn
    simp only [map_add, map_nsmul, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hcast, hcast2]
    apply mul_right_cancel₀ y₀.ne_zero
    rw [hc' n hn, hR n hn, dif_pos hn]
    have hQn := hQ n hn
    linear_combination (-s) * hQn + (-(s * s * c' n hn)) * hinv
  have h1 := hc m hm
  rw [hDeq] at h1
  simp only [map_add, map_nsmul, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hcast, hcast2] at h1
  refine ⟨(c m hm - ψ R m * y₀) * ↑y₀⁻¹, ?_⟩
  apply mul_left_cancel₀ hs
  apply mul_right_cancel₀ y₀.ne_zero
  have hQm := hQ m hm
  linear_combination h1 - s * hQm - s * s * (c m hm - ψ R m * y₀) * hinv

/-- **Assembly.** If `ψ = φ` on the preimages of vectors `u i` that span `ℤ_r ^ g` over `ℤ_r`,
then `ψ = φ` everywhere (coordinates `1, …, g`): integer combinations agree, and the remainder
is divisible by any power of `r`. -/
theorem assemble {H : Type*} [AddCommGroup H] (φ ψ : H →+ (ℕ → ℤ_[r])) (g : ℕ)
    (hsurj : ∀ w : ℕ → ℤ_[r], ∃ h : H, ∀ m ∈ Icc 1 g, φ h m = w m)
    (hinj : ∀ h h' : H, (∀ m ∈ Icc 1 g, φ h m = φ h' m) → h = h')
    {n : ℕ} (u : Fin n → ℕ → ℤ_[r])
    (hspan : ∀ w : ℕ → ℤ_[r], ∃ c : Fin n → ℤ_[r], ∀ m ∈ Icc 1 g, w m = ∑ i, c i * u i m)
    (hu : ∀ (i : Fin n) (Q : H), (∀ m ∈ Icc 1 g, φ Q m = u i m) → ∀ m ∈ Icc 1 g, ψ Q m = φ Q m)
    (y : H) : ∀ m ∈ Icc 1 g, ψ y m = φ y m := by
  intro m hm
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_dvd
  intro k
  obtain ⟨c, hc⟩ := hspan (fun n => φ y n)
  choose Q hQ using fun i => hsurj (u i)
  have ha : ∀ i, ∃ d, c i = (PadicInt.appr (c i) k : ℤ_[r]) + (r : ℤ_[r]) ^ k * d := fun i => by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec k (c i))
    exact ⟨d, by linear_combination -hd⟩
  choose d hd using ha
  obtain ⟨Z, hZ⟩ := hsurj (fun n => ∑ i, d i * u i n)
  have hcast : ((r ^ k : ℕ) : ℤ_[r]) = (r : ℤ_[r]) ^ k := by push_cast; rfl
  have hy : y = ∑ i, PadicInt.appr (c i) k • Q i + (r ^ k : ℕ) • Z := by
    apply hinj
    intro n hn
    simp only [map_add, map_sum, map_nsmul, Pi.add_apply, Finset.sum_apply,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hcast]
    rw [hc n hn, hZ n hn, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ i n hn]
    linear_combination (u i n) * hd i
  have hQψ := fun i => hu i (Q i) (hQ i) m hm
  rw [hy]
  simp only [map_add, map_sum, map_nsmul, Pi.add_apply, Finset.sum_apply,
    nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hcast, hQψ]
  exact ⟨ψ Z m - φ Z m, by ring⟩

/-- **The Vandermonde step.** For `g` elements of `ℤ_r` with unit differences and `g` units
`v i`, the vectors `(x i ^ (m - 1) · v i)_{m = 1..g}` span `ℤ_r ^ g`. -/
theorem span_vandermonde {g : ℕ} (x : Fin g → ℤ_[r]) (hx : ∀ i j : Fin g, i < j → IsUnit (x j - x i))
    (v : Fin g → ℤ_[r]) (hv : ∀ i, IsUnit (v i)) (w : ℕ → ℤ_[r]) :
    ∃ c : Fin g → ℤ_[r], ∀ m ∈ Icc 1 g, w m = ∑ i, c i * (x i ^ (m - 1) * v i) := by
  have hdet : IsUnit (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ =>
      Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun j hj =>
        hx i j (Finset.mem_Ioi.mp hj)
  obtain ⟨d, hd⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)) (fun j : Fin g => w ((j : ℕ) + 1))
  refine ⟨fun i => d i * ↑(hv i).unit⁻¹, fun m hm => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
  have := congrFun hd ⟨m - 1, by omega⟩
  simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] at this
  rw [show m - 1 + 1 = m by omega] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := (hv i).val_inv_mul
  linear_combination (-(d i * x i ^ (m - 1))) * hi

end Abstract

section Concrete

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- The fixed part of the standard local module, as a subgroup. -/
def fixSub (A : ℤ) : AddSubgroup (JLs r A) where
  carrier := {x | FixedL r A x}
  add_mem' := by
    intro a b ha hb σ
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [map_add, ha σ, hb σ]
  zero_mem' := fun σ => map_zero _
  neg_mem' := by
    intro a ha σ
    simp only [Set.mem_ofPred_eq] at ha
    rw [map_neg, ha σ]

private theorem JmapInt_ofPoint' {K K' : Type} [Field K] [Field K'] (ℓ : ℕ) [Fact (Odd ℓ)] (A : ℤ)
    (f : K →+* K') [IsSmooth K ℓ (A : K)] [IsSmooth K' ℓ (A : K')] (x y : K) :
    JmapInt ℓ A f (ofPoint (ℓ := ℓ) (A := (A : K)) x y) = ofPoint (f x) (f y) := by
  have key : ∀ (a : K') (h : a = (A : K')) [IsSmooth K' ℓ a]
      (φ : J K ℓ (A : K) →+ J K' ℓ a) (z : J K ℓ (A : K)),
      φ z = ofPoint (A := a) (f x) (f y) →
      (h ▸ φ : J K ℓ (A : K) →+ J K' ℓ (A : K')) z = ofPoint (f x) (f y) := by
    intro a h _ φ z hz
    subst h
    exact hz
  have : IsSmooth K' ℓ (f (A : K)) := by rw [map_intCast]; infer_instance
  exact key _ (map_intCast f A) _ _ (J.map_ofPoint f x y)

/-- The class of a `ℤ_r`-point is fixed. -/
theorem fixedL_ptLs (A : ℤ) [IsSmooth (Kl r) r (A : Kl r)] (x y : ℤ_[r]) :
    FixedL r A (ptLs r A x y) := by
  intro σ
  show Compl.map r (gL r A σ) (Compl.of r _ _) = _
  have hmap : ∀ (f : J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r)) (z : J (Kl r) r (A : Kl r)),
      Compl.map r f (Compl.of r _ z) = Compl.of r _ (f z) := by
    intro f z
    simp [Compl.map, Compl.of, AdicCompletion.map_of]
  rw [hmap, JmapInt_ofPoint']
  simp only [ptLs, AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom, AlgEquiv.commutes]

end Concrete

end LogUnique

open LogUnique in
/-- **LOG-a from LOG-a0** (`LOGa_unique` of the bridge specification, word for word, with
the statement `LOGa0_fixed` for this setting and anchor as the hypothesis `hfix`). Any tied
`logZ` of an anchored instance is `D.L` on fixed elements, coordinates `1, …, g`. -/
theorem LOGa_unique_of_LOGa0 {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) (S : Setting r A)
    (a : S.Anchor) (hlog : a.LogTie)
    (hfix : ∀ x : S.JL, (∀ σ, S.sL σ x = x) ↔ FixedL r A (a.eL x))
    (x : S.JL) (hx : ∀ σ, S.sL σ x = x) :
    ∀ m ∈ Icc 1 ((r - 1) / 2), S.logZ x m = D.L (a.eL x) m := by
  have : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  obtain ⟨hadd, hsurj, hinj, htie, -⟩ := D.2
  have hr2 : r ≠ 2 := by omega
  set g := (r - 1) / 2 with hg
  let H := fixSub (r := r) A
  have hfixS : ∀ h : H, ∀ σ, S.sL σ (a.eL.symm h.1) = a.eL.symm h.1 := fun h =>
    (hfix _).mpr (by rw [AddEquiv.apply_symm_apply]; exact h.2)
  let φ : H →+ (ℕ → ℤ_[r]) :=
    AddMonoidHom.mk' (fun h => D.L h.1) (fun h h' => funext fun m => hadd _ _ h.2 h'.2 m)
  let ψ : H →+ (ℕ → ℤ_[r]) :=
    AddMonoidHom.mk' (fun h => S.logZ (a.eL.symm h.1)) (fun h h' => funext fun m => by
      show S.logZ (a.eL.symm (h.1 + h'.1)) m = _
      rw [map_add]
      exact S.logZ_add _ _ (hfixS h) (hfixS h') m)
  have hsurjH : ∀ w : ℕ → ℤ_[r], ∃ h : H, ∀ m ∈ Icc 1 g, φ h m = w m := fun w => by
    obtain ⟨Q, hQ, hQw⟩ := hsurj w
    exact ⟨⟨Q, hQ⟩, hQw⟩
  have hinjH : ∀ h h' : H, (∀ m ∈ Icc 1 g, φ h m = φ h' m) → h = h' := fun h h' hh =>
    Subtype.ext (hinj _ _ h.2 h'.2 hh)
  -- the points
  let xs : Fin g → ℤ_[r] := fun i => ((((i : ℕ) + 1 : ℤ) ^ 2 - A : ℤ) : ℤ_[r])
  have hb : ∀ i : Fin g, IsUnit ((((i : ℕ) + 1 : ℤ)) : ℤ_[r]) := fun i =>
    isUnit_intCast fun hd => by
      have := Int.le_of_dvd (by omega) hd
      have := i.2
      omega
  have hcong : ∀ i : Fin g,
      (r : ℤ_[r]) ∣ (xs i ^ r + (A : ℤ_[r])) - (((i : ℕ) + 1 : ℤ) : ℤ_[r]) ^ 2 := fun i => by
    have hz : (r : ℤ) ∣ (((i : ℕ) + 1 : ℤ) ^ 2 - A) ^ r - (((i : ℕ) + 1 : ℤ) ^ 2 - A) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp
      push_cast
      rw [ZMod.pow_card, sub_self]
    have := map_dvd (Int.castRingHom ℤ_[r]) hz
    simp only [map_sub, map_pow, eq_intCast, Int.cast_natCast] at this
    convert this using 1
    simp only [xs]
    push_cast
    ring
  choose y₀ hy₀ hy₀b using fun i => exists_sqrt hr2 (hb i) (hcong i)
  have hy₀u : ∀ i, IsUnit (y₀ i) := fun i => isUnit_of_dvd_sub (hb i) (hy₀b i)
  have hxs : ∀ i j : Fin g, i < j → IsUnit (xs j - xs i) := by
    intro i j hij
    have : xs j - xs i = (((((j : ℕ) + 1 : ℤ) ^ 2 - A) - (((i : ℕ) + 1 : ℤ) ^ 2 - A) : ℤ) : ℤ_[r]) := by
      simp only [xs]; push_cast; ring
    rw [this]
    apply isUnit_intCast
    intro hd
    have hfac : (((j : ℕ) + 1 : ℤ) ^ 2 - A) - (((i : ℕ) + 1 : ℤ) ^ 2 - A)
        = ((j : ℤ) - i) * ((i : ℤ) + j + 2) := by ring
    rw [hfac] at hd
    have hij' : (i : ℕ) < j := hij
    have hjg := j.2
    rcases (Nat.prime_iff_prime_int.mp (Fact.out : r.Prime)).dvd_or_dvd hd with h | h
    · have := Int.le_of_dvd (by omega) h
      omega
    · have := Int.le_of_dvd (by omega) h
      omega
  -- the vectors and the spanning
  let u : Fin g → ℕ → ℤ_[r] := fun i m => xs i ^ (m - 1) * ↑(hy₀u i).unit⁻¹
  have hspan : ∀ w : ℕ → ℤ_[r], ∃ c : Fin g → ℤ_[r], ∀ m ∈ Icc 1 g, w m = ∑ i, c i * u i m :=
    fun w => span_vandermonde xs hxs _ (fun i => Units.isUnit _) w
  -- the pinch at each point
  have hu : ∀ (i : Fin g) (Q : H), (∀ m ∈ Icc 1 g, φ Q m = u i m) →
      ∀ m ∈ Icc 1 g, ψ Q m = φ Q m := by
    intro i Q hQ
    refine pinch φ ψ g hsurjH hinjH (fun m => xs i ^ (m - 1)) (hy₀u i).unit Q ?_ ?_
    · intro m hm
      rw [hQ m hm]
      show xs i ^ (m - 1) * ↑(hy₀u i).unit⁻¹ * ↑(hy₀u i).unit = _
      rw [mul_assoc, Units.inv_mul, mul_one]
    · intro k
      set x1 : ℤ_[r] := xs i + (r : ℤ_[r]) ^ (k + 1) with hx1
      have hdx : x1 - xs i = (r : ℤ_[r]) ^ (k + 1) := by rw [hx1]; ring
      have hrdx : (r : ℤ_[r]) ∣ x1 - xs i := by rw [hdx]; exact dvd_pow_self _ (Nat.succ_ne_zero k)
      have hc1 : (r : ℤ_[r]) ∣ (x1 ^ r + (A : ℤ_[r])) - y₀ i ^ 2 := by
        rw [hy₀ i, show x1 ^ r + (A : ℤ_[r]) - (xs i ^ r + A) = x1 ^ r - xs i ^ r by ring]
        exact hrdx.trans (sub_dvd_pow_sub_pow _ _ _)
      obtain ⟨y1, hy1, hy1b⟩ := exists_sqrt hr2 (hy₀u i) hc1
      have hfD : FixedL r A (ptLs r A x1 y1 - ptLs r A (xs i) (y₀ i)) :=
        (fixSub (r := r) A).sub_mem (fixedL_ptLs A x1 y1) (fixedL_ptLs A (xs i) (y₀ i))
      refine ⟨⟨_, hfD⟩, fun m hm => ⟨?_, ?_⟩⟩
      · obtain ⟨c, hc⟩ := hlog (xs i) (y₀ i) x1 y1 (hy₀ i) hy1 (hy₀u i) hrdx hy1b m hm
        refine ⟨c, ?_⟩
        show S.logZ (a.eL.symm (ptLs r A x1 y1 - ptLs r A (xs i) (y₀ i))) m * y₀ i = _
        rw [map_sub]
        rw [hdx] at hc
        exact hc
      · obtain ⟨c, hc⟩ := htie (xs i) (y₀ i) x1 y1 (hy₀ i) hy1 (hy₀u i) hrdx hy1b m hm
        refine ⟨c, ?_⟩
        rw [hdx] at hc
        exact hc
  intro m hm
  have := assemble φ ψ g hsurjH hinjH u hspan hu ⟨a.eL x, (hfix x).mp hx⟩ m hm
  simpa [φ, ψ] using this

end GenFermat.Bridge
