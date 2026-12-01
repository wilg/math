/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogAssembly
public import GenFermat.FiveFiveLogPointCong
public import GenFermat.FiveFiveBridgeDescent
import Mathlib.Tactic

/-!
# Assembly of gap G14 (`XiOmega`) from the logarithm data

skeleton the bridge specification;

Every proof in this file is complete. Nothing here proves any case of `GenFermat.Conjecture` or constructs a logarithm (`LogData` is the open statement `D01L` of the skeleton).

* `Omega1_sum_mul`: `Ω₁` commutes with finite `𝔽_r`-linear combinations of vectors that agree on
  the coordinates `1, …, (r - 1) / 2`.
* `LOGe_G14_proved`: the statement `LOGe_G14` of the bridge specification, word for word,
  with no extra hypothesis. Combines `LOGa_unique_std`, `LOGe3_span`, `LOGe1_points_proved` and `DescentData.Anchor.Φloc_J` /
  `DescentData.Anchor.zsmul_Tloc`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag GenFermat.OddHyperelliptic

/-- `Ω₁` commutes with a finite linear combination of vectors that agrees on `1, …, (ℓ - 1) / 2`. -/
theorem Omega1_sum_mul {ℓ : ℕ} {ι : Type*} (s : Finset ι) (A' γ : ZMod ℓ) (v : ℕ → ZMod ℓ)
    (c : ι → ZMod ℓ) (w : ι → ℕ → ZMod ℓ)
    (h : ∀ m ∈ Icc 1 ((ℓ - 1) / 2), v m = ∑ i ∈ s, c i * w i m) :
    Omega1 ℓ A' γ v = ∑ i ∈ s, c i * Omega1 ℓ A' γ (w i) := by
  unfold Omega1
  have e : ∑ m ∈ Icc 1 ((ℓ - 1) / 2),
      (((ℓ - 1) / 2 - 1).choose (m - 1) : ZMod ℓ) * A' ^ ((ℓ - 1) / 2 - m) *
        ((((ℓ - 1) / 2 : ℕ) : ZMod ℓ) * (m : ZMod ℓ)⁻¹ + γ) * v m =
      ∑ m ∈ Icc 1 ((ℓ - 1) / 2), ∑ i ∈ s, c i *
        ((((ℓ - 1) / 2 - 1).choose (m - 1) : ZMod ℓ) * A' ^ ((ℓ - 1) / 2 - m) *
          ((((ℓ - 1) / 2 : ℕ) : ZMod ℓ) * (m : ZMod ℓ)⁻¹ + γ) * w i m) :=
    sum_congr rfl fun m hm => by
      rw [h m hm, mul_sum]
      exact sum_congr rfl fun i _ => by ring
  rw [e, sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum]

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **LOG-e (kind O, assembly).** G14 from the data. Depends on: LOG-a, LOG-e1, LOG-e3 and the
tie `Φloc_tie`. The statement of `LOGe_G14` in the bridge specification, word for word,
with no extra hypothesis. -/
theorem LOGe_G14_proved (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) (D : LogData r A)
    (S : Setting r A) (a : S.Anchor) (hlog : a.LogTie) (𝔇 : DescentData S) (b : 𝔇.Anchor a) :
    𝔇.XiOmega := by
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  have : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  have hD : IsLog r A D.L := D.2
  obtain ⟨hadd, -, -, -, hpts⟩ := hD
  intro E hE hphi1
  have hEf : FixedL r A (a.eL E) := (LOGa0_fixed S a E).1 hE
  obtain ⟨k, px, py, n, E', hc, hu, hE'f, hspan⟩ := LOGe3_span h7 A hA D (a.eL E) hEf
  have hPf : ∀ i, FixedL r A (ptLs r A (px i) (py i)) := fun i => ptLs_fixed A (px i) (py i)
  have hSf : FixedL r A (∑ i, n i • ptLs r A (px i) (py i)) :=
    FixedL.sum univ _ fun i _ => (hPf i).zsmul (n i)
  have hlog_mod : ∀ m ∈ Icc 1 ((r - 1) / 2), S.logmod E m =
      ∑ i, (n i : ZMod r) *
        (PadicInt.toZMod (px i) ^ m * ((m : ZMod r) * PadicInt.toZMod (py i))⁻¹) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
    have hm0 : (m : ZMod r) ≠ 0 := PC.natCast_ne_zero' hm1 (by omega)
    have hL : D.L (a.eL E) m =
        (∑ i, (n i : ℤ_[r]) * D.L (ptLs r A (px i) (py i)) m) + ((r : ℤ) : ℤ_[r]) * D.L E' m := by
      rw [hspan, hadd _ _ hSf (hE'f.zsmul (r : ℤ)) m,
        hadd.sum univ _ (fun i _ => (hPf i).zsmul (n i)) m, hadd.zsmul (r : ℤ) hE'f m]
      congr 1
      exact sum_congr rfl fun i _ => hadd.zsmul (n i) (hPf i) m
    unfold Setting.logmod
    rw [LOGa_unique_std h7 A hA0 D S a hlog E hE m hm, hL, map_add, map_sum, map_mul,
      map_intCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    congr 1
    have hpt := hpts (px i) (py i) (hc i) (hu i) m hm
    rw [padic_dvd_iff_toZMod, map_sub, sub_eq_zero, map_mul, map_mul, map_natCast, map_pow] at hpt
    have hpy0 : PadicInt.toZMod (py i) ≠ 0 := (padic_isUnit_iff_toZMod (py i)).1 (hu i)
    exact (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hm0 hpy0)).2 hpt
  have hΩ : ∑ i, (n i : ZMod r) * Omega1 r (A : ZMod r) (gammaA r A)
      (fun m => PadicInt.toZMod (px i) ^ m * ((m : ZMod r) * PadicInt.toZMod (py i))⁻¹) = 0 := by
    rw [← Omega1_sum_mul univ (A : ZMod r) (gammaA r A) (S.logmod E) (fun i => (n i : ZMod r))
      (fun i m => PadicInt.toZMod (px i) ^ m * ((m : ZMod r) * PadicInt.toZMod (py i))⁻¹) hlog_mod]
    exact hphi1
  have hdesc := LOGe1_points_proved h7 A hA k px py n hc hu hΩ
  apply b.eTloc.injective
  rw [map_zero]
  have hE_eq : E = ∑ i, n i • a.eL.symm (ptLs r A (px i) (py i)) + (r : ℤ) • a.eL.symm E' := by
    apply a.eL.injective
    rw [hspan, map_add, map_sum, map_zsmul, AddEquiv.apply_symm_apply]
    congr 1
    exact sum_congr rfl fun i _ => by rw [map_zsmul, AddEquiv.apply_symm_apply]
  rw [hE_eq, map_add, map_zsmul, b.zsmul_Tloc, add_zero, map_sum, map_sum, ← hdesc]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  congr 1
  unfold ptLs
  exact b.Φloc_J _

end GenFermat.Bridge

end
