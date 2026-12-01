/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogSmall
public import GenFermat.FiveFiveLogUnique
import Mathlib.Tactic

/-!
# Three assembly statements of the logarithm of the fifth-powers bridge

Skeleton the bridge specification;

Every proof in this file is complete. Each theorem carries the skeleton's name
and its statement word for word:

* `LOGc_G15`: under an anchor with a tied logarithm, `S.LogIso` (the logarithm is a bijection
  from the fixed part onto `ℤ_r ^ g`), from `LogSurj`, `LogInj` of the data and LOG-a.
* `LOGd_G16`: for `A = A_r`, `S.LogStar` (`log [P_⋆ - ∞] ≡ I_⋆`), from `LogPts` of the data at
  `(20, c_r)`, LOG-a and `ι_cls_eq_ptL`.
* `LOGf_D03`: `S.LevelTwoModel` from level two of the standard logarithm, through LOG-a and the
  identity `eL (lam ^ 2 • y) = (1 - T) ^ 2 (P ^ 2 (eL y))`, `T = zLs`, `ζ_L = zetaL ^ k`,
  `P = ∑_(i < k) T ^ i`.

LOG-a is `LOGa_unique_of_LOGa0` applied to `LOGa0_fixed`; no open statement
of the skeleton is assumed. Nothing here constructs a logarithm: `LogData` is the open statement
`D01L`, and the hypothesis `h2` of `LOGf_D03` is the open statement `LOGk_levelTwo`.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false

open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag GenFermat.OddHyperelliptic

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- Auxiliary declaration. -/
theorem LOGa_unique_std (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) (S : Setting r A)
    (a : S.Anchor) (hlog : a.LogTie) (x : S.JL) (hx : ∀ σ, S.sL σ x = x) :
    ∀ m ∈ Icc 1 ((r - 1) / 2), S.logZ x m = D.L (a.eL x) m :=
  LOGa_unique_of_LOGa0 h7 A hA0 D S a hlog (LOGa0_fixed S a) x hx

/-- **LOG-c (kind O, assembly).** G15 from the data. Depends on: LOG-a0, LOG-a. -/
theorem LOGc_G15 (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) (S : Setting r A)
    (a : S.Anchor) (hlog : a.LogTie) : S.LogIso := by
  have hD : IsLog r A D.L := D.2
  obtain ⟨-, hsurj, hinj, -, -⟩ := hD
  refine ⟨fun w => ?_, fun x y hx hy h => ?_⟩
  · obtain ⟨Q, hQ, hQw⟩ := hsurj w
    have hQ' : ∀ σ, S.sL σ (a.eL.symm Q) = a.eL.symm Q :=
      (LOGa0_fixed S a _).2 (by rwa [AddEquiv.apply_symm_apply])
    refine ⟨a.eL.symm Q, hQ', fun m hm => ?_⟩
    rw [LOGa_unique_std h7 A hA0 D S a hlog _ hQ' m hm, AddEquiv.apply_symm_apply]
    exact hQw m hm
  · apply a.eL.injective
    refine hinj _ _ ((LOGa0_fixed S a x).1 hx) ((LOGa0_fixed S a y).1 hy) fun m hm => ?_
    rw [← LOGa_unique_std h7 A hA0 D S a hlog x hx m hm,
      ← LOGa_unique_std h7 A hA0 D S a hlog y hy m hm]
    exact h m hm

/-- **LOG-d (kind O, assembly + arithmetic of `I_⋆`).** G16 from `LogPts` at `(20, c_r)`. Depends
 on: LOG-a, `ι_cls_eq_ptL`; -/
theorem LOGd_G16 (h7 : 7 ≤ r) (D : LogData r (Ar r)) (S : Setting r (Ar r)) (a : S.Anchor)
    (hlog : a.LogTie) : S.LogStar := by
  have hA0 := Ar_ne_zero r
  have : IsSmooth (Kl r) r ((Ar r : ℤ) : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  have : IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r) := isSmooth_intCast (Kg r) (NeZero.ne r) hA0
  have hD : IsLog r (Ar r) D.L := D.2
  obtain ⟨-, -, -, -, hpts⟩ := hD
  have hι : S.ι (S.pt 1 1) = a.ptL (20 : ℤ_[r]) ((cr r : ℤ) : ℤ_[r]) :=
    ι_cls_eq_ptL a (20 * 1) ((cr r : ℚ) * 1) 20 ((cr r : ℤ) : ℤ_[r]) (by simp; norm_cast) (by simp)
  have heL : a.eL (a.ptL (20 : ℤ_[r]) ((cr r : ℤ) : ℤ_[r]))
      = ptLs r (Ar r) 20 ((cr r : ℤ) : ℤ_[r]) := by
    unfold Setting.Anchor.ptL ptLs
    rw [AddEquiv.apply_symm_apply]
  have hfixed : ∀ σ, S.sL σ (S.ι (S.pt 1 1)) = S.ι (S.pt 1 1) := by
    rw [hι]
    exact (LOGa0_fixed S a _).2 (by rw [heL]; exact ptLs_fixed _ _ _)
  have hcurve : ((cr r : ℤ) : ℤ_[r]) ^ 2 = (20 : ℤ_[r]) ^ r + ((Ar r : ℤ) : ℤ_[r]) := by
    have hq := curve_change (r := r) (X := 1) (Y := 1) (by norm_num)
    have hz : (cr r) ^ 2 = 20 ^ r + Ar r := by
      have : ((cr r : ℚ)) ^ 2 = 20 ^ r + (Ar r : ℚ) := by simpa using hq
      exact_mod_cast this
    have := congrArg (Int.cast : ℤ → ℤ_[r]) hz
    push_cast at this
    exact this
  intro m hm
  have hm' := Finset.mem_Icc.1 hm
  have h1 := hpts 20 _ hcurve (isUnit_cr h7) m hm
  rw [padic_dvd_iff_toZMod, map_sub, sub_eq_zero, map_mul, map_mul, map_natCast, map_intCast,
    map_pow, map_ofNat] at h1
  have hcr : ((cr r : ℤ) : ZMod r) ≠ 0 := by
    have := (padic_isUnit_iff_toZMod _).1 (isUnit_cr (r := r) h7)
    rwa [map_intCast] at this
  have hm0 : ((m : ℕ) : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' hm'.1 (by omega)
  unfold Setting.logmod IStar
  rw [LOGa_unique_std h7 (Ar r) hA0 D S a hlog _ hfixed m hm, hι, heL,
    eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hm0 hcr)]
  exact h1

/-- Under an anchor, `lam ^ 2` acts on the standard module as `(1 - zLs) ^ 2` times an
endomorphism: `eL (lam ^ 2 • y) = y' - 2 zLs y' + zLs (zLs y')` for some `y'`. -/
theorem eL_lam_sq {A : ℤ} (S : Setting r A) (a : S.Anchor) (y : S.JL) :
    ∃ y' : JLs r A, a.eL (S.lam ^ 2 • y) = y' - (2 : ℤ) • zLs r A y' + zLs r A (zLs r A y') := by
  obtain ⟨k, -, hk⟩ := (zetaL_prim r).eq_pow_of_pow_eq_one a.ζL_prim.pow_eq_one
  obtain ⟨T, hT⟩ : ∃ T : AddMonoid.End (JLs r A), T = zLs r A := ⟨_, rfl⟩
  have hTk : TL r A ^ k
      = (J.zeta (A := (A : Kl r)) a.ζL a.ζL_prim.pow_eq_one).toAddMonoidHom := by
    refine DFunLike.ext _ _ fun x => ?_
    refine (zetaEnd_pow_apply (zetaL r) (zetaL_prim r).pow_eq_one k x).trans ?_
    rw [J.zeta_congr _ a.ζL_prim.pow_eq_one hk]
    rfl
  have hZ : ∀ x : S.JL, a.eL (a.ζ • x) = (T ^ k) (a.eL x) := by
    intro x
    rw [a.eL_ζ, hT]
    unfold zLs
    rw [Compl.map_pow, hTk]
    rfl
  obtain ⟨P, hP⟩ : ∃ P : AddMonoid.End (JLs r A), P = ∑ i ∈ range k, T ^ i := ⟨_, rfl⟩
  have hc : (1 - T) * P = P * (1 - T) := by
    rw [hP, mul_neg_geom_sum, geom_sum_mul_neg]
  have key : (1 - T) * (1 - T) * (P * P) = (1 - T ^ k) * (1 - T ^ k) := by
    rw [← mul_neg_geom_sum, ← hP]
    calc (1 - T) * (1 - T) * (P * P) = (1 - T) * ((1 - T) * P) * P := by noncomm_ring
      _ = (1 - T) * (P * (1 - T)) * P := by rw [hc]
      _ = (1 - T) * P * ((1 - T) * P) := by noncomm_ring
  refine ⟨(P * P) (a.eL y), ?_⟩
  have hlhs : a.eL (S.lam ^ 2 • y)
      = a.eL y - (T ^ k) (a.eL y) - ((T ^ k) (a.eL y) - (T ^ k) ((T ^ k) (a.eL y))) := by
    rw [a.lam_eq, show (1 - a.ζ) ^ 2 = 1 - 2 * a.ζ + a.ζ * a.ζ by ring, add_smul, sub_smul,
      one_smul, mul_smul, mul_smul, two_smul]
    simp only [map_add, map_sub, hZ]
    abel
  have happ : ∀ (F : AddMonoid.End (JLs r A)) (z : JLs r A),
      ((1 - F) * (1 - F)) z = z - F z - (F z - F (F z)) := by
    intro F z
    show (1 - F) ((1 - F) z) = _
    have h1 : ∀ w, (1 - F) w = w - F w := fun w => rfl
    rw [h1, h1, map_sub]
  have hrhs := happ T ((P * P) (a.eL y))
  rw [show ((1 - T) * (1 - T)) ((P * P) (a.eL y)) = ((1 - T) * (1 - T) * (P * P)) (a.eL y)
    from rfl, key, happ] at hrhs
  rw [hlhs, hrhs, ← hT, two_zsmul]
  abel

/-- **LOG-f (kind O, assembly).** D03 from level two of the standard logarithm. Depends on:
LOG-a0, LOG-a (and LOG-k for its hypothesis `h2`). -/
theorem LOGf_D03 (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) (h2 : LevelTwoStd r A D)
    (S : Setting r A) (a : S.Anchor) (hlog : a.LogTie) : S.LevelTwoModel := by
  obtain ⟨Λ, hΛ⟩ := h2
  let Λ' : LogLatticeModel r (A : ZMod r) (fermatQuotient r A : ZMod r) (deltaA r A : ZMod r) :=
    { Fil := fun n => {v | ∃ w ∈ Λ.Fil n, ∀ m ∈ Icc 1 ((r - 1) / 2), v m = w m}
      trace_description := by
        rintro n hn v ⟨w, hw, hvw⟩
        obtain ⟨Ds, hDs⟩ := Λ.trace_description n hn w hw
        exact ⟨Ds, fun m hm => (hvw m hm).trans (hDs m hm)⟩ }
  refine ⟨Λ', fun E hE hy => ?_⟩
  obtain ⟨y, rfl⟩ := hy
  refine ⟨fun m => PadicInt.toZMod (D.L (a.eL (S.lam ^ 2 • y)) m),
    hΛ _ ((LOGa0_fixed S a _).1 hE) (eL_lam_sq S a y), fun m hm => ?_⟩
  show PadicInt.toZMod (S.logZ _ m) = _
  rw [LOGa_unique_std h7 A hA0 D S a hlog _ hE m hm]

end GenFermat.Bridge

end
