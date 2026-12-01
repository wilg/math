/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeAnchor
import Mathlib.Tactic

/-!
# Gap G17 of the bridge: the tangent congruence of the logarithm

Skeleton the bridge specification;

Every proof in this file is complete. Nothing here proves any case of `GenFermat.Conjecture`: `G17_log_tangent` is a property of every anchored instance with a tied logarithm, and
no such instance is constructed in `GenFermat/` (that is the open statement `D01`).

* `logTie_tangent`: for any curve `y ^ 2 = x ^ r + A` and two `ℤ_r`-points `P ≠ P₀` in one
  residue disc with `y₀` a unit, `Setting.Anchor.LogTie` gives
  `log [P - P₀]_m = r ^ k (u x₀ ^ (m - 1) + r t_m)` with `u` a unit and `k = v_r(x - x₀) ≥ 1`.
  **This is the only place the tie is used.**
* `ι_pt_eq_ptL`: the anchor ties `eK_cls`, `eL_ι` and `J.map_ofPoint` identify the localisation
  of the class of a rational point with the local class `ptL` of the same point.
* `G17_log_tangent`: the skeleton's statement, word for word.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

/-! ### Two facts about the standard objects -/

/-- `JmapInt` sends the class of the point `(x, y)` to the class of `(f x, f y)`. (The same
proof as `GenFermat.Bridge.Checks.JmapInt_ofPoint`.) -/
theorem JmapInt_ofPoint_eq {K K' : Type} [Field K] [Field K'] (ℓ : ℕ) [Fact (Odd ℓ)] (A : ℤ)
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

theorem Compl.map_of_apply (r : ℕ) {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (x : M) : Compl.map r f (Compl.of r M x) = Compl.of r N (f x) := by
  simp [Compl.map, Compl.of, AdicCompletion.map_of]

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-! ### The tangent congruence from the tie (general curve, general base point) -/

omit [NeZero r] [Fact (Odd r)] in
/-- `r` is not a unit of `ℤ_r`. -/
theorem not_isUnit_natCast_self : ¬IsUnit (r : ℤ_[r]) := by
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hr.out.one_lt)

omit [NeZero r] [Fact (Odd r)] in
/-- An integer not divisible by `r` is a unit of `ℤ_r`. -/
theorem isUnit_intCast_of_not_dvd {n : ℤ} (h : ¬(r : ℤ) ∣ n) : IsUnit (n : ℤ_[r]) := by
  by_contra hn
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_int_lt_one_iff_dvd] at hn
  exact h hn

/-- **The tangent congruence from the tie.** For two `ℤ_r`-points `P = (x, y) ≠ P₀ = (x₀, y₀)`
of `y ^ 2 = x ^ r + A` in one residue disc, `y₀` a unit: there are `k`, a unit `u` and `t` with
`log [P - P₀]_m = r ^ k (u x₀ ^ (m - 1) + r t_m)` for `1 ≤ m ≤ (r - 1) / 2`. Here
`k = v_r(x - x₀) ≥ 1` and `u = (x - x₀) / (r ^ k y₀)`. The tie `hlog` is used once, at
`(x₀, y₀, x, y)`. -/
theorem logTie_tangent {A : ℤ} {S : Setting r A} (a : S.Anchor) (hlog : a.LogTie)
    [IsSmooth (Kl r) r (A : Kl r)] (x₀ y₀ x y : ℤ_[r]) (h₀ : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]))
    (h : y ^ 2 = x ^ r + (A : ℤ_[r])) (hy₀ : IsUnit y₀) (hx : (r : ℤ_[r]) ∣ x - x₀)
    (hy : (r : ℤ_[r]) ∣ y - y₀) (hne : x ≠ x₀) :
    ∃ (k : ℕ) (u : ℤ_[r]) (t : ℕ → ℤ_[r]), IsUnit u ∧ ∀ m ∈ Icc 1 ((r - 1) / 2),
      S.logZ (a.ptL x y - a.ptL x₀ y₀) m = (r : ℤ_[r]) ^ k * (u * x₀ ^ (m - 1) + (r : ℤ_[r]) * t m) := by
  have hz : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hspec := PadicInt.unitCoeff_spec hz
  set w : ℤ_[r] := (PadicInt.unitCoeff hz : ℤ_[r]) with hw
  have hwu : IsUnit w := (PadicInt.unitCoeff hz).isUnit
  obtain ⟨k, hk⟩ : ∃ k, (x - x₀).valuation = k + 1 := by
    rcases hv : (x - x₀).valuation with _ | k
    · exfalso
      rw [hv, pow_zero, mul_one] at hspec
      obtain ⟨d, hd⟩ := hx
      have : IsUnit ((r : ℤ_[r]) * d) := hd ▸ hspec ▸ hwu
      exact not_isUnit_natCast_self (isUnit_of_mul_isUnit_left this)
    · exact ⟨k, rfl⟩
  rw [hk] at hspec
  obtain ⟨yi, hyi⟩ : ∃ yi : ℤ_[r], y₀ * yi = 1 := ⟨(hy₀.unit⁻¹ : ℤ_[r]ˣ), hy₀.mul_val_inv⟩
  have hc := fun m (hm : m ∈ Icc 1 ((r - 1) / 2)) => hlog x₀ y₀ x y h₀ h hy₀ hx hy m hm
  classical
  refine ⟨k + 1, w * yi, fun m => if hm : m ∈ Icc 1 ((r - 1) / 2) then
    (r : ℤ_[r]) ^ k * w * w * yi * (hc m hm).choose else 0, hwu.mul ?_, fun m hm => ?_⟩
  · exact ⟨⟨yi, y₀, by rw [mul_comm]; exact hyi, hyi⟩, rfl⟩
  · simp only [hm, ↓reduceDIte]
    have e := (hc m hm).choose_spec
    generalize (hc m hm).choose = c at e ⊢
    rw [hspec] at e
    linear_combination yi * e - S.logZ (a.ptL x y - a.ptL x₀ y₀) m * hyi

/-! ### From rational points of `5 Y ^ 2 = 4 X ^ r + 1` to `ℤ_r`-points of `y ^ 2 = x ^ r + A_r` -/

omit [NeZero r] [Fact (Odd r)] in
theorem norm_lt_one_of_one_le_padicValRat {q : ℚ} (h : 1 ≤ padicValRat r q) :
    ‖(q : ℚ_[r])‖ < 1 := by
  rw [Padic.eq_padicNorm]
  by_cases hq : q = 0
  · simp [hq]
  rw [padicNorm.eq_zpow_of_ne_zero hq]
  push_cast
  exact zpow_lt_one_of_neg₀ (by exact_mod_cast hr.out.one_lt) (by linarith)

/-- The rational number `q` with `v_r(q) ≥ 1`, as an element of `ℤ_r`. -/
noncomputable def ofRatDisc (q : ℚ) (h : 1 ≤ padicValRat r q) : ℤ_[r] :=
  ⟨(q : ℚ_[r]), (norm_lt_one_of_one_le_padicValRat h).le⟩

omit [NeZero r] [Fact (Odd r)] in
@[simp] theorem coe_ofRatDisc (q : ℚ) (h : 1 ≤ padicValRat r q) :
    ((ofRatDisc q h : ℤ_[r]) : ℚ_[r]) = (q : ℚ_[r]) := rfl

omit [NeZero r] [Fact (Odd r)] in
theorem dvd_ofRatDisc (q : ℚ) (h : 1 ≤ padicValRat r q) : (r : ℤ_[r]) ∣ ofRatDisc q h :=
  (PadicInt.norm_lt_one_iff_dvd _).mp (norm_lt_one_of_one_le_padicValRat h)

omit [NeZero r] [Fact (Odd r)] in
theorem isUnit_two_five (h7 : 7 ≤ r) : IsUnit (2 : ℤ_[r]) ∧ IsUnit (5 : ℤ_[r]) := by
  have h2 : IsUnit ((2 : ℤ) : ℤ_[r]) := isUnit_intCast_of_not_dvd fun hd => by
    have := Int.le_of_dvd (by norm_num) hd; omega
  have h5 : IsUnit ((5 : ℤ) : ℤ_[r]) := isUnit_intCast_of_not_dvd fun hd => by
    have := Int.le_of_dvd (by norm_num) hd; omega
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h5⟩

omit [NeZero r] [Fact (Odd r)] in
/-- `c_r` is prime to `r` for `r ≥ 7`. -/
theorem isUnit_cr (h7 : 7 ≤ r) : IsUnit ((cr r : ℤ) : ℤ_[r]) := by
  obtain ⟨h2, h5⟩ := isUnit_two_five h7
  unfold cr
  push_cast
  exact (h2.pow _).mul (h5.pow _)

omit [NeZero r] [Fact (Odd r)] in
theorem isUnit_twenty (h7 : 7 ≤ r) : IsUnit (20 : ℤ_[r]) := by
  obtain ⟨h2, h5⟩ := isUnit_two_five h7
  have : (20 : ℤ_[r]) = 2 * 2 * 5 := by norm_num
  rw [this]
  exact (h2.mul h2).mul h5

omit hr [NeZero r] in
/-- The change of variables `(x, y) = (20 X, c_r Y)` takes `5 Y ^ 2 = 4 X ^ r + 1` to
`y ^ 2 = x ^ r + A_r` (`r` odd). -/
theorem curve_change {X Y : ℚ} (hc : 5 * Y ^ 2 = 4 * X ^ r + 1) :
    ((cr r : ℚ) * Y) ^ 2 = (20 * X) ^ r + (Ar r : ℚ) := by
  obtain ⟨n, hn⟩ := (inferInstance : Fact (Odd r)).out
  subst hn
  have e1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  have e2 : 2 * n + 1 - 1 = 2 * n := by omega
  unfold cr Ar
  rw [e1, e2]
  push_cast
  have h4 : (4 : ℚ) ^ (2 * n) = 2 ^ (4 * n) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have h20 : (20 : ℚ) ^ (2 * n) = 2 ^ (4 * n) * 5 ^ (2 * n) := by
    rw [show (20 : ℚ) = 4 * 5 by norm_num, mul_pow, h4]
  linear_combination (2 : ℚ) ^ (4 * n) * 5 ^ (2 * n + 1) * hc - 20 * X ^ (2 * n + 1) * h20
    - 5 ^ (2 * n + 1) * h4

/-- The localisation of the class of a rational point of `y ^ 2 = x ^ r + A` is the local class
of the same point (ties `eK_cls`, `eL_ι`; `J.map_ofPoint`). -/
theorem ι_cls_eq_ptL {A : ℤ} {S : Setting r A} (a : S.Anchor) [IsSmooth (Kg r) r (A : Kg r)]
    [IsSmooth (Kl r) r (A : Kl r)] (x y : ℚ) (x' y' : ℤ_[r]) (hx : (x' : ℚ_[r]) = (x : ℚ_[r]))
    (hy : (y' : ℚ_[r]) = (y : ℚ_[r])) : S.ι (S.cls x y) = a.ptL x' y' := by
  apply a.eL.injective
  rw [a.eL_ι, a.eK_cls, Compl.map_of_apply, JmapInt_ofPoint_eq, Setting.Anchor.ptL,
    AddEquiv.apply_symm_apply, hx, hy, map_ratCast, map_ratCast, map_ratCast, map_ratCast]

set_option linter.unusedVariables false in
/-- **G17 (kind O, now small).** For a rational point `P ≠ P_⋆` in the residue disc of `P_⋆`:
`log [P - P_⋆] ≡ r ^ k u e_⋆ (mod r ^ (k + 1))`, `u` a unit. Lemma 7.5 (the
congruence; the existence of the root is `Setting.exists_root`). With the anchors this is
algebra: `Setting.Anchor.LogTie` at `P₀ = P_⋆ = (20, c_r)`, the ties `eK_cls`, `eL_ι` and
`J.map_ofPoint`. The hypotheses `x(P) ≠ x₀` and `y(P) ≡ y₀` of the corrected Lemma 7.5
are the hypotheses `X ≠ 1` and `1 ≤ v_r(Y - 1)` of `Setting.LogTangent`. Depends on: nothing.

Proof: `logTie_tangent` at `P₀ = (20, c_r)`, `P = (20 X, c_r Y)`, through
`ι_cls_eq_ptL`. `hC2` and `hC3` are not used; `h7` makes `20` and `c_r` units of `ℤ_r`. -/
theorem G17_log_tangent (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (hC3 : ¬Wieferich r)
    (S : Setting r (Ar r)) (a : S.Anchor) (hlog : a.LogTie) : S.LogTangent := by
  intro X Y hc hX hvX hvY
  have hA0 := Ar_ne_zero r
  have : IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r) := isSmooth_intCast (Kg r) hr.out.ne_zero hA0
  have : IsSmooth (Kl r) r ((Ar r : ℤ) : Kl r) := isSmooth_intCast (Kl r) hr.out.ne_zero hA0
  set d := ofRatDisc (X - 1) hvX
  set e := ofRatDisc (Y - 1) hvY
  set x₀ : ℤ_[r] := 20
  set y₀ : ℤ_[r] := ((cr r : ℤ) : ℤ_[r])
  set x : ℤ_[r] := 20 * (d + 1)
  set y : ℤ_[r] := ((cr r : ℤ) : ℤ_[r]) * (e + 1)
  have h20c : ((20 : ℤ_[r]) : ℚ_[r]) = 20 := by
    exact_mod_cast PadicInt.coe_natCast 20
  have hxq : (x : ℚ_[r]) = ((20 * X : ℚ) : ℚ_[r]) := by
    simp only [x, d, h20c, PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_one, coe_ofRatDisc]
    push_cast; ring
  have hyq : (y : ℚ_[r]) = (((cr r : ℚ) * Y : ℚ) : ℚ_[r]) := by
    simp only [y, e, PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_one, coe_ofRatDisc,
      PadicInt.coe_intCast]
    push_cast; ring
  have hx₀q : (x₀ : ℚ_[r]) = ((20 * 1 : ℚ) : ℚ_[r]) := by
    simp only [x₀, h20c]; push_cast; ring
  have hy₀q : (y₀ : ℚ_[r]) = (((cr r : ℚ) * 1 : ℚ) : ℚ_[r]) := by
    simp only [y₀, PadicInt.coe_intCast]; push_cast; ring
  have hcurve : ∀ (X Y : ℚ) (x y : ℤ_[r]), (x : ℚ_[r]) = ((20 * X : ℚ) : ℚ_[r]) →
      (y : ℚ_[r]) = (((cr r : ℚ) * Y : ℚ) : ℚ_[r]) → 5 * Y ^ 2 = 4 * X ^ r + 1 →
      y ^ 2 = x ^ r + ((Ar r : ℤ) : ℤ_[r]) := by
    intro X Y x y hx hy hc
    apply Subtype.ext
    show ((y ^ 2 : ℤ_[r]) : ℚ_[r]) = ((x ^ r + ((Ar r : ℤ) : ℤ_[r]) : ℤ_[r]) : ℚ_[r])
    rw [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_intCast, hx, hy]
    have := curve_change (r := r) hc
    exact_mod_cast congrArg (fun q : ℚ => (q : ℚ_[r])) this
  have h₀ : y₀ ^ 2 = x₀ ^ r + ((Ar r : ℤ) : ℤ_[r]) :=
    hcurve 1 1 x₀ y₀ hx₀q hy₀q (by rw [one_pow]; norm_num)
  have h₁ : y ^ 2 = x ^ r + ((Ar r : ℤ) : ℤ_[r]) := hcurve X Y x y hxq hyq hc
  have hdx : (r : ℤ_[r]) ∣ x - x₀ := by
    have : x - x₀ = 20 * d := by simp only [x, x₀]; ring
    rw [this]; exact dvd_mul_of_dvd_right (dvd_ofRatDisc _ _) _
  have hdy : (r : ℤ_[r]) ∣ y - y₀ := by
    have : y - y₀ = ((cr r : ℤ) : ℤ_[r]) * e := by simp only [y, y₀]; ring
    rw [this]; exact dvd_mul_of_dvd_right (dvd_ofRatDisc _ _) _
  have hne : x ≠ x₀ := by
    intro h
    have h' : (x : ℚ_[r]) = (x₀ : ℚ_[r]) := by rw [h]
    rw [hxq, hx₀q] at h'
    have : (20 * X : ℚ) = 20 * 1 := by exact_mod_cast h'
    exact hX (by linarith)
  obtain ⟨k, u, t, hu, hlogt⟩ :=
    logTie_tangent a hlog x₀ y₀ x y h₀ h₁ (isUnit_cr h7) hdx hdy hne
  refine ⟨k, u, t, hu, fun m hm => ?_⟩
  have e1 : S.ι (S.pt X Y) = a.ptL x y := ι_cls_eq_ptL a _ _ x y hxq hyq
  have e2 : S.ι (S.pt 1 1) = a.ptL x₀ y₀ := ι_cls_eq_ptL a _ _ x₀ y₀ hx₀q hy₀q
  rw [map_sub, e1, e2, hlogt m hm]

end GenFermat.Bridge

end
