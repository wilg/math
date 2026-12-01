/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeAnchor
public import GenFermat.FiveFiveBridgeIrred
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# Gap G08 of the bridge: the eigenspace decomposition, reduced to one stability fact

Skeleton the bridge specification;

Every proof in this file is complete. `G08_eigen_decomposition` itself is
**not** proved here. `G08_of_inQ_stable` proves `DescentData.EigDecomp` for every anchored
descent datum over an anchored `Setting` for `A_r`, from **one** hypothesis: `inQ` is closed
under every `sT σ` (on the west's side: the group `𝒬` of `inQStd` is stable under the
automorphisms of `F = ℚ(ζ_r, √A_r)`; open because Mathlib lacks the transport of the valuations
at the primes of `𝓞 F` along a ring automorphism). What is proved:

* `exists_eigen` (A): an action of `(ℤ/r)ˣ` on a group killed by `r`; a non-zero element with
  a property closed under `0`, `+` and the action has a non-zero eigencomponent with that
  property (the projectors `∑ₓ x ^ (-n) • s x`, and `∑ₙ x ^ n = 0` for `x ≠ 1`).
* `Setting.Anchor.u_smul`, `Setting.Anchor.u_zpow_smul` (B): on a module killed by `lam`,
  `u σ` acts as the integer `gal σ` (from `sO_lam`, `sO_ζ`, `lam_eq`, `O_dom`).
* `galK`, `galAut`, `DescentData.Anchor.sT_one`, `DescentData.Anchor.sT_mul` (C): the
  automorphisms of `F` over `ζ ↦ ζ ^ k` fixing `√A` exist, so by `sT_tie` the maps `sT` form an
  action of `(ℤ/r)ˣ`.
* `G08_of_stable` (D): `EigDecomp` from four closure properties.
* `numberField_Fg`, `inQStd_zero'`, `inQStd_add`, `G08_of_stable_Ar` (E): `F` is a number field
  (with C05), so `inQ_tie` applies, and `inQ` contains `0` and is closed under `+`.
* `cyclotomic_irreducible_padic`, `galL`, `embF`, `galLF`, `embF_galAut`,
  `DescentData.Anchor.res_sT`, `G08_of_inQ_stable` (F): `Φ_r` is irreducible over `ℚ_r`, so
  the automorphisms extend to `F_𝔩` compatibly with `F → F_𝔩` ("`𝔩` is the only prime above
  `r`"), and the kernel of `res` is stable under `sT`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset Polynomial GenFermat.OddHyperelliptic

/-! ### A. Eigencomponents of an action of `(ℤ/r)ˣ` on a group killed by `r` -/

section Abstract

variable {r : ℕ} [hr : Fact r.Prime] {T : Type*} [AddCommGroup T]

theorem val_nsmul_eq_smul (hT : ∀ t : T, r • t = 0) (c : ZMod r) (t : T) :
    let _ := AddCommGroup.zmodModule hT
    c.val • t = c • t := by
  let _ := AddCommGroup.zmodModule hT
  rw [← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_zmod_val]

/-- **Eigencomponents.** Let `s` be an action of `(ℤ/r)ˣ` on a group killed by `r`, and `P` a
property closed under `0`, `+` and the action. A non-zero `a` with `P a` has a non-zero
eigencomponent `b` with `P b`: `s x b = x ^ n b` for all `x`. -/
theorem exists_eigen (hT : ∀ t : T, r • t = 0) (s : (ZMod r)ˣ → T →+ T)
    (s_one : ∀ t, s 1 t = t) (s_mul : ∀ x y t, s (x * y) t = s x (s y t))
    (P : T → Prop) (P0 : P 0) (Padd : ∀ a b, P a → P b → P (a + b))
    (Ps : ∀ x a, P a → P (s x a)) (a : T) (hPa : P a) (ha : a ≠ 0) :
    ∃ (n : ℕ) (b : T), P b ∧ b ≠ 0 ∧ ∀ x, s x b = ((x : ZMod r) ^ n).val • b := by
  let _ := AddCommGroup.zmodModule hT
  have hv : ∀ (c : ZMod r) (t : T), c.val • t = c • t := val_nsmul_eq_smul hT
  have Pn : ∀ (k : ℕ) b, P b → P (k • b) := by
    intro k b hb
    induction k with
    | zero => simpa using P0
    | succ n ih => rw [succ_nsmul]; exact Padd _ _ ih hb
  have Psmul : ∀ (c : ZMod r) b, P b → P (c • b) := fun c b hb => by
    rw [← hv]; exact Pn _ _ hb
  have hs : ∀ y (c : ZMod r) t, s y (c • t) = c • s y t := fun y c t => by
    rw [← hv, map_nsmul, hv]
  let B : ℕ → T := fun n => ∑ x : (ZMod r)ˣ, (((x⁻¹ : (ZMod r)ˣ) : ZMod r) ^ n) • s x a
  have PB : ∀ n, P (B n) := fun n =>
    Finset.sum_induction _ P Padd P0 (fun x _ => Psmul _ _ (Ps x a hPa))
  have eigB : ∀ n y, s y (B n) = ((y : ZMod r) ^ n) • B n := by
    intro n y
    simp only [B, map_sum, hs, ← s_mul, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun x => ?_)
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    congr 1
    have hy : (y : ZMod r) * ((y⁻¹ : (ZMod r)ˣ) : ZMod r) = 1 := Units.mul_inv y
    rw [mul_pow, mul_comm (((x⁻¹ : (ZMod r)ˣ) : ZMod r) ^ n), ← mul_assoc, ← mul_pow, hy,
      one_pow, one_mul]
  have hgeom : ∀ x : (ZMod r)ˣ, x ≠ 1 →
      ∑ n ∈ range (r - 1), (((x⁻¹ : (ZMod r)ˣ) : ZMod r) ^ n) = 0 := by
    intro x hx
    have hz1 : ((x⁻¹ : (ZMod r)ˣ) : ZMod r) ≠ 1 := by
      intro h
      apply hx
      have : x⁻¹ = 1 := Units.ext h
      exact inv_eq_one.mp this
    rw [geom_sum_eq hz1, ZMod.pow_card_sub_one_eq_one (Units.ne_zero _), sub_self, zero_div]
  have hsum : ∑ n ∈ range (r - 1), B n = -a := by
    simp only [B]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rw [Finset.sum_eq_single (1 : (ZMod r)ˣ) (fun x _ hx => by rw [hgeom x hx, zero_smul])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [inv_one, Units.val_one, one_pow, Finset.sum_const, Finset.card_range, s_one]
    rw [← hv]
    have hr1 : 1 ≤ r := hr.out.one_lt.le
    have : ((r - 1) • (1 : ZMod r)) = -1 := by
      rw [nsmul_eq_mul, mul_one, Nat.cast_sub hr1, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [this, hv, neg_smul, one_smul]
  have hne : ∑ n ∈ range (r - 1), B n ≠ 0 := by rw [hsum]; exact neg_ne_zero.mpr ha
  obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨n, B n, PB n, hn, fun x => by rw [eigB, hv]⟩

end Abstract

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-! ### B. `u σ` acts as `ω(σ)` on a module killed by `lam` -/

/-- On a module killed by `lam`, `u σ = σ(lam) / lam` acts as the integer `gal σ`. -/
theorem Setting.Anchor.u_smul {A : ℤ} {S : Setting r A} (a : S.Anchor) {M : Type*}
    [AddCommGroup M] [Module S.O M] (hM : ∀ t : M, S.lam • t = 0) (σ : S.G) (t : M) :
    ((S.u σ : S.Oˣ) : S.O) • t = ((a.gal σ : (ZMod r)ˣ) : ZMod r).val • t := by
  have := a.O_dom
  set k := ((a.gal σ : (ZMod r)ˣ) : ZMod r).val
  have hζt : a.ζ • t = t := by
    have h := hM t
    rw [a.lam_eq, sub_smul, one_smul, sub_eq_zero] at h
    exact h.symm
  have hpow : ∀ i : ℕ, a.ζ ^ i • t = t := by
    intro i
    induction i with
    | zero => rw [pow_zero, one_smul]
    | succ i ih => rw [pow_succ, mul_smul, hζt, ih]
  have hne : (1 - a.ζ) ≠ 0 := by
    rw [sub_ne_zero]
    exact (a.ζ_prim.ne_one hr.out.one_lt).symm
  have hu : (S.u σ : S.O) = ∑ i ∈ range k, a.ζ ^ i := by
    have h1 := S.sO_lam σ
    rw [a.lam_eq, map_sub, map_one, a.sO_ζ] at h1
    have h2 := geom_sum_mul a.ζ k
    have h3 : ((S.u σ : S.O) - ∑ i ∈ range k, a.ζ ^ i) * (1 - a.ζ) = 0 := by
      linear_combination -h1 + h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hne)
  rw [hu, Finset.sum_smul]
  simp only [hpow]
  rw [Finset.sum_const, Finset.card_range]

/-- The same for the powers `u σ ^ n` on a module killed by `lam` and by `r`. -/
theorem Setting.Anchor.u_zpow_smul {A : ℤ} {S : Setting r A} (a : S.Anchor) {M : Type*}
    [AddCommGroup M] [Module S.O M] (hM : ∀ t : M, S.lam • t = 0) (hT : ∀ t : M, r • t = 0)
    (σ : S.G) (n : ℕ) (t : M) :
    ((S.u σ ^ (n : ℤ) : S.Oˣ) : S.O) • t = (((a.gal σ : (ZMod r)ˣ) : ZMod r) ^ n).val • t := by
  have : Fact (1 < r) := ⟨hr.out.one_lt⟩
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
  induction n generalizing t with
  | zero => rw [pow_zero, pow_zero, one_smul, ZMod.val_one, one_nsmul]
  | succ n ih =>
    rw [pow_succ, mul_smul, a.u_smul hM, smul_comm, ih, pow_succ,
      val_nsmul_eq_smul hT, val_nsmul_eq_smul hT, val_nsmul_eq_smul hT]
    let _ := AddCommGroup.zmodModule hT
    rw [smul_smul, mul_comm]

/-! ### C. The automorphisms of `F` and the action `sT` -/

section Galois

variable {A : ℤ}

omit hr [Fact (Odd r)] in
/-- `Kg r` is the `r`-th cyclotomic extension of `ℚ` (stated, because instance search does not
find `CyclotomicField.isCyclotomicExtension` here). -/
theorem isCyclotomicExtension_Kg : IsCyclotomicExtension {r} ℚ (Kg r) :=
  CyclotomicField.isCyclotomicExtension r ℚ

attribute [local instance] isCyclotomicExtension_Kg

/-- The automorphism of `K = ℚ(ζ_r)` with `ζK ↦ ζK ^ k`, `k` a unit modulo `r`. -/
noncomputable def galK (a' : Kg r) (ha' : IsPrimitiveRoot a' r) (x : (ZMod r)ˣ) :
    Kg r ≃ₐ[ℚ] Kg r :=
  (ha'.powerBasis ℚ).equivOfMinpoly
    ((ha'.pow_of_coprime _ (ZMod.val_coe_unit_coprime x)).powerBasis ℚ) (by
      rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
        ← Polynomial.cyclotomic_eq_minpoly_rat ha' (NeZero.pos r),
        ← Polynomial.cyclotomic_eq_minpoly_rat (ha'.pow_of_coprime _ (ZMod.val_coe_unit_coprime x))
          (NeZero.pos r)])

omit [Fact (Odd r)] in
theorem galK_apply (a' : Kg r) (ha' : IsPrimitiveRoot a' r) (x : (ZMod r)ˣ) :
    galK a' ha' x a' = a' ^ (x : ZMod r).val := by
  have h := PowerBasis.equivOfMinpoly_gen (ha'.powerBasis ℚ)
    ((ha'.pow_of_coprime _ (ZMod.val_coe_unit_coprime x)).powerBasis ℚ)
  unfold galK
  simpa only [IsPrimitiveRoot.powerBasis_gen] using h _

/-- The automorphism of `F = K(√A)` with `ζK ↦ ζK ^ k` and `√A ↦ √A`. -/
noncomputable def galAut (a' : Kg r) (ha' : IsPrimitiveRoot a' r) (x : (ZMod r)ˣ) :
    Fg r A →+* Fg r A :=
  AdjoinRoot.lift ((AdjoinRoot.of (X ^ 2 - C (A : Kg r))).comp
    ((galK a' ha' x : Kg r ≃ₐ[ℚ] Kg r) : Kg r →+* Kg r)) (AdjoinRoot.root _) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply,
        show ((galK a' ha' x : Kg r ≃ₐ[ℚ] Kg r) : Kg r →+* Kg r) (A : Kg r) = (A : Kg r) from
          map_intCast _ _]
      exact sub_eq_zero.mpr (sqrtA_sq (Kg r) (A : Kg r)))

omit [Fact (Odd r)] in
theorem galAut_of (a' : Kg r) (ha' : IsPrimitiveRoot a' r) (x : (ZMod r)ˣ) :
    galAut (A := A) a' ha' x (AdjoinRoot.of _ a') = AdjoinRoot.of _ a' ^ (x : ZMod r).val := by
  rw [galAut, AdjoinRoot.lift_of, RingHom.comp_apply]
  erw [galK_apply]
  rw [map_pow]

omit [Fact (Odd r)] in
theorem galAut_sqrtA (a' : Kg r) (ha' : IsPrimitiveRoot a' r) (x : (ZMod r)ˣ) :
    galAut (A := A) a' ha' x (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kg r) (A : Kg r) :=
  AdjoinRoot.lift_root _

variable {S : Setting r A} {a : S.Anchor} {𝔇 : DescentData S}

/-- `sT_tie` in the form used below. -/
theorem DescentData.Anchor.sT_eT_symm (b : 𝔇.Anchor a) (σ : S.G) (f : Fg r A →+* Fg r A)
    (h1 : f (AdjoinRoot.of _ a.ζK) = AdjoinRoot.of _ a.ζK ^ ((a.gal σ : (ZMod r)ˣ) : ZMod r).val)
    (h2 : f (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kg r) (A : Kg r)) (u : (Fg r A)ˣ) :
    𝔇.sT σ (b.eT.symm (unitClass r u)) = b.eT.symm (unitClass r (Units.map (f : Fg r A →* Fg r A) u)) := by
  rw [← b.sT_tie σ f h1 h2 u, AddEquiv.symm_apply_apply]

theorem DescentData.Anchor.exists_eq (b : 𝔇.Anchor a) (t : 𝔇.T) :
    ∃ u : (Fg r A)ˣ, t = b.eT.symm (unitClass r u) := by
  obtain ⟨u, hu⟩ := unitClass_surjective (K := Kg r) (A := (A : Kg r)) r (b.eT t)
  exact ⟨u, by rw [hu, AddEquiv.symm_apply_apply]⟩

/-- `sT` at the identity of `(ℤ/r)ˣ` is the identity. -/
theorem DescentData.Anchor.sT_one (b : 𝔇.Anchor a) (t : 𝔇.T) :
    𝔇.sT (a.gal.symm 1) t = t := by
  have : Fact (1 < r) := ⟨hr.out.one_lt⟩
  obtain ⟨u, rfl⟩ := b.exists_eq t
  rw [b.sT_eT_symm _ (RingHom.id _) (by simp [ZMod.val_one]) rfl]
  rfl

/-- `sT` is an action of `(ℤ/r)ˣ`. -/
theorem DescentData.Anchor.sT_mul (b : 𝔇.Anchor a) (x y : (ZMod r)ˣ) (t : 𝔇.T) :
    𝔇.sT (a.gal.symm (x * y)) t = 𝔇.sT (a.gal.symm x) (𝔇.sT (a.gal.symm y) t) := by
  obtain ⟨u, rfl⟩ := b.exists_eq t
  have hz : (AdjoinRoot.of (X ^ 2 - C (A : Kg r)) a.ζK) ^ r = 1 := by
    rw [← map_pow, a.ζK_prim.pow_eq_one, map_one]
  rw [b.sT_eT_symm (a.gal.symm y) (galAut a.ζK a.ζK_prim y) (by rw [Equiv.apply_symm_apply, galAut_of])
      (galAut_sqrtA _ _ _),
    b.sT_eT_symm (a.gal.symm x) (galAut a.ζK a.ζK_prim x) (by rw [Equiv.apply_symm_apply, galAut_of])
      (galAut_sqrtA _ _ _),
    b.sT_eT_symm (a.gal.symm (x * y)) ((galAut a.ζK a.ζK_prim x).comp (galAut a.ζK a.ζK_prim y)) (by
        rw [Equiv.apply_symm_apply, RingHom.comp_apply, galAut_of, map_pow, galAut_of, ← pow_mul,
          Units.val_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hz])
      (by rw [RingHom.comp_apply, galAut_sqrtA, galAut_sqrtA])]
  rfl

end Galois

/-! ### D. G08 from the four closure properties -/

/-- **G08 reduced.** For every anchored descent datum over an anchored `Setting` (any `A`): if
`inQ` contains `0` and is closed under `+` and under every `sT σ`, and the kernel of `res` is
closed under every `sT σ`, then `DescentData.EigDecomp` holds. The eigencomponent has
`ν = n ≥ 0`. -/
theorem G08_of_stable {A : ℤ} (S : Setting r A) (a : S.Anchor) (𝔇 : DescentData S)
    (b : 𝔇.Anchor a) (hQ0 : 𝔇.inQ 0) (hQadd : ∀ s t, 𝔇.inQ s → 𝔇.inQ t → 𝔇.inQ (s + t))
    (hQs : ∀ σ t, 𝔇.inQ t → 𝔇.inQ (𝔇.sT σ t))
    (hRs : ∀ σ t, 𝔇.res t = 0 → 𝔇.res (𝔇.sT σ t) = 0) : 𝔇.EigDecomp := by
  intro a₀ hQ ha hres
  have hT : ∀ t : 𝔇.T, r • t = 0 := fun t => b.eT.injective (by
    rw [map_nsmul, map_zero]; exact nsmul_descentTarget r _)
  obtain ⟨n, c, ⟨hcQ, hcres⟩, hc0, hceig⟩ := exists_eigen hT (fun x => 𝔇.sT (a.gal.symm x))
    b.sT_one b.sT_mul (fun t => 𝔇.inQ t ∧ 𝔇.res t = 0) ⟨hQ0, map_zero _⟩
    (fun s t hs ht => ⟨hQadd s t hs.1 ht.1, by rw [map_add, hs.2, ht.2, add_zero]⟩)
    (fun x t ht => ⟨hQs _ t ht.1, hRs _ t ht.2⟩) a₀ ⟨hQ, hres⟩ ha
  refine ⟨n, c, hcQ, hc0, hcres, fun σ => ?_⟩
  have h := hceig (a.gal σ)
  rw [Equiv.symm_apply_apply] at h
  rw [h, a.u_zpow_smul b.T_lam hT]

/-! ### E. `F` is a number field; `𝒬` contains `0` and is closed under `+` -/

section Q

open NumberField IsDedekindDomain

omit hr [Fact (Odd r)] in
/-- **`F = K(√A)` is a number field** when `X ^ 2 - A` is irreducible over `K`: the instance
under which the ties `inQ_tie` and `Cl_tie` of `DescentData.Anchor` are stated. -/
theorem numberField_Fg (A : ℤ) [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] :
    NumberField (Fg r A) := by
  have hmon : (X ^ 2 - C (A : Kg r) : (Kg r)[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have : Module.Finite (Kg r) (Fg r A) := (AdjoinRoot.powerBasis' hmon).finite
  have : CharZero (Fg r A) := charZero_of_injective_algebraMap (algebraMap ℚ (Fg r A)).injective
  have : FiniteDimensional ℚ (Fg r A) := Module.Finite.trans (Kg r) (Fg r A)
  exact ⟨⟩

omit hr [Fact (Odd r)] in
theorem inQStd_zero' {A : ℤ} [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] : inQStd r A 0 := by
  refine ⟨⟨1, 1, ?_, by simp⟩, fun 𝔔 => ?_⟩
  · exact (unitClass_eq_zero_iff r 1).mpr ⟨1, by simp⟩
  · exact map_one (𝔔.valuationOfNeZeroMod r)

omit hr [Fact (Odd r)] in
theorem inQStd_add {A : ℤ} [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] {s t : DescentTarget (Kg r) (A : Kg r) r} (hs : inQStd r A s)
    (ht : inQStd r A t) : inQStd r A (s + t) := by
  obtain ⟨⟨u, c, hu, hc⟩, hvs⟩ := hs
  obtain ⟨⟨v, d, hv, hd⟩, hvt⟩ := ht
  refine ⟨⟨u * v, c * d, by rw [unitClass_mul, hu, hv], by
    rw [Units.val_mul, map_mul, hc, hd, mul_pow]⟩, fun 𝔔 => ?_⟩
  rw [toMul_add, map_mul, hvs 𝔔, hvt 𝔔, one_mul]

/-- **G08 for the curve of the theorem, reduced to two stability facts.** For `A = A_r`
(`X ^ 2 - A_r` irreducible over `K` by C05, so `F` is a number field and `inQ_tie` applies):
if `inQ` is closed under every `sT σ` and the kernel of `res` is closed under every `sT σ`, then
`DescentData.EigDecomp` holds. -/
theorem G08_of_stable_Ar (h7 : 7 ≤ r) (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S)
    (b : 𝔇.Anchor a) (hQs : ∀ σ t, 𝔇.inQ t → 𝔇.inQ (𝔇.sT σ t))
    (hRs : ∀ σ t, 𝔇.res t = 0 → 𝔇.res (𝔇.sT σ t) = 0) : 𝔇.EigDecomp := by
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X])) :=
    ⟨C05_irreducible_global' r h7⟩
  have : NumberField (Fg r (Ar r)) := numberField_Fg (Ar r)
  refine G08_of_stable S a 𝔇 b ?_ ?_ hQs hRs
  · exact (b.inQ_tie 0).mpr (by rw [map_zero]; exact inQStd_zero')
  · intro s t hs ht
    rw [b.inQ_tie] at hs ht ⊢
    rw [map_add]
    exact inQStd_add hs ht

end Q

/-! ### F. The local automorphisms; the kernel of `res` is stable under `sT`

`𝔩` is the only prime of `F` above `r`: every automorphism `galAut x` of `F` extends along
`embF : F → F_𝔩` to the automorphism `galLF x` of `F_𝔩` (`embF_galAut`). This needs the
automorphisms of `K_λ = ℚ_r(ζ_r)` with `ζ ↦ ζ ^ k`, hence that `Φ_r` is irreducible over `ℚ_r`. -/

section Local

variable {A : ℤ} {S : Setting r A}

omit [NeZero r] [Fact (Odd r)] in
/-- **`Φ_r` is irreducible over `ℚ_r`** (Eisenstein at `r` for `Φ_r(X + 1)` over `ℤ_r`, then
Gauss's lemma). Not in Mathlib. -/
theorem cyclotomic_irreducible_padic (r : ℕ) [hr : Fact r.Prime] :
    Irreducible (cyclotomic r ℚ_[r]) := by
  have E := cyclotomic_comp_X_add_one_isEisensteinAt r
  set φ : ℤ →+* ℤ_[r] := Int.castRingHom ℤ_[r]
  set P : Ideal ℤ_[r] := Ideal.span {(r : ℤ_[r])}
  have hP : P.IsPrime := by
    rw [show P = IsLocalRing.maximalIdeal ℤ_[r] from (PadicInt.maximalIdeal_eq_span_p).symm]
    infer_instance
  have hg : (cyclotomic r ℤ_[r]).comp (X + 1) = ((cyclotomic r ℤ).comp (X + 1)).map φ := by
    rw [Polynomial.map_comp, map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one]
  have hmem : ∀ c : ℤ, c ∈ Submodule.span ℤ {(r : ℤ)} → φ c ∈ P := by
    intro c hc
    rw [Ideal.mem_span_singleton]
    rw [Submodule.mem_span_singleton] at hc
    obtain ⟨a, rfl⟩ := hc
    exact ⟨(a : ℤ_[r]), by simp [φ, mul_comm]⟩
  have hmon : ((cyclotomic r ℤ_[r]).comp (X + 1)).Monic :=
    (cyclotomic.monic r ℤ_[r]).comp (monic_X_add_C 1) (by
      rw [show (X + 1 : ℤ_[r][X]) = X + C 1 by rw [map_one], natDegree_X_add_C]; norm_num)
  have hdeg : ((cyclotomic r ℤ_[r]).comp (X + 1)).natDegree = r - 1 := by
    rw [natDegree_comp, natDegree_cyclotomic, Nat.totient_prime hr.out]
    rw [show (X + 1 : ℤ_[r][X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]
  have hE : ((cyclotomic r ℤ_[r]).comp (X + 1)).IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmon.leadingCoeff]
      intro h
      exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    · intro n hn
      rw [hg, coeff_map]
      apply hmem
      apply E.mem
      rw [hg, natDegree_map_eq_of_injective (RingHom.injective_int φ)] at hn
      exact hn
    · rw [hg, coeff_map, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
        eval_one_cyclotomic_prime, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro h
      obtain ⟨c, hc⟩ := h
      have hr0 : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
      have h1 : (r : ℤ_[r]) * (1 - (r : ℤ_[r]) * c) = 0 := by
        have : φ (r : ℤ) = (r : ℤ_[r]) := by simp [φ]
        rw [this] at hc
        linear_combination hc
      have h2 : (1 : ℤ_[r]) = (r : ℤ_[r]) * c := by
        have := (mul_eq_zero.mp h1).resolve_left hr0
        linear_combination this
      have hu : IsUnit ((r : ℤ_[r]) * c) := h2 ▸ isUnit_one
      have hnu : ¬IsUnit (r : ℤ_[r]) := by
        rw [PadicInt.not_isUnit_iff, PadicInt.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hr.out.one_lt)
      exact hnu (isUnit_of_mul_isUnit_left hu)
  have hirr : Irreducible ((cyclotomic r ℤ_[r]).comp (X + 1)) :=
    hE.irreducible hP hmon.isPrimitive (by rw [hdeg]; have := hr.out.two_le; omega)
  have hirrQ := (hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[r])).mp hirr
  rw [Polynomial.map_comp, map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one] at hirrQ
  have e : (cyclotomic r ℚ_[r]).comp (X + 1) = algEquivAevalXAddC (1 : ℚ_[r]) (cyclotomic r ℚ_[r]) := by
    rw [algEquivAevalXAddC_apply, map_one, comp_eq_aeval]
  rw [e] at hirrQ
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC (1 : ℚ_[r])).toMulEquiv).mp hirrQ

omit [Fact (Odd r)] in
theorem isCyclotomicExtension_Kl : IsCyclotomicExtension {r} ℚ_[r] (Kl r) :=
  @CyclotomicField.isCyclotomicExtension r _ ℚ_[r] _ ⟨Nat.cast_ne_zero.mpr hr.out.ne_zero⟩

attribute [local instance] isCyclotomicExtension_Kl isCyclotomicExtension_Kg

omit [Fact (Odd r)] in
theorem minpoly_Kl {μ : Kl r} (hμ : IsPrimitiveRoot μ r) : minpoly ℚ_[r] μ = cyclotomic r ℚ_[r] :=
  (hμ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic_irreducible_padic r)).symm

noncomputable def galL (μ : Kl r) (hμ : IsPrimitiveRoot μ r) (x : (ZMod r)ˣ) :
    Kl r ≃ₐ[ℚ_[r]] Kl r :=
  (hμ.powerBasis ℚ_[r]).equivOfMinpoly
    ((hμ.pow_of_coprime _ (ZMod.val_coe_unit_coprime x)).powerBasis ℚ_[r]) (by
      rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen, minpoly_Kl hμ,
        minpoly_Kl (hμ.pow_of_coprime _ (ZMod.val_coe_unit_coprime x))])

omit [Fact (Odd r)] in
theorem galL_apply (μ : Kl r) (hμ : IsPrimitiveRoot μ r) (x : (ZMod r)ˣ) :
    galL μ hμ x μ = μ ^ (x : ZMod r).val := by
  have h := PowerBasis.equivOfMinpoly_gen (hμ.powerBasis ℚ_[r])
    ((hμ.pow_of_coprime _ (ZMod.val_coe_unit_coprime x)).powerBasis ℚ_[r])
  unfold galL
  simpa only [IsPrimitiveRoot.powerBasis_gen] using h _


theorem emb_galK (a : S.Anchor) (x : (ZMod r)ˣ) (c : Kg r) :
    a.emb (galK a.ζK a.ζK_prim x c) = galL a.ζL a.ζL_prim x (a.emb c) := by
  have h := (a.ζK_prim.powerBasis ℚ).algHom_ext
    (f := (a.emb.comp ((galK a.ζK a.ζK_prim x : Kg r ≃ₐ[ℚ] Kg r) : Kg r →+* Kg r)).toRatAlgHom)
    (g := (((galL a.ζL a.ζL_prim x : Kl r ≃ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r).comp a.emb).toRatAlgHom)
    (by
      simp only [IsPrimitiveRoot.powerBasis_gen, RingHom.toRatAlgHom_apply, RingHom.comp_apply]
      erw [galK_apply, map_pow, a.emb_ζ, galL_apply])
  exact congrArg (fun φ => φ c) h

/-- The embedding `F → F_𝔩` over `emb` fixing `√A`. -/
noncomputable def embF (a : S.Anchor) : Fg r A →+* Fl r A :=
  AdjoinRoot.lift ((AdjoinRoot.of (X ^ 2 - C (A : Kl r))).comp a.emb) (AdjoinRoot.root _) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply,
      show a.emb (A : Kg r) = (A : Kl r) from map_intCast _ _]
    exact sub_eq_zero.mpr (sqrtA_sq (Kl r) (A : Kl r)))

/-- The automorphism of `F_𝔩` over `galL` fixing `√A`. -/
noncomputable def galLF (a : S.Anchor) (x : (ZMod r)ˣ) : Fl r A →+* Fl r A :=
  AdjoinRoot.lift ((AdjoinRoot.of (X ^ 2 - C (A : Kl r))).comp
    ((galL a.ζL a.ζL_prim x : Kl r ≃ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r)) (AdjoinRoot.root _) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply,
        show ((galL a.ζL a.ζL_prim x : Kl r ≃ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r) (A : Kl r) = (A : Kl r)
          from map_intCast _ _]
      exact sub_eq_zero.mpr (sqrtA_sq (Kl r) (A : Kl r)))

/-- `𝔩` is the only prime above `r`, in the form used: `embF ∘ galAut = galLF ∘ embF`. -/
theorem embF_galAut (a : S.Anchor) (x : (ZMod r)ˣ) :
    (embF a).comp (galAut a.ζK a.ζK_prim x) = (galLF a x).comp (embF a) := by
  apply AdjoinRoot.ringHom_ext
  · ext c
    simp only [embF, galLF, galAut, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact congrArg (AdjoinRoot.of _) (emb_galK a x c)
  · simp only [embF, galLF, galAut, RingHom.comp_apply, AdjoinRoot.lift_root]

/-- **The kernel of `res` is stable under `sT`** (for every anchored descent datum, any `A`). -/
theorem DescentData.Anchor.res_sT {a : S.Anchor} {𝔇 : DescentData S} (b : 𝔇.Anchor a) (σ : S.G)
    (t : 𝔇.T) (h : 𝔇.res t = 0) : 𝔇.res (𝔇.sT σ t) = 0 := by
  obtain ⟨u, rfl⟩ := b.exists_eq t
  have hσ : σ = a.gal.symm (a.gal σ) := (Equiv.symm_apply_apply _ _).symm
  have hres := fun v => b.res_tie (embF a) (fun c => by simp [embF, AdjoinRoot.lift_of])
    (by simp [embF]) v
  rw [b.sT_eT_symm σ (galAut a.ζK a.ζK_prim (a.gal σ)) (galAut_of _ _ _) (galAut_sqrtA _ _ _)]
  apply b.eTloc.injective
  rw [map_zero, hres]
  have h0 : unitClass r (Units.map ((embF a : Fg r A →+* Fl r A) : Fg r A →* Fl r A) u) = 0 := by
    rw [← hres, h, map_zero]
  obtain ⟨v, hv⟩ := (unitClass_eq_zero_iff r _).mp h0
  have e : Units.map ((embF a : Fg r A →+* Fl r A) : Fg r A →* Fl r A)
      (Units.map ((galAut a.ζK a.ζK_prim (a.gal σ) : Fg r A →+* Fg r A) : Fg r A →* Fg r A) u)
      = Units.map ((galLF a (a.gal σ) : Fl r A →+* Fl r A) : Fl r A →* Fl r A)
        (Units.map ((embF a : Fg r A →+* Fl r A) : Fg r A →* Fl r A) u) := by
    apply Units.ext
    exact congrArg (fun φ : Fg r A →+* Fl r A => φ (u : Fg r A)) (embF_galAut a (a.gal σ))
  rw [e, ← hv, map_pow]
  exact unitClass_pow r _

/-- **G08 for the curve of the theorem, reduced to one stability fact.** For `A = A_r`: if `inQ`
is closed under every `sT σ`, then `DescentData.EigDecomp` holds. (The other three closure
properties of `G08_of_stable` are proved: `inQStd_zero'`, `inQStd_add`, `res_sT`.) -/
theorem G08_of_inQ_stable (h7 : 7 ≤ r) (S : Setting r (Ar r)) (a : S.Anchor)
    (𝔇 : DescentData S) (b : 𝔇.Anchor a) (hQs : ∀ σ t, 𝔇.inQ t → 𝔇.inQ (𝔇.sT σ t)) :
    𝔇.EigDecomp :=
  G08_of_stable_Ar h7 S a 𝔇 b hQs (fun σ t h => b.res_sT σ t h)

end Local

end GenFermat.Bridge

end
