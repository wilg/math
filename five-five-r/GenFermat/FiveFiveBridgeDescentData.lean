/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeDescent
public import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic

/-!
# Gap D02: every anchored `Setting` carries an anchored `DescentData`

Gap D02 of the bridge specification, proved here under the skeleton's name
`GenFermat.Bridge.D02_descent` with its statement word for word.

A construction; nothing here proves any case of `GenFermat.Conjecture`.

Layers:
* `Setting.Anchor.not_isUnit_lam`: `lam` is not a unit in `O` (Nakayama over `ℤ_r`, from the
  anchor fields `O_gen`, `O_dom`, `ζ_prim` and `natCast_eq`).
* `Setting.Anchor.psi : O →+* ZMod r`, the reduction modulo `lam` (`ζ ↦ 1`, `algZ c ↦ c mod r`).
* `zmodModuleDT`, `Setting.Anchor.moduleT`: `Fˣ / (Fˣ) ^ r` as an `𝔽_r`-module and, through `ψ`,
  an `O`-module.
* `Compl.liftMod`, `descentCompl`: the descent map extended to the `r`-adic completion through
  `J / r J`; `Setting.Anchor.Phi` (`O`-linear), `Setting.Anchor.Philoc`.
* `Setting.Anchor.galHom`, `ringHom_ext_Kg'`: the automorphism of `ℚ(ζ_r)` chosen for `σ`, and
  uniqueness of ring maps out of `ℚ(ζ_r)`.
* `Setting.Anchor.descentData` with `res`, `sT` from `descentTargetMap`, `inQ`, `ClNonzero`
  quantified over the instances; one lemma per field of `DescentData.Anchor`
  (`Setting.Anchor.descentData_<field>`); `Setting.Anchor.descentAnchor`; `D02_descent`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset Polynomial GenFermat.OddHyperelliptic
open scoped nonZeroDivisors

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

theorem Setting.Anchor.not_isUnit_lam {A : ℤ} {S : Setting r A} (a : S.Anchor) :
    ¬ IsUnit S.lam := by
  intro hu
  have hr : IsUnit (r : S.O) := by
    rw [S.natCast_eq]; exact S.v.isUnit.mul (hu.pow _)
  let _ : Algebra ℤ_[r] S.O := a.algZ.toAlgebra
  have hz : a.ζ ^ r = 1 := a.ζ_prim.pow_eq_one
  have hspan : Submodule.span ℤ_[r] (Set.range fun i : Fin r => a.ζ ^ (i : ℕ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := a.O_gen x
    rw [Polynomial.eval₂_eq_sum_range]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : a.ζ ^ i ∈ Submodule.span ℤ_[r] (Set.range fun i : Fin r => a.ζ ^ (i : ℕ)) := by
      rw [pow_eq_pow_mod i hz]
      exact Submodule.subset_span ⟨⟨i % r, Nat.mod_lt _ (NeZero.pos r)⟩, rfl⟩
    have := Submodule.smul_mem _ (p.coeff i) hmem
    rwa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at this
  have fg : (⊤ : Submodule ℤ_[r] S.O).FG := hspan ▸ Submodule.fg_span (Set.finite_range _)
  have hrm : (r : ℤ_[r]) ∈ IsLocalRing.maximalIdeal ℤ_[r] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  have hle : (⊤ : Submodule ℤ_[r] S.O) ≤ IsLocalRing.maximalIdeal ℤ_[r] • ⊤ := by
    intro x _
    have hx : x = (r : ℤ_[r]) • ((hr.unit⁻¹ : S.Oˣ) * x) := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_natCast, ← mul_assoc]
      rw [hr.mul_val_inv, one_mul]
    rw [hx]
    exact Submodule.smul_mem_smul hrm Submodule.mem_top
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ fg hle
    (IsLocalRing.ringJacobson_eq_maximalIdeal (R := ℤ_[r])).ge
  have := a.O_dom
  have h1 : (1 : S.O) ∈ (⊥ : Submodule ℤ_[r] S.O) := hbot ▸ Submodule.mem_top
  exact one_ne_zero ((Submodule.mem_bot _).mp h1)

theorem Setting.Anchor.toZMod_eval_one_eq_zero {A : ℤ} {S : Setting r A} (a : S.Anchor)
    (p : ℤ_[r][X]) (hp : p.eval₂ a.algZ a.ζ = 0) : PadicInt.toZMod (p.eval 1) = 0 := by
  by_contra h
  have hu : IsUnit (p.eval 1) := by
    by_contra hnu
    apply h
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have hd : S.lam ∣ a.algZ (p.eval 1) := by
    have := Polynomial.sub_dvd_eval_sub 1 a.ζ (p.map a.algZ)
    rw [Polynomial.eval_map, Polynomial.eval_map, hp, sub_zero, ← a.lam_eq] at this
    rw [← Polynomial.eval₂_hom, map_one]
    exact this
  exact a.not_isUnit_lam (isUnit_of_dvd_unit hd (hu.map a.algZ))


section Psi

variable {A : ℤ} {S : Setting r A}

/-- The value of `ψ` on `x`: `p(1) mod r` for a chosen `p` with `p(ζ) = x`. -/
noncomputable def Setting.Anchor.psiFun (a : S.Anchor) (x : S.O) : ZMod r :=
  PadicInt.toZMod ((a.O_gen x).choose.eval 1)

theorem Setting.Anchor.psiFun_eval₂ (a : S.Anchor) (p : ℤ_[r][X]) :
    a.psiFun (p.eval₂ a.algZ a.ζ) = PadicInt.toZMod (p.eval 1) := by
  have hq := (a.O_gen (p.eval₂ a.algZ a.ζ)).choose_spec
  have h := a.toZMod_eval_one_eq_zero ((a.O_gen (p.eval₂ a.algZ a.ζ)).choose - p)
    (by rw [Polynomial.eval₂_sub, hq, sub_self])
  rw [Polynomial.eval_sub, map_sub, sub_eq_zero] at h
  exact h

/-- **`ψ : O → 𝔽_r`**, the reduction modulo `lam`: `ζ ↦ 1`, `algZ c ↦ c mod r`. -/
noncomputable def Setting.Anchor.psi (a : S.Anchor) : S.O →+* ZMod r where
  toFun := a.psiFun
  map_one' := by
    have := a.psiFun_eval₂ (C 1)
    rwa [Polynomial.eval₂_C, map_one, Polynomial.eval_C, map_one] at this
  map_mul' x y := by
    obtain ⟨p, rfl⟩ := a.O_gen x
    obtain ⟨q, rfl⟩ := a.O_gen y
    rw [← Polynomial.eval₂_mul, a.psiFun_eval₂, a.psiFun_eval₂, a.psiFun_eval₂,
      Polynomial.eval_mul, map_mul]
  map_zero' := by
    have := a.psiFun_eval₂ (C 0)
    rwa [Polynomial.eval₂_C, map_zero, Polynomial.eval_C, map_zero] at this
  map_add' x y := by
    obtain ⟨p, rfl⟩ := a.O_gen x
    obtain ⟨q, rfl⟩ := a.O_gen y
    rw [← Polynomial.eval₂_add, a.psiFun_eval₂, a.psiFun_eval₂, a.psiFun_eval₂,
      Polynomial.eval_add, map_add]

theorem Setting.Anchor.psi_eval₂ (a : S.Anchor) (p : ℤ_[r][X]) :
    a.psi (p.eval₂ a.algZ a.ζ) = PadicInt.toZMod (p.eval 1) := a.psiFun_eval₂ p

theorem Setting.Anchor.psi_ζ (a : S.Anchor) : a.psi a.ζ = 1 := by
  have := a.psi_eval₂ X
  rwa [Polynomial.eval₂_X, Polynomial.eval_X, map_one] at this

theorem Setting.Anchor.psi_algZ (a : S.Anchor) (c : ℤ_[r]) :
    a.psi (a.algZ c) = PadicInt.toZMod c := by
  have := a.psi_eval₂ (C c)
  rwa [Polynomial.eval₂_C, Polynomial.eval_C] at this

theorem Setting.Anchor.psi_lam (a : S.Anchor) : a.psi S.lam = 0 := by
  rw [a.lam_eq, map_sub, map_one, a.psi_ζ, sub_self]

end Psi

/-! ### Additive maps out of the completion into a group killed by `r` -/

/-- The additive map `Compl r M → T` induced by `f : M → T` when `r` kills `T`: through
`M / r M`. -/
noncomputable def Compl.liftMod (r : ℕ) {M T : Type} [AddCommGroup M] [AddCommGroup T]
    (f : M →+ T) (hT : ∀ t : T, (r : ℤ) • t = 0) : Compl r M →+ T :=
  ((Submodule.liftQ ((Ideal.span {(r : ℤ)}) ^ 1 • ⊤ : Submodule ℤ M) f.toIntLinearMap (by
      rw [pow_one]
      refine Submodule.smul_le.mpr fun c hc m _ => ?_
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      rw [LinearMap.mem_ker, map_smul, mul_smul]
      show b • ((r : ℤ) • f m) = 0
      rw [hT, smul_zero])).comp
    (AdicCompletion.eval (Ideal.span {(r : ℤ)}) M 1)).toAddMonoidHom

theorem Compl.liftMod_of (r : ℕ) {M T : Type} [AddCommGroup M] [AddCommGroup T]
    (f : M →+ T) (hT : ∀ t : T, (r : ℤ) • t = 0) (m : M) :
    Compl.liftMod r f hT (Compl.of r M m) = f m := by
  simp only [Compl.liftMod, Compl.of, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp,
    Function.comp_apply, AdicCompletion.eval_of]
  rfl

theorem Compl.liftMod_zsmul (r : ℕ) {M T : Type} [AddCommGroup M] [AddCommGroup T]
    (f : M →+ T) (hT : ∀ t : T, (r : ℤ) • t = 0) (y : Compl r M) :
    Compl.liftMod r f hT ((r : ℤ) • y) = 0 := by
  rw [map_zsmul, hT]


/-! ### The module structures on the target -/

/-- `Fˣ / (Fˣ) ^ r` is a vector space over `𝔽_r`. -/
noncomputable abbrev zmodModuleDT (K : Type) [Field K] (A' : K) (r : ℕ) :
    Module (ZMod r) (DescentTarget K A' r) :=
  AddCommGroup.zmodModule (n := r) (G := DescentTarget K A' r) (nsmul_descentTarget r)

attribute [local instance] zmodModuleDT

theorem zmod_smul_def {K : Type} [Field K] (A' : K) (c : ZMod r) (t : DescentTarget K A' r) :
    c • t = c.val • t := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos r)).symm⟩
  rfl

section Data

variable {A : ℤ} {S : Setting r A}

/-- **The `O`-module structure on `T = Fˣ / (Fˣ) ^ r`**, through `ψ : O → 𝔽_r`. -/
noncomputable abbrev Setting.Anchor.moduleT (a : S.Anchor) :
    Module S.O (DescentTarget (Kg r) (A : Kg r) r) :=
  Module.compHom _ a.psi

theorem Setting.Anchor.moduleT_smul (a : S.Anchor) (c : S.O)
    (t : DescentTarget (Kg r) (A : Kg r) r) :
    (letI := a.moduleT; c • t) = a.psi c • t := rfl

/-- The descent map of the curve over `K`, extended to the completion (through `J / r J`). -/
noncomputable def descentCompl (K : Type) [Field K] (r : ℕ) [Fact (Odd r)]
    (A : ℤ) [IsSmooth K r (A : K)] : Compl r (J K r (A : K)) →+ DescentTarget K (A : K) r :=
  Compl.liftMod r (M := J K r (A : K)) (T := DescentTarget K (A : K) r) J.descent
    (descentTarget_zsmul_eq_zero _ r)

theorem descentCompl_of (K : Type) [Field K] (r : ℕ) [Fact (Odd r)]
    (A : ℤ) [IsSmooth K r (A : K)] (D : J K r (A : K)) :
    descentCompl K r A (Compl.of r _ D) = J.descent D := by
  unfold descentCompl
  rw [Compl.liftMod_of]

theorem descentCompl_zsmul (K : Type) [Field K] (r : ℕ) [Fact (Odd r)]
    (A : ℤ) [IsSmooth K r (A : K)] (y : Compl r (J K r (A : K))) :
    descentCompl K r A ((r : ℤ) • y) = 0 := by
  rw [map_zsmul, descentTarget_zsmul_eq_zero]

/-- `ζ` does not change the extended descent map. -/
theorem descentCompl_zeta (K : Type) [Field K] (r : ℕ) [Fact (Odd r)]
    (A : ℤ) [IsSmooth K r (A : K)] (ζ : K) (hζ : ζ ^ r = 1) (y : Compl r (J K r (A : K))) :
    descentCompl K r A (Compl.map r (J.zeta (A := (A : K)) ζ hζ).toAddMonoidHom y) =
      descentCompl K r A y := by
  refine Compl.addHom_eq r (T := DescentTarget K (A : K) r) ((descentCompl K r A).comp
    (Compl.map r (J.zeta (A := (A : K)) ζ hζ).toAddMonoidHom)) (descentCompl K r A)
    ?_ ?_ ?_ y
  · intro m
    rw [AddMonoidHom.comp_apply, Compl.map_of, descentCompl_of, descentCompl_of]
    exact J.descent_zeta ζ hζ m
  · intro y
    rw [AddMonoidHom.comp_apply, map_zsmul, descentCompl_zsmul]
  · intro y
    exact descentCompl_zsmul K r A y

/-- `Φ` as an additive map: `JK ≅ Compl J(K) → T`. -/
noncomputable def Setting.Anchor.PhiAdd (a : S.Anchor) (hA0 : A ≠ 0) :
    S.JK →+ DescentTarget (Kg r) (A : Kg r) r :=
  haveI := isSmooth_intCast (Kg r) (NeZero.ne r) hA0
  (descentCompl (Kg r) r A).comp a.eK.toAddMonoidHom

theorem Setting.Anchor.PhiAdd_ζ (a : S.Anchor) (hA0 : A ≠ 0) (x : S.JK) :
    a.PhiAdd hA0 (a.ζ • x) = a.PhiAdd hA0 x := by
  have := isSmooth_intCast (Kg r) (NeZero.ne r) hA0
  show descentCompl (Kg r) r A (a.eK (a.ζ • x)) = descentCompl (Kg r) r A (a.eK x)
  rw [a.eK_ζ, descentCompl_zeta]

theorem Setting.Anchor.PhiAdd_algZ (a : S.Anchor) (hA0 : A ≠ 0) (c : ℤ_[r]) (x : S.JK) :
    a.PhiAdd hA0 (a.algZ c • x) = a.psi (a.algZ c) • a.PhiAdd hA0 x := by
  have hspec := PadicInt.toZMod_spec c
  rw [PadicInt.maximalIdeal_eq_span_p] at hspec
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hspec
  have hc : c = ((PadicInt.toZMod c).val : ℤ_[r]) + d * r := by
    rw [hd, ZMod.cast_eq_val]; ring
  have hrx : a.PhiAdd hA0 ((r : S.O) • (a.algZ d • x)) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_descentTarget]
  have e : a.algZ c • x = (PadicInt.toZMod (p := r) c).val • x + (r : S.O) • (a.algZ d • x) := by
    conv_lhs => rw [hc, map_add, map_mul, map_natCast, map_natCast, add_smul, mul_comm, mul_smul,
      Nat.cast_smul_eq_nsmul]
  rw [a.psi_algZ, zmod_smul_def, e, map_add (a.PhiAdd hA0), hrx, map_nsmul (a.PhiAdd hA0)]
  exact add_zero (_ : DescentTarget (Kg r) (A : Kg r) r)

theorem Setting.Anchor.PhiAdd_smul (a : S.Anchor) (hA0 : A ≠ 0) (c : S.O) (x : S.JK) :
    a.PhiAdd hA0 (c • x) = a.psi c • a.PhiAdd hA0 x := by
  obtain ⟨p, rfl⟩ := a.O_gen c
  induction p using Polynomial.induction_on generalizing x with
  | C c => rw [Polynomial.eval₂_C, a.PhiAdd_algZ]
  | add p q hp hq => rw [Polynomial.eval₂_add, add_smul, map_add, hp, hq, map_add, add_smul]
  | monomial n c h =>
    have e : (C c * X ^ (n + 1)).eval₂ a.algZ a.ζ = (C c * X ^ n).eval₂ a.algZ a.ζ * a.ζ := by
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_succ,
        mul_assoc]
    rw [e, mul_smul, h, a.PhiAdd_ζ, map_mul, a.psi_ζ, mul_one]

/-- **`Φ`**, `O`-linear for the structure `moduleT`. -/
noncomputable def Setting.Anchor.Phi (a : S.Anchor) (hA0 : A ≠ 0) :
    letI := a.moduleT; S.JK →ₗ[S.O] DescentTarget (Kg r) (A : Kg r) r :=
  letI := a.moduleT
  { toFun := a.PhiAdd hA0
    map_add' := map_add _
    map_smul' := fun c x => a.PhiAdd_smul hA0 c x }

/-- **`Φloc`**: `JL ≅ Compl J(K_λ) → Tloc`. -/
noncomputable def Setting.Anchor.Philoc (a : S.Anchor) (hA0 : A ≠ 0) :
    S.JL →+ DescentTarget (Kl r) (A : Kl r) r :=
  haveI := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  (descentCompl (Kl r) r A).comp a.eL.toAddMonoidHom

/-- The automorphism of `K` chosen for `σ`: `ζK ↦ ζK ^ σ`. -/
noncomputable def Setting.Anchor.galHom (a : S.Anchor) (σ : S.G) : Kg r →+* Kg r :=
  (exists_ringHom_pow a.ζK_prim _ (ZMod.val_coe_unit_coprime (a.gal σ))).choose

theorem Setting.Anchor.galHom_ζK (a : S.Anchor) (σ : S.G) :
    a.galHom σ a.ζK = a.ζK ^ ((a.gal σ : (ZMod r)ˣ) : ZMod r).val :=
  (exists_ringHom_pow a.ζK_prim _ (ZMod.val_coe_unit_coprime (a.gal σ))).choose_spec

open NumberField in
/-- **The descent data over an anchored `Setting`.** -/
noncomputable def Setting.Anchor.descentData (a : S.Anchor) (hA0 : A ≠ 0) : DescentData S where
  T := DescentTarget (Kg r) (A : Kg r) r
  moduleT := a.moduleT
  Tloc := DescentTarget (Kl r) (A : Kl r) r
  Φ := a.Phi hA0
  Φloc := a.Philoc hA0
  res := descentTargetMap r a.emb (map_intCast a.emb A)
  sT σ := descentTargetMap r (a.galHom σ) (map_intCast _ A)
  inQ t := ∀ [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)],
    inQStd r A t
  ClNonzero ν := ∀ [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)], ClNonzeroStd r A ν

omit [Fact r.Prime] [Fact (Odd r)] in
/-- Ring homomorphisms out of `K = ℚ(ζ_r)` that agree on a primitive `r`-th root of unity
agree. -/
theorem ringHom_ext_Kg' {R : Type} [Ring R] [Algebra ℚ R] {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r)
    {f g : Kg r →+* R} (h : f ζ = g ζ) : f = g := by
  have := isCyclotomicExtension_Kg (r := r)
  have h' := (hζ.powerBasis ℚ).algHom_ext (f := f.toRatAlgHom) (g := g.toRatAlgHom)
    (by simpa only [IsPrimitiveRoot.powerBasis_gen, RingHom.toRatAlgHom_apply] using h)
  ext x
  exact congrArg (fun φ => φ x) h'

/-! ### The fields of `DescentData.Anchor`, one lemma each -/

theorem Setting.Anchor.descentData_T_lam (a : S.Anchor) (hA0 : A ≠ 0)
    (t : (a.descentData hA0).T) : S.lam • t = 0 := by
  have key : ∀ t' : DescentTarget (Kg r) (A : Kg r) r, (letI := a.moduleT; S.lam • t') = 0 :=
    fun t' => by rw [a.moduleT_smul, a.psi_lam, zero_smul]
  exact key t

theorem Setting.Anchor.descentData_Φ_tie (a : S.Anchor) (hA0 : A ≠ 0)
    [IsSmooth (Kg r) r (A : Kg r)] (I : (Ideal (CoordRing (Kg r) r (A : Kg r)))⁰)
    (hI : (I : Ideal (CoordRing (Kg r) r (A : Kg r)))
      ⊔ Ideal.span {CoordRing.x (Kg r) r (A : Kg r)} = ⊤) :
    (AddEquiv.refl (DescentTarget (Kg r) (A : Kg r) r))
      ((a.descentData hA0).Φ (a.eK.symm (Compl.of r _ (Additive.ofMul (ClassGroup.mk0 I)))))
      = deltaClass (I : Ideal (CoordRing (Kg r) r (A : Kg r))) hI := by
  show descentCompl (Kg r) r A (a.eK (a.eK.symm (Compl.of r _ (Additive.ofMul (ClassGroup.mk0 I)))))
    = _
  rw [AddEquiv.apply_symm_apply, descentCompl_of, J.descent_mk0]

theorem Setting.Anchor.descentData_Φloc_tie (a : S.Anchor) (hA0 : A ≠ 0)
    [IsSmooth (Kl r) r (A : Kl r)] (I : (Ideal (CoordRing (Kl r) r (A : Kl r)))⁰)
    (hI : (I : Ideal (CoordRing (Kl r) r (A : Kl r)))
      ⊔ Ideal.span {CoordRing.x (Kl r) r (A : Kl r)} = ⊤) :
    (AddEquiv.refl (DescentTarget (Kl r) (A : Kl r) r))
      ((a.descentData hA0).Φloc (a.eL.symm (Compl.of r _ (Additive.ofMul (ClassGroup.mk0 I)))))
      = deltaClass (I : Ideal (CoordRing (Kl r) r (A : Kl r))) hI := by
  show descentCompl (Kl r) r A (a.eL (a.eL.symm (Compl.of r _ (Additive.ofMul (ClassGroup.mk0 I)))))
    = _
  rw [AddEquiv.apply_symm_apply, descentCompl_of, J.descent_mk0]

theorem Setting.Anchor.descentData_res_tie (a : S.Anchor) (hA0 : A ≠ 0)
    (g : Fg r A →+* Fl r A) (hg : ∀ c : Kg r, g (AdjoinRoot.of _ c) = AdjoinRoot.of _ (a.emb c))
    (hs : g (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kl r) (A : Kl r)) (u : (Fg r A)ˣ) :
    (AddEquiv.refl (DescentTarget (Kl r) (A : Kl r) r)) ((a.descentData hA0).res
      ((AddEquiv.refl (DescentTarget (Kg r) (A : Kg r) r)).symm (unitClass r u)))
      = unitClass r (Units.map (g : Fg r A →* Fl r A) u) := by
  have hgeq : g = descentAlgMap a.emb (map_intCast a.emb A) :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun c => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hg, descentAlgMap_of])
      (by rw [hs, descentAlgMap_sqrtA])
  subst hgeq
  exact descentTargetMap_unitClass r a.emb (map_intCast a.emb A) u

theorem Setting.Anchor.descentData_sT_tie (a : S.Anchor) (hA0 : A ≠ 0)
    (σ : S.G) (f : Fg r A →+* Fg r A)
    (hf : f (AdjoinRoot.of _ a.ζK) = AdjoinRoot.of _ a.ζK ^ ((a.gal σ : (ZMod r)ˣ) : ZMod r).val)
    (hs : f (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kg r) (A : Kg r)) (u : (Fg r A)ˣ) :
    (AddEquiv.refl (DescentTarget (Kg r) (A : Kg r) r)) ((a.descentData hA0).sT σ
      ((AddEquiv.refl (DescentTarget (Kg r) (A : Kg r) r)).symm (unitClass r u)))
      = unitClass r (Units.map (f : Fg r A →* Fg r A) u) := by
  have hfeq : f = descentAlgMap (a.galHom σ) (map_intCast _ A) :=
    AdjoinRoot.ringHom_ext (ringHom_ext_Kg' a.ζK_prim (by
      rw [RingHom.comp_apply, RingHom.comp_apply, hf, descentAlgMap_of, a.galHom_ζK, map_pow]))
      (by rw [hs, descentAlgMap_sqrtA])
  subst hfeq
  exact descentTargetMap_unitClass r (a.galHom σ) (map_intCast _ A) u

open NumberField in
theorem Setting.Anchor.descentData_inQ_tie (a : S.Anchor) (hA0 : A ≠ 0)
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)]
    (t : (a.descentData hA0).T) :
    (a.descentData hA0).inQ t ↔
      inQStd r A ((AddEquiv.refl (DescentTarget (Kg r) (A : Kg r) r)) t) :=
  ⟨fun h => h, fun h _ _ => h⟩

open NumberField in
theorem Setting.Anchor.descentData_Cl_tie (a : S.Anchor) (hA0 : A ≠ 0)
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)] (ν : ℤ) :
    (a.descentData hA0).ClNonzero ν ↔ ClNonzeroStd r A ν :=
  ⟨fun h => h, fun h _ _ => h⟩

/-- **The anchor of `descentData`.** -/
noncomputable def Setting.Anchor.descentAnchor (a : S.Anchor) (hA0 : A ≠ 0) :
    (a.descentData hA0).Anchor a where
  eT := AddEquiv.refl _
  T_lam := a.descentData_T_lam hA0
  Φ_tie := fun I hI => a.descentData_Φ_tie hA0 I hI
  eTloc := AddEquiv.refl _
  Φloc_tie := fun I hI => a.descentData_Φloc_tie hA0 I hI
  res_tie := a.descentData_res_tie hA0
  sT_tie := a.descentData_sT_tie hA0
  inQ_tie := fun t => a.descentData_inQ_tie hA0 t
  Cl_tie := fun ν => a.descentData_Cl_tie hA0 ν

end Data

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **D02 (kind D).** Every anchored `Setting` carries an anchored `DescentData`. -/
theorem D02_descent (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (S : Setting r A) (a : S.Anchor) :
    ∃ 𝔇 : DescentData S, Nonempty (𝔇.Anchor a) :=
  ⟨a.descentData hA0, ⟨a.descentAnchor hA0⟩⟩

end GenFermat.Bridge

end
