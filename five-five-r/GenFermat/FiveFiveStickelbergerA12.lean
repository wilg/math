/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBernoulliH5
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Basic
public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Smoothing
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Smoothing
import Mathlib.Tactic

/-!
# Deductions A.1 and A.2: from Tau Ceti's Stickelberger annihilation to `ClNonzeroStd`

Every proof here is complete.

This module proves both deductions A.1 and A.2 of `the literature audit` section 6 from Tau Ceti's
`Ideal.isPrincipal_prod_inv_smul_pow_mul_div` and links `B1` to
`TauCeti.lift_stickelberger_eq_generalizedBernoulli` and
`DirichletCharacter.generalizedBernoulli_one_of_ne_one`:

* **Section 1 (Bernoulli and Stickelberger evaluation)**:
  - `B1_eq_generalizedBernoulli_one`: for a nontrivial `ℤ_[p]`-valued Dirichlet character `ψ`
    modulo `m`, `B1 ψ` equals `(ψ.ringHomComp (algebraMap ℤ_[p] ℚ_[p])).generalizedBernoulli 1`.
  - `B1_inv_eq_lift_stickelberger`: for an odd character `χ` (`p ≠ 2`), `B1 χ⁻¹` equals the
    evaluation of `TauCeti.stickelberger m` at `χ` (`TauCeti.lift_stickelberger_eq_generalizedBernoulli`).
  - `smoothedStickelbergerSum`, `mul_smoothedStickelbergerSum_eq`,
    `smoothedStickelbergerSum_eq_sub_mul_B1`, and `smoothedStickelbergerSum_eq_lift`: the smoothed
    character sum `∑_a χ⁻¹(a) ⌊b a / m⌋` equals `(b - χ(b)) B1 χ⁻¹` in `ℚ_[p]` and agrees with the
    evaluation of `TauCeti.smoothedStickelberger m b`.
* **Section 2 (A.2: Stickelberger annihilation of an odd `χ ≢ ω` eigenpart on `ℚ(ζ_m)`)**:
  - `A2_cyclotomic_eigenclass_eq_one`: unconditional annihilation on the `m`-th cyclotomic field
    `M` when `‖B1 χ⁻¹‖ = 1` (without needing `¬ p ∣ [M : ℚ]`, `χ.IsPrimitive`, or `hfac`).
  - `A2_mazurWilesUnit_cyclotomic`: `Known.MazurWilesUnit` restricted to `L = M`, `ι = id`, proved
    outright (`the literature audit` section 6, row A.2).
* **Section 3 (A.1: Extension of ideal classes and passage to a subfield of prime-to-`p` index)**:
  - `extClassGroupHom`: the homomorphism `ClassGroup (𝓞 L) →* ClassGroup (𝓞 M)` along `ι : L →+* M`.
  - `A1_extClassGroupHom_equivariant`: equivariance with respect to compatible automorphisms.
  - `A1_pow_relDeg_eq_one_of_extClassGroupHom_eq_one`: norm–extension (`ext c = 1 → c ^ [M : L] = 1`).
  - `A1_eq_one_of_extClassGroupHom_eq_one`: injectivity on `p^k`-torsion when `¬ p ∣ [M : L]`.
  - `A1_eigenclass_ext`: compatibility of eigenclasses with extension along `ι`.
* **Section 4 (Combined A.1 + A.2 and unconditional replacement of `Known.MazurWilesUnit` for `F`)**:
  - `mazurWilesUnit_of_not_dvd_relDeg` and `mazurWilesUnit_of_not_dvd_totient`: `MazurWilesUnit`
    proved outright whenever `¬ p ∣ [M : L]` (in particular whenever `¬ p ∣ m.totient`).
  - `MazurWilesUnitDvdRelDeg` and `mazurWilesUnit_of_dvd_relDeg`: reduction of full
    `Known.MazurWilesUnit` to the complementary `p ∣ [M : L]` case.
  - `relDeg_Fg_five_mul_eq_two` and `not_dvd_relDeg_Fg_five_mul`: `[ℚ(ζ_{5r}) : F] = 2`, not
    divisible by `r`.
-/

@[expose] public section

open Finset Polynomial NumberField IsDedekindDomain MonoidAlgebra
open GenFermat.OddHyperelliptic GenFermat.FiveFive
open scoped nonZeroDivisors Pointwise

namespace GenFermat.Bridge

/-! ## 1. Linking `B1` to Tau Ceti's `generalizedBernoulli` and `stickelberger` -/

section BernoulliLink

variable {p m : ℕ} [hp : Fact p.Prime] [NeZero m]

/-- An odd `ℤ_[p]`-valued Dirichlet character with `p ≠ 2` forces `2 ≤ m`. -/
theorem two_le_of_odd_char (hp2 : p ≠ 2) {χ : DirichletCharacter ℤ_[p] m} (hodd : χ.Odd) :
    2 ≤ m := by
  have hm0 : m ≠ 0 := NeZero.ne m
  by_contra hlt
  have hm1 : m = 1 := by omega
  subst hm1
  have h1 : (-1 : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
  have ho : χ (-1) = -1 := hodd
  rw [h1, map_one] at ho
  have h20 : ((2 : ℕ) : ℤ_[p]) = 0 := by
    push_cast
    linear_combination ho
  have h2z : ((2 : ℕ) : ZMod p) = 0 := by
    have := congrArg (PadicInt.toZMod (p := p)) h20
    rwa [map_natCast, map_zero] at this
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  have hge := hp.out.two_le
  omega

/-- An odd `ℤ_[p]`-valued Dirichlet character (`p ≠ 2`) remains nontrivial after extending scalars
along `algebraMap ℤ_[p] ℚ_[p]`. -/
theorem ringHomComp_ne_one_of_odd (hp2 : p ≠ 2) {χ : DirichletCharacter ℤ_[p] m}
    (hodd : χ.Odd) :
    (χ.ringHomComp (algebraMap ℤ_[p] ℚ_[p]) : DirichletCharacter ℚ_[p] m) ≠ 1 := by
  have hm2 : 2 ≤ m := two_le_of_odd_char hp2 hodd
  intro h1
  have hval := congrArg (fun f : DirichletCharacter ℚ_[p] m => f (-1)) h1
  simp only [MulChar.ringHomComp_apply, MulChar.one_apply (isUnit_one.neg)] at hval
  have ho : χ (-1) = -1 := hodd
  rw [ho, map_neg, map_one] at hval
  have h20 : (2 : ℚ_[p]) = 0 := by linear_combination -hval
  exact (Nat.cast_ne_zero.mpr (by norm_num : (2 : ℕ) ≠ 0)) h20

/-- **Compatibility of `B1` with Tau Ceti's `DirichletCharacter.generalizedBernoulli 1`.**
For any `ψ : DirichletCharacter ℤ_[p] m` whose scalar extension `ψ_ℚ` to `ℚ_[p]` is nontrivial,
`B1 ψ` equals `ψ_ℚ.generalizedBernoulli 1`. -/
theorem B1_eq_generalizedBernoulli_one {ψ : DirichletCharacter ℤ_[p] m}
    (hψ : (ψ.ringHomComp (algebraMap ℤ_[p] ℚ_[p]) : DirichletCharacter ℚ_[p] m) ≠ 1) :
    B1 ψ = DirichletCharacter.generalizedBernoulli
      (ψ.ringHomComp (algebraMap ℤ_[p] ℚ_[p]) : DirichletCharacter ℚ_[p] m) 1 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one hψ, B1, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [MulChar.ringHomComp_apply, map_div₀, map_natCast, map_natCast, div_eq_mul_inv]
  have hcoe : (algebraMap ℤ_[p] ℚ_[p] (ψ a)) = ((ψ a : ℤ_[p]) : ℚ_[p]) := rfl
  rw [hcoe]
  ring

/-- **Compatibility of `B1 χ⁻¹` with Tau Ceti's `lift_stickelberger_eq_generalizedBernoulli`.**
For an odd character `χ` (`p ≠ 2`), `B1 χ⁻¹` is the evaluation of the rational Stickelberger
element `TauCeti.stickelberger m` at `χ` in `ℚ_[p]`. -/
theorem B1_inv_eq_lift_stickelberger (hp2 : p ≠ 2) {χ : DirichletCharacter ℤ_[p] m}
    (hodd : χ.Odd) :
    B1 χ⁻¹ = lift ℚ ℚ_[p] (ZMod m)ˣ
      (((χ.ringHomComp (algebraMap ℤ_[p] ℚ_[p]) : DirichletCharacter ℚ_[p] m) :
        ZMod m →* ℚ_[p]).comp (Units.coeHom (ZMod m)))
      (TauCeti.stickelberger m) := by
  have hne := ringHomComp_ne_one_of_odd hp2 hodd
  have hinv_eq : (χ⁻¹.ringHomComp (algebraMap ℤ_[p] ℚ_[p]) : DirichletCharacter ℚ_[p] m) =
      (χ.ringHomComp (algebraMap ℤ_[p] ℚ_[p]) : DirichletCharacter ℚ_[p] m)⁻¹ :=
    (MulChar.ringHomComp_inv χ (algebraMap ℤ_[p] ℚ_[p])).symm
  have hne_inv : (χ⁻¹.ringHomComp (algebraMap ℤ_[p] ℚ_[p]) : DirichletCharacter ℚ_[p] m) ≠ 1 := by
    rw [hinv_eq]
    exact inv_ne_one.mpr hne
  rw [B1_eq_generalizedBernoulli_one hne_inv, hinv_eq,
    ← TauCeti.lift_stickelberger_eq_generalizedBernoulli m hne]

/-- **The positively smoothed character sum** `T_b(χ) = ∑_{a ∈ ZMod m} χ⁻¹(a) ⌊b a / m⌋` in `ℤ_[p]`,
which is the eigenvalue mod `p^k` by which the smoothed Stickelberger product acts on a
`χ`-eigenclass. -/
noncomputable def smoothedStickelbergerSum {p m : ℕ} [Fact p.Prime] [NeZero m]
    (χ : DirichletCharacter ℤ_[p] m) (b : ℕ) : ℤ_[p] :=
  ∑ a : ZMod m, χ⁻¹ a * ((b * a.val / m : ℕ) : ℤ_[p])

omit [NeZero m] in
/-- On a unit `a : (ZMod m)ˣ`, `χ(a⁻¹) = χ⁻¹(a)`. -/
theorem apply_inv_unit (χ : DirichletCharacter ℤ_[p] m) (a : (ZMod m)ˣ) :
    χ ((a⁻¹ : (ZMod m)ˣ) : ZMod m) = χ⁻¹ (a : ZMod m) := by
  have h1 : χ ((a⁻¹ : (ZMod m)ˣ) : ZMod m) * χ (a : ZMod m) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : χ⁻¹ (a : ZMod m) * χ (a : ZMod m) = 1 := by
    have h := congrArg (fun f : DirichletCharacter ℤ_[p] m => f (a : ZMod m)) (MulChar.inv_mul χ)
    simp only [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply_coe] at h
    exact h
  have hne : χ (a : ZMod m) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Summing `ψ(a) * g(a)` over `a : ZMod m` equals summing over units `(ZMod m)ˣ`. -/
theorem sum_units_eq_sum_zmod (ψ : DirichletCharacter ℤ_[p] m) (g : ZMod m → ℤ_[p]) :
    ∑ u : (ZMod m)ˣ, ψ (u : ZMod m) * g (u : ZMod m) = ∑ a : ZMod m, ψ a * g a := by
  classical
  rw [← sum_filter_add_sum_filter_not univ IsUnit (fun a => ψ a * g a)]
  have h0 : ∑ a ∈ univ.filter (fun a => ¬IsUnit a), ψ a * g a = 0 :=
    sum_eq_zero fun a ha => by rw [MulChar.map_nonunit ψ (mem_filter.mp ha).2, zero_mul]
  rw [h0, add_zero]
  exact sum_bij (fun (u : (ZMod m)ˣ) _ => (u : ZMod m))
    (fun u _ => mem_filter.mpr ⟨mem_univ _, u.isUnit⟩)
    (fun _ _ _ _ h => Units.ext h)
    (fun a ha => ⟨(mem_filter.mp ha).2.unit, mem_univ _, IsUnit.unit_spec _⟩)
    (fun _ _ => rfl)

/-- **Exact integral multiplier identity**: for any `b` coprime to `m`,
`m · smoothedStickelbergerSum χ b = (b - χ(b)) · ∑_a χ⁻¹(a) a` in `ℤ_[p]`. -/
theorem mul_smoothedStickelbergerSum_eq (χ : DirichletCharacter ℤ_[p] m) {b : ℕ}
    (hb : b.Coprime m) :
    ((m : ℕ) : ℤ_[p]) * smoothedStickelbergerSum χ b =
      ((b : ℤ_[p]) - χ (b : ZMod m)) * (∑ a : ZMod m, χ⁻¹ a * (a.val : ℤ_[p])) := by
  set u : (ZMod m)ˣ := ZMod.unitOfCoprime b hb with hu
  have hucoe : ((u : ZMod m) : ZMod m) = (b : ZMod m) := ZMod.coe_unitOfCoprime b hb
  have hinv : χ⁻¹ (b : ZMod m) * χ (b : ZMod m) = 1 := by
    rw [← hucoe]
    have h := congrArg (fun f : DirichletCharacter ℤ_[p] m => f (u : ZMod m)) (MulChar.inv_mul χ)
    simp only [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply_coe] at h
    exact h
  have hperm := Equiv.sum_comp (Units.mulLeft u) (fun a : ZMod m => χ⁻¹ a * (a.val : ℤ_[p]))
  have hid : ∑ a : ZMod m, χ⁻¹ a * (a.val : ℤ_[p]) =
      χ⁻¹ (b : ZMod m) * ((b : ℤ_[p]) * ∑ a : ZMod m, χ⁻¹ a * (a.val : ℤ_[p]) -
        (m : ℤ_[p]) * smoothedStickelbergerSum χ b) := by
    unfold smoothedStickelbergerSum
    conv_lhs => rw [← hperm]
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hval : (Units.mulLeft u a).val = b * a.val % m := by
      rw [Units.mulLeft_apply, hucoe, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    have hmod := congrArg (Nat.cast : ℕ → ℤ_[p]) (Nat.mod_add_div (b * a.val) m)
    push_cast at hmod
    rw [hval, Units.mulLeft_apply, hucoe, map_mul]
    linear_combination (χ⁻¹ (b : ZMod m) * χ⁻¹ a) * hmod
  generalize (∑ a : ZMod m, χ⁻¹ a * (a.val : ℤ_[p])) = S at hid ⊢
  generalize smoothedStickelbergerSum χ b = T at hid ⊢
  linear_combination χ (b : ZMod m) * hid + ((b : ℤ_[p]) * S - (m : ℤ_[p]) * T) * hinv

/-- **Rational/p-adic smoothing identity**: in `ℚ_[p]`,
`smoothedStickelbergerSum χ b = (b - χ(b)) · B1 χ⁻¹` for every `b` coprime to `m`. -/
theorem smoothedStickelbergerSum_eq_sub_mul_B1 (χ : DirichletCharacter ℤ_[p] m) {b : ℕ}
    (hb : b.Coprime m) :
    (smoothedStickelbergerSum χ b : ℚ_[p]) =
      (((b : ℤ_[p]) - χ (b : ZMod m) : ℤ_[p]) : ℚ_[p]) * B1 χ⁻¹ := by
  have hm : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hid := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (mul_smoothedStickelbergerSum_eq χ hb)
  push_cast at hid ⊢
  have hB1 : B1 χ⁻¹ = (m : ℚ_[p])⁻¹ *
      (((∑ a : ZMod m, χ⁻¹ a * (a.val : ℤ_[p])) : ℤ_[p]) : ℚ_[p]) := by
    unfold B1
    rw [PadicInt.coe_sum]
    push_cast
    rfl
  rw [hB1]
  have hminv : (m : ℚ_[p])⁻¹ * (m : ℚ_[p]) = 1 := inv_mul_cancel₀ hm
  generalize (smoothedStickelbergerSum χ b : ℚ_[p]) = Tq at hid ⊢
  generalize (((∑ a : ZMod m, χ⁻¹ a * (a.val : ℤ_[p])) : ℤ_[p]) : ℚ_[p]) = Sq at hid ⊢
  linear_combination (m : ℚ_[p])⁻¹ * hid - Tq * hminv

/-- `smoothedStickelbergerSum χ b` equals the evaluation of `TauCeti.smoothedStickelberger m b`
at `χ` in `ℤ_[p]`. -/
theorem smoothedStickelbergerSum_eq_lift (χ : DirichletCharacter ℤ_[p] m) (b : ℕ) :
    smoothedStickelbergerSum χ b =
      lift ℤ ℤ_[p] (ZMod m)ˣ ((χ : ZMod m →* ℤ_[p]).comp (Units.coeHom (ZMod m)))
        (TauCeti.smoothedStickelberger m b) := by
  rw [TauCeti.smoothedStickelberger_def, map_sum, smoothedStickelbergerSum]
  rw [← sum_units_eq_sum_zmod χ⁻¹ (fun a => ((b * a.val / m : ℕ) : ℤ_[p]))]
  refine sum_congr rfl fun a _ => ?_
  simp only [lift_single, zsmul_eq_mul, Int.cast_natCast, MonoidHom.comp_apply,
    Units.coeHom_apply, mul_comm]
  change ((b * (a : ZMod m).val / m : ℕ) : ℤ_[p]) * χ⁻¹ (a : ZMod m) =
    ((b * (a : ZMod m).val / m : ℕ) : ℤ_[p]) * χ ((a⁻¹ : (ZMod m)ˣ) : ZMod m)
  rw [apply_inv_unit]

end BernoulliLink

/-! ## 2. Deduction A.2: Stickelberger annihilation on the cyclotomic field -/

section A2

/-- **A.2 (general cyclotomic form, proved).** On an `m`-th cyclotomic field `M` with primitive
`m`-th root `ξ`, let `p` be an odd prime and `χ : DirichletCharacter ℤ_[p] m` an odd character
satisfying `χ(a) ≢ a (mod p)` for some unit `a` and `‖B1 χ⁻¹‖ = 1`. Then every class
`c : ClassGroup (𝓞 M)` of `p`-power order on which `Gal(M/ℚ)` acts via `χ` modulo `p^k` is `1`.
Neither `¬ p ∣ [M : ℚ]` nor `χ.IsPrimitive` is needed on `M` itself. -/
theorem A2_cyclotomic_eigenclass_eq_one
    (M : Type*) [Field M] [CharZero M] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ M] (ξ : M) (hξ : IsPrimitiveRoot ξ m)
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℤ_[p] m) (hodd : χ.Odd)
    (hω : ∃ a : (ZMod m)ˣ, PadicInt.toZMod (χ (a : ZMod m)) ≠ (((a : ZMod m).val : ℕ) : ZMod p))
    (hB : ‖B1 χ⁻¹‖ = 1)
    (k : ℕ) (c : ClassGroup (𝓞 M)) (hcp : c ^ (p ^ k) = 1)
    (heig : ∀ (a : (ZMod m)ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod m).val →
      ∀ (e : ℕ), (p : ℤ_[p]) ^ k ∣ (e : ℤ_[p]) - χ (a : ZMod m) →
        ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv τ) c = c ^ e) :
    c = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hcp
  have : NumberField M := IsCyclotomicExtension.numberField {m} ℚ M
  have hζm := (IsCyclotomicExtension.zeta_spec m ℚ M).toInteger_isPrimitiveRoot
  have : HasEnoughRootsOfUnity (𝓞 M) m := ⟨⟨_, hζm⟩, rootsOfUnity.isCyclic _ _⟩
  have hm2 : 2 ≤ m := two_le_of_odd_char hp2 hodd
  obtain ⟨a₀, ha₀⟩ := hω
  set b : ℕ := (a₀ : ZMod m).val with hb
  have hbcop : b.Coprime m := ZMod.val_coe_unit_coprime a₀
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI0 : (I : Ideal (𝓞 M)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  have hsmul0 : ∀ σ : Gal(M/ℚ), σ⁻¹ • (I : Ideal (𝓞 M)) ≠ 0 := by
    intro σ h0
    apply hI0
    rw [← inv_smul_smul σ⁻¹ (I : Ideal (𝓞 M)), h0, smul_zero]
  have hprod0 : (∏ σ : Gal(M/ℚ),
      (σ⁻¹ • (I : Ideal (𝓞 M))) ^ (b * (IsCyclotomicExtension.Rat.galEquivZMod m M σ : ZMod m).val / m))
        ∈ (Ideal (𝓞 M))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (hsmul0 σ)
  have hprin := Ideal.isPrincipal_prod_inv_smul_pow_mul_div hm2 hbcop (I : Ideal (𝓞 M))
  have hmk1 : ClassGroup.mk0 ⟨_, hprod0⟩ = (1 : ClassGroup (𝓞 M)) :=
    (ClassGroup.mk0_eq_one_iff hprod0).mpr hprin
  have hsub_prod : (⟨∏ σ : Gal(M/ℚ),
      (σ⁻¹ • (I : Ideal (𝓞 M))) ^ (b * (IsCyclotomicExtension.Rat.galEquivZMod m M σ : ZMod m).val / m),
        hprod0⟩ : (Ideal (𝓞 M))⁰) =
      ∏ σ : Gal(M/ℚ), (⟨σ⁻¹ • (I : Ideal (𝓞 M)),
        mem_nonZeroDivisors_iff_ne_zero.mpr (hsmul0 σ)⟩ : (Ideal (𝓞 M))⁰) ^
          (b * (IsCyclotomicExtension.Rat.galEquivZMod m M σ : ZMod m).val / m) := by
    ext
    simp
  rw [hsub_prod, map_prod] at hmk1
  have hsmul_cls : ∀ σ : Gal(M/ℚ),
      ClassGroup.mk0 (⟨σ⁻¹ • (I : Ideal (𝓞 M)),
        mem_nonZeroDivisors_iff_ne_zero.mpr (hsmul0 σ)⟩ : (Ideal (𝓞 M))⁰) =
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv (σ⁻¹ : M ≃+* M)) (ClassGroup.mk0 I) := by
    intro σ
    rw [ClassGroup.mulEquiv_mk0]
    congr 1
  set e : (ZMod m)ˣ → ℕ := fun u => (χ (u : ZMod m)).appr k
  have he_dvd : ∀ u : (ZMod m)ˣ, (p : ℤ_[p]) ^ k ∣ (e u : ℤ_[p]) - χ (u : ZMod m) := by
    intro u
    have hsp := PadicInt.appr_spec k (χ (u : ZMod m))
    rw [Ideal.mem_span_singleton] at hsp
    obtain ⟨q, hq⟩ := hsp
    exact ⟨-q, by linear_combination -hq⟩
  have hterm : ∀ σ : Gal(M/ℚ),
      ClassGroup.mk0 ((⟨σ⁻¹ • (I : Ideal (𝓞 M)),
        mem_nonZeroDivisors_iff_ne_zero.mpr (hsmul0 σ)⟩ : (Ideal (𝓞 M))⁰) ^
          (b * (IsCyclotomicExtension.Rat.galEquivZMod m M σ : ZMod m).val / m)) =
      (ClassGroup.mk0 I) ^
        (e ((IsCyclotomicExtension.Rat.galEquivZMod m M σ)⁻¹) *
          (b * (IsCyclotomicExtension.Rat.galEquivZMod m M σ : ZMod m).val / m)) := by
    intro σ
    rw [map_pow, hsmul_cls σ]
    set u := IsCyclotomicExtension.Rat.galEquivZMod m M σ
    have hτξ : ((σ⁻¹ : Gal(M/ℚ)) : M ≃+* M) ξ = ξ ^ ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val := by
      have hpow := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m M (σ⁻¹) hξ.pow_eq_one
      rw [map_inv] at hpow
      exact hpow
    rw [heig u⁻¹ (σ⁻¹ : M ≃+* M) hτξ (e u⁻¹) (he_dvd u⁻¹), ← pow_mul]
  have hprod_eq : (∏ σ : Gal(M/ℚ), ClassGroup.mk0 ((⟨σ⁻¹ • (I : Ideal (𝓞 M)),
      mem_nonZeroDivisors_iff_ne_zero.mpr (hsmul0 σ)⟩ : (Ideal (𝓞 M))⁰) ^
        (b * (IsCyclotomicExtension.Rat.galEquivZMod m M σ : ZMod m).val / m))) =
      (ClassGroup.mk0 I) ^ (∑ a : (ZMod m)ˣ, e a⁻¹ * (b * (a : ZMod m).val / m)) := by
    simp_rw [hterm, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Equiv.sum_comp (IsCyclotomicExtension.Rat.galEquivZMod m M).toEquiv
      (fun a : (ZMod m)ˣ => e a⁻¹ * (b * (a : ZMod m).val / m))
  rw [hprod_eq] at hmk1
  set Nexp : ℕ := ∑ a : (ZMod m)ˣ, e a⁻¹ * (b * (a : ZMod m).val / m) with hNexp
  have he_mod : ∀ a : (ZMod m)ˣ, ((e a⁻¹ : ℕ) : ZMod p) = PadicInt.toZMod (χ⁻¹ (a : ZMod m)) := by
    intro a
    obtain ⟨q, hq⟩ := he_dvd a⁻¹
    have hpk : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ k := dvd_pow_self _ (by omega)
    obtain ⟨q', hq'⟩ := dvd_trans hpk ⟨q, hq⟩
    have hz := congrArg (PadicInt.toZMod (p := p)) hq'
    rw [map_sub, map_mul, map_natCast, map_natCast, ZMod.natCast_self, zero_mul, sub_eq_zero,
      apply_inv_unit] at hz
    exact hz
  have hN_mod : ((Nexp : ℕ) : ZMod p) = PadicInt.toZMod (smoothedStickelbergerSum χ b) := by
    have hTu : smoothedStickelbergerSum χ b =
        ∑ a : (ZMod m)ˣ, χ⁻¹ (a : ZMod m) * ((b * (a : ZMod m).val / m : ℕ) : ℤ_[p]) :=
      (sum_units_eq_sum_zmod χ⁻¹ (fun x => ((b * x.val / m : ℕ) : ℤ_[p]))).symm
    rw [hNexp, hTu, Nat.cast_sum, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Nat.cast_mul, map_mul, map_natCast, he_mod]
  have hb_cast : (b : ZMod m) = (a₀ : ZMod m) := ZMod.natCast_zmod_val (a₀ : ZMod m)
  set D : ℤ_[p] := (b : ℤ_[p]) - χ (b : ZMod m) with hD
  have hD_ne : PadicInt.toZMod D ≠ 0 := by
    rw [hD, hb_cast, map_sub, map_natCast, sub_ne_zero]
    exact ha₀.symm
  have hD_norm : ‖(D : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.norm_def]
    exact norm_eq_one_of_toZMod_ne_zero hD_ne
  have hT_eq : (smoothedStickelbergerSum χ b : ℚ_[p]) = (D : ℚ_[p]) * B1 χ⁻¹ :=
    smoothedStickelbergerSum_eq_sub_mul_B1 χ hbcop
  have hT_norm : ‖smoothedStickelbergerSum χ b‖ = 1 := by
    rw [PadicInt.norm_def, hT_eq, norm_mul, hD_norm, hB, one_mul]
  have hT_ne : PadicInt.toZMod (smoothedStickelbergerSum χ b) ≠ 0 := by
    intro h0
    have hlt := norm_lt_one_of_toZMod_eq_zero h0
    rw [hT_norm] at hlt
    exact lt_irrefl 1 hlt
  have hndvd : ¬ p ∣ Nexp := by
    rw [← ZMod.natCast_eq_zero_iff, hN_mod]
    exact hT_ne
  have hcop : Nat.Coprime Nexp (p ^ k) :=
    ((hp.out.coprime_iff_not_dvd.mpr hndvd).symm).pow_right k
  have hgcd := pow_gcd_eq_one.mpr ⟨hmk1, hcp⟩
  rwa [hcop.gcd_eq_one, pow_one] at hgcd

/-- **A.2 (`the literature audit` section 6, row A.2): `Known.MazurWilesUnit` restricted to the cyclotomic field
`L = M`, `ι = RingHom.id M`, proved outright.** -/
theorem A2_mazurWilesUnit_cyclotomic
    (M : Type) [Field M] [NumberField M] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ M] (ξ : M) (hξ : IsPrimitiveRoot ξ m)
    (ρ : (ZMod m)ˣ → (M ≃+* M))
    (hρ : ∀ (a : (ZMod m)ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod m).val →
      ∀ x, RingHom.id M (ρ a x) = τ (RingHom.id M x))
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hdeg : ¬ p ∣ Module.finrank ℚ M)
    (χ : DirichletCharacter ℤ_[p] m) (hprim : χ.IsPrimitive) (hodd : χ.Odd)
    (hfac : ∀ a b : (ZMod m)ˣ, ρ a = ρ b → χ (a : ZMod m) = χ (b : ZMod m))
    (hω : ∃ a : (ZMod m)ˣ, PadicInt.toZMod (χ (a : ZMod m)) ≠ (((a : ZMod m).val : ℕ) : ZMod p))
    (hB : ‖B1 χ⁻¹‖ = 1)
    (k : ℕ) (c : ClassGroup (𝓞 M)) (hcp : c ^ (p ^ k) = 1)
    (heig : ∀ (a : (ZMod m)ˣ) (e : ℕ), (p : ℤ_[p]) ^ k ∣ (e : ℤ_[p]) - χ (a : ZMod m) →
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv (ρ a)) c = c ^ e) :
    c = 1 := by
  clear hdeg hprim hfac
  refine A2_cyclotomic_eigenclass_eq_one M m ξ hξ p hp2 χ hodd hω hB k c hcp ?_
  intro a τ hτ e he
  have hρτ : ρ a = τ := RingEquiv.ext fun x => (hρ a τ hτ x)
  rw [← hρτ]
  exact heig a e he

end A2

/-! ## 3. Deduction A.1: Extension of ideal classes and passage to a subfield -/

section A1

/-- `RingOfIntegers.mapRingHom ι` is injective for any ring homomorphism `ι : L →+* M` of fields. -/
theorem mapRingHom_injective {L M : Type*} [Field L] [Field M] (ι : L →+* M) :
    Function.Injective (RingOfIntegers.mapRingHom ι) := by
  intro x y h
  apply RingOfIntegers.ext
  have h' : (RingOfIntegers.mapRingHom ι x : M) = (RingOfIntegers.mapRingHom ι y : M) :=
    congrArg Subtype.val h
  rw [RingOfIntegers.mapRingHom_apply, RingOfIntegers.mapRingHom_apply] at h'
  exact ι.injective h'

/-- **Extension of ideal classes** `ClassGroup (𝓞 L) →* ClassGroup (𝓞 M)` induced by an embedding
`ι : L →+* M` of number fields, via Mathlib's `ClassGroup.map`. -/
noncomputable def extClassGroupHom {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
    (ι : L →+* M) : ClassGroup (𝓞 L) →* ClassGroup (𝓞 M) :=
  ClassGroup.map (RingOfIntegers.mapRingHom ι) (mapRingHom_injective ι)

theorem ag22_classGroup_map_congr {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] {f g : A →+* B} (hfg : f = g) (hf : Function.Injective f)
    (hg : Function.Injective g) : ClassGroup.map f hf = ClassGroup.map g hg := by
  subst hfg; rfl

/-- **A.1 (equivariance)**: `extClassGroupHom ι` intertwines compatible field automorphisms
`φ : L ≃+* L` and `τ : M ≃+* M`. -/
theorem A1_extClassGroupHom_equivariant {L M : Type*} [Field L] [NumberField L] [Field M]
    [NumberField M] (ι : L →+* M) (φ : L ≃+* L) (τ : M ≃+* M)
    (hcomm : ∀ x : L, ι (φ x) = τ (ι x)) (c : ClassGroup (𝓞 L)) :
    ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv τ) (extClassGroupHom ι c) =
      extClassGroupHom ι (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv φ) c) := by
  unfold extClassGroupHom
  rw [ClassGroup.mulEquiv_apply, ClassGroup.mulEquiv_apply, ClassGroup.map_map, ClassGroup.map_map]
  have hcomp : (RingOfIntegers.mapRingEquiv τ : 𝓞 M →+* 𝓞 M).comp (RingOfIntegers.mapRingHom ι) =
      (RingOfIntegers.mapRingHom ι).comp (RingOfIntegers.mapRingEquiv φ : 𝓞 L →+* 𝓞 L) := by
    ext x
    simp [RingOfIntegers.mapRingHom_apply, RingOfIntegers.mapRingEquiv_apply, hcomm x.val]
  exact DFunLike.congr_fun (ag22_classGroup_map_congr hcomp _ _) c

/-- For `ι : L →+* M` of number fields, `[L : ℚ]` divides `[M : ℚ]`. -/
theorem finrank_dvd_finrank_of_ringHom {L M : Type*} [Field L] [NumberField L] [Field M]
    [NumberField M] (ι : L →+* M) : Module.finrank ℚ L ∣ Module.finrank ℚ M := by
  let _ : Algebra L M := ι.toAlgebra
  have : IsScalarTower ℚ L M := IsScalarTower.of_algebraMap_eq fun q => by
    show algebraMap ℚ M q = ι (algebraMap ℚ L q)
    simp [eq_ratCast]
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite ℚ L M
  exact ⟨Module.finrank L M, (Module.finrank_mul_finrank ℚ L M).symm⟩

/-- **A.1 (norm–extension on kernels)**: if `c : ClassGroup (𝓞 L)` becomes principal in `𝓞 M`
(`extClassGroupHom ι c = 1`), then its relative-degree power `c ^ ([M : ℚ] / [L : ℚ])` is `1`. -/
theorem A1_pow_relDeg_eq_one_of_extClassGroupHom_eq_one {L M : Type*} [Field L] [NumberField L]
    [Field M] [NumberField M] (ι : L →+* M) {c : ClassGroup (𝓞 L)}
    (hc : extClassGroupHom ι c = 1) :
    c ^ (Module.finrank ℚ M / Module.finrank ℚ L) = 1 := by
  let _ : Algebra L M := ι.toAlgebra
  let _ : Algebra (𝓞 L) (𝓞 M) := (RingOfIntegers.mapRingHom ι).toAlgebra
  have hstQ : IsScalarTower ℚ L M := IsScalarTower.of_algebraMap_eq fun q => by
    show algebraMap ℚ M q = ι (algebraMap ℚ L q)
    simp [eq_ratCast]
  let _ : Algebra (𝓞 L) M := (ι.comp (algebraMap (𝓞 L) L)).toAlgebra
  have hstL : IsScalarTower (𝓞 L) L M := IsScalarTower.of_algebraMap_eq' rfl
  have hstO : IsScalarTower (𝓞 L) (𝓞 M) M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htf : Module.IsTorsionFree (𝓞 L) (𝓞 M) :=
    ⟨fun _ hr _ _ hxy => mul_left_cancel₀
      ((map_ne_zero_iff _ (mapRingHom_injective ι)).mpr hr.ne_zero) hxy⟩
  have hstZ : IsScalarTower ℤ (𝓞 L) (𝓞 M) := IsScalarTower.of_algebraMap_eq fun z => by
    ext; simp
  have hfinO : Module.Finite (𝓞 L) (𝓞 M) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 M)
  have hdeg : Module.finrank ℚ M / Module.finrank ℚ L = Module.finrank (𝓞 L) (𝓞 M) := by
    have hmul := Module.finrank_mul_finrank ℚ L M
    have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
    rw [← hmul, Nat.mul_div_right _ hpos]
    exact IsFractionRing.finrank_eq (𝓞 L) L (𝓞 M) M
  rw [hdeg]
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  unfold extClassGroupHom at hc
  rw [ClassGroup.map_mk0, ClassGroup.mk0_eq_one_iff] at hc
  obtain ⟨x, hx⟩ := hc
  have hnorm := congrArg (Ideal.relNorm (𝓞 L)) hx
  have halg : (RingOfIntegers.mapRingHom ι) = algebraMap (𝓞 L) (𝓞 M) := rfl
  rw [halg, Ideal.relNorm_algebraMap (𝓞 M), Ideal.relNorm_singleton] at hnorm
  rw [← map_pow, ClassGroup.mk0_eq_one_iff]
  exact ⟨Algebra.intNorm (𝓞 L) (𝓞 M) x, by simpa using hnorm⟩

/-- **A.1 (injectivity on `p`-power torsion; `the literature audit` section 6, row A.1)**: when `p` does not
divide `[M : L] = [M : ℚ] / [L : ℚ]`, a class `c` of `L` with `c ^ (p ^ k) = 1` whose image in
`ClassGroup (𝓞 M)` is `1` satisfies `c = 1`. -/
theorem A1_eq_one_of_extClassGroupHom_eq_one {L M : Type*} [Field L] [NumberField L]
    [Field M] [NumberField M] (ι : L →+* M) {p : ℕ} [hp : Fact p.Prime]
    (hndvd : ¬ p ∣ Module.finrank ℚ M / Module.finrank ℚ L) {k : ℕ} {c : ClassGroup (𝓞 L)}
    (hcp : c ^ (p ^ k) = 1) (hext : extClassGroupHom ι c = 1) :
    c = 1 := by
  have hcd := A1_pow_relDeg_eq_one_of_extClassGroupHom_eq_one ι hext
  have hcop : Nat.Coprime (Module.finrank ℚ M / Module.finrank ℚ L) (p ^ k) :=
    ((hp.out.coprime_iff_not_dvd.mpr hndvd).symm).pow_right k
  have hgcd := pow_gcd_eq_one.mpr ⟨hcd, hcp⟩
  rwa [hcop.gcd_eq_one, pow_one] at hgcd

/-- **A.1 (component compatibility; `the literature audit` section 6, row A.1)**: if `c : ClassGroup (𝓞 L)` is
a `ρ`-eigenclass for `χ` modulo `p^k` and `ρ` is compatible with `Gal(M/ℚ)` through `ι`, then
`extClassGroupHom ι c` is an eigenclass on `M` for `χ` modulo `p^k`. -/
theorem A1_eigenclass_ext {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
    {m p k : ℕ} [Fact p.Prime] [NeZero m] (ξ : M) (ι : L →+* M)
    (ρ : (ZMod m)ˣ → (L ≃+* L))
    (hρ : ∀ (a : (ZMod m)ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod m).val →
      ∀ x, ι (ρ a x) = τ (ι x))
    (χ : DirichletCharacter ℤ_[p] m) {c : ClassGroup (𝓞 L)}
    (heig : ∀ (a : (ZMod m)ˣ) (e : ℕ), (p : ℤ_[p]) ^ k ∣ (e : ℤ_[p]) - χ (a : ZMod m) →
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv (ρ a)) c = c ^ e) :
    ∀ (a : (ZMod m)ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod m).val →
      ∀ (e : ℕ), (p : ℤ_[p]) ^ k ∣ (e : ℤ_[p]) - χ (a : ZMod m) →
        ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv τ) (extClassGroupHom ι c) =
          (extClassGroupHom ι c) ^ e := by
  intro a τ hτ e he
  rw [A1_extClassGroupHom_equivariant ι (ρ a) τ (hρ a τ hτ) c, heig a e he, map_pow]

end A1

/-! ## 4. Combined A.1 + A.2 and unconditional `ClNonzeroStd` theorems for `F = ℚ(ζ_r, √A_r)` -/

section Combined

/-- **A.1 + A.2 combined (proved outright)**: for any number field `L` embedded via `ι : L →+* M`
into an `m`-th cyclotomic field `M` with `¬ p ∣ ([M : ℚ] / [L : ℚ])`, an odd character `χ ≢ ω`
with `‖B1 χ⁻¹‖ = 1` annihilates the `χ`-part of `Cl(L)[p^k]`. -/
theorem mazurWilesUnit_of_not_dvd_relDeg
    (L M : Type*) [Field L] [NumberField L] [Field M] [CharZero M] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ M] (ξ : M) (hξ : IsPrimitiveRoot ξ m)
    (ι : L →+* M) (ρ : (ZMod m)ˣ → (L ≃+* L))
    (hρ : ∀ (a : (ZMod m)ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod m).val →
      ∀ x, ι (ρ a x) = τ (ι x))
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hrel : ¬ p ∣ let _ : NumberField M := IsCyclotomicExtension.numberField {m} ℚ M;
      Module.finrank ℚ M / Module.finrank ℚ L)
    (χ : DirichletCharacter ℤ_[p] m) (hodd : χ.Odd)
    (hω : ∃ a : (ZMod m)ˣ, PadicInt.toZMod (χ (a : ZMod m)) ≠ (((a : ZMod m).val : ℕ) : ZMod p))
    (hB : ‖B1 χ⁻¹‖ = 1)
    (k : ℕ) (c : ClassGroup (𝓞 L)) (hcp : c ^ (p ^ k) = 1)
    (heig : ∀ (a : (ZMod m)ˣ) (e : ℕ), (p : ℤ_[p]) ^ k ∣ (e : ℤ_[p]) - χ (a : ZMod m) →
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv (ρ a)) c = c ^ e) :
    c = 1 := by
  let _ : NumberField M := IsCyclotomicExtension.numberField {m} ℚ M
  have hext : extClassGroupHom ι c = 1 :=
    A2_cyclotomic_eigenclass_eq_one M m ξ hξ p hp2 χ hodd hω hB k (extClassGroupHom ι c)
      (by rw [← map_pow, hcp, map_one]) (A1_eigenclass_ext ξ ι ρ hρ χ heig)
  exact A1_eq_one_of_extClassGroupHom_eq_one ι hrel hcp hext

/-- **`MazurWilesUnit` when `¬ p ∣ m.totient` (proved outright)**: since `[M : ℚ] = φ(m)` and
`[M : L]` divides `[M : ℚ]`, `¬ p ∣ φ(m)` immediately implies `¬ p ∣ [M : L]`. -/
theorem mazurWilesUnit_of_not_dvd_totient
    (L M : Type*) [Field L] [NumberField L] [Field M] [CharZero M] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ M] (ξ : M) (hξ : IsPrimitiveRoot ξ m)
    (ι : L →+* M) (ρ : (ZMod m)ˣ → (L ≃+* L))
    (hρ : ∀ (a : (ZMod m)ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod m).val →
      ∀ x, ι (ρ a x) = τ (ι x))
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (htot : ¬ p ∣ m.totient)
    (χ : DirichletCharacter ℤ_[p] m) (hodd : χ.Odd)
    (hω : ∃ a : (ZMod m)ˣ, PadicInt.toZMod (χ (a : ZMod m)) ≠ (((a : ZMod m).val : ℕ) : ZMod p))
    (hB : ‖B1 χ⁻¹‖ = 1)
    (k : ℕ) (c : ClassGroup (𝓞 L)) (hcp : c ^ (p ^ k) = 1)
    (heig : ∀ (a : (ZMod m)ˣ) (e : ℕ), (p : ℤ_[p]) ^ k ∣ (e : ℤ_[p]) - χ (a : ZMod m) →
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv (ρ a)) c = c ^ e) :
    c = 1 := by
  let _ : NumberField M := IsCyclotomicExtension.numberField {m} ℚ M
  have hfinM : Module.finrank ℚ M = m.totient :=
    IsCyclotomicExtension.finrank M (cyclotomic.irreducible_rat (NeZero.pos m))
  have hdvdL : Module.finrank ℚ L ∣ Module.finrank ℚ M := finrank_dvd_finrank_of_ringHom ι
  have hrel : ¬ p ∣ Module.finrank ℚ M / Module.finrank ℚ L := by
    intro hd
    apply htot
    rw [← hfinM]
    exact dvd_trans hd (Nat.div_dvd_of_dvd hdvdL)
  exact mazurWilesUnit_of_not_dvd_relDeg L M m ξ hξ ι ρ hρ p hp2 hrel χ hodd hω hB k c hcp heig

/-- **The complementary branch of `Known.MazurWilesUnit`** where `p ∣ ([M : ℚ] / [L : ℚ])` while
`¬ p ∣ [L : ℚ]`. At `m = 5r` and `p = r ≥ 7`, `[M : F] = 2`, so the project never enters this
branch (`not_dvd_relDeg_Fg_five_mul`). -/
def MazurWilesUnitDvdRelDeg : Prop :=
  ∀ (L M : Type) [Field L] [NumberField L] [Field M] [CharZero M] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ M] (ξ : M) (_ : IsPrimitiveRoot ξ m)
    (ι : L →+* M) (ρ : (ZMod m)ˣ → (L ≃+* L)),
    (∀ (a : (ZMod m)ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod m).val → ∀ x, ι (ρ a x) = τ (ι x)) →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ p ∣ Module.finrank ℚ L →
      (p ∣ let _ : NumberField M := IsCyclotomicExtension.numberField {m} ℚ M;
        Module.finrank ℚ M / Module.finrank ℚ L) →
    ∀ χ : DirichletCharacter ℤ_[p] m, χ.IsPrimitive → χ.Odd →
      (∀ a b : (ZMod m)ˣ, ρ a = ρ b → χ (a : ZMod m) = χ (b : ZMod m)) →
      (∃ a : (ZMod m)ˣ, PadicInt.toZMod (χ (a : ZMod m)) ≠ (((a : ZMod m).val : ℕ) : ZMod p)) →
      ‖B1 χ⁻¹‖ = 1 →
      ∀ (k : ℕ) (c : ClassGroup (𝓞 L)), c ^ (p ^ k) = 1 →
        (∀ (a : (ZMod m)ˣ) (e : ℕ), (p : ℤ_[p]) ^ k ∣ (e : ℤ_[p]) - χ (a : ZMod m) →
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv (ρ a)) c = c ^ e) →
        c = 1

/-- Reduction of unrestricted `Known.MazurWilesUnit` to `MazurWilesUnitDvdRelDeg`: the prime-to-`p`
relative-degree case is proved outright by `mazurWilesUnit_of_not_dvd_relDeg`. -/
theorem mazurWilesUnit_of_dvd_relDeg (hdvd : MazurWilesUnitDvdRelDeg) : Known.MazurWilesUnit := by
  intro L M _ _ _ _ m _ _ ξ hξ ι ρ hρ p _ hp2 hdeg χ hprim hodd hfac hω hB k c hcp heig
  by_cases hrel : (p ∣ let _ : NumberField M := IsCyclotomicExtension.numberField {m} ℚ M;
      Module.finrank ℚ M / Module.finrank ℚ L)
  · exact hdvd L M m ξ hξ ι ρ hρ p hp2 hdeg hrel χ hprim hodd hfac hω hB k c hcp heig
  · exact mazurWilesUnit_of_not_dvd_relDeg L M m ξ hξ ι ρ hρ p hp2 hrel χ hodd hω hB k c hcp heig

end Combined

/-! ## 5. Unconditional `ClNonzeroStd` theorems for `F = ℚ(ζ_r, √A_r)` (dropping `Known.MazurWilesUnit`) -/

section FiveFiveField

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r]

/-- For prime `r ≥ 7` and `M` a `5r`-th cyclotomic field, `[M : F] = 2` where `F = ℚ(ζ_r, √A_r)`. -/
theorem relDeg_Fg_five_mul_eq_two (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
    (M : Type*) [Field M] [CharZero M] [IsCyclotomicExtension {5 * r} ℚ M] :
    (let _ : NumberField M := IsCyclotomicExtension.numberField {5 * r} ℚ M;
      Module.finrank ℚ M / Module.finrank ℚ (Fg r (Ar r))) = 2 := by
  let _ : NumberField M := IsCyclotomicExtension.numberField {5 * r} ℚ M
  have hcop : Nat.Coprime 5 r :=
    (Nat.coprime_primes (by norm_num) hr.out).mpr (by omega)
  have hfinM : Module.finrank ℚ M = 4 * (r - 1) := by
    rw [IsCyclotomicExtension.finrank M (cyclotomic.irreducible_rat (n := 5 * r) (by positivity)),
      Nat.totient_mul hcop, Nat.totient_prime hr.out]
    have h5 : Nat.totient 5 = 4 := by decide
    rw [h5]
  rw [hfinM, KN_D4]
  have hpos : 0 < r - 1 := by omega
  have hrew : 4 * (r - 1) = 2 * (2 * (r - 1)) := by ring
  rw [hrew, Nat.mul_div_cancel _ (by omega)]

/-- For prime `r ≥ 7`, `r` does not divide `[M : F] = 2` (nor `(5 * r).totient = 4 * (r - 1)`). -/
theorem not_dvd_relDeg_Fg_five_mul (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
    (M : Type*) [Field M] [CharZero M] [IsCyclotomicExtension {5 * r} ℚ M] :
    ¬ r ∣ (let _ : NumberField M := IsCyclotomicExtension.numberField {5 * r} ℚ M;
      Module.finrank ℚ M / Module.finrank ℚ (Fg r (Ar r))) := by
  rw [relDeg_Fg_five_mul_eq_two h7 M]
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  omega

/-- **`not_clNonzeroStd_of_mazurWiles` with `Known.MazurWilesUnit` eliminated (proved from Tau
Ceti's Stickelberger annihilation via A.1 and A.2).** Every remaining binder is identical, word for
word, to `GenFermat.Bridge.not_clNonzeroStd_of_mazurWiles` (`GenFermat/FiveFiveBridgeKnown.lean`). -/
theorem not_clNonzeroStd_of_stickelberger (h7 : 7 ≤ r)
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
    (ν : ℤ) (χ : DirichletCharacter ℤ_[r] (5 * r)) (hprim : χ.IsPrimitive) (hodd : χ.Odd)
    (hfac : ∀ a b : (ZMod (5 * r))ˣ, ρ a = ρ b → χ (a : ZMod (5 * r)) = χ (b : ZMod (5 * r)))
    (hχ : ∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (χ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
        (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ ν : (ZMod r)ˣ) : ZMod r))
    (hω : ∃ a : (ZMod (5 * r))ˣ,
      PadicInt.toZMod (χ (a : ZMod (5 * r))) ≠ (((a : ZMod (5 * r)).val : ℕ) : ZMod r))
    (hB : ‖B1 χ⁻¹‖ = 1) (hdeg : ¬ r ∣ Module.finrank ℚ (Fg r (Ar r))) :
    ¬ClNonzeroStd r (Ar r) ν := by
  clear hprim hfac hdeg
  rintro ⟨c, hc1, hcr, hact⟩
  have h2 : r ≠ 2 := by omega
  apply hc1
  refine mazurWilesUnit_of_not_dvd_relDeg (Fg r (Ar r)) M (5 * r) ξ hξ ι ρ hρ r h2
    (not_dvd_relDeg_Fg_five_mul h7 M) χ hodd hω hB 1 c (by rwa [pow_one]) ?_
  intro a e he
  have hζ := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  set k : (ZMod r)ˣ := ZMod.unitsMap (dvd_mul_left r 5) a
  have key := hact (ρ a) k _ hζ (hρζ a _ hζ)
  have he' : ((e : ℕ) : ZMod r) = PadicInt.toZMod (χ (a : ZMod (5 * r))) := by
    obtain ⟨d, hd⟩ := he
    have := congrArg PadicInt.toZMod hd
    rw [map_sub, map_mul, map_pow, map_natCast, map_natCast, ZMod.natCast_self, zero_pow
      one_ne_zero, zero_mul, sub_eq_zero] at this
    exact this
  rw [hχ] at he'
  set v : ℕ := ((k ^ ν : (ZMod r)ˣ) : ZMod r).val
  have hvcast : ((v : ℕ) : ZMod r) = ((k ^ ν : (ZMod r)ˣ) : ZMod r) := ZMod.natCast_zmod_val _
  rcases chi5_unit a with h1 | h1
  · have hs : ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) = sqrtA (Kg r) ((Ar r : ℤ) : Kg r) := by
      rw [hρs, h1, Int.cast_one, one_mul]
    rw [key.1 hs]
    apply pow_eq_pow_of_natCast_eq hcr
    rw [hvcast, he', h1, Int.cast_one, one_mul]
  · have hs : ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) = -sqrtA (Kg r) ((Ar r : ℤ) : Kg r) := by
      rw [hρs, h1, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [key.2 hs]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    have h0 : ((e + v : ℕ) : ZMod r) = ((0 : ℕ) : ZMod r) := by
      rw [Nat.cast_add, he', hvcast, h1, Int.cast_neg, Int.cast_one, Nat.cast_zero]
      ring
    rw [pow_eq_pow_of_natCast_eq hcr h0, pow_zero]

/-- **`not_clNonzeroStd_neg_one_of_mazurWiles` (the G11 corollary at `ν = -1`) with
`Known.MazurWilesUnit` eliminated.** Every remaining binder is identical, word for word, to
`GenFermat.Bridge.not_clNonzeroStd_neg_one_of_mazurWiles` (`GenFermat/FiveFiveBernoulliH5.lean`): only the
objects KN-D1 (`M`, `ξ`, `ι`, `ρ`) and KN-D2 (`χ`) remain hypotheses. -/
theorem not_clNonzeroStd_neg_one_of_stickelberger (h7 : 7 ≤ r)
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
  not_clNonzeroStd_of_stickelberger h7 M ξ hξ ι ρ hρ hρζ hρs (-1) χ hprim hodd hfac hχ hω
    (hB_of_chi5_omega_inv h7 χ hχ) (hdeg_of_KN_D4 (by omega))

end FiveFiveField

end GenFermat.Bridge

end
