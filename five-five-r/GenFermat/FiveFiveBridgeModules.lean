/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeAnchor
public import TauCeti.RingTheory.Ideal.Norm.Galois
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Tactic

/-!
# Gap D01a: an anchored instance of the bridge interface exists

A construction of `GenFermat.Bridge.Setting r A` with a `Setting.Anchor`, for every
prime `r ≥ 7` and every integer `A ≠ 0` (`GenFermat.Bridge.D01a_modules`). The logarithm field is `0`
(the anchor does not constrain it; `Setting.Anchor.LogTie` does, and it is not part of D01a).

* Section `Ring`: `O = ℤ_r[X] / Φ_r` (a domain: `Φ_r` is Eisenstein over `ℤ_r`), `ζ`, `λ = 1 - ζ`,
  `r = v * λ ^ (r - 1)`, the action of `(ℤ/r)ˣ` and the units `u σ = σ(λ) / λ`.
* Section `Fields`: `ζ` in `ℚ(ζ_r)` and `ℚ_r(ζ_r)`, their automorphisms `ζ ↦ ζ ^ σ` (over `ℚ_r`
  this uses the irreducibility of `Φ_r` over `ℚ_r`), the embedding `ℚ(ζ_r) → ℚ_r(ζ_r)`, and the
  uniqueness of maps out of these fields determined by `ζ`.
* Section `NormRel`: **`1 + ζ + … + ζ ^ (ℓ - 1) = 0` on the class group `J`** of
  `y ^ 2 = x ^ ℓ + A` over any field with a primitive `ℓ`-th root of unity
  (`GenFermat.Bridge.J.sum_zeta_iterate`): the roots of unity are a Galois group of the coordinate
  ring over `K[y]` (`isGaloisGroup_scale`), so the product of the translates of an ideal is the
  extension of its norm (Tau Ceti's `Ideal.prod_smul_eq_map_relNorm`), a principal ideal.
* Section `Compl`: `ℤ_r → ` the `r`-adic completion of `ℤ`, and the `O`-module structure on the
  completion of a group with an endomorphism `T` satisfying `1 + T + … + T ^ (r - 1) = 0`.
* Section `JMap`: the maps of class groups commute with `J.zeta`, compose, and send points to
  points.
* Section `Instance`: the instance, one lemma per field of `Setting.Anchor`, and `D01a_modules`.
-/

@[expose] public section

open Polynomial GenFermat.OddHyperelliptic
open scoped nonZeroDivisors

set_option linter.unusedSectionVars false

namespace GenFermat.Bridge

section Ring

variable (r : ℕ) [hr : Fact r.Prime]

/-- `Φ_r(X + 1)` is Eisenstein at `(r)` over `ℤ_r`. -/
theorem cyclotomic_comp_isEisensteinAt_padicInt :
    ((cyclotomic r ℤ_[r]).comp (X + 1)).IsEisensteinAt (Ideal.span {(r : ℤ_[r])}) := by
  have hZ := cyclotomic_comp_X_add_one_isEisensteinAt r
  have hmap : (cyclotomic r ℤ_[r]).comp (X + 1) =
      ((cyclotomic r ℤ).comp (X + 1)).map (Int.castRingHom ℤ_[r]) := by
    rw [Polynomial.map_comp, map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one]
  have hmonic : ((cyclotomic r ℤ).comp (X + 1)).Monic := by
    rw [show (X + 1 : ℤ[X]) = X + C 1 by simp]
    exact (cyclotomic.monic r ℤ).comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; omega)
  have hdeg : ((cyclotomic r ℤ_[r]).comp (X + 1)).natDegree =
      ((cyclotomic r ℤ).comp (X + 1)).natDegree := by
    rw [hmap, hmonic.natDegree_map]
  have hmemZ : ∀ z : ℤ, z ∈ Submodule.span ℤ {(r : ℤ)} →
      (z : ℤ_[r]) ∈ Ideal.span {(r : ℤ_[r])} := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact Ideal.mem_span_singleton'.mpr ⟨c, by push_cast; ring⟩
  refine ⟨?_, fun {n} hn => ?_, ?_⟩
  · rw [hmap, (hmonic.map _).leadingCoeff]
    intro h
    exact (Ideal.span_singleton_eq_top.not.mpr (fun hu => PadicInt.p_nonunit hu))
      ((Ideal.eq_top_iff_one _).mpr h)
  · rw [hdeg] at hn
    rw [hmap, coeff_map]
    exact hmemZ _ (hZ.mem hn)
  · rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
      eval_one_cyclotomic_prime, Ideal.span_singleton_pow]
    intro h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
    have hr0 : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
    have h1 : c * (r : ℤ_[r]) = 1 := by
      have : (r : ℤ_[r]) * (c * r - 1) = 0 := by linear_combination hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr0)
    exact PadicInt.p_nonunit ⟨⟨r, c, by rw [mul_comm]; exact h1, h1⟩, rfl⟩

theorem irreducible_cyclotomic_padicInt : Irreducible (cyclotomic r ℤ_[r]) := by
  have hmax : (Ideal.span {(r : ℤ_[r])}).IsPrime := by
    rw [← PadicInt.maximalIdeal_eq_span_p]; exact Ideal.IsMaximal.isPrime inferInstance
  have hmon : ((cyclotomic r ℤ_[r]).comp (X + C 1)).Monic :=
    (cyclotomic.monic r ℤ_[r]).comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; omega)
  have hirr : Irreducible ((cyclotomic r ℤ_[r]).comp (X + C 1)) := by
    have h := cyclotomic_comp_isEisensteinAt_padicInt r
    rw [show (X + 1 : ℤ_[r][X]) = X + C 1 by simp] at h
    refine h.irreducible hmax hmon.isPrimitive ?_
    rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_cyclotomic, Nat.totient_prime hr.out]
    have := hr.out.two_le; omega
  rw [comp_eq_aeval, ← algEquivAevalXAddC_apply] at hirr
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC (1 : ℤ_[r]))).mp hirr

theorem irreducible_cyclotomic_padic : Irreducible (cyclotomic r ℚ_[r]) := by
  have h := (cyclotomic.monic r ℤ_[r]).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ_[r]) |>.mp (irreducible_cyclotomic_padicInt r)
  rwa [map_cyclotomic] at h


/-- **The ring `O = ℤ_r[ζ_r] = ℤ_r[X] / Φ_r`.** -/
abbrev OR : Type := AdjoinRoot (cyclotomic r ℤ_[r])

instance : IsDomain (OR r) :=
  AdjoinRoot.isDomain_of_prime (irreducible_cyclotomic_padicInt r).prime

/-- `ζ_r` in `O`. -/
noncomputable def zetaO : OR r := AdjoinRoot.root _

/-- `λ = 1 - ζ_r`. -/
noncomputable def lamO : OR r := 1 - zetaO r

theorem zetaO_pow : zetaO r ^ r = 1 := by
  have h : AdjoinRoot.mk (cyclotomic r ℤ_[r]) (X ^ r - 1) = 0 := by
    rw [AdjoinRoot.mk_eq_zero, ← cyclotomic_prime_mul_X_sub_one]
    exact dvd_mul_right _ _
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact sub_eq_zero.mp h

theorem zetaO_ne_one (h3 : 3 ≤ r) : zetaO r ≠ 1 := by
  intro h
  have h' : AdjoinRoot.mk (cyclotomic r ℤ_[r]) (X - 1) = 0 := by
    rw [map_sub, AdjoinRoot.mk_X, map_one]; exact sub_eq_zero.mpr h
  rw [AdjoinRoot.mk_eq_zero, show (X - 1 : ℤ_[r][X]) = X - C 1 by simp] at h'
  have hd := natDegree_le_of_dvd h' (X_sub_C_ne_zero (1 : ℤ_[r]))
  rw [natDegree_cyclotomic, Nat.totient_prime hr.out, natDegree_X_sub_C] at hd
  omega

theorem zetaO_prim (h3 : 3 ≤ r) : IsPrimitiveRoot (zetaO r) r :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (zetaO_pow r) (zetaO_ne_one r h3))

theorem lamO_ne_zero (h3 : 3 ≤ r) : lamO r ≠ 0 := fun h =>
  zetaO_ne_one r h3 (sub_eq_zero.mp h).symm

theorem one_sub_pow_eq (x : OR r) (i : ℕ) :
    1 - x ^ i = (∑ a ∈ Finset.range i, x ^ a) * (1 - x) := by
  have := geom_sum_mul x i
  linear_combination this

/-- For two primitive `r`-th roots of unity `μ`, `ζ`: `1 - μ = w * (1 - ζ)` with `w` a unit. -/
theorem exists_unit_one_sub (h3 : 3 ≤ r) {μ : OR r} (hμ : IsPrimitiveRoot μ r) :
    ∃ w : (OR r)ˣ, 1 - μ = w * lamO r := by
  have hζ := zetaO_prim r h3
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have e1 := one_sub_pow_eq r (zetaO r) i
  have e2 := one_sub_pow_eq r μ j
  rw [hi] at e1
  rw [hj] at e2
  have hab : (∑ a ∈ Finset.range i, zetaO r ^ a) * (∑ b ∈ Finset.range j, μ ^ b) = 1 := by
    have h0 : (1 - zetaO r) * ((∑ a ∈ Finset.range i, zetaO r ^ a) *
        (∑ b ∈ Finset.range j, μ ^ b) - 1) = 0 := by
      linear_combination -(∑ b ∈ Finset.range j, μ ^ b) * e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (lamO_ne_zero r h3))
  exact ⟨⟨_, _, hab, by rw [mul_comm]; exact hab⟩, e1⟩

open Classical in
/-- The unit `(1 - μ) / (1 - ζ)` (and `1` when `μ` is not a primitive root). -/
noncomputable def ratioUnit (h3 : 3 ≤ r) (μ : OR r) : (OR r)ˣ :=
  if h : IsPrimitiveRoot μ r then Classical.choose (exists_unit_one_sub r h3 h) else 1

theorem ratioUnit_spec (h3 : 3 ≤ r) {μ : OR r} (hμ : IsPrimitiveRoot μ r) :
    1 - μ = ratioUnit r h3 μ * lamO r := by
  unfold ratioUnit
  split_ifs
  exact Classical.choose_spec (exists_unit_one_sub r h3 hμ)

/-- `v = r / λ ^ (r - 1)`. -/
noncomputable def vO (h3 : 3 ≤ r) : (OR r)ˣ :=
  ∏ μ ∈ primitiveRoots r (OR r), ratioUnit r h3 μ

/-- **Lemma 8.1**: `r = v * λ ^ (r - 1)` in `O`. -/
theorem natCast_eq_vO (h3 : 3 ≤ r) : (r : OR r) = vO r h3 * lamO r ^ (r - 1) := by
  have hζ := zetaO_prim r h3
  have h := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [eval_one_cyclotomic_prime, eval_prod] at h
  simp only [eval_sub, eval_X, eval_C] at h
  have hc : (primitiveRoots r (OR r)).card = r - 1 := by
    rw [hζ.card_primitiveRoots, Nat.totient_prime hr.out]
  rw [h, vO, Units.coe_prod, ← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  · exact Finset.prod_congr rfl fun μ hμ => ratioUnit_spec r h3
      ((mem_primitiveRoots hr.out.pos).mp hμ)


theorem pow_val_prim (h3 : 3 ≤ r) (σ : (ZMod r)ˣ) :
    IsPrimitiveRoot (zetaO r ^ (σ : ZMod r).val) r :=
  (zetaO_prim r h3).pow_of_coprime _ (ZMod.val_coe_unit_coprime σ)

/-- **The action of `(ℤ/r)ˣ` on `O`**: `ζ ↦ ζ ^ σ`, trivial on `ℤ_r`. -/
noncomputable def sOR (h3 : 3 ≤ r) (σ : (ZMod r)ˣ) : OR r →+* OR r :=
  AdjoinRoot.lift (AdjoinRoot.of _) (zetaO r ^ (σ : ZMod r).val) (by
    have := (pow_val_prim r h3 σ).isRoot_cyclotomic hr.out.pos
    rwa [IsRoot.def, ← map_cyclotomic r (AdjoinRoot.of (cyclotomic r ℤ_[r])), eval_map] at this)

theorem sOR_zeta (h3 : 3 ≤ r) (σ : (ZMod r)ˣ) :
    sOR r h3 σ (zetaO r) = zetaO r ^ (σ : ZMod r).val := AdjoinRoot.lift_root _

theorem sOR_of (h3 : 3 ≤ r) (σ : (ZMod r)ˣ) (c : ℤ_[r]) :
    sOR r h3 σ (AdjoinRoot.of _ c) = AdjoinRoot.of _ c := AdjoinRoot.lift_of _

/-- `u σ = σ(λ) / λ`. -/
noncomputable def uO (h3 : 3 ≤ r) (σ : (ZMod r)ˣ) : (OR r)ˣ :=
  ratioUnit r h3 (zetaO r ^ (σ : ZMod r).val)

theorem sOR_lam (h3 : 3 ≤ r) (σ : (ZMod r)ˣ) : sOR r h3 σ (lamO r) = uO r h3 σ * lamO r := by
  rw [lamO, map_sub, map_one, sOR_zeta, uO]
  exact ratioUnit_spec r h3 (pow_val_prim r h3 σ)

end Ring

section Fields

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r]

/-- `K = ℚ(ζ_r)` is the `r`-th cyclotomic extension of `ℚ` (stated explicitly: instance search
does not find it for `ℚ`). -/
instance instCycloKg : IsCyclotomicExtension {r} ℚ (Kg r) :=
  CyclotomicField.isCyclotomicExtension r ℚ

/-- `ζ_r` in `K = ℚ(ζ_r)`. -/
noncomputable def zetaK : Kg r := IsCyclotomicExtension.zeta r ℚ (Kg r)

theorem zetaK_prim : IsPrimitiveRoot (zetaK r) r := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)

/-- `ζ_r` in `K_λ = ℚ_r(ζ_r)`. -/
noncomputable def zetaL : Kl r := IsCyclotomicExtension.zeta r ℚ_[r] (Kl r)

theorem zetaL_prim : IsPrimitiveRoot (zetaL r) r := IsCyclotomicExtension.zeta_spec r ℚ_[r] (Kl r)

/-- The automorphism `ζ ↦ ζ ^ σ` of `K`. -/
noncomputable def autK (σ : (ZMod r)ˣ) : Kg r ≃ₐ[ℚ] Kg r :=
  (IsCyclotomicExtension.autEquivPow (Kg r) (cyclotomic.irreducible_rat hr.out.pos)).symm σ

theorem autK_zeta (σ : (ZMod r)ˣ) : autK r σ (zetaK r) = zetaK r ^ (σ : ZMod r).val :=
  IsCyclotomicExtension.autEquivPow_symm_apply_zeta _ _ σ

/-- The automorphism `ζ ↦ ζ ^ σ` of `K_λ` over `ℚ_r` (it exists because `Φ_r` is irreducible
over `ℚ_r`). -/
noncomputable def autL (σ : (ZMod r)ˣ) : Kl r ≃ₐ[ℚ_[r]] Kl r :=
  (IsCyclotomicExtension.autEquivPow (Kl r) (irreducible_cyclotomic_padic r)).symm σ

theorem autL_zeta (σ : (ZMod r)ˣ) : autL r σ (zetaL r) = zetaL r ^ (σ : ZMod r).val :=
  IsCyclotomicExtension.autEquivPow_symm_apply_zeta _ _ σ

/-- The embedding `K → K_λ` with `ζ ↦ ζ`. -/
noncomputable def embKL : Kg r →+* Kl r :=
  ((zetaK_prim r).powerBasis ℚ).lift (zetaL r) (by
    rw [IsPrimitiveRoot.powerBasis_gen, ← cyclotomic_eq_minpoly_rat (zetaK_prim r) hr.out.pos,
      aeval_def, ← eval_map, map_cyclotomic]
    exact (zetaL_prim r).isRoot_cyclotomic hr.out.pos) |>.toRingHom

theorem embKL_zeta : embKL r (zetaK r) = zetaL r := by
  have := ((zetaK_prim r).powerBasis ℚ).lift_gen (zetaL r) (by
    rw [IsPrimitiveRoot.powerBasis_gen, ← cyclotomic_eq_minpoly_rat (zetaK_prim r) hr.out.pos,
      aeval_def, ← eval_map, map_cyclotomic]
    exact (zetaL_prim r).isRoot_cyclotomic hr.out.pos)
  calc embKL r (zetaK r) = embKL r ((zetaK_prim r).powerBasis ℚ).gen := by
        rw [IsPrimitiveRoot.powerBasis_gen]
    _ = zetaL r := this

/-- A ring homomorphism out of `K` is determined by the image of `ζ`. -/
theorem ringHom_ext_Kg {L : Type} [Field L] [CharZero L] {f g : Kg r →+* L}
    (h : f (zetaK r) = g (zetaK r)) : f = g := by
  have := ((zetaK_prim r).powerBasis ℚ).algHom_ext (f := f.toRatAlgHom) (g := g.toRatAlgHom)
    (by rw [IsPrimitiveRoot.powerBasis_gen]; exact h)
  ext x
  exact congrArg (fun φ : Kg r →ₐ[ℚ] L => φ x) this

/-- A `ℚ_r`-algebra homomorphism of `K_λ` is determined by the image of `ζ`. -/
theorem algHom_ext_Kl {f g : Kl r →ₐ[ℚ_[r]] Kl r} (h : f (zetaL r) = g (zetaL r)) : f = g :=
  ((zetaL_prim r).powerBasis ℚ_[r]).algHom_ext (by rw [IsPrimitiveRoot.powerBasis_gen]; exact h)

theorem embKL_comp_autK (σ : (ZMod r)ˣ) :
    (embKL r).comp (autK r σ : Kg r →+* Kg r) =
      ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r).comp (embKL r) := by
  apply ringHom_ext_Kg r
  simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom]
  rw [autK_zeta, map_pow, embKL_zeta, autL_zeta]

end Fields


section NormRel

variable {K : Type} [Field K] {ℓ : ℕ} [hℓ : Fact (Odd ℓ)] {A : K}

/-- `x ↦ c * x` on the second presentation, over `K[y]`. -/
noncomputable def scaleYHom (c : K) (hc : c ^ ℓ = 1) :
    CoordRingY K ℓ A →ₐ[K[X]] CoordRingY K ℓ A :=
  AdjoinRoot.liftAlgHom (polyY K ℓ A) (Algebra.ofId _ _)
    (AdjoinRoot.of _ (C c) * AdjoinRoot.root _) (by
      rw [eval₂_polyY, mul_pow, rootY_pow, ← map_pow, ← C_pow, hc, C_1, map_one, one_mul]
      simp [Algebra.ofId_apply, AdjoinRoot.algebraMap_eq])

theorem scaleYHom_root (c : K) (hc : c ^ ℓ = 1) :
    scaleYHom (A := A) c hc (AdjoinRoot.root _) = AdjoinRoot.of _ (C c) * AdjoinRoot.root _ := by
  simp [scaleYHom]

theorem scaleYHom_of (c : K) (hc : c ^ ℓ = 1) (p : K[X]) :
    scaleYHom (A := A) c hc (AdjoinRoot.of _ p) = AdjoinRoot.of _ p := by
  have := (scaleYHom (A := A) c hc).commutes p
  simpa [AdjoinRoot.algebraMap_eq] using this

theorem scaleYHom_mul (c c' : K) (hc : c ^ ℓ = 1) (hc' : c' ^ ℓ = 1) :
    (scaleYHom (A := A) c hc).comp (scaleYHom c' hc') =
      scaleYHom (c * c') (by rw [mul_pow, hc, hc', one_mul]) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, scaleYHom_root, map_mul, scaleYHom_of, C_mul]
  ring

theorem scaleYHom_one : scaleYHom (ℓ := ℓ) (A := A) (1 : K) (one_pow _) = AlgHom.id _ _ := by
  apply AdjoinRoot.algHom_ext
  simp [scaleYHom_root]

/-- The group of `ℓ`-th roots of unity of `K`, as a type of its own (so that it does not act
on `K`-algebras by scalars). -/
def ScaleGrp (K : Type) [Field K] (ℓ : ℕ) : Type := ↥(rootsOfUnity ℓ K)

noncomputable instance : CommGroup (ScaleGrp K ℓ) :=
  inferInstanceAs (CommGroup ↥(rootsOfUnity ℓ K))

noncomputable instance : Fintype (ScaleGrp K ℓ) :=
  haveI : NeZero ℓ := ⟨hℓ.out.pos.ne'⟩
  haveI : Finite ↥(rootsOfUnity ℓ K) := inferInstance
  Fintype.ofFinite ↥(rootsOfUnity ℓ K)

/-- The root of unity in `K`. -/
def ScaleGrp.val (c : ScaleGrp K ℓ) : K := ((show ↥(rootsOfUnity ℓ K) from c : Kˣ) : K)

/-- An `ℓ`-th root of unity as an element of `ScaleGrp`. -/
def ScaleGrp.mk (c : ↥(rootsOfUnity ℓ K)) : ScaleGrp K ℓ := c

@[simp] theorem ScaleGrp.val_mk (c : ↥(rootsOfUnity ℓ K)) :
    (ScaleGrp.mk c).val = ((c : Kˣ) : K) := rfl

@[simp] theorem ScaleGrp.val_one : (1 : ScaleGrp K ℓ).val = 1 := rfl

@[simp] theorem ScaleGrp.val_mul (c c' : ScaleGrp K ℓ) : (c * c').val = c.val * c'.val := rfl

theorem ScaleGrp.ext {c c' : ScaleGrp K ℓ} (h : c.val = c'.val) : c = c' :=
  Subtype.ext (Units.ext h)

theorem rou_pow (c : ScaleGrp K ℓ) : c.val ^ ℓ = 1 := by
  rw [ScaleGrp.val, ← Units.val_pow_eq_pow_val,
    (mem_rootsOfUnity _ _).mp (show ↥(rootsOfUnity ℓ K) from c).2, Units.val_one]

theorem scaleYHom_congr {c c' : K} (hc : c ^ ℓ = 1) (hc' : c' ^ ℓ = 1) (h : c = c') :
    scaleYHom (A := A) c hc = scaleYHom c' hc' := by subst h; rfl

/-- The action of the `ℓ`-th roots of unity on the second presentation. -/
noncomputable instance instScaleAction :
    MulSemiringAction (ScaleGrp K ℓ) (CoordRingY K ℓ A) where
  smul c b := scaleYHom c.val (rou_pow c) b
  one_smul b := by
    show scaleYHom _ _ b = b
    rw [scaleYHom_congr _ (one_pow ℓ) (by simp), scaleYHom_one, AlgHom.id_apply]
  mul_smul c c' b := by
    show scaleYHom _ _ b = scaleYHom _ _ (scaleYHom _ _ b)
    rw [← AlgHom.comp_apply, scaleYHom_mul]
    exact congrArg (fun f : CoordRingY K ℓ A →ₐ[K[X]] CoordRingY K ℓ A => f b)
      (scaleYHom_congr _ _ (by simp))
  smul_zero c := map_zero _
  smul_add c x y := map_add _ x y
  smul_one c := map_one _
  smul_mul c x y := map_mul _ x y

theorem scale_smul_def (c : ScaleGrp K ℓ) (b : CoordRingY K ℓ A) :
    c • b = scaleYHom c.val (rou_pow c) b := rfl

theorem scale_smul_root (c : ScaleGrp K ℓ) :
    c • AdjoinRoot.root (polyY K ℓ A) =
      AdjoinRoot.of _ (C c.val) * AdjoinRoot.root (polyY K ℓ A) := by
  rw [scale_smul_def, scaleYHom_root]

theorem rootY_ne_zero : AdjoinRoot.root (polyY K ℓ A) ≠ 0 := by
  intro h
  have h1 := rootY_pow (K := K) (ℓ := ℓ) (A := A)
  rw [h, zero_pow hℓ.out.pos.ne'] at h1
  have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos
    (polyY_monic (K := K) (A := A) hℓ.out.pos.ne') (by
      rw [degree_eq_natDegree (polyY_monic (K := K) (A := A) hℓ.out.pos.ne').ne_zero,
        natDegree_polyY]; exact_mod_cast hℓ.out.pos)
  have h2 : (X ^ 2 - C A : K[X]) = 0 := hinj (by rw [← h1, map_zero])
  have h3 := congrArg natDegree h2
  rw [natDegree_X_pow_sub_C, natDegree_zero] at h3
  exact two_ne_zero h3

instance instScaleFaithful : FaithfulSMul (ScaleGrp K ℓ) (CoordRingY K ℓ A) := by
  constructor
  intro g h hgh
  have e := hgh (AdjoinRoot.root _)
  rw [scale_smul_root, scale_smul_root] at e
  have e2 := mul_right_cancel₀ (rootY_ne_zero (K := K) (ℓ := ℓ) (A := A)) e
  have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos
    (polyY_monic (K := K) (A := A) hℓ.out.pos.ne') (by
      rw [degree_eq_natDegree (polyY_monic (K := K) (A := A) hℓ.out.pos.ne').ne_zero,
        natDegree_polyY]; exact_mod_cast hℓ.out.pos)
  have e3 := C_injective (hinj e2)
  exact ScaleGrp.ext e3

instance instScaleComm : SMulCommClass (ScaleGrp K ℓ) K[X] (CoordRingY K ℓ A) :=
  ⟨fun g a b => by rw [scale_smul_def, scale_smul_def, map_smul]⟩

theorem isInvariant_scale {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    Algebra.IsInvariant K[X] (CoordRingY K ℓ A) (ScaleGrp K ℓ) := by
  haveI : NeZero ℓ := ⟨hℓ.out.pos.ne'⟩
  constructor
  intro b hb
  let pb := AdjoinRoot.powerBasis' (polyY_monic (K := K) (A := A) hℓ.out.pos.ne')
  have hdim : pb.dim = ℓ := natDegree_polyY
  let g : ScaleGrp K ℓ := ScaleGrp.mk hζ.toRootsOfUnity
  have hg : g.val = ζ := hζ.val_toRootsOfUnity_coe
  have e : g • b = ∑ i : Fin pb.dim, (C (ζ ^ (i : ℕ)) * pb.basis.repr b i) • pb.basis i := by
    conv_lhs => rw [← pb.basis.sum_repr b]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, PowerBasis.coe_basis, scale_smul_def]
    simp only [map_pow]
    rw [show pb.gen = AdjoinRoot.root (polyY K ℓ A) from rfl, scaleYHom_root, hg, mul_pow,
      ← map_pow, ← C_pow]
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul]
    ring
  have key : ∀ i, pb.basis.repr b i = C (ζ ^ (i : ℕ)) * pb.basis.repr b i := by
    intro i
    have := congrArg (fun z => pb.basis.repr z i) e
    simp only [hb g, Module.Basis.repr_sum_self] at this
    exact this
  have hzero : ∀ i : Fin pb.dim, (i : ℕ) ≠ 0 → pb.basis.repr b i = 0 := by
    intro i hi
    have hne : C (ζ ^ (i : ℕ)) ≠ (1 : K[X]) := by
      rw [Ne, ← C_1, C_inj]
      exact hζ.pow_ne_one_of_pos_of_lt hi (lt_of_lt_of_eq i.2 hdim)
    have h0 : (C (ζ ^ (i : ℕ)) - 1) * pb.basis.repr b i = 0 := by
      rw [sub_mul, ← key i, one_mul, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
  have hpos : 0 < pb.dim := by rw [hdim]; exact hℓ.out.pos
  refine ⟨pb.basis.repr b ⟨0, hpos⟩, ?_⟩
  conv_rhs => rw [← pb.basis.sum_repr b]
  rw [Finset.sum_eq_single ⟨0, hpos⟩ (fun i _ hi => by
      rw [hzero i (fun h => hi (Fin.ext h)), zero_smul]) (by simp)]
  rw [PowerBasis.coe_basis]
  simp [Algebra.smul_def]

theorem isGaloisGroup_scale {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    IsGaloisGroup (ScaleGrp K ℓ) K[X] (CoordRingY K ℓ A) :=
  ⟨inferInstance, inferInstance, isInvariant_scale hζ⟩

open scoped Pointwise in
/-- **The product of the `ℓ` translates of an ideal is principal.** -/
theorem prod_smul_isPrincipal [IsSmooth K ℓ A] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)
    (I : Ideal (CoordRingY K ℓ A)) :
    (∏ g : ScaleGrp K ℓ, g • I).IsPrincipal := by
  haveI := isGaloisGroup_scale (A := A) hζ
  rw [Ideal.prod_smul_eq_map_relNorm K[X] (ScaleGrp K ℓ) I]
  obtain ⟨n, hn⟩ := (Submodule.IsPrincipal.principal (Ideal.relNorm K[X] I))
  rw [hn, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨_, rfl⟩⟩


/-- The scaling commutes with the exchange of the two presentations. -/
theorem swap_comp_scaleHom (c : K) (hc : c ^ ℓ = 1) :
    (swap (K := K) (ℓ := ℓ) (A := A)).toRingHom.comp (scaleHom c hc) =
      (scaleYHom (A := A) c hc).toRingHom.comp
        (swap (K := K) (ℓ := ℓ) (A := A)).toRingHom := by
  have hx : AdjoinRoot.of (poly K ℓ A) X = CoordRing.x K ℓ A := rfl
  have hy : AdjoinRoot.root (poly K ℓ A) = CoordRing.y K ℓ A := rfl
  have hC : ∀ a : K, AdjoinRoot.of (poly K ℓ A) (C a) = algebraMap K (CoordRing K ℓ A) a := by
    intro a; simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
  have hCY : ∀ a : K, algebraMap K (CoordRingY K ℓ A) a = AdjoinRoot.of (polyY K ℓ A) (C a) := by
    intro a; simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
  · simp only [RingHom.comp_apply, scaleHom_of, aeval_C, Polynomial.algebraMap_eq,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    rw [hC, swap_algebraMap, hCY, scaleYHom_of]
  · simp only [RingHom.comp_apply, scaleHom_of, aeval_X, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul]
    rw [hC, hx, swap_algebraMap, swap_x, scaleYHom_root, hCY]
  · simp only [RingHom.comp_apply, scaleHom_root, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [hy, swap_y, scaleYHom_of]

theorem scaleHom_congr {c c' : K} (hc : c ^ ℓ = 1) (hc' : c' ^ ℓ = 1) (h : c = c') :
    scaleHom (A := A) c hc = scaleHom c' hc' := by subst h; rfl

theorem scaleHom_pow (c : K) (hc : c ^ ℓ = 1) (k : ℕ) :
    ((scaleHom (A := A) c hc)^[k]) = scaleHom (c ^ k) (by rw [← pow_mul, mul_comm, pow_mul, hc,
      one_pow]) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, pow_zero]
    rw [scaleHom_eq_id _ _ rfl]; rfl
  | succ k ih =>
    rw [Function.iterate_succ', ih, ← RingHom.coe_comp, scaleHom_comp]
    exact congrArg _ (scaleHom_congr _ _ (by ring))

theorem map_scaleHom_mem (c : K) (hc : c ^ ℓ = 1) (I : (Ideal (CoordRing K ℓ A))⁰) :
    I.val.map (scaleHom (A := A) c hc) ∈ (Ideal (CoordRing K ℓ A))⁰ :=
  mem_nonZeroDivisors_iff_ne_zero.mpr <| (Ideal.map_eq_bot_iff_of_injective
    (scaleEquiv (A := A) c hc).injective).not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.property)

/-- The class of the translate of `I` by `x ↦ c * x`. -/
noncomputable def classOf [IsSmooth K ℓ A] (c : K) (hc : c ^ ℓ = 1)
    (I : (Ideal (CoordRing K ℓ A))⁰) : J K ℓ A :=
  Additive.ofMul (ClassGroup.mk0 ⟨I.val.map (scaleHom (A := A) c hc), map_scaleHom_mem c hc I⟩)

theorem classOf_one [IsSmooth K ℓ A] (I : (Ideal (CoordRing K ℓ A))⁰) :
    classOf (A := A) 1 (one_pow ℓ) I = Additive.ofMul (ClassGroup.mk0 I) := by
  unfold classOf
  congr 2
  refine Subtype.ext ?_
  show I.val.map _ = I.val
  rw [scaleHom_eq_id _ _ rfl, Ideal.map_id]

theorem scaleEquiv_toRingHom (c : K) (hc : c ^ ℓ = 1) :
    ((scaleEquiv (A := A) c hc : CoordRing K ℓ A ≃+* CoordRing K ℓ A) :
      CoordRing K ℓ A →+* CoordRing K ℓ A) = scaleHom c hc :=
  RingHom.ext fun _ => rfl

theorem J.zeta_ofMul [IsSmooth K ℓ A] (ζ : K) (hζ : ζ ^ ℓ = 1) (x : ClassGroup (CoordRing K ℓ A)) :
    J.zeta (A := A) ζ hζ (Additive.ofMul x) =
      Additive.ofMul (ClassGroup.mulEquiv (scaleEquiv (A := A) ζ⁻¹
        (by rw [inv_pow, hζ, inv_one])) x) := rfl

theorem classOf_congr [IsSmooth K ℓ A] {c c' : K} (hc : c ^ ℓ = 1) (hc' : c' ^ ℓ = 1) (h : c = c')
    (I : (Ideal (CoordRing K ℓ A))⁰) : classOf (A := A) c hc I = classOf c' hc' I := by
  subst h; rfl

theorem zeta_classOf [IsSmooth K ℓ A] (ζ : K) (hζ : ζ ^ ℓ = 1) (c : K) (hc : c ^ ℓ = 1)
    (I : (Ideal (CoordRing K ℓ A))⁰) :
    J.zeta (A := A) ζ hζ (classOf c hc I) =
      classOf (ζ⁻¹ * c) (by rw [mul_pow, inv_pow, hζ, hc, inv_one, one_mul]) I := by
  unfold classOf
  rw [J.zeta_ofMul, ClassGroup.mulEquiv_mk0]
  refine congrArg (fun I => Additive.ofMul (ClassGroup.mk0 I)) (Subtype.ext ?_)
  simp only
  rw [← Ideal.map_coe, scaleEquiv_toRingHom, Ideal.map_map, scaleHom_comp]

theorem J.zeta_iterate_mk0 [IsSmooth K ℓ A] (ζ : K) (hζ : ζ ^ ℓ = 1) (k : ℕ)
    (I : (Ideal (CoordRing K ℓ A))⁰) :
    (J.zeta (A := A) ζ hζ)^[k] (Additive.ofMul (ClassGroup.mk0 I)) =
      classOf (ζ⁻¹ ^ k) (by rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ, inv_one, one_pow])
        I := by
  induction k with
  | zero =>
    rw [Function.iterate_zero, id_eq, ← classOf_one]
    exact classOf_congr _ _ (pow_zero _).symm I
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, zeta_classOf]
    exact classOf_congr _ _ (by ring) I

open scoped Pointwise in
/-- **`1 + ζ + … + ζ ^ (ℓ - 1) = 0` on the group** (for `ζ` a primitive `ℓ`-th root of unity
of `K`): the sum of the `ℓ` translates of a class is `0`, because the product of the `ℓ`
translates of an ideal is the extension of its norm to `K[y]`, a principal ideal domain. -/
theorem J.sum_zeta_iterate [IsSmooth K ℓ A] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) (x : J K ℓ A) :
    ∑ k ∈ Finset.range ℓ, (J.zeta (A := A) ζ hζ.pow_eq_one)^[k] x = 0 := by
  haveI : NeZero ℓ := ⟨hℓ.out.pos.ne'⟩
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (Additive.toMul x)
  have hx : x = Additive.ofMul (ClassGroup.mk0 I) := by rw [hI]; rfl
  subst hx
  simp only [J.zeta_iterate_mk0, classOf]
  rw [← ofMul_prod, ← map_prod]
  have hμ : IsPrimitiveRoot ζ⁻¹ ℓ := hζ.inv
  -- the product ideal
  set P : Ideal (CoordRing K ℓ A) := ∏ k ∈ Finset.range ℓ, I.val.map (scaleHom (A := A) (ζ⁻¹ ^ k)
    (by rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow])) with hP
  have hprin : P.IsPrincipal := by
    set I' : Ideal (CoordRingY K ℓ A) := I.val.map (swap (K := K) (ℓ := ℓ) (A := A)).toRingHom
    have h1 := prod_smul_isPrincipal (A := A) hζ I'
    have h2 : (∏ g : ScaleGrp K ℓ, g • I').map
        (swap (K := K) (ℓ := ℓ) (A := A)).symm.toRingHom = P := by
      rw [← Ideal.mapHom_apply, map_prod]
      simp only [Ideal.mapHom_apply]
      symm
      refine Finset.prod_bij (fun k _ => ScaleGrp.mk (hμ.toRootsOfUnity ^ k)) (by simp)
        (fun a ha b hb hab => ?_) (fun g _ => ?_) (fun k hk => ?_)
      · have := congrArg ScaleGrp.val hab
        simp only [ScaleGrp.val_mk, Units.val_pow_eq_pow_val, Subgroup.coe_pow,
          hμ.val_toRootsOfUnity_coe] at this
        exact hμ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) this
      · obtain ⟨i, hi, hgi⟩ := hμ.eq_pow_of_pow_eq_one (rou_pow g)
        refine ⟨i, Finset.mem_range.mpr hi, ScaleGrp.ext ?_⟩
        simp only [ScaleGrp.val_mk, Units.val_pow_eq_pow_val, Subgroup.coe_pow,
          hμ.val_toRootsOfUnity_coe, hgi]
      · rw [Ideal.pointwise_smul_def, Ideal.map_map, Ideal.map_map]
        congr 1
        have hc := swap_comp_scaleHom (A := A) (ζ⁻¹ ^ k)
          (by rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow])
        refine RingHom.ext fun z => ?_
        have := congrArg (fun f => (swap (K := K) (ℓ := ℓ) (A := A)).symm (f z)) hc
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          RingEquiv.symm_apply_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at this ⊢
        rw [this]
        have hv : (ScaleGrp.mk (hμ.toRootsOfUnity ^ k)).val = ζ⁻¹ ^ k := by
          simp [hμ.val_toRootsOfUnity_coe]
        show _ = (swap (K := K) (ℓ := ℓ) (A := A)).symm
          (scaleYHom (ScaleGrp.mk (hμ.toRootsOfUnity ^ k)).val (rou_pow _) (swap z))
        rw [scaleYHom_congr (rou_pow _) (by rw [← hv]; exact rou_pow _) hv]
    rw [← h2]
    obtain ⟨a, ha⟩ := h1
    rw [ha, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have hmem : P ∈ (Ideal (CoordRing K ℓ A))⁰ := by
    exact prod_mem fun k _ => map_scaleHom_mem _ _ I
  have hk : ∀ k : ℕ, (ζ⁻¹ ^ k) ^ ℓ = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow]
  have he : (∏ k ∈ Finset.range ℓ, (⟨I.val.map (scaleHom (A := A) (ζ⁻¹ ^ k) (hk k)),
      map_scaleHom_mem _ (hk k) I⟩ :
      (Ideal (CoordRing K ℓ A))⁰)) = ⟨P, hmem⟩ := by
    refine Subtype.ext ?_
    rw [Submonoid.coe_finsetProd]
  rw [he]
  show Additive.ofMul (ClassGroup.mk0 ⟨P, hmem⟩) = Additive.ofMul 1
  rw [(ClassGroup.mk0_eq_one_iff hmem).mpr hprin]

end NormRel


section Compl

variable (r : ℕ) [hr : Fact r.Prime]

/-- The ideal `(r)` of `ℤ`. -/
abbrev Ir : Ideal ℤ := Ideal.span {(r : ℤ)}

theorem Ir_pow (n : ℕ) : Ideal.span {(((r ^ n : ℕ) : ℤ))} = Ir r ^ n := by
  rw [Ideal.span_singleton_pow]; push_cast; rfl

/-- `ℤ / (r ^ n)` as a quotient of `ℤ`. -/
noncomputable def zmodToQuot (n : ℕ) : ZMod (r ^ n) →+* ℤ ⧸ Ir r ^ n :=
  (Ideal.quotEquivOfEq (Ir_pow r n)).toRingHom.comp
    (Int.quotientSpanNatEquivZMod (r ^ n)).symm.toRingHom

/-- `ℤ_r → ℤ / (r ^ n)`. -/
noncomputable def toQuotPow (n : ℕ) : ℤ_[r] →+* ℤ ⧸ Ir r ^ n :=
  (zmodToQuot r n).comp (PadicInt.toZModPow n)

/-- **`ℤ_r` maps to the `r`-adic completion of `ℤ`.** -/
noncomputable def padicToCompl : ℤ_[r] →+* AdicCompletion (Ir r) ℤ :=
  AdicCompletion.liftRingHom (Ir r) (toQuotPow r) (fun {m n} hle => by
    have key : (Ideal.Quotient.factorPow (Ir r) hle).comp (zmodToQuot r n) =
        (zmodToQuot r m).comp (ZMod.castHom (pow_dvd_pow r hle) _) := Subsingleton.elim _ _
    unfold toQuotPow
    rw [← PadicInt.zmod_cast_comp_toZModPow m n hle, ← RingHom.comp_assoc, ← RingHom.comp_assoc,
      key])



variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- Multiplication by an element of `ℤ_r` on the completion. -/
noncomputable def scalZ : ℤ_[r] →+* AddMonoid.End (Compl r M) :=
  (Module.toAddMonoidEnd (AdicCompletion (Ir r) ℤ) (Compl r M)).comp (padicToCompl r)

theorem Compl.map_comp' (f : M →+ N) (g : N →+ P) :
    Compl.map r (g.comp f) = (Compl.map r g).comp (Compl.map r f) := by
  have h : (g.comp f).toIntLinearMap = g.toIntLinearMap ∘ₗ f.toIntLinearMap :=
    LinearMap.ext fun _ => rfl
  unfold Compl.map
  rw [h, ← AdicCompletion.map_comp]
  rfl

theorem Compl.map_id' : Compl.map r (AddMonoidHom.id M) = AddMonoidHom.id _ := by
  have h : (AddMonoidHom.id M).toIntLinearMap = LinearMap.id := LinearMap.ext fun _ => rfl
  unfold Compl.map
  rw [h, AdicCompletion.map_id]
  rfl

/-- `Compl.map` as an additive map in its argument. -/
noncomputable def complMapHom : (M →+ N) →+ (Compl r M →+ Compl r N) where
  toFun f := Compl.map r f
  map_zero' := by
    have h : (0 : M →+ N).toIntLinearMap = 0 := LinearMap.ext fun _ => rfl
    unfold Compl.map
    rw [h, AdicCompletion.map_zero]
    rfl
  map_add' f g := by
    have h : (f + g).toIntLinearMap = f.toIntLinearMap + g.toIntLinearMap :=
      LinearMap.ext fun _ => rfl
    unfold Compl.map
    rw [h, map_add]
    rfl

theorem Compl.map_scalZ (f : M →+ N) (a : ℤ_[r]) (x : Compl r M) :
    Compl.map r f (scalZ r a x) = scalZ r a (Compl.map r f x) :=
  LinearMap.map_smul (AdicCompletion.map (Ir r) f.toIntLinearMap) _ _

theorem Compl.map_pow (T : AddMonoid.End M) (k : ℕ) :
    (show AddMonoid.End (Compl r M) from Compl.map r T) ^ k = Compl.map r (T ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact (Compl.map_id' r).symm
  | succ k ih => rw [pow_succ, pow_succ, ih]; exact (Compl.map_comp' r _ _).symm

/-- `p ↦ p(T)` on the completion, with `ℤ_r` acting by scalars. -/
noncomputable def psiE (T : AddMonoid.End M) : ℤ_[r][X] →+* AddMonoid.End (Compl r M) :=
  eval₂RingHom' (scalZ r) (Compl.map r T) (fun a => AddMonoidHom.ext fun x =>
    (Compl.map_scalZ r T a x).symm)

theorem psiE_C (T : AddMonoid.End M) (a : ℤ_[r]) : psiE r T (C a) = scalZ r a := eval₂_C _ _

theorem psiE_X (T : AddMonoid.End M) : psiE r T X = Compl.map r T := eval₂_X _ _

theorem psiE_cyclotomic (T : AddMonoid.End M) (hT : ∑ k ∈ Finset.range r, T ^ k = 0) :
    psiE r T (cyclotomic r ℤ_[r]) = 0 := by
  rw [cyclotomic_prime, map_sum]
  have e : ∀ k, psiE r T (X ^ k) = Compl.map r (T ^ k) := fun k => by
    rw [map_pow, psiE_X]; exact Compl.map_pow r T k
  simp only [e]
  have h2 : ∑ x ∈ Finset.range r, Compl.map r (T ^ x) =
      complMapHom r (M := M) (N := M) (∑ x ∈ Finset.range r, T ^ x) :=
    (map_sum (complMapHom r (M := M) (N := M)) (fun k => T ^ k) _).symm
  refine h2.trans ?_
  exact (congrArg (complMapHom r (M := M) (N := M)) hT).trans (map_zero _)

/-- **The action of `O = ℤ_r[ζ]` on the completion**, `ζ` acting as the completion of `T`; it
needs `1 + T + … + T ^ (r - 1) = 0`. -/
noncomputable def rhoO (T : AddMonoid.End M) (hT : ∑ k ∈ Finset.range r, T ^ k = 0) :
    OR r →+* AddMonoid.End (Compl r M) :=
  Ideal.Quotient.lift _ (psiE r T) (fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, psiE_cyclotomic r T hT, zero_mul])

theorem rhoO_mk (T : AddMonoid.End M) (hT : ∑ k ∈ Finset.range r, T ^ k = 0) (p : ℤ_[r][X]) :
    rhoO r T hT (AdjoinRoot.mk _ p) = psiE r T p := Ideal.Quotient.lift_mk _ _ _

theorem rhoO_root (T : AddMonoid.End M) (hT : ∑ k ∈ Finset.range r, T ^ k = 0) :
    rhoO r T hT (AdjoinRoot.root _) = Compl.map r T := by
  rw [← AdjoinRoot.mk_X, rhoO_mk, psiE_X]

theorem rhoO_of (T : AddMonoid.End M) (hT : ∑ k ∈ Finset.range r, T ^ k = 0) (a : ℤ_[r]) :
    rhoO r T hT (AdjoinRoot.of _ a) = scalZ r a := by
  rw [← AdjoinRoot.mk_C, rhoO_mk, psiE_C]

/-- A map that commutes with the constants and with `X` commutes with every polynomial. -/
theorem comm_of_gen {E F : Type} [AddCommGroup E] [AddCommGroup F] (G : E →+ F)
    (ψ : ℤ_[r][X] →+* AddMonoid.End E) (χ : ℤ_[r][X] →+* AddMonoid.End F)
    (hC : ∀ a x, G (ψ (C a) x) = χ (C a) (G x)) (hX : ∀ x, G (ψ X x) = χ X (G x))
    (p : ℤ_[r][X]) (x : E) : G (ψ p x) = χ p (G x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => exact hC a x
  | add p q hp hq =>
    rw [map_add, map_add]
    show G (ψ p x + ψ q x) = χ p (G x) + χ q (G x)
    rw [map_add, hp, hq]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, ψ.map_mul (C a * X ^ n) X, χ.map_mul (C a * X ^ n) X]
    show G (ψ (C a * X ^ n) (ψ X x)) = χ (C a * X ^ n) (χ X (G x))
    rw [h, hX]

end Compl


section JMap

variable {K K' K'' : Type} [Field K] [Field K'] [Field K''] {ℓ : ℕ} [Fact (Odd ℓ)]

/-- `J.map f` with the constant of the target curve rewritten along `h : f a = a'`. -/
noncomputable def JmapEq (f : K →+* K') (a : K) (a' : K') (h : f a = a') :
    J K ℓ a →+ J K' ℓ a' :=
  h ▸ (J.map f : J K ℓ a →+ J K' ℓ (f a))

theorem JmapInt_eq (A : ℤ) (f : K →+* K') :
    JmapInt ℓ A f = JmapEq f (A : K) (A : K') (map_intCast f A) := rfl

theorem JmapEq_congr {f f' : K →+* K'} (hf : f = f') (a : K) (a' : K') (h : f a = a')
    (h' : f' a = a') : JmapEq (ℓ := ℓ) f a a' h = JmapEq f' a a' h' := by subst hf; rfl

theorem classGroup_map_congr {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    {φ ψ : R →+* S} (h : φ = ψ) (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    ClassGroup.map φ hφ = ClassGroup.map ψ hψ := by subst h; rfl

theorem coordMap_comp_scaleHom (f : K →+* K') {a : K} (c : K) (hc : c ^ ℓ = 1) :
    (CoordRing.map (ℓ := ℓ) (A := a) f).comp (scaleHom c hc) =
      (scaleHom (f c) (by rw [← map_pow, hc, map_one])).comp (CoordRing.map f) := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun b => ?_) ?_) ?_
  · simp
  · simp
  · simp

theorem coordMap_comp (f : K →+* K') (g : K' →+* K'') {a : K} :
    (CoordRing.map (ℓ := ℓ) (A := f a) g).comp (CoordRing.map (ℓ := ℓ) (A := a) f) =
      CoordRing.map (g.comp f) := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun b => ?_) ?_) ?_
  · simp
  · simp
  · simp

theorem J.map_apply' (f : K →+* K') {a : K} (x : J K ℓ a) :
    J.map f x = Additive.ofMul (ClassGroup.map (CoordRing.map f) (CoordRing.map_injective f)
      (Additive.toMul x)) := rfl

theorem scaleHom_injective {a : K} (c : K) (hc : c ^ ℓ = 1) :
    Function.Injective (scaleHom (A := a) c hc) :=
  fun _ _ h => (scaleEquiv (A := a) c hc).injective h

theorem J.zeta_apply' {a : K} (ζ : K) (hζ : ζ ^ ℓ = 1) (x : J K ℓ a) :
    J.zeta ζ hζ x = Additive.ofMul (ClassGroup.map
      (scaleHom (A := a) ζ⁻¹ (by rw [inv_pow, hζ, inv_one]))
      (scaleHom_injective _ _)
      (Additive.toMul x)) := rfl

theorem Jmap_zeta (f : K →+* K') {a : K} (ζ : K) (hζ : ζ ^ ℓ = 1) (x : J K ℓ a) :
    J.map f (J.zeta ζ hζ x) = J.zeta (f ζ) (by rw [← map_pow, hζ, map_one]) (J.map f x) := by
  rw [J.zeta_apply', J.map_apply', J.map_apply', J.zeta_apply', toMul_ofMul, toMul_ofMul,
    ClassGroup.map_map, ClassGroup.map_map]
  congr 1
  refine congrArg (fun φ : ClassGroup (CoordRing K ℓ a) →* ClassGroup (CoordRing K' ℓ (f a)) =>
    φ (Additive.toMul x)) (classGroup_map_congr ?_ _ _)
  rw [coordMap_comp_scaleHom]
  congr 1
  exact scaleHom_congr _ _ (map_inv₀ f ζ)

theorem JmapEq_zeta (f : K →+* K') (a : K) (a' : K') (h : f a = a') (ζ : K) (hζ : ζ ^ ℓ = 1)
    (x : J K ℓ a) :
    JmapEq f a a' h (J.zeta ζ hζ x) =
      J.zeta (f ζ) (by rw [← map_pow, hζ, map_one]) (JmapEq f a a' h x) := by
  subst h; exact Jmap_zeta f ζ hζ x

theorem Jmap_comp (f : K →+* K') (g : K' →+* K'') {a : K} (x : J K ℓ a) :
    J.map g (J.map f x) = J.map (g.comp f) x := by
  rw [J.map_apply', J.map_apply', J.map_apply', toMul_ofMul, ClassGroup.map_map]
  congr 1
  exact congrArg (fun φ => φ (Additive.toMul x)) (classGroup_map_congr (coordMap_comp f g) _ _)

theorem JmapEq_comp (f : K →+* K') (g : K' →+* K'') (a : K) (a' : K') (a'' : K'')
    (h1 : f a = a') (h2 : g a' = a'') (x : J K ℓ a) :
    JmapEq g a' a'' h2 (JmapEq f a a' h1 x) =
      JmapEq (g.comp f) a a'' (by rw [RingHom.comp_apply, h1, h2]) x := by
  subst h1; subst h2; exact Jmap_comp f g x

theorem JmapEq_ofPoint (f : K →+* K') (a : K) (a' : K') (h : f a = a') [IsSmooth K ℓ a]
    [IsSmooth K' ℓ a'] (x y : K) :
    JmapEq f a a' h (ofPoint (ℓ := ℓ) (A := a) x y) = ofPoint (f x) (f y) := by
  subst h; exact J.map_ofPoint f x y

theorem J.zeta_congr {a : K} {ζ ζ' : K} (hζ : ζ ^ ℓ = 1) (hζ' : ζ' ^ ℓ = 1) (h : ζ = ζ') :
    J.zeta (A := a) ζ hζ = J.zeta ζ' hζ' := by subst h; rfl

theorem J.zeta_zeta {a : K} (ζ ζ' : K) (hζ : ζ ^ ℓ = 1) (hζ' : ζ' ^ ℓ = 1) (x : J K ℓ a) :
    J.zeta ζ hζ (J.zeta ζ' hζ' x) = J.zeta (ζ * ζ') (by rw [mul_pow, hζ, hζ', one_mul]) x := by
  rw [J.zeta_apply', J.zeta_apply', J.zeta_apply', toMul_ofMul, ClassGroup.map_map]
  congr 1
  refine congrArg (fun φ : ClassGroup (CoordRing K ℓ a) →* ClassGroup (CoordRing K ℓ a) =>
    φ (Additive.toMul x)) (classGroup_map_congr ?_ _ _)
  rw [scaleHom_comp]
  exact scaleHom_congr _ _ (by rw [mul_inv])

theorem J.zeta_one {a : K} (x : J K ℓ a) : J.zeta (1 : K) (one_pow ℓ) x = x := by
  rw [J.zeta_apply', classGroup_map_congr (ψ := RingHom.id _) (scaleHom_eq_id _ _ inv_one) _ Function.injective_id, ClassGroup.map_id]
  rfl

theorem J.zeta_iterate {a : K} (ζ : K) (hζ : ζ ^ ℓ = 1) (k : ℕ) (x : J K ℓ a) :
    (J.zeta ζ hζ)^[k] x = J.zeta (ζ ^ k) (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) x := by
  induction k with
  | zero =>
    rw [Function.iterate_zero, id_eq, J.zeta_congr _ (one_pow ℓ) (pow_zero ζ), J.zeta_one]
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, J.zeta_zeta,
      J.zeta_congr _ (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow])
        (show ζ * ζ ^ k = ζ ^ (k + 1) by ring)]

/-- `J.zeta` as an endomorphism. -/
noncomputable def zetaEnd {a : K} (ζ : K) (hζ : ζ ^ ℓ = 1) : AddMonoid.End (J K ℓ a) :=
  (J.zeta ζ hζ).toAddMonoidHom

theorem zetaEnd_pow_apply {a : K} (ζ : K) (hζ : ζ ^ ℓ = 1) (k : ℕ) (x : J K ℓ a) :
    (zetaEnd ζ hζ ^ k) x = J.zeta (ζ ^ k) (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) x := by
  rw [AddMonoid.End.coe_pow]
  exact J.zeta_iterate ζ hζ k x

theorem sum_zetaEnd [IsSmooth K ℓ a] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    ∑ k ∈ Finset.range ℓ, zetaEnd (a := a) ζ hζ.pow_eq_one ^ k = 0 := by
  refine AddMonoidHom.ext fun x => ?_
  show (∑ k ∈ Finset.range ℓ, (show J K ℓ a →+ J K ℓ a from zetaEnd ζ hζ.pow_eq_one ^ k)) x = 0
  rw [AddMonoidHom.finsetSum_apply]
  simp only [AddMonoid.End.coe_pow]
  exact J.sum_zeta_iterate hζ x

end JMap

section Instance

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- The class of `ζ` acting on `J(K)`. -/
noncomputable abbrev TK (A : ℤ) : AddMonoid.End (J (Kg r) r (A : Kg r)) :=
  zetaEnd (zetaK r) (zetaK_prim r).pow_eq_one

/-- The class of `ζ` acting on `J(K_λ)`. -/
noncomputable abbrev TL (A : ℤ) : AddMonoid.End (J (Kl r) r (A : Kl r)) :=
  zetaEnd (zetaL r) (zetaL_prim r).pow_eq_one

theorem sum_TK {A : ℤ} (hA0 : A ≠ 0) : ∑ k ∈ Finset.range r, TK r A ^ k = 0 :=
  haveI := isSmooth_intCast (Kg r) (NeZero.ne r) hA0
  sum_zetaEnd (zetaK_prim r)

theorem sum_TL {A : ℤ} (hA0 : A ≠ 0) : ∑ k ∈ Finset.range r, TL r A ^ k = 0 :=
  haveI := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  sum_zetaEnd (zetaL_prim r)

/-- The map `J(K) → J(K)` of `σ`. -/
noncomputable abbrev gK (A : ℤ) (σ : (ZMod r)ˣ) : J (Kg r) r (A : Kg r) →+ J (Kg r) r (A : Kg r) :=
  JmapInt r A (autK r σ : Kg r →+* Kg r)

/-- The map `J(K_λ) → J(K_λ)` of `σ`. -/
noncomputable abbrev gL (A : ℤ) (σ : (ZMod r)ˣ) : J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r) :=
  JmapInt r A ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r)

/-- The map `J(K) → J(K_λ)`. -/
noncomputable abbrev gι (A : ℤ) : J (Kg r) r (A : Kg r) →+ J (Kl r) r (A : Kl r) :=
  JmapInt r A (embKL r)

theorem gι_TK (A : ℤ) (x : J (Kg r) r (A : Kg r)) : gι r A (TK r A x) = TL r A (gι r A x) := by
  show JmapEq _ _ _ _ (J.zeta _ _ x) = J.zeta _ _ (JmapEq _ _ _ _ x)
  rw [JmapEq_zeta, J.zeta_congr _ _ (embKL_zeta r)]

theorem gK_TK (A : ℤ) (σ : (ZMod r)ˣ) (x : J (Kg r) r (A : Kg r)) :
    gK r A σ (TK r A x) = (TK r A ^ (σ : ZMod r).val) (gK r A σ x) := by
  show JmapEq _ _ _ _ (J.zeta _ _ x) = _
  rw [JmapEq_zeta, zetaEnd_pow_apply]
  have h : ((autK r σ : Kg r ≃ₐ[ℚ] Kg r) : Kg r →+* Kg r) (zetaK r) =
    zetaK r ^ (σ : ZMod r).val := autK_zeta r σ
  rw [J.zeta_congr _ _ h]
  rfl

theorem gL_TL (A : ℤ) (σ : (ZMod r)ˣ) (x : J (Kl r) r (A : Kl r)) :
    gL r A σ (TL r A x) = (TL r A ^ (σ : ZMod r).val) (gL r A σ x) := by
  show JmapEq _ _ _ _ (J.zeta _ _ x) = _
  rw [JmapEq_zeta, zetaEnd_pow_apply]
  have h : (((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r)) (zetaL r) =
    zetaL r ^ (σ : ZMod r).val := autL_zeta r σ
  rw [J.zeta_congr _ _ h]
  rfl

theorem gι_gK (A : ℤ) (σ : (ZMod r)ˣ) (x : J (Kg r) r (A : Kg r)) :
    gι r A (gK r A σ x) = gL r A σ (gι r A x) := by
  simp only [gι, gK, gL, JmapInt_eq]
  rw [JmapEq_comp, JmapEq_comp]
  exact congrArg (fun φ : J (Kg r) r (A : Kg r) →+ J (Kl r) r (A : Kl r) => φ x)
    (JmapEq_congr (embKL_comp_autK r σ) _ _ _ _)

theorem gK_ofPoint (A : ℤ) [IsSmooth (Kg r) r (A : Kg r)] (σ : (ZMod r)ˣ) (x y : ℚ) :
    gK r A σ (ofPoint (ℓ := r) (A := (A : Kg r)) (x : Kg r) (y : Kg r)) =
      ofPoint (ℓ := r) (A := (A : Kg r)) (x : Kg r) (y : Kg r) := by
  simp only [gK, JmapInt_eq]
  rw [JmapEq_ofPoint, map_ratCast, map_ratCast]

/-- A map of groups that commutes with the endomorphisms commutes with the `O`-actions on the
completions. -/
theorem complMap_rhoO {M N : Type} [AddCommGroup M] [AddCommGroup N] (T : AddMonoid.End M)
    (T' : AddMonoid.End N) (hT : ∑ k ∈ Finset.range r, T ^ k = 0)
    (hT' : ∑ k ∈ Finset.range r, T' ^ k = 0) (g : M →+ N) (hg : ∀ x, g (T x) = T' (g x))
    (c : OR r) (x : Compl r M) :
    Compl.map r g (rhoO r T hT c x) = rhoO r T' hT' c (Compl.map r g x) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
  rw [rhoO_mk, rhoO_mk]
  refine comm_of_gen r (Compl.map r g) (psiE r T) (psiE r T') (fun a y => ?_) (fun y => ?_) p x
  · rw [psiE_C, psiE_C]; exact Compl.map_scalZ r g a y
  · rw [psiE_X, psiE_X]
    have h : g.comp T = T'.comp g := AddMonoidHom.ext hg
    exact congrArg (fun φ : Compl r M →+ Compl r N => φ y) ((Compl.map_comp' r T g).symm.trans
      ((congrArg (Compl.map r) h).trans (Compl.map_comp' r g T')))

/-- The same for a map that turns `T` into `T ^ k`, against the automorphism `ζ ↦ ζ ^ σ` of `O`. -/
theorem complMap_rhoO_sO (h3 : 3 ≤ r) {M : Type} [AddCommGroup M] (T : AddMonoid.End M)
    (hT : ∑ k ∈ Finset.range r, T ^ k = 0) (σ : (ZMod r)ˣ) (g : M →+ M)
    (hg : ∀ x, g (T x) = (T ^ (σ : ZMod r).val) (g x)) (c : OR r) (x : Compl r M) :
    Compl.map r g (rhoO r T hT c x) = rhoO r T hT (sOR r h3 σ c) (Compl.map r g x) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
  rw [rhoO_mk]
  change _ = ((rhoO r T hT).comp ((sOR r h3 σ).comp (AdjoinRoot.mk _))) p _
  refine comm_of_gen r (Compl.map r g) (psiE r T) _ (fun a y => ?_) (fun y => ?_) p x
  · simp only [RingHom.comp_apply, AdjoinRoot.mk_C, sOR_of, rhoO_of, psiE_C]
    exact Compl.map_scalZ r g a y
  · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, psiE_X]
    change _ = rhoO r T hT (sOR r h3 σ (zetaO r)) _
    rw [sOR_zeta, map_pow, zetaO, rhoO_root, Compl.map_pow]
    have h : g.comp T = (T ^ (σ : ZMod r).val).comp g := AddMonoidHom.ext hg
    exact congrArg (fun φ : Compl r M →+ Compl r M => φ y) ((Compl.map_comp' r T g).symm.trans
      ((congrArg (Compl.map r) h).trans (Compl.map_comp' r g _)))

/-- The `O`-module structure on the completion of `J(K)`. -/
noncomputable abbrev modK (A : ℤ) (hA0 : A ≠ 0) : Module (OR r) (Compl r (J (Kg r) r (A : Kg r))) :=
  Module.compHom _ (rhoO r (TK r A) (sum_TK r hA0))

/-- The `O`-module structure on the completion of `J(K_λ)`. -/
noncomputable abbrev modL (A : ℤ) (hA0 : A ≠ 0) : Module (OR r) (Compl r (J (Kl r) r (A : Kl r))) :=
  Module.compHom _ (rhoO r (TL r A) (sum_TL r hA0))

/-- The localisation map of completions, `O`-linear. -/
noncomputable def iotaLin (A : ℤ) (hA0 : A ≠ 0) :
    letI := modK r A hA0; letI := modL r A hA0
    Compl r (J (Kg r) r (A : Kg r)) →ₗ[OR r] Compl r (J (Kl r) r (A : Kl r)) :=
  letI := modK r A hA0; letI := modL r A hA0
  { toFun := Compl.map r (gι r A)
    map_add' := map_add _
    map_smul' := fun c x => complMap_rhoO r _ _ (sum_TK r hA0) (sum_TL r hA0) _ (gι_TK r A) c x }

/-- **The instance**: `O = ℤ_r[ζ]`, `JK`, `JL` the `r`-adic completions of the class groups of
`y ^ 2 = x ^ r + A` over `ℚ(ζ_r)` and `ℚ_r(ζ_r)`, and the logarithm `0`. -/
noncomputable def theSetting (h3 : 3 ≤ r) (A : ℤ) (hA0 : A ≠ 0) : Setting r A :=
  haveI := isSmooth_intCast (Kg r) (NeZero.ne r) hA0
  { O := OR r
    commRing := inferInstance
    lam := lamO r
    v := vO r h3
    natCast_eq := natCast_eq_vO r h3
    G := (ZMod r)ˣ
    sO := sOR r h3
    u := uO r h3
    sO_lam := sOR_lam r h3
    JK := Compl r (J (Kg r) r (A : Kg r))
    addCommGroupK := inferInstance
    moduleK := modK r A hA0
    JL := Compl r (J (Kl r) r (A : Kl r))
    addCommGroupL := inferInstance
    moduleL := modL r A hA0
    ι := iotaLin r A hA0
    sK := fun σ => Compl.map r (gK r A σ)
    sK_smul := fun σ c x => complMap_rhoO_sO r h3 _ (sum_TK r hA0) σ _ (gK_TK r A σ) c x
    sL := fun σ => Compl.map r (gL r A σ)
    ι_sK := fun σ x => by
      show Compl.map r (gι r A) (Compl.map r (gK r A σ) x) =
        Compl.map r (gL r A σ) (Compl.map r (gι r A) x)
      rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Compl.map_comp',
        ← Compl.map_comp']
      exact congrArg (fun φ => Compl.map r φ x) (AddMonoidHom.ext (gι_gK r A σ))
    cls := fun x y => Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kg r)) (x : Kg r) (y : Kg r))
    cls_fixed := fun x y σ => (AdicCompletion.map_of _ _ _).trans
      (congrArg _ (gK_ofPoint r A σ x y))
    logZ := fun _ _ => 0
    logZ_add := fun _ _ _ _ _ => (add_zero 0).symm
    logZ_natCast_smul := fun _ _ _ _ => (mul_zero _).symm }

/-- **The anchor of the instance.** -/
noncomputable def theAnchor (h3 : 3 ≤ r) (A : ℤ) (hA0 : A ≠ 0) : (theSetting r h3 A hA0).Anchor where
  algZ := AdjoinRoot.of _
  ζ := zetaO r
  ζ_prim := zetaO_prim r h3
  lam_eq := rfl
  O_gen := fun x => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨p, AdjoinRoot.aeval_eq p⟩
  O_dom := inferInstanceAs (IsDomain (OR r))
  gal := Equiv.refl _
  sO_ζ := fun σ => sOR_zeta r h3 σ
  sO_algZ := fun σ c => sOR_of r h3 σ c
  ζK := zetaK r
  ζK_prim := zetaK_prim r
  ζL := zetaL r
  ζL_prim := zetaL_prim r
  emb := embKL r
  emb_ζ := embKL_zeta r
  eK := AddEquiv.refl _
  eK_ζ := fun x =>
    congrArg (fun φ : AddMonoid.End (Compl r (J (Kg r) r (A : Kg r))) => φ x)
      (rhoO_root r _ (sum_TK r hA0))
  eK_sK := fun σ f hf x => by
    have : f = (autK r σ : Kg r →+* Kg r) := ringHom_ext_Kg r (hf.trans (autK_zeta r σ).symm)
    subst this
    rfl
  eK_cls := fun _ _ => rfl
  eL := AddEquiv.refl _
  eL_ζ := fun x =>
    congrArg (fun φ : AddMonoid.End (Compl r (J (Kl r) r (A : Kl r))) => φ x)
      (rhoO_root r _ (sum_TL r hA0))
  eL_sL := fun σ f hf x => by
    have : f = (autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) := algHom_ext_Kl r (hf.trans (autL_zeta r σ).symm)
    subst this
    rfl
  eL_ι := fun _ => rfl

/-- **D01a.** An anchored `Setting` exists. -/
theorem D01a_modules (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) :
    ∃ S : Setting r A, Nonempty S.Anchor :=
  ⟨theSetting r (by omega) A hA0, ⟨theAnchor r (by omega) A hA0⟩⟩

end Instance


end GenFermat.Bridge

end
