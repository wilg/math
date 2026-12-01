/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBernoulliH5
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic

/-!
# The missing objects KN-D1 and KN-D2

Every proof here is complete; statements not independently reviewed.

* **KN-D1** (`gaussFive`, `sqrtArInCyclo`, `embFg`, `autFg`, `KN_D1`):
  - `gaussFive ζ₅ = ζ₅ - ζ₅ ^ 2 - ζ₅ ^ 3 + ζ₅ ^ 4`: the quadratic Gauss sum modulo `5`, satisfying
    `gaussFive ζ₅ ^ 2 = 5` whenever `ζ₅ ^ 4 + ζ₅ ^ 3 + ζ₅ ^ 2 + ζ₅ + 1 = 0`.
  - `sqrtArInCyclo r ξ = 2 ^ (r - 1) * 5 ^ ((r - 1) / 2) * gaussFive (ξ ^ r)`: the explicit square
    root of `A_r` inside any `(5 r)`-th cyclotomic extension with primitive root `ξ`, on which
    `σ_a : ξ ↦ ξ ^ a` acts by `χ₅(a)`.
  - `embFg`: the ring embedding `ℚ(ζ_r, √A_r) →+* M` sending `ζ_r ↦ ξ ^ 5` and
    `√A_r ↦ sqrtArInCyclo r ξ`.
  - `autFg`: the Galois automorphisms `(ZMod (5 * r))ˣ → (Fg r (Ar r) ≃+* Fg r (Ar r))` satisfying
    `KN_D1_hρ`, `KN_D1_hρζ`, and `KN_D1_hρs`, matching the binders of
    `not_clNonzeroStd_of_mazurWiles` and `not_clNonzeroStd_neg_one_of_mazurWiles` word for word.
* **KN-D2** (`teichmullerUnits`, `chi5CharZ`, `chi5Omega`, `KN_D2`, `KN_D2_neg_one`):
  - `teichmullerUnits r : (ZMod r)ˣ →* ℤ_[r]ˣ`: the Teichmüller character lifting each unit modulo
    `r` to its unique `(r - 1)`-st root of unity in `ℤ_[r]ˣ` (built from Mathlib's
    `WittVector.teichmuller` and `WittVector.toPadicInt`).
  - `chi5Omega r ν : DirichletCharacter ℤ_[r] (5 * r)`: the character `χ₅ ω ^ ν`, proved primitive
    whenever `(r - 1) ∤ ν` (`KN_D2_hprim`), odd for odd `ν` (`KN_D2_hodd`), constant on the fibres
    of `ρ` (`KN_D2_hfac`), congruent modulo `r` to `χ₅(a) (a mod r) ^ ν` (`KN_D2_hχ`), and not
    congruent to `a ↦ a` (`KN_D2_hω`).
* **Corollaries for G11 and G12**:
  - `not_clNonzeroStd_neg_one_of_known` and `G11_of_mazurWiles`: all data hypotheses of
    `not_clNonzeroStd_neg_one_of_mazurWiles` discharged, giving the skeleton's `G11` from
    `Known.MazurWilesUnit` alone.
  - `not_clNonzeroStd_odd_of_mazurWiles`: under `BernoulliTest r` and `H5Reduced r n` for even
    `2 ≤ n ≤ r - 1`, `¬ClNonzeroStd r (Ar r) ν` holds for every odd `ν` (the odd branch `hodd` of
    `G12_of_parts`).
-/

@[expose] public section

open Polynomial GenFermat.OddHyperelliptic NumberField GenFermat.FiveFive

namespace GenFermat.Bridge

/-! ## 1. KN-D1: the Gauss sum for `√5`, the embedding `ι`, and the automorphisms `ρ` -/

section KND1

/-- The quadratic Gauss sum modulo `5`: `𝔤(ζ₅) = ζ₅ - ζ₅ ^ 2 - ζ₅ ^ 3 + ζ₅ ^ 4`. -/
def gaussFive {R : Type*} [CommRing R] (ζ₅ : R) : R :=
  ζ₅ - ζ₅ ^ 2 - ζ₅ ^ 3 + ζ₅ ^ 4

/-- Over any commutative ring, if `ζ₅ ^ 4 + ζ₅ ^ 3 + ζ₅ ^ 2 + ζ₅ + 1 = 0`, then
`gaussFive ζ₅ ^ 2 = 5`. -/
theorem gaussFive_sq_of_cyclotomic {R : Type*} [CommRing R] {ζ₅ : R}
    (hcyc : ζ₅ ^ 4 + ζ₅ ^ 3 + ζ₅ ^ 2 + ζ₅ + 1 = 0) :
    gaussFive ζ₅ ^ 2 = 5 := by
  unfold gaussFive
  linear_combination (ζ₅ ^ 4 - 3 * ζ₅ ^ 3 + ζ₅ ^ 2 + 5 * ζ₅ - 5) * hcyc

/-- Over any integral domain, a primitive fifth root of unity `ζ₅` satisfies
`gaussFive ζ₅ ^ 2 = 5`. -/
theorem gaussFive_sq {R : Type*} [CommRing R] [IsDomain R] {ζ₅ : R}
    (hζ₅ : IsPrimitiveRoot ζ₅ 5) :
    gaussFive ζ₅ ^ 2 = 5 := by
  apply gaussFive_sq_of_cyclotomic
  have h1 : (ζ₅ - 1) * (ζ₅ ^ 4 + ζ₅ ^ 3 + ζ₅ ^ 2 + ζ₅ + 1) = 0 := by
    linear_combination hζ₅.pow_eq_one
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (hζ₅.ne_one (by norm_num)))

/-- Galois action on `gaussFive ζ₅`: raising `ζ₅` (with `ζ₅ ^ 5 = 1`) to a power `n` not divisible
by `5` multiplies `gaussFive ζ₅` by `χ₅(n)`. -/
theorem gaussFive_pow {R : Type*} [CommRing R] {ζ₅ : R} (hp5 : ζ₅ ^ 5 = 1) {n : ℕ}
    (hn : n % 5 ≠ 0) :
    gaussFive (ζ₅ ^ n) = (chi5 n : R) * gaussFive ζ₅ := by
  have hpow : ζ₅ ^ n = ζ₅ ^ (n % 5) := by
    conv_lhs => rw [← Nat.div_add_mod n 5]
    rw [pow_add, pow_mul, hp5, one_pow, one_mul]
  rw [hpow, chi5_mod5]
  have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  set m := n % 5
  interval_cases m
  · exact absurd rfl hn
  · have hc1 : chi5 1 = 1 := by decide
    rw [hc1, Int.cast_one, one_mul, pow_one]
  · have hc2 : chi5 2 = -1 := by decide
    rw [hc2, Int.cast_neg, Int.cast_one]
    unfold gaussFive
    linear_combination (ζ₅ ^ 3 - ζ₅) * hp5
  · have hc3 : chi5 3 = -1 := by decide
    rw [hc3, Int.cast_neg, Int.cast_one]
    unfold gaussFive
    linear_combination (ζ₅ ^ 2 * (ζ₅ ^ 5 + 1) - ζ₅ ^ 4 - ζ₅) * hp5
  · have hc4 : chi5 4 = 1 := by decide
    rw [hc4, Int.cast_one, one_mul]
    unfold gaussFive
    linear_combination (ζ₅ * (ζ₅ ^ 10 + ζ₅ ^ 5 + 1) - ζ₅ ^ 2 * (ζ₅ ^ 5 + 1) - ζ₅ ^ 3) * hp5

/-- The explicit square root of `A_r = 4 ^ (r - 1) * 5 ^ r` inside a ring containing a `(5 r)`-th
root of unity `ξ`: `2 ^ (r - 1) * 5 ^ ((r - 1) / 2) * gaussFive (ξ ^ r)`. -/
def sqrtArInCyclo (r : ℕ) {M : Type*} [CommRing M] (ξ : M) : M :=
  ((2 ^ (r - 1) * 5 ^ ((r - 1) / 2) : ℤ) : M) * gaussFive (ξ ^ r)

/-- For odd `r` and `ξ` a primitive `(5 r)`-th root of unity in an integral domain,
`sqrtArInCyclo r ξ ^ 2 = A_r`. -/
theorem sqrtArInCyclo_sq {r : ℕ} [NeZero r] (hodd : Odd r)
    {M : Type*} [CommRing M] [IsDomain M] {ξ : M} (hξ : IsPrimitiveRoot ξ (5 * r)) :
    sqrtArInCyclo r ξ ^ 2 = (Ar r : M) := by
  have hpos : 0 < 5 * r := Nat.mul_pos (by norm_num) (NeZero.pos r)
  have hζ₅ : IsPrimitiveRoot (ξ ^ r) 5 := hξ.pow hpos (mul_comm 5 r)
  unfold sqrtArInCyclo
  rw [mul_pow, gaussFive_sq hζ₅, Ar_eq_sq_mul_five hodd]
  push_cast
  rfl

/-- Any ring homomorphism `τ` sending `ξ ↦ ξ ^ a.val` multiplies `sqrtArInCyclo r ξ` by `χ₅(a)`. -/
theorem map_sqrtArInCyclo {r : ℕ} [NeZero r] {M : Type*} [CommRing M] {ξ : M}
    (hξ : IsPrimitiveRoot ξ (5 * r)) (a : (ZMod (5 * r))ˣ) {F : Type*} [FunLike F M M]
    [RingHomClass F M M] (τ : F) (hτ : τ ξ = ξ ^ (a : ZMod (5 * r)).val) :
    τ (sqrtArInCyclo r ξ) = (chi5 (a : ZMod (5 * r)).val : M) * sqrtArInCyclo r ξ := by
  have hp5 : (ξ ^ r) ^ 5 = 1 := by rw [← pow_mul, mul_comm r 5, hξ.pow_eq_one]
  have hcop : Nat.Coprime (a : ZMod (5 * r)).val (5 * r) := ZMod.val_coe_unit_coprime a
  have hn5 : (a : ZMod (5 * r)).val % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ Nat.gcd (a : ZMod (5 * r)).val (5 * r) :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_mul_right 5 r)
    rw [hcop] at hd
    omega
  have hmap_g : τ (gaussFive (ξ ^ r)) = gaussFive ((ξ ^ r) ^ (a : ZMod (5 * r)).val) := by
    unfold gaussFive
    simp only [map_add, map_sub, map_pow, hτ, pow_right_comm _ _ r]
  unfold sqrtArInCyclo
  rw [map_mul, map_intCast, hmap_g, gaussFive_pow hp5 hn5]
  ring

/-- The embedding `Kg r = ℚ(ζ_r) →+* M` sending the canonical primitive `r`-th root `ζ_r` to
`ξ ^ 5`. -/
noncomputable def embKg (r : ℕ) [NeZero r] {M : Type*} [Field M] [CharZero M]
    (ξ : M) (hξ : IsPrimitiveRoot ξ (5 * r)) : Kg r →+* M := by
  let hζ₀ := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  have hpos : 0 < 5 * r := Nat.mul_pos (by norm_num) (NeZero.pos r)
  have hξ5 : IsPrimitiveRoot (ξ ^ 5) r := hξ.pow hpos rfl
  refine ((hζ₀.powerBasis ℚ).lift (ξ ^ 5) ?_).toRingHom
  rw [IsPrimitiveRoot.powerBasis_gen, ← Polynomial.cyclotomic_eq_minpoly_rat hζ₀ (NeZero.pos r)]
  have hr := hξ5.isRoot_cyclotomic (NeZero.pos r)
  rwa [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic r (algebraMap ℚ M),
    Polynomial.eval_map, ← Polynomial.aeval_def] at hr

theorem embKg_zeta (r : ℕ) [NeZero r] {M : Type*} [Field M] [CharZero M]
    (ξ : M) (hξ : IsPrimitiveRoot ξ (5 * r)) :
    embKg r ξ hξ (IsCyclotomicExtension.zeta r ℚ (Kg r)) = ξ ^ 5 := by
  unfold embKg
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IsPrimitiveRoot.powerBasis_gen] using
    PowerBasis.lift_gen ((IsCyclotomicExtension.zeta_spec r ℚ (Kg r)).powerBasis ℚ) (ξ ^ 5) _

/-- **KN-D1, the embedding `ι : ℚ(ζ_r, √A_r) →+* M`** sending `ζ_r ↦ ξ ^ 5` and
`√A_r ↦ sqrtArInCyclo r ξ`. -/
noncomputable def embFg (r : ℕ) [NeZero r] (hodd : Odd r) {M : Type*} [Field M] [CharZero M]
    (ξ : M) (hξ : IsPrimitiveRoot ξ (5 * r)) : Fg r (Ar r) →+* M :=
  AdjoinRoot.lift (embKg r ξ hξ) (sqrtArInCyclo r ξ) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_intCast, sqrtArInCyclo_sq hodd hξ, sub_self])

theorem embFg_of (r : ℕ) [NeZero r] (hodd : Odd r) {M : Type*} [Field M] [CharZero M]
    (ξ : M) (hξ : IsPrimitiveRoot ξ (5 * r)) (c : Kg r) :
    embFg r hodd ξ hξ (AdjoinRoot.of _ c) = embKg r ξ hξ c :=
  AdjoinRoot.lift_of _

theorem embFg_sqrtA (r : ℕ) [NeZero r] (hodd : Odd r) {M : Type*} [Field M] [CharZero M]
    (ξ : M) (hξ : IsPrimitiveRoot ξ (5 * r)) :
    embFg r hodd ξ hξ (sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) = sqrtArInCyclo r ξ :=
  AdjoinRoot.lift_root _

/-- The ring endomorphism of `F = ℚ(ζ_r, √A_r)` sending `ζ_r ↦ ζ_r ^ (a mod r)` and
`√A_r ↦ χ₅(a) √A_r`. -/
noncomputable def autFgHom (r : ℕ) [Fact r.Prime] [NeZero r] (a : (ZMod (5 * r))ˣ) :
    Fg r (Ar r) →+* Fg r (Ar r) :=
  let hζ₀ := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  let k : (ZMod r)ˣ := ZMod.unitsMap (dvd_mul_left r 5) a
  let gK : Kg r →+* Kg r := (galK _ hζ₀ k : Kg r ≃ₐ[ℚ] Kg r).toRingHom
  AdjoinRoot.lift ((AdjoinRoot.of (X ^ 2 - C ((Ar r : ℤ) : Kg r))).comp gK)
    ((chi5 (a : ZMod (5 * r)).val : Fg r (Ar r)) * sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) (by
      have hs2 : ((chi5 (a : ZMod (5 * r)).val : Fg r (Ar r))) ^ 2 = 1 := by
        rcases chi5_unit a with h | h <;> rw [h] <;> norm_num
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, hs2, one_mul, RingHom.comp_apply,
        show gK ((Ar r : ℤ) : Kg r) = ((Ar r : ℤ) : Kg r) from map_intCast _ _]
      exact sub_eq_zero.mpr (sqrtA_sq (Kg r) ((Ar r : ℤ) : Kg r)))

/-- **KN-D1, the Galois automorphism `ρ a : Fg r (Ar r) ≃+* Fg r (Ar r)`** induced by a unit
`a ∈ (ZMod (5 * r))ˣ`. -/
noncomputable def autFg (r : ℕ) [Fact r.Prime] [NeZero r]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (a : (ZMod (5 * r))ˣ) :
    Fg r (Ar r) ≃+* Fg r (Ar r) :=
  RingEquiv.ofBijective (autFgHom r a)
    (Algebra.IsAlgebraic.algHom_bijective (autFgHom r a).toRatAlgHom)

theorem autFg_apply (r : ℕ) [Fact r.Prime] [NeZero r]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (a : (ZMod (5 * r))ˣ) (x : Fg r (Ar r)) :
    autFg r a x = autFgHom r a x := rfl

/-- **KN-D1 (`hρs`)**: `autFg r a` acts on `√A_r` as multiplication by `χ₅(a)`. -/
theorem KN_D1_hρs {r : ℕ} [Fact r.Prime] [NeZero r]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] (a : (ZMod (5 * r))ˣ) :
    autFg r a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
      = (chi5 (a : ZMod (5 * r)).val : Fg r (Ar r)) * sqrtA (Kg r) ((Ar r : ℤ) : Kg r) := by
  rw [autFg_apply, autFgHom]
  exact AdjoinRoot.lift_root _

/-- **KN-D1 (`hρζ`)**: `autFg r a` raises every primitive `r`-th root `ζ ∈ Kg r` to `a mod r`. -/
theorem KN_D1_hρζ {r : ℕ} [Fact r.Prime] [NeZero r]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))]
    (a : (ZMod (5 * r))ˣ) (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) :
    autFg r a (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^
      ((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) : ZMod r).val := by
  set p : (Kg r)[X] := X ^ 2 - C ((Ar r : ℤ) : Kg r)
  set ζ₀ := IsCyclotomicExtension.zeta r ℚ (Kg r)
  have hζ₀ := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  set k : (ZMod r)ˣ := ZMod.unitsMap (dvd_mul_left r 5) a
  have h0 : autFg r a (AdjoinRoot.of p ζ₀) = AdjoinRoot.of p ζ₀ ^ (k : ZMod r).val := by
    rw [autFg_apply, autFgHom, AdjoinRoot.lift_of, RingHom.comp_apply]
    change AdjoinRoot.of p (galK ζ₀ hζ₀ k ζ₀) = _
    rw [galK_apply, map_pow]
  obtain ⟨j, -, rfl⟩ := hζ₀.eq_pow_of_pow_eq_one hζ.pow_eq_one
  change autFg r a (AdjoinRoot.of p (ζ₀ ^ j)) = AdjoinRoot.of p (ζ₀ ^ j) ^ (k : ZMod r).val
  rw [map_pow, map_pow, h0, pow_right_comm]

/-- **KN-D1 (`hρ`)**: `embFg` intertwines `autFg r a` with any automorphism `τ` of `M` sending
`ξ ↦ ξ ^ a.val`. -/
theorem KN_D1_hρ {r : ℕ} [Fact r.Prime] [NeZero r] (hodd : Odd r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))]
    {M : Type*} [Field M] [CharZero M] (ξ : M) (hξ : IsPrimitiveRoot ξ (5 * r))
    (a : (ZMod (5 * r))ˣ) (τ : M ≃+* M) (hτ : τ ξ = ξ ^ (a : ZMod (5 * r)).val)
    (x : Fg r (Ar r)) :
    embFg r hodd ξ hξ (autFg r a x) = τ (embFg r hodd ξ hξ x) := by
  set φ : Fg r (Ar r) →+* M := (embFg r hodd ξ hξ).comp (autFg r a).toRingHom
  set ψ : Fg r (Ar r) →+* M := τ.toRingHom.comp (embFg r hodd ξ hξ)
  suffices hφψ : φ = ψ from congrArg (fun f : Fg r (Ar r) →+* M => f x) hφψ
  have hζ₀ := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  set ζ₀ := IsCyclotomicExtension.zeta r ℚ (Kg r)
  apply AdjoinRoot.ringHom_ext
  · have halg : (φ.comp (AdjoinRoot.of _)).toRatAlgHom = (ψ.comp (AdjoinRoot.of _)).toRatAlgHom := by
      refine PowerBasis.algHom_ext (hζ₀.powerBasis ℚ) ?_
      rw [IsPrimitiveRoot.powerBasis_gen]
      change embFg r hodd ξ hξ (autFg r a (AdjoinRoot.of _ ζ₀)) =
        τ (embFg r hodd ξ hξ (AdjoinRoot.of _ ζ₀))
      rw [KN_D1_hρζ a ζ₀ hζ₀, map_pow, embFg_of, embKg_zeta, map_pow, hτ, ← pow_right_comm ξ 5]
      have hξ5r : (ξ ^ 5) ^ r = 1 := by rw [← pow_mul, hξ.pow_eq_one]
      apply pow_eq_pow_of_natCast_eq (r := r) hξ5r
      rw [ZMod.natCast_zmod_val, ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass,
        ZMod.castHom_apply, ZMod.cast_eq_val]
    ext c
    exact congrArg (fun g : Kg r →ₐ[ℚ] M => g c) halg
  · change embFg r hodd ξ hξ (autFg r a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r))) =
      τ (embFg r hodd ξ hξ (sqrtA (Kg r) ((Ar r : ℤ) : Kg r)))
    rw [KN_D1_hρs, map_mul, map_intCast, embFg_sqrtA, map_sqrtArInCyclo hξ a τ hτ]

/-- **KN-D1 (packaged for `M = CyclotomicField (5 * r) ℚ`)**: there exist a primitive `(5 r)`-th
root `ξ`, an embedding `ι : Fg r (Ar r) →+* CyclotomicField (5 * r) ℚ`, and automorphisms `ρ`
satisfying the exact hypotheses `hξ`, `hρ`, `hρζ`, `hρs` of `not_clNonzeroStd_of_mazurWiles`. -/
theorem KN_D1 {r : ℕ} [hr : Fact r.Prime] [NeZero r] (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] :
    have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
    ∃ (ξ : CyclotomicField (5 * r) ℚ) (_ : IsPrimitiveRoot ξ (5 * r))
      (ι : Fg r (Ar r) →+* CyclotomicField (5 * r) ℚ)
      (ρ : (ZMod (5 * r))ˣ → (Fg r (Ar r) ≃+* Fg r (Ar r))),
      (∀ (a : (ZMod (5 * r))ˣ) (τ : CyclotomicField (5 * r) ℚ ≃+* CyclotomicField (5 * r) ℚ),
        τ ξ = ξ ^ (a : ZMod (5 * r)).val → ∀ x, ι (ρ a x) = τ (ι x)) ∧
      (∀ (a : (ZMod (5 * r))ˣ) (ζ : Kg r), IsPrimitiveRoot ζ r →
        ρ a (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^
          ((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) : ZMod r).val) ∧
      (∀ a : (ZMod (5 * r))ˣ, ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
        = (chi5 (a : ZMod (5 * r)).val : Fg r (Ar r)) * sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  have hodd : Odd r := hr.out.odd_of_ne_two (by omega)
  let ξ := IsCyclotomicExtension.zeta (5 * r) ℚ (CyclotomicField (5 * r) ℚ)
  have hξ := IsCyclotomicExtension.zeta_spec (5 * r) ℚ (CyclotomicField (5 * r) ℚ)
  exact ⟨ξ, hξ, embFg r hodd ξ hξ, autFg r,
    fun a τ hτ x => KN_D1_hρ hodd ξ hξ a τ hτ x, KN_D1_hρζ, KN_D1_hρs⟩

end KND1

/-! ## 2. KN-D2: the Teichmüller character `ω` and the Dirichlet character `χ₅ ω ^ ν` -/

section KND2

/-- Every ring homomorphism `ℤ_[r] →+* ZMod r` equals `PadicInt.toZMod`. -/
theorem ringHom_padicInt_to_zmod_eq {r : ℕ} [Fact r.Prime] (g : ℤ_[r] →+* ZMod r) :
    g = PadicInt.toZMod := by
  ext x
  have hm : x - x.zmodRepr ∈ Ideal.span {(r : ℤ_[r])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    exact PadicInt.sub_zmodRepr_mem x
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hm
  have hg := congrArg g hy
  rw [map_sub, map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul, sub_eq_zero] at hg
  rw [hg, ← PadicInt.val_toZMod_eq_zmodRepr, ZMod.natCast_zmod_val]

/-- Reduction of `WittVector.toPadicInt r w` modulo `r` is the zeroth Witt coordinate `w.coeff 0`. -/
theorem toZMod_toPadicInt {r : ℕ} [Fact r.Prime] (w : WittVector r (ZMod r)) :
    PadicInt.toZMod (WittVector.toPadicInt r w) = w.coeff 0 := by
  have hg := ringHom_padicInt_to_zmod_eq
    ((WittVector.constantCoeff (p := r) (R := ZMod r)).comp (WittVector.fromPadicInt r))
  rw [← hg, RingHom.comp_apply]
  change WittVector.constantCoeff (((WittVector.fromPadicInt r).comp (WittVector.toPadicInt r)) w)
    = w.coeff 0
  rw [WittVector.fromPadicInt_comp_toPadicInt_ext]
  rfl

/-- **KN-D2, the Teichmüller character `ω : (ZMod r)ˣ →* ℤ_[r]ˣ`** lifting each residue unit to its
`(r - 1)`-st root of unity in `ℤ_[r]ˣ`, via `WittVector.teichmuller` and `WittVector.toPadicInt`. -/
noncomputable def teichmullerUnits (r : ℕ) [Fact r.Prime] : (ZMod r)ˣ →* ℤ_[r]ˣ :=
  Units.map ((WittVector.toPadicInt r).toMonoidHom.comp (WittVector.teichmuller r))

/-- `teichmullerUnits r u` reduces modulo `r` to `u`. -/
@[simp]
theorem toZMod_teichmullerUnits {r : ℕ} [Fact r.Prime] (u : (ZMod r)ˣ) :
    PadicInt.toZMod (teichmullerUnits r u : ℤ_[r]) = (u : ZMod r) := by
  change PadicInt.toZMod (WittVector.toPadicInt r (WittVector.teichmuller r (u : ZMod r))) = _
  rw [toZMod_toPadicInt, WittVector.teichmuller_coeff_zero]

/-- Every value of `teichmullerUnits r` is an `(r - 1)`-st root of unity in `ℤ_[r]ˣ`. -/
theorem teichmullerUnits_pow_sub_one {r : ℕ} [Fact r.Prime] (u : (ZMod r)ˣ) :
    teichmullerUnits r u ^ (r - 1) = 1 := by
  rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]

/-- For an odd prime `r`, the Teichmüller lift of `-1` is `-1`. -/
theorem teichmullerUnits_neg_one {r : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2) :
    teichmullerUnits r (-1) = -1 := by
  have hsq : ((teichmullerUnits r (-1) : ℤ_[r]ˣ) : ℤ_[r]) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hmod := congrArg PadicInt.toZMod h1
    rw [toZMod_teichmullerUnits, Units.val_neg, Units.val_one, map_one] at hmod
    have h20 : ((2 : ℕ) : ZMod r) = 0 := by linear_combination -hmod
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h20
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).mp hdvd)
  · exact Units.ext hm1

private theorem monoidHom_pow_apply {G H : Type*} [Monoid G] [CommGroup H]
    (f : G →* H) (n : ℕ) (x : G) :
    (f ^ n) x = f x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, MonoidHom.mul_apply, ih]

/-- Pointwise evaluation of `f ^ ν` for a monoid homomorphism `f : G →* H` into a commutative
group. -/
private theorem monoidHom_zpow_apply {G H : Type*} [Monoid G] [CommGroup H]
    (f : G →* H) (ν : ℤ) (x : G) :
    (f ^ ν) x = f x ^ ν := by
  cases ν with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, monoidHom_pow_apply]
  | negSucc n =>
    simp only [zpow_negSucc, MonoidHom.inv_apply, monoidHom_pow_apply]

/-- The quadratic character modulo `5` as a `ℤ`-valued Dirichlet character of level `5`. -/
def chi5CharZ : DirichletCharacter ℤ 5 where
  toFun x := chi5 x.val
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

@[simp]
theorem chi5CharZ_apply (x : ZMod 5) : chi5CharZ x = chi5 x.val := rfl

/-- **KN-D2, the Dirichlet character `χ₅ ω ^ ν` of level `5 r` with values in `ℤ_[r]`**. -/
noncomputable def chi5Omega (r : ℕ) [Fact r.Prime] (ν : ℤ) :
    DirichletCharacter ℤ_[r] (5 * r) :=
  DirichletCharacter.changeLevel (dvd_mul_right 5 r)
      (chi5CharZ.ringHomComp (Int.castRingHom ℤ_[r])) *
    DirichletCharacter.changeLevel (dvd_mul_left r 5)
      (MulChar.ofUnitHom (teichmullerUnits r) ^ ν)

/-- Explicit value of `chi5Omega r ν` on a unit `a : (ZMod (5 * r))ˣ`:
`χ₅(a) · ω((a mod r) ^ ν)`. -/
theorem chi5Omega_apply_unit {r : ℕ} [Fact r.Prime] [NeZero r] (ν : ℤ) (a : (ZMod (5 * r))ˣ) :
    chi5Omega r ν (a : ZMod (5 * r)) =
      (chi5 (a : ZMod (5 * r)).val : ℤ_[r]) *
        (teichmullerUnits r ((ZMod.unitsMap (dvd_mul_left r 5) a) ^ ν) : ℤ_[r]) := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  unfold chi5Omega
  rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd]
  congr 1
  · simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom, chi5CharZ_apply]
    congr 1
    rw [ZMod.cast_eq_val, ZMod.val_natCast, ← chi5_mod5]
  · set k : (ZMod r)ˣ := ZMod.unitsMap (dvd_mul_left r 5) a
    have h2 : DirichletCharacter.changeLevel (dvd_mul_left r 5)
        (MulChar.ofUnitHom (teichmullerUnits r) ^ ν) (a : ZMod (5 * r)) =
        ((MulChar.ofUnitHom (teichmullerUnits r) ^ ν).toUnitHom k : ℤ_[r]) := by
      rw [← MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply]
    rw [h2]
    have hhom : (MulChar.ofUnitHom (teichmullerUnits r) ^ ν).toUnitHom =
        (teichmullerUnits r) ^ ν := by
      change MulChar.mulEquivToUnitHom (MulChar.ofUnitHom (teichmullerUnits r) ^ ν) = _
      rw [map_zpow]
      congr 1
      exact MulChar.equivToUnitHom.right_inv (teichmullerUnits r)
    rw [hhom, monoidHom_zpow_apply, ← map_zpow]

/-- `chi5Omega r ν` depends on `ν` only modulo `r - 1`. -/
theorem chi5Omega_congr_mod {r : ℕ} [Fact r.Prime] [NeZero r] {ν₁ ν₂ : ℤ}
    (h : ((r - 1 : ℕ) : ℤ) ∣ ν₁ - ν₂) :
    chi5Omega r ν₁ = chi5Omega r ν₂ := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  ext a
  rw [chi5Omega_apply_unit, chi5Omega_apply_unit]
  obtain ⟨q, hq⟩ := h
  have hk : (ZMod.unitsMap (dvd_mul_left r 5) a) ^ ν₁ =
      (ZMod.unitsMap (dvd_mul_left r 5) a) ^ ν₂ := by
    have heq : ν₁ = ((r - 1 : ℕ) : ℤ) * q + ν₂ := by linarith
    rw [heq, zpow_add, zpow_mul, zpow_natCast, ZMod.units_pow_card_sub_one_eq_one,
      one_zpow, one_mul]
  rw [hk]

/-- **KN-D2 (`hχ`)**: the reduction of `chi5Omega r ν` modulo `r` on units matches
`not_clNonzeroStd_of_mazurWiles` word for word. -/
theorem KN_D2_hχ {r : ℕ} [Fact r.Prime] [NeZero r] (ν : ℤ) (a : (ZMod (5 * r))ˣ) :
    PadicInt.toZMod (chi5Omega r ν (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
        (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ ν : (ZMod r)ˣ) : ZMod r) := by
  rw [chi5Omega_apply_unit, map_mul, map_intCast, toZMod_teichmullerUnits]

/-- **KN-D2 (`hχ` at `ν = -1`)**: the exact hypothesis `hχ` of
`not_clNonzeroStd_neg_one_of_mazurWiles`. -/
theorem KN_D2_hχ_neg_one {r : ℕ} [Fact r.Prime] [NeZero r] (a : (ZMod (5 * r))ˣ) :
    PadicInt.toZMod (chi5Omega r (-1) (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
        (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ (-1 : ℤ) : (ZMod r)ˣ) : ZMod r) :=
  KN_D2_hχ (-1) a

/-- Helper: Chinese Remainder lift of a unit `u₅ : (ZMod 5)ˣ` and a unit `u_r : (ZMod r)ˣ` to a
unit modulo `5 * r` when `5 ≠ r`. -/
noncomputable def crtUnit {r : ℕ} [hr : Fact r.Prime] (hr5 : r ≠ 5)
    (u₅ : (ZMod 5)ˣ) (ur : (ZMod r)ˣ) : (ZMod (5 * r))ˣ := by
  have hcop : Nat.Coprime 5 r := (Nat.coprime_primes Nat.prime_five hr.out).2 hr5.symm
  let c := Nat.chineseRemainder hcop (u₅ : ZMod 5).val (ur : ZMod r).val
  have hc5 : c.val.Coprime 5 := by
    apply (ZMod.isUnit_iff_coprime c.val 5).mp
    have hmod := (ZMod.natCast_eq_natCast_iff c.val (u₅ : ZMod 5).val 5).mpr c.property.1
    rw [ZMod.natCast_zmod_val] at hmod
    rw [hmod]
    exact u₅.isUnit
  have hcr : c.val.Coprime r := by
    apply (ZMod.isUnit_iff_coprime c.val r).mp
    have hmod := (ZMod.natCast_eq_natCast_iff c.val (ur : ZMod r).val r).mpr c.property.2
    rw [ZMod.natCast_zmod_val] at hmod
    rw [hmod]
    exact ur.isUnit
  exact ZMod.unitOfCoprime c.val (Nat.Coprime.mul_right hc5 hcr)

theorem crtUnit_mod5 {r : ℕ} [hr : Fact r.Prime] [NeZero r] (hr5 : r ≠ 5)
    (u₅ : (ZMod 5)ˣ) (ur : (ZMod r)ˣ) :
    ZMod.unitsMap (dvd_mul_right 5 r) (crtUnit hr5 u₅ ur) = u₅ := by
  have hcop : Nat.Coprime 5 r := (Nat.coprime_primes Nat.prime_five hr.out).2 hr5.symm
  let c := Nat.chineseRemainder hcop (u₅ : ZMod 5).val (ur : ZMod r).val
  apply Units.ext
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
    crtUnit, ZMod.coe_unitOfCoprime, ZMod.cast_natCast (dvd_mul_right 5 r)]
  have hmod := (ZMod.natCast_eq_natCast_iff c.val (u₅ : ZMod 5).val 5).2 c.property.1
  rwa [ZMod.natCast_zmod_val] at hmod

theorem crtUnit_mod_r {r : ℕ} [hr : Fact r.Prime] [NeZero r] (hr5 : r ≠ 5)
    (u₅ : (ZMod 5)ˣ) (ur : (ZMod r)ˣ) :
    ZMod.unitsMap (dvd_mul_left r 5) (crtUnit hr5 u₅ ur) = ur := by
  have hcop : Nat.Coprime 5 r := (Nat.coprime_primes Nat.prime_five hr.out).2 hr5.symm
  let c := Nat.chineseRemainder hcop (u₅ : ZMod 5).val (ur : ZMod r).val
  apply Units.ext
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
    crtUnit, ZMod.coe_unitOfCoprime, ZMod.cast_natCast (dvd_mul_left r 5)]
  have hmod := (ZMod.natCast_eq_natCast_iff c.val (ur : ZMod r).val r).2 c.property.2
  rwa [ZMod.natCast_zmod_val] at hmod

theorem crtUnit_val_mod5 {r : ℕ} [hr : Fact r.Prime] [NeZero r] (hr5 : r ≠ 5)
    (u₅ : (ZMod 5)ˣ) (ur : (ZMod r)ˣ) :
    ((crtUnit hr5 u₅ ur : ZMod (5 * r)).val) % 5 = (u₅ : ZMod 5).val := by
  have h := congrArg Units.val (crtUnit_mod5 hr5 u₅ ur)
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
    ZMod.cast_eq_val] at h
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast] at hv

/-- **KN-D2 (`hω`)**: for `r ≥ 7` and every `ν : ℤ`, `chi5Omega r ν` differs modulo `r` from
`a ↦ a` at the CRT unit `a ≡ 2 (mod 5)`, `a ≡ 1 (mod r)`. -/
theorem KN_D2_hω {r : ℕ} [hr : Fact r.Prime] [NeZero r] (h7 : 7 ≤ r) (ν : ℤ) :
    ∃ a : (ZMod (5 * r))ˣ,
      PadicInt.toZMod (chi5Omega r ν (a : ZMod (5 * r))) ≠ (((a : ZMod (5 * r)).val : ℕ) : ZMod r) := by
  have hr5 : r ≠ 5 := by omega
  let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let a := crtUnit hr5 u2 1
  refine ⟨a, ?_⟩
  rw [KN_D2_hχ ν a, crtUnit_mod_r hr5 u2 1, one_zpow, Units.val_one, mul_one,
    chi5_mod5, crtUnit_val_mod5 hr5 u2 1]
  have hu2 : chi5 (u2 : ZMod 5).val = -1 := by decide
  rw [hu2, Int.cast_neg, Int.cast_one]
  have ha_r : (((a : ZMod (5 * r)).val : ℕ) : ZMod r) = 1 := by
    have h := congrArg Units.val (crtUnit_mod_r hr5 u2 (1 : (ZMod r)ˣ))
    rwa [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
      ZMod.cast_eq_val, Units.val_one] at h
  rw [ha_r]
  intro heq
  have h20 : ((2 : ℕ) : ZMod r) = 0 := by linear_combination -heq
  have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h20
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- **KN-D2 (`hodd`)**: for `r ≥ 7` and odd `ν`, `chi5Omega r ν` is an odd Dirichlet character
(`χ(-1) = -1`). -/
theorem KN_D2_hodd {r : ℕ} [hr : Fact r.Prime] [NeZero r] (h7 : 7 ≤ r) {ν : ℤ} (hν : Odd ν) :
    (chi5Omega r ν).Odd := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  unfold DirichletCharacter.Odd
  change chi5Omega r ν ((-1 : (ZMod (5 * r))ˣ) : ZMod (5 * r)) = -1
  rw [chi5Omega_apply_unit]
  have hval_neg1 : ((-1 : ZMod (5 * r)).val) % 5 = 4 := by
    have hv : (-1 : ZMod (5 * r)).val = 5 * r - 1 := by
      have he : (-1 : ZMod (5 * r)) = ((5 * r - 1 : ℕ) : ZMod (5 * r)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [he, ZMod.val_cast_of_lt (by omega)]
    omega
  have hchi5 : chi5 ((-1 : ZMod (5 * r)).val) = 1 := by
    rw [chi5_mod5, hval_neg1]; decide
  have hum : ZMod.unitsMap (dvd_mul_left r 5) (-1 : (ZMod (5 * r))ˣ) = -1 := by
    apply Units.ext
    change ZMod.castHom (dvd_mul_left r 5) (ZMod r) ((-1 : (ZMod (5 * r))ˣ) : ZMod (5 * r)) = -1
    rw [Units.val_neg, Units.val_one, map_neg, map_one]
  have hpow : (-1 : (ZMod r)ˣ) ^ ν = -1 := by
    obtain ⟨m, rfl⟩ := hν
    rw [zpow_add, zpow_one, zpow_mul, show (-1 : (ZMod r)ˣ) ^ (2 : ℤ) = 1 from neg_one_sq,
      one_zpow, one_mul]
  rw [Units.val_neg, Units.val_one, hchi5, Int.cast_one, one_mul, hum, hpow,
    teichmullerUnits_neg_one (by omega), Units.val_neg, Units.val_one]

/-- **KN-D2 (`hprim`)**: for `r ≥ 7` and `(r - 1) ∤ ν`, `chi5Omega r ν` is primitive of conductor
`5 * r`. -/
theorem KN_D2_hprim {r : ℕ} [hr : Fact r.Prime] [NeZero r] (h7 : 7 ≤ r) {ν : ℤ}
    (hν : ¬((r : ℤ) - 1 ∣ ν)) :
    (chi5Omega r ν).IsPrimitive := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  have hr5 : r ≠ 5 := by omega
  have hcop5r : Nat.Coprime 5 r := (Nat.coprime_primes Nat.prime_five hr.out).2 hr5.symm
  set χ := chi5Omega r ν
  -- 1. `χ` does not factor through `r`
  have hnot_r : ¬χ.FactorsThrough r := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (dvd_mul_left r 5)]
    intro hle
    let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    let a := crtUnit hr5 u2 1
    have hker : a ∈ (ZMod.unitsMap (dvd_mul_left r 5)).ker :=
      MonoidHom.mem_ker.mpr (crtUnit_mod_r hr5 u2 1)
    have h1 : χ (a : ZMod (5 * r)) = 1 := by
      have := MonoidHom.mem_ker.mp (hle hker)
      simpa only [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] using this
    have hmod := congrArg PadicInt.toZMod h1
    rw [KN_D2_hχ ν a, crtUnit_mod_r hr5 u2 1, one_zpow, Units.val_one, mul_one,
      chi5_mod5, crtUnit_val_mod5 hr5 u2 1, show chi5 (u2 : ZMod 5).val = -1 by decide,
      Int.cast_neg, Int.cast_one, map_one] at hmod
    have h20 : ((2 : ℕ) : ZMod r) = 0 := by linear_combination -hmod
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h20
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- 2. `χ` does not factor through `5`
  have hnot_5 : ¬χ.FactorsThrough 5 := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (dvd_mul_right 5 r)]
    intro hle
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
    let a := crtUnit hr5 1 g
    have hker : a ∈ (ZMod.unitsMap (dvd_mul_right 5 r)).ker :=
      MonoidHom.mem_ker.mpr (crtUnit_mod5 hr5 1 g)
    have h1 : χ (a : ZMod (5 * r)) = 1 := by
      have := MonoidHom.mem_ker.mp (hle hker)
      simpa only [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] using this
    have hmod := congrArg PadicInt.toZMod h1
    rw [KN_D2_hχ ν a, crtUnit_mod_r hr5 1 g, chi5_mod5, crtUnit_val_mod5 hr5 1 g,
      show chi5 ((1 : (ZMod 5)ˣ) : ZMod 5).val = 1 by decide, Int.cast_one, one_mul,
      map_one] at hmod
    have hgnu : g ^ ν = 1 := Units.ext (by simpa using hmod)
    have hord : orderOf g = r - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hdvd : (orderOf g : ℤ) ∣ ν := orderOf_dvd_iff_zpow_eq_one.mpr hgnu
    rw [hord, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hdvd
    exact hν hdvd
  -- 3. `χ.conductor` divides `5 * r`, so both `5` and `r` must divide `χ.conductor`
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : χ.conductor ∣ 5 * r := χ.conductor_dvd_level
  have h5_dvd : 5 ∣ χ.conductor := by
    by_contra h5nd
    have hcop5c : Nat.Coprime 5 χ.conductor :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5nd
    have hc_r : χ.conductor ∣ r := hcop5c.symm.dvd_of_dvd_mul_left hdvd
    exact hnot_r (χ.factorsThrough_conductor.mono χ hc_r (dvd_mul_left r 5))
  have hr_dvd : r ∣ χ.conductor := by
    by_contra hrnd
    have hcoprc : Nat.Coprime r χ.conductor :=
      (Nat.Prime.coprime_iff_not_dvd hr.out).mpr hrnd
    have hc_5 : χ.conductor ∣ 5 := hcoprc.symm.dvd_of_dvd_mul_right hdvd
    exact hnot_5 (χ.factorsThrough_conductor.mono χ hc_5 (dvd_mul_right 5 r))
  exact Nat.dvd_antisymm hdvd (hcop5r.mul_dvd_of_dvd_of_dvd h5_dvd hr_dvd)

/-- For `r ≥ 7` and odd `ν`, `(r - 1) ∤ ν` holds automatically (`r - 1` is even), so
`chi5Omega r ν` is primitive. -/
theorem KN_D2_hprim_odd {r : ℕ} [hr : Fact r.Prime] [NeZero r] (h7 : 7 ≤ r) {ν : ℤ}
    (hν : Odd ν) :
    (chi5Omega r ν).IsPrimitive := by
  refine KN_D2_hprim h7 fun hdvd => ?_
  have hrodd : Odd r := hr.out.odd_of_ne_two (by omega)
  obtain ⟨k, rfl⟩ := hrodd
  obtain ⟨m, rfl⟩ := hν
  obtain ⟨q, hq⟩ := hdvd
  have h2 : (2 : ℤ) ∣ 2 * m + 1 := ⟨(k : ℤ) * q, by push_cast at hq; linear_combination hq⟩
  omega

/-- **KN-D2 (`hfac`)**: for any family `ρ` satisfying `hρζ` and `hρs` (in particular `autFg r`),
`chi5Omega r ν` is constant on the fibres of `ρ`. -/
theorem KN_D2_hfac {r : ℕ} [Fact r.Prime] [NeZero r]
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    (ν : ℤ) (ρ : (ZMod (5 * r))ˣ → (Fg r (Ar r) ≃+* Fg r (Ar r)))
    (hρζ : ∀ (a : (ZMod (5 * r))ˣ) (ζ : Kg r), IsPrimitiveRoot ζ r →
      ρ a (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^
        ((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) : ZMod r).val)
    (hρs : ∀ a : (ZMod (5 * r))ˣ, ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
      = (chi5 (a : ZMod (5 * r)).val : Fg r (Ar r)) * sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
    (a b : (ZMod (5 * r))ˣ) (hab : ρ a = ρ b) :
    chi5Omega r ν (a : ZMod (5 * r)) = chi5Omega r ν (b : ZMod (5 * r)) := by
  have hζ₀ := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  set ζ₀ := IsCyclotomicExtension.zeta r ℚ (Kg r)
  have hζF := isPrimitiveRoot_of_Fg (A := Ar r) hζ₀
  -- 1. Equality of `a mod r` and `b mod r`
  have hk : ZMod.unitsMap (dvd_mul_left r 5) a = ZMod.unitsMap (dvd_mul_left r 5) b := by
    have hz := congrArg (fun f : Fg r (Ar r) ≃+* Fg r (Ar r) => f (AdjoinRoot.of _ ζ₀)) hab
    rw [hρζ a ζ₀ hζ₀, hρζ b ζ₀ hζ₀] at hz
    exact Units.ext (ZMod.val_injective _ (hζF.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hz))
  -- 2. Equality of `chi5 a.val` and `chi5 b.val`
  have hchi : chi5 (a : ZMod (5 * r)).val = chi5 (b : ZMod (5 * r)).val := by
    have hs := congrArg (fun f : Fg r (Ar r) ≃+* Fg r (Ar r) =>
      f (sqrtA (Kg r) ((Ar r : ℤ) : Kg r))) hab
    rw [hρs a, hρs b] at hs
    have hcancel := mul_right_cancel₀ (sqrtA_ne_zero (r := r) (A := Ar r)) hs
    have : CharZero (Fg r (Ar r)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (Fg r (Ar r))).injective
    exact Int.cast_injective hcancel
  rw [chi5Omega_apply_unit, chi5Omega_apply_unit, hk, hchi]

/-- **KN-D2 (packaged for general odd `ν`)**: `chi5Omega r ν` satisfies all five character
hypotheses (`hprim`, `hodd`, `hfac`, `hχ`, `hω`) of `not_clNonzeroStd_of_mazurWiles`. -/
theorem KN_D2 {r : ℕ} [Fact r.Prime] [NeZero r] (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    (ρ : (ZMod (5 * r))ˣ → (Fg r (Ar r) ≃+* Fg r (Ar r)))
    (hρζ : ∀ (a : (ZMod (5 * r))ˣ) (ζ : Kg r), IsPrimitiveRoot ζ r →
      ρ a (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^
        ((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) : ZMod r).val)
    (hρs : ∀ a : (ZMod (5 * r))ˣ, ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
      = (chi5 (a : ZMod (5 * r)).val : Fg r (Ar r)) * sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
    (ν : ℤ) (hν : Odd ν) :
    ∃ χ : DirichletCharacter ℤ_[r] (5 * r),
      χ.IsPrimitive ∧ χ.Odd ∧
      (∀ a b : (ZMod (5 * r))ˣ, ρ a = ρ b → χ (a : ZMod (5 * r)) = χ (b : ZMod (5 * r))) ∧
      (∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (χ (a : ZMod (5 * r)))
        = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
          (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ ν : (ZMod r)ˣ) : ZMod r)) ∧
      (∃ a : (ZMod (5 * r))ˣ,
        PadicInt.toZMod (χ (a : ZMod (5 * r))) ≠ (((a : ZMod (5 * r)).val : ℕ) : ZMod r)) :=
  ⟨chi5Omega r ν, KN_D2_hprim_odd h7 hν, KN_D2_hodd h7 hν,
    KN_D2_hfac ν ρ hρζ hρs, KN_D2_hχ ν, KN_D2_hω h7 ν⟩

/-- **KN-D2 at `ν = -1`**: `chi5Omega r (-1)` satisfies all five character hypotheses of
`not_clNonzeroStd_neg_one_of_mazurWiles`. -/
theorem KN_D2_neg_one {r : ℕ} [Fact r.Prime] [NeZero r] (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    (ρ : (ZMod (5 * r))ˣ → (Fg r (Ar r) ≃+* Fg r (Ar r)))
    (hρζ : ∀ (a : (ZMod (5 * r))ˣ) (ζ : Kg r), IsPrimitiveRoot ζ r →
      ρ a (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^
        ((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) : ZMod r).val)
    (hρs : ∀ a : (ZMod (5 * r))ˣ, ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
      = (chi5 (a : ZMod (5 * r)).val : Fg r (Ar r)) * sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) :
    ∃ χ : DirichletCharacter ℤ_[r] (5 * r),
      χ.IsPrimitive ∧ χ.Odd ∧
      (∀ a b : (ZMod (5 * r))ˣ, ρ a = ρ b → χ (a : ZMod (5 * r)) = χ (b : ZMod (5 * r))) ∧
      (∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (χ (a : ZMod (5 * r)))
        = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
          (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ (-1 : ℤ) : (ZMod r)ˣ) : ZMod r)) ∧
      (∃ a : (ZMod (5 * r))ˣ,
        PadicInt.toZMod (χ (a : ZMod (5 * r))) ≠ (((a : ZMod (5 * r)).val : ℕ) : ZMod r)) :=
  KN_D2 h7 ρ hρζ hρs (-1) ⟨-1, by ring⟩

end KND2

/-! ## 3. Assembled consequences for G11 and G12 (odd `ν`) -/

section Consequences

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r]

/-- **G11's standard statement from `Known.MazurWilesUnit` alone**, with KN-D1, KN-D2, KN-D3
(`n = 2`) and KN-D4 all discharged: `¬ClNonzeroStd r (Ar r) (-1)`. -/
theorem not_clNonzeroStd_neg_one_of_known (hMW : Known.MazurWilesUnit) (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))] :
    ¬ClNonzeroStd r (Ar r) (-1) := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  have : NeZero ((5 * r : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne (5 * r)⟩
  obtain ⟨ξ, hξ, ι, ρ, hρ, hρζ, hρs⟩ := KN_D1 (r := r) h7
  obtain ⟨χ, hprim, hodd, hfac, hχ, hω⟩ := KN_D2_neg_one (r := r) h7 ρ hρζ hρs
  exact not_clNonzeroStd_neg_one_of_mazurWiles hMW h7 (CyclotomicField (5 * r) ℚ)
    ξ hξ ι ρ hρ hρζ hρs χ hprim hodd hfac hχ hω

/-- **The skeleton's G11 (`G11_class_group_minus_one`) from `Known.MazurWilesUnit` alone**, word
for word. -/
theorem G11_of_mazurWiles [Fact (Odd r)] (hMW : Known.MazurWilesUnit)
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClMinusOne :=
  G11_of_std (not_clNonzeroStd_neg_one_of_known hMW h7) h7 hC2 S a 𝔇 b

omit [NeZero r] in
/-- A rational `q` with `‖(q : ℚ_[r])‖ ≤ 1` whose numerator is not divisible by `r` has `r`-adic
norm `1`. -/
theorem norm_rat_eq_one_of_le_one_of_not_dvd_num {q : ℚ} (hle : ‖(q : ℚ_[r])‖ ≤ 1)
    (hnum : ¬(r : ℤ) ∣ q.num) :
    ‖(q : ℚ_[r])‖ = 1 := by
  apply le_antisymm hle
  have hn1 : ‖(q.num : ℚ_[r])‖ = 1 := by
    have h := norm_eq_one_of_toZMod_ne_zero (r := r) (x := (q.num : ℤ_[r])) (by
      rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hnum)
    rwa [PadicInt.norm_def, PadicInt.coe_intCast] at h
  have hd_le : ‖(q.den : ℚ_[r])‖ ≤ 1 := by
    rw [← PadicInt.coe_natCast, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one _
  have hd_pos : 0 < ‖(q.den : ℚ_[r])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_nz)
  rw [Rat.cast_def, norm_div, hn1, le_div_iff₀ hd_pos, one_mul]
  exact hd_le

/-- **The odd branch `hodd` of `G12_of_parts`**, from `Known.MazurWilesUnit`, `BernoulliTest r`
(C4), and `H5Reduced r n` for even `2 ≤ n ≤ r - 1`: for every odd `ν`,
`¬ClNonzeroStd r (Ar r) ν`. -/
theorem not_clNonzeroStd_odd_of_mazurWiles (hMW : Known.MazurWilesUnit) (h7 : 7 ≤ r)
    (hC4 : BernoulliTest r)
    (hH5 : ∀ n, 2 ≤ n → n ≤ r - 1 → Even n → H5Reduced r n)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r (Ar r))]
    (ν : ℤ) (hν : Odd ν) :
    ¬ClNonzeroStd r (Ar r) ν := by
  have : NeZero (5 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  have : NeZero ((5 * r : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne (5 * r)⟩
  -- Reduce `1 - ν` modulo `r - 1` to an even `n` with `2 ≤ n ≤ r - 1`
  have hrodd : Odd r := hr.out.odd_of_ne_two (by omega)
  set d : ℤ := ((r - 1 : ℕ) : ℤ) with hd_def
  have hd_pos : 0 < d := by omega
  set m : ℤ := (1 - ν) % d with hm_def
  have hm_nonneg : 0 ≤ m := Int.emod_nonneg _ (by omega)
  have hm_lt : m < d := Int.emod_lt_of_pos _ hd_pos
  have hdiv : m + d * ((1 - ν) / d) = 1 - ν := Int.emod_add_mul_ediv (1 - ν) d
  have hm_even : Even m := by
    obtain ⟨kr, hkr⟩ := hrodd
    obtain ⟨kν, hkν⟩ := hν
    have hd2 : d = 2 * (kr : ℤ) := by rw [hd_def, hkr]; omega
    refine ⟨-kν - (kr : ℤ) * ((1 - ν) / d), ?_⟩
    linear_combination hdiv - ((1 - ν) / d) * hd2 - hkν
  set n : ℕ := if m = 0 then r - 1 else m.toNat with hn_def
  have hn2 : 2 ≤ n := by
    by_cases hm0 : m = 0
    · simp [hn_def, hm0]; omega
    · simp only [hn_def, hm0, ite_false]
      obtain ⟨km, hkm⟩ := hm_even
      omega
  have hnr : n ≤ r - 1 := by
    by_cases hm0 : m = 0
    · simp [hn_def, hm0]
    · simp only [hn_def, hm0, ite_false]; omega
  have hn_even : Even n := by
    by_cases hm0 : m = 0
    · simp only [hn_def, hm0, ite_true]
      obtain ⟨kr, hkr⟩ := hrodd
      exact ⟨kr, by omega⟩
    · simp only [hn_def, hm0, ite_false]
      obtain ⟨km, hkm⟩ := hm_even
      exact ⟨km.toNat, by omega⟩
  have hcongr : d ∣ ν - ((1 : ℤ) - n) := by
    by_cases hm0 : m = 0
    · simp only [hn_def, hm0, ite_true]
      rw [hm0, zero_add] at hdiv
      refine ⟨1 - (1 - ν) / d, ?_⟩
      rw [← hd_def]
      linarith
    · simp only [hn_def, hm0, ite_false]
      have hmn : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
      rw [hmn]
      refine ⟨-((1 - ν) / d), ?_⟩
      linarith
  have hχeq : chi5Omega r ν = chi5Omega r ((1 : ℤ) - n) := chi5Omega_congr_mod hcongr
  -- Compute `‖B1 (chi5Omega r ν)⁻¹‖ = 1` from `H5Reduced r n` and `BernoulliTest r`
  have hred : H5Reduced r n := hH5 n hn2 hnr hn_even
  have hc := KN_D3_of_reduced hn2 (chi5Omega r ((1 : ℤ) - n)) (KN_D2_hχ ((1 : ℤ) - n)) hred
  obtain ⟨_, _, _, _, hβ_le, -⟩ := hred
  have hnn : ¬r ∣ n := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnorm_n : ‖(n : ℚ_[r])‖ = 1 := norm_natCast_eq_one hnn
  have hBq_le : ‖(Bchi5 n : ℚ_[r])‖ ≤ 1 := by
    have : ‖((Bchi5 n / n : ℚ) : ℚ_[r])‖ = ‖(Bchi5 n : ℚ_[r])‖ := by
      rw [Rat.cast_div, Rat.cast_natCast, norm_div, hnorm_n, div_one]
    rwa [← this]
  have hBq_one : ‖(Bchi5 n : ℚ_[r])‖ = 1 :=
    norm_rat_eq_one_of_le_one_of_not_dvd_num hBq_le (hC4 n hn2 hnr hn_even)
  have hβ_one : ‖((Bchi5 n / n : ℚ) : ℚ_[r])‖ = 1 := by
    rw [Rat.cast_div, Rat.cast_natCast, norm_div, hBq_one, hnorm_n, div_one]
  set β := ((Bchi5 n / n : ℚ) : ℚ_[r])
  have hB : ‖B1 (chi5Omega r ν)⁻¹‖ = 1 := by
    rw [hχeq]
    apply le_antisymm
    · calc ‖B1 (chi5Omega r ((1 : ℤ) - n))⁻¹‖
          = ‖(B1 (chi5Omega r ((1 : ℤ) - n))⁻¹ - β) + β‖ := by rw [sub_add_cancel]
        _ ≤ max ‖B1 (chi5Omega r ((1 : ℤ) - n))⁻¹ - β‖ ‖β‖ := Padic.nonarchimedean _ _
        _ ≤ 1 := max_le hc.le hβ_one.le
    · by_contra hlt
      push Not at hlt
      have : ‖β‖ < 1 := calc
        ‖β‖ = ‖B1 (chi5Omega r ((1 : ℤ) - n))⁻¹ + -(B1 (chi5Omega r ((1 : ℤ) - n))⁻¹ - β)‖ := by
          ring_nf
        _ ≤ max ‖B1 (chi5Omega r ((1 : ℤ) - n))⁻¹‖
              ‖-(B1 (chi5Omega r ((1 : ℤ) - n))⁻¹ - β)‖ := Padic.nonarchimedean _ _
        _ < 1 := by rw [norm_neg]; exact max_lt hlt hc
      rw [hβ_one] at this
      exact lt_irrefl _ this
  obtain ⟨ξ, hξ, ι, ρ, hρ, hρζ, hρs⟩ := KN_D1 (r := r) h7
  exact not_clNonzeroStd_of_mazurWiles hMW h7 (CyclotomicField (5 * r) ℚ)
    ξ hξ ι ρ hρ hρζ hρs ν (chi5Omega r ν) (KN_D2_hprim_odd h7 hν) (KN_D2_hodd h7 hν)
    (KN_D2_hfac ν ρ hρζ hρs) (KN_D2_hχ ν) (KN_D2_hω h7 ν) hB (hdeg_of_KN_D4 (by omega))

end Consequences

end GenFermat.Bridge

end
