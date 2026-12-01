/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The two-level global argument, as module algebra

Nothing here is about a curve, a class group or an exponent. This file proves
one statement of abstract algebra, the shape of the global step of the fifth-powers argument, so that the step can later be
applied to concrete groups. It proves no case of `GenFermat.Conjecture` and removes no hypothesis
from any theorem of this repository. Every proof is complete. The statements have **not been
independently reviewed**.

## Setting

`O` is a commutative ring and `lam : O`. A natural number `n` is a unit times a power of `lam` in
`O` (in the application `n = r` is prime and the power is `r - 1`). `JK` and `JL` are `O`-modules
and `ι : JK →ₗ[O] JL` is `O`-linear. There is a family of "symmetries" indexed by `G`: each `σ`
acts on `O` by a ring endomorphism, with `σ lam = u σ * lam` for a unit `u σ`; on `JK` by an
additive map that is semilinear (`σ (c • x) = σ c • σ x`); and on `JL` by an additive map; `ι`
commutes with them. An element is *fixed* when every `σ` fixes it.

## Hypotheses (each is an explicit argument; none is a definition of this file)

* (TF) `lam • x = 0 → x = 0` in `JK` and in `JL`.
* (SAT) if `ι D` is `lam` times an element of `JL` then `D` is `lam` times an element of `JK`.
* (EIG) an `E₁ : JK` with `σ E₁ = (u σ)⁻¹ • E₁` for every `σ` is `lam` times an element of `JK`.
* `φ₁ φ₂ : JL → ZMod n`, additive on fixed elements; a fixed `E` with `φ₁ E = 0` is `lam` times
  an element of `JL`; `φ₂` vanishes on every fixed element that is `lam ^ 2` times an element.

## Results

* `GenFermat.TwoLevel.sat_pow`: (SAT) and (TF) in `JL` give saturation at every level: if `ι D` is
  `lam ^ k` times an element then so is `D`.
* `GenFermat.TwoLevel.exists_fixed_root`: if `D` is fixed and `ι D = n ^ k • Q`, then `Q = ι Q'` for a
  fixed `Q' : JK` with `D = n ^ k • Q'`.
* `GenFermat.TwoLevel.det_eq_zero_of_maps`: for fixed `D`, `D₀ : JK` and `Q : JL` with
  `ι D = n ^ k • Q`: `φ₁ (ι D₀) * φ₂ Q - φ₁ Q * φ₂ (ι D₀) = 0`.
* `GenFermat.TwoLevel.det_eq_zero`: the same statement in the form written in the specification: `G` a monoid acting
  through `MulSemiringAction` and `DistribMulAction`, `n = r` prime, `r = v * lam ^ (r - 1)`,
  `φ₁`, `φ₂` additive maps on `FixedPoints.addSubgroup G JL`, (EIG) in its congruence form, and
  the exponent `m + 1`.

`det_eq_zero_of_maps` assumes strictly less than the specification wrote: `G` is any index type (no group
law is used); `n` need not be prime and the exponent of `lam` is arbitrary; the action on `JL`
need not be semilinear; `Q` need not be assumed fixed (it follows); (EIG) is needed only for
exact eigenvectors; the exponent `k` may be `0`.
-/

@[expose] public section

namespace GenFermat.TwoLevel

variable {O JK JL : Type*} [CommRing O] [AddCommGroup JK] [Module O JK]
  [AddCommGroup JL] [Module O JL]

/-! ### Torsion -/

/-- A unit of `O` kills nothing. -/
theorem eq_zero_of_unit_smul_eq_zero {J : Type*} [AddCommGroup J] [Module O J] (w : Oˣ) (x : J)
    (h : (w : O) • x = 0) : x = 0 := by
  have h1 : ((w⁻¹ : Oˣ) : O) • ((w : O) • x) = 0 := by rw [h, smul_zero]
  rwa [smul_smul, Units.inv_mul, one_smul] at h1

/-- If `lam` kills nothing in `J`, no power of `lam` does. -/
theorem eq_zero_of_pow_smul_eq_zero {J : Type*} [AddCommGroup J] [Module O J] (lam : O)
    (hT : ∀ x : J, lam • x = 0 → x = 0) (k : ℕ) (x : J) (h : lam ^ k • x = 0) : x = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_smul] at h
    exact ih (hT _ h)

/-- If `lam` kills nothing in `J` and the natural number `n` is a unit times a power of `lam`,
no power of `n` kills anything in `J`. -/
theorem eq_zero_of_natCast_pow_smul_eq_zero {J : Type*} [AddCommGroup J] [Module O J] (lam : O)
    (n e : ℕ) (v : Oˣ) (hn : (n : O) = v * lam ^ e) (hT : ∀ x : J, lam • x = 0 → x = 0)
    (k : ℕ) (x : J) (h : (n : O) ^ k • x = 0) : x = 0 := by
  rw [hn, mul_pow, ← pow_mul, mul_smul, ← Units.val_pow_eq_pow_val] at h
  exact eq_zero_of_pow_smul_eq_zero lam hT _ x (eq_zero_of_unit_smul_eq_zero _ _ h)

/-! ### Saturation at every level -/

/-- **Saturation at every level** (the two-level argument). If `lam` kills nothing in `JL` and `ι` detects
divisibility by `lam`, then `ι` detects divisibility by every power of `lam`. The torsion
hypothesis is used at every step after the first and cannot be dropped. -/
theorem sat_pow (lam : O) (ι : JK →ₗ[O] JL) (hTL : ∀ x : JL, lam • x = 0 → x = 0)
    (hSAT : ∀ D : JK, (∃ y : JL, ι D = lam • y) → ∃ D₁ : JK, D = lam • D₁) (k : ℕ) (D : JK)
    (h : ∃ y : JL, ι D = lam ^ k • y) : ∃ D₁ : JK, D = lam ^ k • D₁ := by
  induction k generalizing D with
  | zero => exact ⟨D, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := h
    obtain ⟨D₁, rfl⟩ := hSAT D ⟨lam ^ k • y, by rw [hy, pow_succ', mul_smul]⟩
    have h0 : lam • (ι D₁ - lam ^ k • y) = 0 := by
      rw [smul_sub, ← map_smul, hy, pow_succ', mul_smul, sub_self]
    obtain ⟨D₂, rfl⟩ := ih D₁ ⟨y, sub_eq_zero.mp (hTL _ h0)⟩
    exact ⟨D₂, by rw [pow_succ', mul_smul]⟩

/-! ### The local root is global and fixed -/

/-- **The local root comes from a fixed global element** (the two-level argument). If `D : JK` is fixed
by every `σ` and `ι D` is `n ^ k` times some `Q : JL`, then `Q` is the image of a fixed
`Q' : JK`, and `D = n ^ k • Q'`. -/
theorem exists_fixed_root {G : Type*} (lam : O) (n e : ℕ) (v : Oˣ)
    (hn : (n : O) = v * lam ^ e) (sO : G → O →+* O) (sK : G → JK →+ JK)
    (hsK : ∀ (σ : G) (c : O) (x : JK), sK σ (c • x) = sO σ c • sK σ x) (ι : JK →ₗ[O] JL)
    (hTK : ∀ x : JK, lam • x = 0 → x = 0) (hTL : ∀ x : JL, lam • x = 0 → x = 0)
    (hSAT : ∀ D : JK, (∃ y : JL, ι D = lam • y) → ∃ D₁ : JK, D = lam • D₁) (k : ℕ) (D : JK)
    (hD : ∀ σ, sK σ D = D) (Q : JL) (hDQ : ι D = (n : O) ^ k • Q) :
    ∃ Q' : JK, (∀ σ, sK σ Q' = Q') ∧ ι Q' = Q ∧ D = (n : O) ^ k • Q' := by
  have hpow : (n : O) ^ k = ((v ^ k : Oˣ) : O) * lam ^ (e * k) := by
    rw [hn, mul_pow, ← pow_mul, Units.val_pow_eq_pow_val]
  obtain ⟨Q₁, hQ₁⟩ := sat_pow lam ι hTL hSAT (e * k) D
    ⟨((v ^ k : Oˣ) : O) • Q, by rw [hDQ, hpow, smul_smul, mul_comm]⟩
  have hDQ' : D = (n : O) ^ k • (((v ^ k)⁻¹ : Oˣ) : O) • Q₁ := by
    rw [hQ₁, hpow, smul_smul, mul_right_comm, Units.mul_inv, one_mul]
  refine ⟨(((v ^ k)⁻¹ : Oˣ) : O) • Q₁, fun σ => ?_, ?_, hDQ'⟩
  · have h0 : (n : O) ^ k • (sK σ ((((v ^ k)⁻¹ : Oˣ) : O) • Q₁) - (((v ^ k)⁻¹ : Oˣ) : O) • Q₁)
        = 0 := by
      have h1 := hD σ
      rw [hDQ', hsK, map_pow, map_natCast] at h1
      rw [smul_sub, h1, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_natCast_pow_smul_eq_zero lam n e v hn hTK k _ h0)
  · have h0 : (n : O) ^ k • (ι ((((v ^ k)⁻¹ : Oˣ) : O) • Q₁) - Q) = 0 := by
      rw [smul_sub, ← map_smul, ← hDQ', hDQ, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_natCast_pow_smul_eq_zero lam n e v hn hTL k _ h0)

/-! ### Maps that are additive on fixed elements -/

/-- A map that is additive on the elements fixed by a family of additive maps sends an integer
combination of two fixed elements to the same combination of the values. -/
theorem map_zsmul_sub_zsmul_of_fixed {G J A : Type*} [AddCommGroup J] [AddCommGroup A]
    (s : G → J →+ J) (φ : J → A)
    (hadd : ∀ x y : J, (∀ σ, s σ x = x) → (∀ σ, s σ y = y) → φ (x + y) = φ x + φ y) (a b : ℤ)
    (x y : J) (hx : ∀ σ, s σ x = x) (hy : ∀ σ, s σ y = y) :
    φ (a • x - b • y) = a • φ x - b • φ y := by
  let S : AddSubgroup J :=
    { carrier := {z | ∀ σ, s σ z = z}
      add_mem' := fun {z w} hz hw σ => by rw [map_add, hz σ, hw σ]
      zero_mem' := fun σ => map_zero _
      neg_mem' := fun {z} hz σ => by rw [map_neg, hz σ] }
  let Φ : S →+ A := AddMonoidHom.mk' (fun z => φ z) (fun z w => hadd z w z.2 w.2)
  have h1 : Φ (a • ⟨x, hx⟩ - b • ⟨y, hy⟩) = a • Φ ⟨x, hx⟩ - b • Φ ⟨y, hy⟩ := by
    rw [map_sub, map_zsmul, map_zsmul]
  exact h1

/-! ### The two-level argument -/

/-- **The two-level argument, for a family of maps** (the two-level argument).

`n` is a unit times a power of `lam`. Each `σ` acts on `O` by a ring endomorphism multiplying
`lam` by the unit `u σ`, on `JK` by a semilinear additive map and on `JL` by an additive map;
`ι : JK → JL` is linear and commutes with them. Assume: `lam` kills nothing in `JK` or `JL`;
(SAT); (EIG) for exact eigenvectors; `φ₁`, `φ₂` are additive on fixed elements, a fixed element
of `JL` in the kernel of `φ₁` is divisible by `lam`, and `φ₂` vanishes on fixed elements
divisible by `lam ^ 2`. Then for fixed `D`, `D₀ : JK` and any `Q : JL` with `ι D = n ^ k • Q`,
the determinant `φ₁ (ι D₀) * φ₂ Q - φ₁ Q * φ₂ (ι D₀)` is zero. -/
theorem det_eq_zero_of_maps {G : Type*} (lam : O) (n e : ℕ) (v : Oˣ)
    (hn : (n : O) = v * lam ^ e) (sO : G → O →+* O) (u : G → Oˣ)
    (hu : ∀ σ, sO σ lam = u σ * lam) (sK : G → JK →+ JK)
    (hsK : ∀ (σ : G) (c : O) (x : JK), sK σ (c • x) = sO σ c • sK σ x) (sL : G → JL →+ JL)
    (ι : JK →ₗ[O] JL) (hι : ∀ (σ : G) (x : JK), ι (sK σ x) = sL σ (ι x))
    (hTK : ∀ x : JK, lam • x = 0 → x = 0) (hTL : ∀ x : JL, lam • x = 0 → x = 0)
    (hSAT : ∀ D : JK, (∃ y : JL, ι D = lam • y) → ∃ D₁ : JK, D = lam • D₁)
    (hEIG : ∀ E₁ : JK, (∀ σ, sK σ E₁ = (↑(u σ)⁻¹ : O) • E₁) → ∃ y : JK, E₁ = lam • y)
    (φ₁ φ₂ : JL → ZMod n)
    (hφ₁add : ∀ x y : JL, (∀ σ, sL σ x = x) → (∀ σ, sL σ y = y) → φ₁ (x + y) = φ₁ x + φ₁ y)
    (hφ₂add : ∀ x y : JL, (∀ σ, sL σ x = x) → (∀ σ, sL σ y = y) → φ₂ (x + y) = φ₂ x + φ₂ y)
    (hφ₁ : ∀ E : JL, (∀ σ, sL σ E = E) → φ₁ E = 0 → ∃ y : JL, E = lam • y)
    (hφ₂ : ∀ E : JL, (∀ σ, sL σ E = E) → (∃ y : JL, E = lam ^ 2 • y) → φ₂ E = 0) (k : ℕ)
    (D D₀ : JK) (hD : ∀ σ, sK σ D = D) (hD₀ : ∀ σ, sK σ D₀ = D₀) (Q : JL)
    (hDQ : ι D = (n : O) ^ k • Q) : φ₁ (ι D₀) * φ₂ Q - φ₁ Q * φ₂ (ι D₀) = 0 := by
  -- the local root is the image of a fixed global element
  obtain ⟨Q', hQ', rfl, -⟩ :=
    exists_fixed_root lam n e v hn sO sK hsK ι hTK hTL hSAT k D hD Q hDQ
  have hfQ : ∀ σ, sL σ (ι Q') = ι Q' := fun σ => by rw [← hι, hQ' σ]
  have hfD₀ : ∀ σ, sL σ (ι D₀) = ι D₀ := fun σ => by rw [← hι, hD₀ σ]
  -- integer lifts of the two values of `φ₁`
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (a : ZMod n) = φ₁ (ι D₀) := ⟨_, ZMod.intCast_zmod_cast _⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (b : ZMod n) = φ₁ (ι Q') := ⟨_, ZMod.intCast_zmod_cast _⟩
  -- the combination killed by `φ₁`
  obtain ⟨E, hEdef⟩ : ∃ E : JK, E = a • Q' - b • D₀ := ⟨_, rfl⟩
  have hE : ∀ σ, sK σ E = E := fun σ => by
    rw [hEdef, map_sub, map_zsmul, map_zsmul, hQ' σ, hD₀ σ]
  have hιE : ι E = a • ι Q' - b • ι D₀ := by rw [hEdef, map_sub, map_zsmul, map_zsmul]
  have hfE : ∀ σ, sL σ (ι E) = ι E := fun σ => by rw [← hι, hE σ]
  have h1 : φ₁ (ι E) = 0 := by
    rw [hιE, map_zsmul_sub_zsmul_of_fixed sL φ₁ hφ₁add a b _ _ hfQ hfD₀, zsmul_eq_mul,
      zsmul_eq_mul, ha, hb]
    ring
  -- level one: `E` is divisible by `lam`
  obtain ⟨y, hy⟩ := hφ₁ (ι E) hfE h1
  obtain ⟨E₁, hE₁⟩ := hSAT E ⟨y, hy⟩
  -- the quotient is an exact eigenvector
  have heig : ∀ σ, sK σ E₁ = (↑(u σ)⁻¹ : O) • E₁ := by
    intro σ
    have h2 := hE σ
    rw [hE₁, hsK, hu] at h2
    have h0 : lam • ((u σ : O) • sK σ E₁ - E₁) = 0 := by
      rw [smul_sub, smul_smul, mul_comm, h2, sub_self]
    have h3 : (u σ : O) • sK σ E₁ = E₁ := sub_eq_zero.mp (hTK _ h0)
    calc sK σ E₁ = (↑(u σ)⁻¹ : O) • ((u σ : O) • sK σ E₁) := by
          rw [smul_smul, Units.inv_mul, one_smul]
      _ = (↑(u σ)⁻¹ : O) • E₁ := by rw [h3]
  -- level two: `E` is divisible by `lam ^ 2`
  obtain ⟨E₂, hE₂⟩ := hEIG E₁ heig
  have h4 : φ₂ (ι E) = 0 :=
    hφ₂ (ι E) hfE ⟨ι E₂, by rw [hE₁, hE₂, map_smul, map_smul, smul_smul, pow_two]⟩
  rw [hιE, map_zsmul_sub_zsmul_of_fixed sL φ₂ hφ₂add a b _ _ hfQ hfD₀, zsmul_eq_mul,
    zsmul_eq_mul, ha, hb] at h4
  exact h4

/-- **The two-level argument, as stated in the specification** (target S2).

`G` is a monoid acting on the commutative ring `O` by ring endomorphisms and on the `O`-modules
`JK`, `JL` by additive maps; both actions on the modules are semilinear; `ι : JK → JL` is linear
and equivariant. `r` is a prime with `r = v * lam ^ (r - 1)` for a unit `v`, and
`σ • lam = u σ * lam` for units `u σ`. Assume: `lam` kills nothing in `JK` or `JL`; (SAT) if
`ι D` is divisible by `lam` in `JL` then `D` is divisible by `lam` in `JK`; (EIG) if
`σ • E₁ - (u σ)⁻¹ • E₁` is divisible by `lam` for every `σ` then `E₁` is divisible by `lam`;
`φ₁`, `φ₂` are additive maps from the fixed points of `JL` to `ZMod r`, an element of the
kernel of `φ₁` is divisible by `lam` in `JL`, and `φ₂` vanishes on fixed points divisible by
`lam ^ 2` in `JL`. Then for fixed points `D`, `D₀` of `JK` and `Q`, `R₀` of `JL` with
`ι D = r ^ (m + 1) • Q` and `ι D₀ = R₀`: `φ₁ R₀ * φ₂ Q - φ₁ Q * φ₂ R₀ = 0`.

Two of the hypotheses the specification lists are not used and are kept only so that the statement is the
one written there: that `r` is prime (`_hr`) and that the action on `JL` is semilinear
(`_hsL`). -/
theorem det_eq_zero {G : Type*} [Monoid G] [MulSemiringAction G O] [DistribMulAction G JK]
    [DistribMulAction G JL] (r : ℕ) (_hr : r.Prime) (lam : O) (v : Oˣ)
    (hrv : (r : O) = v * lam ^ (r - 1)) (u : G → Oˣ) (hu : ∀ σ : G, σ • lam = u σ * lam)
    (hsK : ∀ (σ : G) (c : O) (x : JK), σ • c • x = (σ • c) • σ • x)
    (_hsL : ∀ (σ : G) (c : O) (x : JL), σ • c • x = (σ • c) • σ • x) (ι : JK →ₗ[O] JL)
    (hι : ∀ (σ : G) (x : JK), ι (σ • x) = σ • ι x) (hTK : ∀ x : JK, lam • x = 0 → x = 0)
    (hTL : ∀ x : JL, lam • x = 0 → x = 0)
    (hSAT : ∀ D : JK, (∃ y : JL, ι D = lam • y) → ∃ D₁ : JK, D = lam • D₁)
    (hEIG : ∀ E₁ : JK, (∀ σ : G, ∃ y : JK, σ • E₁ - (↑(u σ)⁻¹ : O) • E₁ = lam • y) →
      ∃ y : JK, E₁ = lam • y)
    (φ₁ φ₂ : FixedPoints.addSubgroup G JL →+ ZMod r)
    (hφ₁ : ∀ E : FixedPoints.addSubgroup G JL, φ₁ E = 0 → ∃ y : JL, (E : JL) = lam • y)
    (hφ₂ : ∀ E : FixedPoints.addSubgroup G JL, (∃ y : JL, (E : JL) = lam ^ 2 • y) → φ₂ E = 0)
    (m : ℕ) (D D₀ : FixedPoints.addSubgroup G JK) (Q R₀ : FixedPoints.addSubgroup G JL)
    (hDQ : ι D = (r : O) ^ (m + 1) • (Q : JL)) (hR₀ : ι D₀ = R₀) :
    φ₁ R₀ * φ₂ Q - φ₁ Q * φ₂ R₀ = 0 := by
  classical
  -- extend the two maps by zero outside the fixed points
  let ψ : (FixedPoints.addSubgroup G JL →+ ZMod r) → JL → ZMod r := fun φ x =>
    if h : x ∈ FixedPoints.addSubgroup G JL then φ ⟨x, h⟩ else 0
  have hψ : ∀ (φ : FixedPoints.addSubgroup G JL →+ ZMod r) (x : JL)
      (hx : x ∈ FixedPoints.addSubgroup G JL), ψ φ x = φ ⟨x, hx⟩ :=
    fun φ x hx => dite_eq_left hx
  have hψadd : ∀ (φ : FixedPoints.addSubgroup G JL →+ ZMod r) (x y : JL),
      (∀ σ : G, σ • x = x) → (∀ σ : G, σ • y = y) → ψ φ (x + y) = ψ φ x + ψ φ y := by
    intro φ x y hx hy
    rw [hψ φ (x + y) ((FixedPoints.addSubgroup G JL).add_mem hx hy), hψ φ x hx, hψ φ y hy]
    exact map_add φ ⟨x, hx⟩ ⟨y, hy⟩
  have key := det_eq_zero_of_maps (G := G) lam r (r - 1) v hrv
    (fun σ => MulSemiringAction.toRingHom G O σ) u hu
    (fun σ => DistribSMul.toAddMonoidHom JK σ) hsK
    (fun σ => DistribSMul.toAddMonoidHom JL σ) ι hι hTK hTL hSAT
    (fun E₁ h => hEIG E₁ fun σ => ⟨0, by rw [smul_zero, sub_eq_zero]; exact h σ⟩)
    (ψ φ₁) (ψ φ₂) (hψadd φ₁) (hψadd φ₂)
    (fun E hE h => hφ₁ ⟨E, hE⟩ (by rw [← hψ φ₁ E hE]; exact h))
    (fun E hE h => by rw [hψ φ₂ E hE]; exact hφ₂ ⟨E, hE⟩ h)
    (m + 1) D D₀ D.2 D₀.2 Q hDQ
  rw [hR₀, hψ φ₁ R₀ R₀.2, hψ φ₂ Q Q.2, hψ φ₁ Q Q.2, hψ φ₂ R₀ R₀.2] at key
  exact key

end GenFermat.TwoLevel
