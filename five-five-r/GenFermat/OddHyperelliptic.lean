/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-!
# The curve `y ^ 2 = x ^ ℓ + A` (`ℓ` odd) and its group, as a class group

Scaffolding: textbook mathematics, put into Lean so that later statements about "the Jacobian"
of this curve have a Lean meaning. Every proof in this file is complete.

**What is and is not asserted.** This file defines a commutative ring and an abelian group and
proves properties of them. It does **not** construct a curve, a Jacobian variety or its group of
rational points, and it does not prove that the group defined here is that group.

## Definitions (all in the namespace `GenFermat.OddHyperelliptic`)

* `poly K ℓ A`: the polynomial `Y ^ 2 - (X ^ ℓ + A)` in `K[X][Y]`.
* `CoordRing K ℓ A`: the ring `K[X][Y] / (Y ^ 2 - (X ^ ℓ + A))`, with `CoordRing.x`, `CoordRing.y`.
* `polyY K ℓ A`, `CoordRingY K ℓ A`: the same ring presented over the other variable,
  `K[Y][X] / (X ^ ℓ - (Y ^ 2 - A))`, and `swap`, the isomorphism between the two.
* `IsSmooth K ℓ A`: the hypothesis `2 * ℓ * A ≠ 0` in `K`. Oddness of `ℓ` is `Fact (Odd ℓ)`.
* `conj`: the involution `y ↦ -y`. `scaleEquiv c hc`: the automorphism `x ↦ c * x` for
  `c ^ ℓ = 1`.
* `J K ℓ A`: the class group of `CoordRing K ℓ A`, written additively. `J.equivY`: the same group
  from the second presentation.
* `pointIdeal x₀ y₀`: the ideal `(x - x₀, y - y₀)`; `evalAt x₀ y₀ h`: evaluation at a point of
  the curve; `ofPoint x₀ y₀`: the class of `pointIdeal x₀ y₀` in `J K ℓ A`.
* `CoordRing.map f`, `J.map f`: the maps induced by a homomorphism of fields `f : K →+* K'`.
* `J.zeta ζ hζ`: the action of an `ℓ`-th root of unity on `J K ℓ A`.

## Results

* `instIsDomainCoordRing`: the ring is a domain (`ℓ` odd; nothing else).
* `finrank_coordRing`, `exists_rep`, `rep_eq_zero`: free of rank 2 over `K[X]`, basis `1, y`.
* `finrank_coordRingY`, `swap`: free of rank `ℓ` over `K[y]`.
* `exists_of_isIntegral`, `instIsDedekindDomainCoordRing`, `instIsDedekindDomainCoordRingY`:
  integrally closed, hence a Dedekind domain (`ℓ` odd and `2 * ℓ * A ≠ 0`).
* `pointIdeal_isMaximal`, `pointIdeal_eq_top`, `ofPoint_eq_zero`: the ideal of a point of the
  curve is maximal; for a pair off the curve it is the unit ideal and the class is `0`.
* `J.map_ofPoint`, `J.zeta_ofPoint`: the two maps on the classes of points.
-/

@[expose] public section

open Polynomial

namespace GenFermat.OddHyperelliptic

universe u v

/-! ### The ring -/

section Defs

variable (K : Type u) [Field K] (ℓ : ℕ) (A : K)

/-- The polynomial `Y ^ 2 - (X ^ ℓ + A)`, as a polynomial in `Y` over `K[X]`. -/
noncomputable def poly : K[X][X] := X ^ 2 - C (X ^ ℓ + C A)

/-- The affine coordinate ring `K[X][Y] / (Y ^ 2 - (X ^ ℓ + A))` of the curve
`y ^ 2 = x ^ ℓ + A`. It is a `K[X]`-algebra (and a `K`-algebra) through `AdjoinRoot`. -/
abbrev CoordRing : Type u := AdjoinRoot (poly K ℓ A)

/-- The function `x` in the coordinate ring. -/
noncomputable abbrev CoordRing.x : CoordRing K ℓ A := AdjoinRoot.of (poly K ℓ A) X

/-- The function `y` in the coordinate ring. -/
noncomputable abbrev CoordRing.y : CoordRing K ℓ A := AdjoinRoot.root (poly K ℓ A)

/-- The polynomial `X ^ ℓ - (Y ^ 2 - A)`, as a polynomial in `X` over `K[Y]`: the same curve
with the roles of the two variables exchanged. -/
noncomputable def polyY : K[X][X] := X ^ ℓ - C (X ^ 2 - C A)

/-- The same coordinate ring presented as `K[Y][X] / (X ^ ℓ - (Y ^ 2 - A))`. Its `K[X]`-algebra
structure from `AdjoinRoot` is the `K[y]`-algebra structure of the coordinate ring: the base
variable is `y`, and `AdjoinRoot.root` is `x`. -/
abbrev CoordRingY : Type u := AdjoinRoot (polyY K ℓ A)

/-- The hypothesis `2 * ℓ * A ≠ 0` in `K`: the characteristic is not `2`, does not divide `ℓ`,
and `A ≠ 0`. For `ℓ ≥ 2` this says exactly that the affine curve `y ^ 2 = x ^ ℓ + A` has no
singular point over an algebraic closure. -/
class IsSmooth : Prop where
  /-- `2 * ℓ * A ≠ 0` in `K`. -/
  ne_zero : (2 : K) * (ℓ : K) * A ≠ 0

end Defs

variable {K : Type u} [Field K] {ℓ : ℕ} {A : K}

theorem IsSmooth.two_ne_zero (h : IsSmooth K ℓ A) : (2 : K) ≠ 0 :=
  fun h2 => h.ne_zero (by rw [h2, zero_mul, zero_mul])

theorem IsSmooth.natCast_ne_zero (h : IsSmooth K ℓ A) : (ℓ : K) ≠ 0 :=
  fun h2 => h.ne_zero (by rw [h2, mul_zero, zero_mul])

theorem IsSmooth.const_ne_zero (h : IsSmooth K ℓ A) : A ≠ 0 :=
  fun h2 => h.ne_zero (by rw [h2, mul_zero])

theorem poly_monic : (poly K ℓ A).Monic :=
  monic_X_pow_sub_C _ (by norm_num)

theorem natDegree_poly : (poly K ℓ A).natDegree = 2 :=
  natDegree_X_pow_sub_C _

theorem degree_poly_ne_zero : (poly K ℓ A).degree ≠ 0 := by
  rw [degree_eq_natDegree poly_monic.ne_zero, natDegree_poly]
  norm_num

/-- `Y ^ 2 - (X ^ ℓ + A)` is irreducible when `ℓ` is odd, over any field (no condition on the
characteristic or on `A`): `X ^ ℓ + A` has odd degree, so it is not a square. -/
theorem irreducible_poly (hℓ : Odd ℓ) : Irreducible (poly K ℓ A) := by
  by_contra h
  obtain ⟨c₁, c₂, h0, h1⟩ :=
    (poly_monic.not_irreducible_iff_exists_add_mul_eq_coeff natDegree_poly).mp h
  have e0 : (poly K ℓ A).coeff 0 = -(X ^ ℓ + C A) := by
    rw [poly, coeff_sub, coeff_X_pow, coeff_C_zero]
    simp
  have e1 : (poly K ℓ A).coeff 1 = 0 := by
    rw [poly, coeff_sub, coeff_X_pow, coeff_C]
    simp
  rw [e0] at h0
  rw [e1] at h1
  have hc : c₂ = -c₁ := by linear_combination -h1
  subst hc
  have hsq : X ^ ℓ + C A = c₁ ^ 2 := by linear_combination -h0
  have hdeg := congrArg natDegree hsq
  rw [natDegree_X_pow_add_C, natDegree_pow] at hdeg
  obtain ⟨k, hk⟩ := hℓ
  omega

/-- **The coordinate ring is an integral domain** when `ℓ` is odd. -/
instance instIsDomainCoordRing [Fact (Odd ℓ)] : IsDomain (CoordRing K ℓ A) :=
  AdjoinRoot.isDomain_of_prime (irreducible_poly Fact.out).prime

/-! ### Free of rank 2 over `K[X]` -/

instance instFreeCoordRing : Module.Free K[X] (CoordRing K ℓ A) :=
  poly_monic.free_adjoinRoot

instance instFiniteCoordRing : Module.Finite K[X] (CoordRing K ℓ A) :=
  poly_monic.finite_adjoinRoot

instance instIsIntegralCoordRing : Algebra.IsIntegral K[X] (CoordRing K ℓ A) :=
  AdjoinRoot.isIntegral_of_monic poly_monic

/-- **The coordinate ring has rank 2 over `K[X]`.** -/
theorem finrank_coordRing : Module.finrank K[X] (CoordRing K ℓ A) = 2 := by
  rw [(AdjoinRoot.powerBasis' poly_monic).finrank, AdjoinRoot.powerBasis'_dim, natDegree_poly]

theorem of_injective :
    Function.Injective (AdjoinRoot.of (poly K ℓ A)) :=
  AdjoinRoot.of.injective_of_degree_ne_zero degree_poly_ne_zero

/-- The relation `y ^ 2 = x ^ ℓ + A`, in the form used by the proofs. -/
theorem root_sq :
    AdjoinRoot.root (poly K ℓ A) ^ 2 = AdjoinRoot.of (poly K ℓ A) (X ^ ℓ + C A) := by
  have h : AdjoinRoot.mk (poly K ℓ A) (X ^ 2 - C (X ^ ℓ + C A)) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

/-- **The relation `y ^ 2 = x ^ ℓ + A`** in the coordinate ring. -/
theorem CoordRing.y_sq :
    CoordRing.y K ℓ A ^ 2 = CoordRing.x K ℓ A ^ ℓ + algebraMap K (CoordRing K ℓ A) A := by
  rw [root_sq, AdjoinRoot.algebraMap_eq']
  simp [Polynomial.algebraMap_eq]

/-- Every element of the coordinate ring is `p(x) + q(x) * y`. -/
theorem exists_rep (z : CoordRing K ℓ A) :
    ∃ p q : K[X], z = AdjoinRoot.of _ p + AdjoinRoot.of _ q * AdjoinRoot.root _ := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  have hlt : (f %ₘ poly K ℓ A).natDegree < 2 := by
    have h1 : poly K ℓ A ≠ 1 := fun h => by
      have := natDegree_poly (K := K) (ℓ := ℓ) (A := A)
      rw [h, natDegree_one] at this
      omega
    simpa [natDegree_poly] using natDegree_modByMonic_lt f poly_monic h1
  have hr := eq_X_add_C_of_degree_le_one
    (degree_le_of_natDegree_le (Nat.lt_succ_iff.mp hlt))
  refine ⟨(f %ₘ poly K ℓ A).coeff 0, (f %ₘ poly K ℓ A).coeff 1, ?_⟩
  have hmk : AdjoinRoot.mk (poly K ℓ A) f = AdjoinRoot.mk (poly K ℓ A) (f %ₘ poly K ℓ A) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨f /ₘ poly K ℓ A, by
      have := modByMonic_add_div f (poly K ℓ A)
      linear_combination -this⟩
  rw [hmk]
  conv_lhs => rw [hr]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

/-- The representation `p(x) + q(x) * y` is unique: `1, y` are independent over `K[X]`. -/
theorem rep_eq_zero {p q : K[X]}
    (h : AdjoinRoot.of (poly K ℓ A) p + AdjoinRoot.of _ q * AdjoinRoot.root _ = 0) :
    p = 0 ∧ q = 0 := by
  have h' : AdjoinRoot.mk (poly K ℓ A) (C q * X + C p) = 0 := by
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    linear_combination h
  by_contra hne
  have hne0 : (C q * X + C p : K[X][X]) ≠ 0 := by
    intro h0
    apply hne
    have h1 := congrArg (fun r => r.coeff 0) h0
    have h2 := congrArg (fun r => r.coeff 1) h0
    simp at h1 h2
    exact ⟨h1, h2⟩
  refine AdjoinRoot.mk_ne_zero_of_natDegree_lt poly_monic hne0 ?_ h'
  rw [natDegree_poly]
  exact lt_of_le_of_lt (natDegree_linear_le) (by norm_num)

theorem rep_ext {p q p' q' : K[X]}
    (h : AdjoinRoot.of (poly K ℓ A) p + AdjoinRoot.of _ q * AdjoinRoot.root _ =
      AdjoinRoot.of _ p' + AdjoinRoot.of _ q' * AdjoinRoot.root _) :
    p = p' ∧ q = q' := by
  have h0 : AdjoinRoot.of (poly K ℓ A) (p - p') +
      AdjoinRoot.of _ (q - q') * AdjoinRoot.root _ = 0 := by
    simp only [map_sub]
    linear_combination h
  obtain ⟨h1, h2⟩ := rep_eq_zero h0
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-! ### The other presentation: free of rank `ℓ` over `K[Y]` -/

theorem polyY_monic (hℓ : ℓ ≠ 0) : (polyY K ℓ A).Monic :=
  monic_X_pow_sub_C _ hℓ

theorem natDegree_polyY : (polyY K ℓ A).natDegree = ℓ :=
  natDegree_X_pow_sub_C _

/-- The relation `x ^ ℓ = y ^ 2 - A` in the second presentation. -/
theorem rootY_pow :
    AdjoinRoot.root (polyY K ℓ A) ^ ℓ = AdjoinRoot.of (polyY K ℓ A) (X ^ 2 - C A) := by
  have h : AdjoinRoot.mk (polyY K ℓ A) (X ^ ℓ - C (X ^ 2 - C A)) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

instance instFreeCoordRingY [Fact (Odd ℓ)] : Module.Free K[X] (CoordRingY K ℓ A) :=
  (polyY_monic (Fact.out : Odd ℓ).pos.ne').free_adjoinRoot

instance instFiniteCoordRingY [Fact (Odd ℓ)] : Module.Finite K[X] (CoordRingY K ℓ A) :=
  (polyY_monic (Fact.out : Odd ℓ).pos.ne').finite_adjoinRoot

/-- **The second presentation has rank `ℓ` over its base `K[Y]`.** -/
theorem finrank_coordRingY (hℓ : ℓ ≠ 0) : Module.finrank K[X] (CoordRingY K ℓ A) = ℓ := by
  rw [(AdjoinRoot.powerBasis' (polyY_monic hℓ)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_polyY]

/-- The ring homomorphism from the first presentation to the second: `x ↦ root`, `y ↦ Y`. -/
noncomputable def toY : CoordRing K ℓ A →+* CoordRingY K ℓ A :=
  AdjoinRoot.lift (aeval (AdjoinRoot.root (polyY K ℓ A)) : K[X] →ₐ[K] CoordRingY K ℓ A).toRingHom
    (AdjoinRoot.of (polyY K ℓ A) X) (by
      rw [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_pow, aeval_X, aeval_C,
        rootY_pow, AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq,
        map_sub]
      ring)

/-- The ring homomorphism from the second presentation to the first: `Y ↦ y`, `root ↦ x`. -/
noncomputable def ofY : CoordRingY K ℓ A →+* CoordRing K ℓ A :=
  AdjoinRoot.lift (aeval (AdjoinRoot.root (poly K ℓ A)) : K[X] →ₐ[K] CoordRing K ℓ A).toRingHom
    (AdjoinRoot.of (poly K ℓ A) X) (by
      rw [polyY, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow, aeval_X, aeval_C,
        root_sq, AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq,
        map_add]
      ring)

@[simp]
theorem toY_of (p : K[X]) :
    toY (AdjoinRoot.of (poly K ℓ A) p) = aeval (AdjoinRoot.root (polyY K ℓ A)) p := by
  simp [toY]

@[simp]
theorem toY_root :
    toY (AdjoinRoot.root (poly K ℓ A)) = AdjoinRoot.of (polyY K ℓ A) X := by
  simp [toY]

@[simp]
theorem ofY_of (p : K[X]) :
    ofY (AdjoinRoot.of (polyY K ℓ A) p) = aeval (AdjoinRoot.root (poly K ℓ A)) p := by
  simp [ofY]

@[simp]
theorem ofY_root :
    ofY (AdjoinRoot.root (polyY K ℓ A)) = AdjoinRoot.of (poly K ℓ A) X := by
  simp [ofY]

theorem ofY_comp_toY : (ofY (K := K) (ℓ := ℓ) (A := A)).comp toY = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
  · simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
  · simp
  · simp

theorem toY_comp_ofY : (toY (K := K) (ℓ := ℓ) (A := A)).comp ofY = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
  · simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
  · simp
  · simp

/-- **The two presentations are the same ring**: the isomorphism
`K[X][Y] / (Y ^ 2 - (X ^ ℓ + A)) ≃ K[Y][X] / (X ^ ℓ - (Y ^ 2 - A))` exchanging the variables.
With `finrank_coordRingY` this is the statement that the coordinate ring is free of rank `ℓ` over
`K[y]`. -/
noncomputable def swap : CoordRing K ℓ A ≃+* CoordRingY K ℓ A :=
  RingEquiv.ofRingHom toY ofY toY_comp_ofY ofY_comp_toY

@[simp]
theorem swap_x : swap (CoordRing.x K ℓ A) = AdjoinRoot.root (polyY K ℓ A) := by
  simp [swap]

@[simp]
theorem swap_y : swap (CoordRing.y K ℓ A) = AdjoinRoot.of (polyY K ℓ A) X := by
  simp [swap]

@[simp]
theorem swap_algebraMap (a : K) :
    swap (algebraMap K (CoordRing K ℓ A) a) = algebraMap K (CoordRingY K ℓ A) a := by
  simp [swap, AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]

/-! ### Evaluating the two defining polynomials -/

theorem eval₂_poly {S : Type*} [CommRing S] (i : K[X] →+* S) (a : S) :
    (poly K ℓ A).eval₂ i a = a ^ 2 - i (X ^ ℓ + C A) := by
  rw [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]

theorem eval₂_polyY {S : Type*} [CommRing S] (i : K[X] →+* S) (a : S) :
    (polyY K ℓ A).eval₂ i a = a ^ ℓ - i (X ^ 2 - C A) := by
  rw [polyY, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]

/-! ### The conjugation `y ↦ -y` -/

/-- The ring homomorphism `y ↦ -y` of the coordinate ring, fixing `K[X]`. -/
noncomputable def conjHom : CoordRing K ℓ A →+* CoordRing K ℓ A :=
  AdjoinRoot.lift (AdjoinRoot.of (poly K ℓ A)) (-AdjoinRoot.root (poly K ℓ A)) (by
    rw [eval₂_poly, neg_sq, root_sq, sub_self])

@[simp]
theorem conjHom_of (p : K[X]) :
    conjHom (AdjoinRoot.of (poly K ℓ A) p) = AdjoinRoot.of (poly K ℓ A) p := by
  simp [conjHom]

@[simp]
theorem conjHom_root :
    conjHom (AdjoinRoot.root (poly K ℓ A)) = -AdjoinRoot.root (poly K ℓ A) := by
  simp [conjHom]

theorem conjHom_comp_conjHom :
    (conjHom (K := K) (ℓ := ℓ) (A := A)).comp conjHom = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun p => ?_) ?_
  · simp
  · simp

/-- **The hyperelliptic involution** `y ↦ -y`, as a ring automorphism of the coordinate ring. -/
noncomputable def conj : CoordRing K ℓ A ≃+* CoordRing K ℓ A :=
  RingEquiv.ofRingHom conjHom conjHom conjHom_comp_conjHom conjHom_comp_conjHom

@[simp]
theorem conj_of (p : K[X]) :
    conj (AdjoinRoot.of (poly K ℓ A) p) = AdjoinRoot.of (poly K ℓ A) p := by
  simp [conj]

@[simp]
theorem conj_root :
    conj (AdjoinRoot.root (poly K ℓ A)) = -AdjoinRoot.root (poly K ℓ A) := by
  simp [conj]

theorem conj_rep (p q : K[X]) :
    conj (AdjoinRoot.of (poly K ℓ A) p + AdjoinRoot.of _ q * AdjoinRoot.root _) =
      AdjoinRoot.of _ p - AdjoinRoot.of _ q * AdjoinRoot.root _ := by
  rw [map_add, map_mul, conj_of, conj_of, conj_root]
  ring

/-- The norm to `K[X]`: `(p + q y)(p - q y) = p ^ 2 - q ^ 2 (x ^ ℓ + A)`. -/
theorem rep_mul_conj (p q : K[X]) :
    (AdjoinRoot.of (poly K ℓ A) p + AdjoinRoot.of _ q * AdjoinRoot.root _) *
        (AdjoinRoot.of _ p - AdjoinRoot.of _ q * AdjoinRoot.root _) =
      AdjoinRoot.of _ (p ^ 2 - q ^ 2 * (X ^ ℓ + C A)) := by
  simp only [map_sub, map_mul, map_pow]
  linear_combination
    (-(AdjoinRoot.of (poly K ℓ A) q) ^ 2) * root_sq (K := K) (ℓ := ℓ) (A := A)

/-! ### Integrally closed, and Dedekind -/

/-- In a unique factorisation domain: if `d ^ 2` divides `c ^ 2 * f` and `f` is squarefree then
`d` divides `c`. -/
theorem dvd_of_mul_self_dvd_mul_self_mul {α : Type*} [CommRing α] [IsDomain α]
    [UniqueFactorizationMonoid α] {f : α} (hf : Squarefree f) (d : α) :
    ∀ c : α, d * d ∣ c * c * f → d ∣ c := by
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro c h
    have h0 : c * c * f = 0 := by simpa using h
    have hc : c = 0 := by simpa [hf.ne_zero] using h0
    simp [hc]
  | h₂ x hx => exact fun c _ => hx.dvd
  | h₃ a p _ hp ih =>
    intro c h
    have hpc : p ∣ c := by
      by_contra hpc
      have h1 : p ^ 2 ∣ c * c * f := dvd_trans ⟨a * a, by ring⟩ h
      have hpcc : ¬p ∣ c * c := fun hh => hpc ((hp.dvd_or_dvd hh).elim id id)
      have h2 : p ^ 2 ∣ f := hp.pow_dvd_of_dvd_mul_left 2 hpcc h1
      exact hp.not_isUnit (hf p (by rwa [sq] at h2))
    obtain ⟨c', rfl⟩ := hpc
    have h3 : a * a ∣ c' * c' * f := by
      have h4 : p * p * (a * a) ∣ p * p * (c' * c' * f) := by
        convert h using 1 <;> ring
      exact (mul_dvd_mul_iff_left (mul_ne_zero hp.ne_zero hp.ne_zero)).mp h4
    exact mul_dvd_mul_left p (ih c' h3)

/-- `X ^ ℓ + A` is squarefree when `ℓ * A ≠ 0` in `K`. -/
theorem squarefree_rhs (hℓ : (ℓ : K) ≠ 0) (hA : A ≠ 0) : Squarefree (X ^ ℓ + C A : K[X]) := by
  have h : (X ^ ℓ + C A : K[X]) = X ^ ℓ - C (-A) := by rw [C_neg, sub_neg_eq_add]
  rw [h]
  exact (separable_X_pow_sub_C (-A) hℓ (neg_ne_zero.mpr hA)).squarefree

section Dedekind

variable [Fact (Odd ℓ)]

/-- A quotient `u / d` of two polynomials in `x`, read in the fraction field of the coordinate
ring, is integral over `K[X]` only if `d` divides `u`: `K[X]` is integrally closed. -/
theorem dvd_of_isIntegral_div {u d : K[X]} (hd : d ≠ 0)
    (h : IsIntegral K[X]
      (algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A)) (AdjoinRoot.of _ u) /
        algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A)) (AdjoinRoot.of _ d))) :
    d ∣ u := by
  have hinj : Function.Injective
      (algebraMap K[X] (FractionRing (CoordRing K ℓ A))) := by
    rw [IsScalarTower.algebraMap_eq K[X] (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))]
    exact (IsFractionRing.injective (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))).comp
      (by rw [AdjoinRoot.algebraMap_eq]; exact of_injective)
  have : FaithfulSMul K[X] (FractionRing (CoordRing K ℓ A)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let : Algebra (FractionRing K[X]) (FractionRing (CoordRing K ℓ A)) :=
    FractionRing.liftAlgebra K[X] (FractionRing (CoordRing K ℓ A))
  have : IsScalarTower K[X] (FractionRing K[X]) (FractionRing (CoordRing K ℓ A)) :=
    FractionRing.isScalarTower_liftAlgebra K[X] (FractionRing (CoordRing K ℓ A))
  have key : algebraMap (FractionRing K[X]) (FractionRing (CoordRing K ℓ A))
      (algebraMap K[X] (FractionRing K[X]) u / algebraMap K[X] (FractionRing K[X]) d) =
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A)) (AdjoinRoot.of _ u) /
        algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A)) (AdjoinRoot.of _ d) := by
    rw [map_div₀,
      ← IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) (FractionRing (CoordRing K ℓ A)),
      ← IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) (FractionRing (CoordRing K ℓ A)),
      IsScalarTower.algebraMap_apply K[X] (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A)),
      IsScalarTower.algebraMap_apply K[X] (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A)),
      AdjoinRoot.algebraMap_eq]
  rw [← key] at h
  have h' : IsIntegral K[X]
      (algebraMap K[X] (FractionRing K[X]) u / algebraMap K[X] (FractionRing K[X]) d) :=
    isIntegral_algebraMap_iff.mp h
  obtain ⟨v, hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  have hd' : algebraMap K[X] (FractionRing K[X]) d ≠ 0 :=
    fun h0 => hd (IsFractionRing.injective K[X] (FractionRing K[X]) (by rw [h0, map_zero]))
  rw [eq_div_iff hd', ← map_mul] at hv
  exact ⟨v, by rw [mul_comm]; exact (IsFractionRing.injective K[X] (FractionRing K[X]) hv).symm⟩

/-- **The coordinate ring is integrally closed** when `ℓ` is odd and `2 * ℓ * A ≠ 0`: an element
of its fraction field that is integral over it lies in it. The proof is the trace-and-norm
argument: with `z` its conjugate under `y ↦ -y` is integral over `K[X]`, so are their sum and
product, and `X ^ ℓ + A` is squarefree. -/
theorem exists_of_isIntegral [hsm : IsSmooth K ℓ A] (z : FractionRing (CoordRing K ℓ A))
    (hz : IsIntegral (CoordRing K ℓ A) z) :
    ∃ r : CoordRing K ℓ A, algebraMap _ (FractionRing (CoordRing K ℓ A)) r = z := by
  have hzX : IsIntegral K[X] z := isIntegral_trans z hz
  have hφ := IsFractionRing.injective (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
  obtain ⟨a, b, hb, hzab⟩ := IsFractionRing.div_surjective (A := CoordRing K ℓ A) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨p, q, rfl⟩ := exists_rep b
  have hnorm := rep_mul_conj (K := K) (ℓ := ℓ) (A := A) p q
  have hconj_ne : AdjoinRoot.of (poly K ℓ A) p - AdjoinRoot.of _ q * AdjoinRoot.root _ ≠ 0 := by
    intro h0
    rw [← conj_rep] at h0
    exact hb0 ((map_eq_zero_iff conj conj.injective).mp h0)
  have hd0 : p ^ 2 - q ^ 2 * (X ^ ℓ + C A) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hnorm
    exact (mul_ne_zero hb0 hconj_ne) hnorm
  obtain ⟨c₀, c₁, hc⟩ := exists_rep
    (a * (AdjoinRoot.of (poly K ℓ A) p - AdjoinRoot.of _ q * AdjoinRoot.root _))
  have hφd : algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
      (AdjoinRoot.of _ (p ^ 2 - q ^ 2 * (X ^ ℓ + C A))) ≠ 0 :=
    fun h0 => hd0 (of_injective (hφ (by rw [h0, map_zero, map_zero])))
  have hz_eq : z = algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ c₀ + AdjoinRoot.of _ c₁ * AdjoinRoot.root _) /
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ (p ^ 2 - q ^ 2 * (X ^ ℓ + C A))) := by
    have h1 : algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ p + AdjoinRoot.of _ q * AdjoinRoot.root _) ≠ 0 :=
      fun h0 => hb0 (hφ (by rw [h0, map_zero]))
    have h2 : algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ p - AdjoinRoot.of _ q * AdjoinRoot.root _) ≠ 0 :=
      fun h0 => hconj_ne (hφ (by rw [h0, map_zero]))
    rw [← hzab, ← hc, ← hnorm, map_mul, map_mul]
    field_simp
  -- the conjugation on the fraction field
  have hσ : ∀ r : CoordRing K ℓ A,
      IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (CoordRing K ℓ A))
        (L := FractionRing (CoordRing K ℓ A)) (conj (K := K) (ℓ := ℓ) (A := A))
        (algebraMap _ _ r) = algebraMap _ _ (conj r) :=
    fun r => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r
  have hσz : IsIntegral K[X]
      (IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (CoordRing K ℓ A))
        (L := FractionRing (CoordRing K ℓ A)) (conj (K := K) (ℓ := ℓ) (A := A)) z) := by
    refine IsIntegral.map_of_comp_eq (RingHom.id K[X])
      (IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (CoordRing K ℓ A))
        (L := FractionRing (CoordRing K ℓ A)) (conj (K := K) (ℓ := ℓ) (A := A))).toRingHom
      (RingHom.ext fun r => ?_) hzX
    simp only [RingHom.comp_apply, RingHom.id_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [IsScalarTower.algebraMap_apply K[X] (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A)),
      hσ, AdjoinRoot.algebraMap_eq, conj_of]
  have hσz_eq : IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (CoordRing K ℓ A))
        (L := FractionRing (CoordRing K ℓ A)) (conj (K := K) (ℓ := ℓ) (A := A)) z =
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ c₀ - AdjoinRoot.of _ c₁ * AdjoinRoot.root _) /
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ (p ^ 2 - q ^ 2 * (X ^ ℓ + C A))) := by
    rw [hz_eq, map_div₀, hσ, hσ, conj_rep, conj_of]
  have hsum := hzX.add hσz
  have hprod := hzX.mul hσz
  rw [hσz_eq] at hsum hprod
  rw [hz_eq] at hsum hprod
  have hsum' : algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ c₀ + AdjoinRoot.of _ c₁ * AdjoinRoot.root _) /
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ (p ^ 2 - q ^ 2 * (X ^ ℓ + C A))) +
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ c₀ - AdjoinRoot.of _ c₁ * AdjoinRoot.root _) /
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ (p ^ 2 - q ^ 2 * (X ^ ℓ + C A))) =
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ (2 * c₀)) /
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ (p ^ 2 - q ^ 2 * (X ^ ℓ + C A))) := by
    rw [← add_div, ← map_add]
    congr 2
    rw [map_mul, map_ofNat]
    ring
  have hprod' : algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ c₀ + AdjoinRoot.of _ c₁ * AdjoinRoot.root _) /
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ (p ^ 2 - q ^ 2 * (X ^ ℓ + C A))) *
      (algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ c₀ - AdjoinRoot.of _ c₁ * AdjoinRoot.root _) /
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ (p ^ 2 - q ^ 2 * (X ^ ℓ + C A)))) =
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ (c₀ ^ 2 - c₁ ^ 2 * (X ^ ℓ + C A))) /
      algebraMap (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))
        (AdjoinRoot.of _ ((p ^ 2 - q ^ 2 * (X ^ ℓ + C A)) * (p ^ 2 - q ^ 2 * (X ^ ℓ + C A)))) := by
    rw [div_mul_div_comm, ← map_mul, ← map_mul, rep_mul_conj, ← map_mul]
  rw [hsum'] at hsum
  rw [hprod'] at hprod
  have h1 : p ^ 2 - q ^ 2 * (X ^ ℓ + C A) ∣ 2 * c₀ := dvd_of_isIntegral_div hd0 hsum
  have h2 : (p ^ 2 - q ^ 2 * (X ^ ℓ + C A)) * (p ^ 2 - q ^ 2 * (X ^ ℓ + C A)) ∣
      c₀ ^ 2 - c₁ ^ 2 * (X ^ ℓ + C A) :=
    dvd_of_isIntegral_div (mul_ne_zero hd0 hd0) hprod
  have hu : IsUnit (2 : K[X]) := by
    have h2' : (2 : K[X]) = C (2 : K) := (map_ofNat (C : K →+* K[X]) 2).symm
    rw [h2']
    exact isUnit_C.mpr (IsUnit.mk0 _ hsm.two_ne_zero)
  obtain ⟨e₀, he₀⟩ := (hu.dvd_mul_left).mp h1
  have h3 : (p ^ 2 - q ^ 2 * (X ^ ℓ + C A)) * (p ^ 2 - q ^ 2 * (X ^ ℓ + C A)) ∣
      c₁ * c₁ * (X ^ ℓ + C A) := by
    obtain ⟨w, hw⟩ := h2
    exact ⟨e₀ ^ 2 - w, by rw [he₀] at hw; linear_combination -hw⟩
  obtain ⟨e₁, he₁⟩ := dvd_of_mul_self_dvd_mul_self_mul
    (squarefree_rhs hsm.natCast_ne_zero hsm.const_ne_zero) _ c₁ h3
  refine ⟨AdjoinRoot.of _ e₀ + AdjoinRoot.of _ e₁ * AdjoinRoot.root _, ?_⟩
  rw [hz_eq, eq_div_iff hφd, ← map_mul]
  congr 1
  rw [he₀, he₁]
  simp only [map_mul]
  ring

instance instIsIntegrallyClosedCoordRing [IsSmooth K ℓ A] :
    IsIntegrallyClosed (CoordRing K ℓ A) :=
  (isIntegrallyClosed_iff (FractionRing (CoordRing K ℓ A))).mpr
    fun {z} hz => exists_of_isIntegral z hz

instance instDimensionLEOneCoordRing : Ring.DimensionLEOne (CoordRing K ℓ A) :=
  Ring.DimensionLEOne.of_isIntegral K[X] (CoordRing K ℓ A)

/-- **The coordinate ring of `y ^ 2 = x ^ ℓ + A` is a Dedekind domain** when `ℓ` is odd and
`2 * ℓ * A ≠ 0` in `K`. -/
instance instIsDedekindDomainCoordRing [IsSmooth K ℓ A] :
    IsDedekindDomain (CoordRing K ℓ A) :=
  (isDedekindDomain_iff (CoordRing K ℓ A) (FractionRing (CoordRing K ℓ A))).mpr
    ⟨inferInstance, inferInstance, inferInstance, fun {z} hz => exists_of_isIntegral z hz⟩

/-! ### The same facts for the second presentation -/

instance instIsDomainCoordRingY : IsDomain (CoordRingY K ℓ A) :=
  Function.Injective.isDomain (swap (K := K) (ℓ := ℓ) (A := A)).symm
    (swap (K := K) (ℓ := ℓ) (A := A)).symm.injective

instance instIsIntegralCoordRingY : Algebra.IsIntegral K[X] (CoordRingY K ℓ A) :=
  AdjoinRoot.isIntegral_of_monic (polyY_monic (Fact.out : Odd ℓ).pos.ne')

/-- **The second presentation is a Dedekind domain** under the same hypotheses, by transport
along `swap`. With `instFiniteCoordRingY` this is what `Ideal.relNorm K[X]` asks of it. -/
instance instIsDedekindDomainCoordRingY [IsSmooth K ℓ A] :
    IsDedekindDomain (CoordRingY K ℓ A) :=
  (isDedekindDomain_iff (CoordRingY K ℓ A) (FractionRing (CoordRingY K ℓ A))).mpr
    ⟨inferInstance, inferInstance, Ring.DimensionLEOne.of_isIntegral K[X] (CoordRingY K ℓ A),
      fun {_} hz => (isIntegrallyClosed_iff (FractionRing (CoordRingY K ℓ A))).mp
        (IsIntegrallyClosed.of_equiv (swap (K := K) (ℓ := ℓ) (A := A))) hz⟩

end Dedekind

/-! ### The automorphisms `x ↦ c * x` for `c ^ ℓ = 1` -/

/-- The ring homomorphism `x ↦ c * x`, `y ↦ y` of the coordinate ring, for `c ^ ℓ = 1`. -/
noncomputable def scaleHom (c : K) (hc : c ^ ℓ = 1) : CoordRing K ℓ A →+* CoordRing K ℓ A :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (poly K ℓ A)).comp (aeval (C c * X) : K[X] →ₐ[K] K[X]).toRingHom)
    (AdjoinRoot.root (poly K ℓ A)) (by
      have h : (aeval (C c * X) : K[X] →ₐ[K] K[X]).toRingHom (X ^ ℓ + C A) = X ^ ℓ + C A := by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_pow, aeval_X, aeval_C,
          Polynomial.algebraMap_eq]
        rw [mul_pow, ← C_pow, hc, C_1, one_mul]
      rw [eval₂_poly, RingHom.comp_apply, h, root_sq, sub_self])

@[simp]
theorem scaleHom_of (c : K) (hc : c ^ ℓ = 1) (p : K[X]) :
    scaleHom c hc (AdjoinRoot.of (poly K ℓ A) p) =
      AdjoinRoot.of (poly K ℓ A) (aeval (C c * X) p) := by
  simp [scaleHom]

@[simp]
theorem scaleHom_root (c : K) (hc : c ^ ℓ = 1) :
    scaleHom c hc (AdjoinRoot.root (poly K ℓ A)) = AdjoinRoot.root (poly K ℓ A) := by
  simp [scaleHom]

theorem scaleHom_comp (c c' : K) (hc : c ^ ℓ = 1) (hc' : c' ^ ℓ = 1) :
    (scaleHom (A := A) c hc).comp (scaleHom c' hc') =
      scaleHom (c * c') (by rw [mul_pow, hc, hc', one_mul]) := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
  · simp
  · simp only [RingHom.comp_apply, scaleHom_of, map_mul, aeval_C, aeval_X,
      Polynomial.algebraMap_eq]
    ring
  · simp

theorem scaleHom_eq_id (c : K) (hc : c ^ ℓ = 1) (h1 : c = 1) :
    scaleHom (A := A) c hc = RingHom.id _ := by
  subst h1
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
  · simp
  · simp
  · simp

theorem ne_zero_of_pow_eq_one [Fact (Odd ℓ)] {c : K} (hc : c ^ ℓ = 1) : c ≠ 0 := by
  rintro rfl
  rw [zero_pow (Fact.out : Odd ℓ).pos.ne'] at hc
  exact zero_ne_one hc

/-- **The automorphism `x ↦ c * x`, `y ↦ y`** of the coordinate ring, for `c ^ ℓ = 1`. Its
inverse is the same map for `c⁻¹`. -/
noncomputable def scaleEquiv [Fact (Odd ℓ)] (c : K) (hc : c ^ ℓ = 1) :
    CoordRing K ℓ A ≃+* CoordRing K ℓ A :=
  RingEquiv.ofRingHom (scaleHom c hc) (scaleHom c⁻¹ (by rw [inv_pow, hc, inv_one]))
    (by rw [scaleHom_comp]; exact scaleHom_eq_id _ _ (mul_inv_cancel₀ (ne_zero_of_pow_eq_one hc)))
    (by rw [scaleHom_comp]; exact scaleHom_eq_id _ _ (inv_mul_cancel₀ (ne_zero_of_pow_eq_one hc)))

@[simp]
theorem scaleEquiv_of [Fact (Odd ℓ)] (c : K) (hc : c ^ ℓ = 1) (p : K[X]) :
    scaleEquiv c hc (AdjoinRoot.of (poly K ℓ A) p) =
      AdjoinRoot.of (poly K ℓ A) (aeval (C c * X) p) := by
  simp [scaleEquiv]

theorem scaleEquiv_x [Fact (Odd ℓ)] (c : K) (hc : c ^ ℓ = 1) :
    scaleEquiv c hc (CoordRing.x K ℓ A) =
      algebraMap K (CoordRing K ℓ A) c * CoordRing.x K ℓ A := by
  simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]

@[simp]
theorem scaleEquiv_y [Fact (Odd ℓ)] (c : K) (hc : c ^ ℓ = 1) :
    scaleEquiv c hc (CoordRing.y K ℓ A) = CoordRing.y K ℓ A := by
  simp [scaleEquiv]

/-! ### The group -/

/-- **The group of the curve `y ^ 2 = x ^ ℓ + A`, by definition**: the class group of the affine
coordinate ring, written additively.

Nothing in Lean says this is the group of rational points of a Jacobian. On paper it is, when
`ℓ` is odd and `2 * ℓ * A ≠ 0` in `K` (`IsSmooth K ℓ A`); without `IsSmooth` the ring is not
integrally closed in general and this group is a different one (the Picard group of a singular
affine curve). The definition itself needs only that the ring is a domain. -/
abbrev J (K : Type u) [Field K] (ℓ : ℕ) [Fact (Odd ℓ)] (A : K) : Type u :=
  Additive (ClassGroup (CoordRing K ℓ A))

/-- The group computed from the second presentation `CoordRingY` is the same group. -/
noncomputable def J.equivY [Fact (Odd ℓ)] :
    J K ℓ A ≃+ Additive (ClassGroup (CoordRingY K ℓ A)) :=
  MulEquiv.toAdditive (ClassGroup.mulEquiv (GenFermat.OddHyperelliptic.swap (K := K) (ℓ := ℓ) (A := A)))

/-- The ideal `(x - x₀, y - y₀)` of the coordinate ring. It is the maximal ideal of the point
`(x₀, y₀)` when the point is on the curve, and the unit ideal otherwise. -/
noncomputable def pointIdeal (x₀ y₀ : K) : Ideal (CoordRing K ℓ A) :=
  Ideal.span {AdjoinRoot.of (poly K ℓ A) (X - C x₀),
    AdjoinRoot.root (poly K ℓ A) - AdjoinRoot.of (poly K ℓ A) (C y₀)}

theorem pointIdeal_ne_bot (x₀ y₀ : K) : pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ ≠ ⊥ := by
  intro h
  have hmem : AdjoinRoot.of (poly K ℓ A) (X - C x₀) ∈ pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [h, Ideal.mem_bot] at hmem
  exact X_sub_C_ne_zero x₀ (of_injective (by rw [hmem, map_zero]))

/-- In the second presentation the ideal of a point is `(x - x₀, y - y₀)` again: there `x` is
`AdjoinRoot.root` and `y` is the polynomial variable. -/
theorem map_swap_pointIdeal (x₀ y₀ : K) :
    (pointIdeal (ℓ := ℓ) (A := A) x₀ y₀).map swap =
      Ideal.span {AdjoinRoot.root (polyY K ℓ A) - AdjoinRoot.of (polyY K ℓ A) (C x₀),
        AdjoinRoot.of (polyY K ℓ A) (X - C y₀)} := by
  have h1 : swap (AdjoinRoot.of (poly K ℓ A) (X - C x₀)) =
      AdjoinRoot.root (polyY K ℓ A) - AdjoinRoot.of (polyY K ℓ A) (C x₀) := by
    simp [swap, AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
  have h2 : swap (AdjoinRoot.root (poly K ℓ A) - AdjoinRoot.of (poly K ℓ A) (C y₀)) =
      AdjoinRoot.of (polyY K ℓ A) (X - C y₀) := by
    simp [swap, AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
  rw [pointIdeal, Ideal.map_span, Set.image_pair, h1, h2]

/-- The class of the ideal `(x - x₀, y - y₀)` in the group. For a point `P = (x₀, y₀)` on the
curve this is, on paper, the class of the divisor `P - ∞`, under the identification that sends
the class of an ideal `I` to the class of the sum of `ord_Q I * (Q - ∞)` over the points `Q`.
For a pair that is not on the curve the ideal is the unit ideal and the class is `0`
(`ofPoint_eq_zero`): this definition does not check that `(x₀, y₀)` is a point. -/
noncomputable def ofPoint [Fact (Odd ℓ)] [IsSmooth K ℓ A] (x₀ y₀ : K) : J K ℓ A :=
  Additive.ofMul (ClassGroup.mk0
    ⟨pointIdeal x₀ y₀, mem_nonZeroDivisors_iff_ne_zero.mpr (pointIdeal_ne_bot x₀ y₀)⟩)

/-! ### Points on and off the curve -/

/-- Evaluation at a point `(x₀, y₀)` of the curve: the ring homomorphism to `K` with `x ↦ x₀`,
`y ↦ y₀`. -/
noncomputable def evalAt (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ ℓ + A) : CoordRing K ℓ A →+* K :=
  AdjoinRoot.lift (evalRingHom x₀) y₀ (by
    rw [eval₂_poly, coe_evalRingHom, eval_add, eval_pow, eval_X, eval_C, h, sub_self])

@[simp]
theorem evalAt_of (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ ℓ + A) (p : K[X]) :
    evalAt x₀ y₀ h (AdjoinRoot.of (poly K ℓ A) p) = p.eval x₀ := by
  simp [evalAt]

@[simp]
theorem evalAt_root (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ ℓ + A) :
    evalAt x₀ y₀ h (AdjoinRoot.root (poly K ℓ A)) = y₀ := by
  simp [evalAt]

theorem evalAt_surjective (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ ℓ + A) :
    Function.Surjective (evalAt x₀ y₀ h) :=
  fun a => ⟨AdjoinRoot.of (poly K ℓ A) (C a), by rw [evalAt_of, eval_C]⟩

/-- For a point of the curve, `(x - x₀, y - y₀)` is the kernel of evaluation at the point. -/
theorem pointIdeal_eq_ker (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ ℓ + A) :
    pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ = RingHom.ker (evalAt x₀ y₀ h) := by
  apply le_antisymm
  · rw [pointIdeal, Ideal.span_le]
    rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, evalAt_of]
      simp
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, evalAt_root, evalAt_of]
      simp
  · intro z hz
    obtain ⟨p, q, rfl⟩ := exists_rep z
    rw [RingHom.mem_ker, map_add, map_mul, evalAt_of, evalAt_of, evalAt_root] at hz
    obtain ⟨p', hp'⟩ := X_sub_C_dvd_sub_C_eval (a := x₀) (p := p)
    obtain ⟨q', hq'⟩ := X_sub_C_dvd_sub_C_eval (a := x₀) (p := q)
    have e1 : AdjoinRoot.of (poly K ℓ A) p =
        AdjoinRoot.of _ (X - C x₀) * AdjoinRoot.of _ p' + AdjoinRoot.of _ (C (p.eval x₀)) := by
      rw [← map_mul, ← map_add]
      congr 1
      linear_combination hp'
    have e2 : AdjoinRoot.of (poly K ℓ A) q =
        AdjoinRoot.of _ (X - C x₀) * AdjoinRoot.of _ q' + AdjoinRoot.of _ (C (q.eval x₀)) := by
      rw [← map_mul, ← map_add]
      congr 1
      linear_combination hq'
    have e3 : AdjoinRoot.of (poly K ℓ A) (C (p.eval x₀)) +
        AdjoinRoot.of _ (C (q.eval x₀)) * AdjoinRoot.of _ (C y₀) = 0 := by
      rw [← map_mul, ← map_add, ← C_mul, ← C_add, hz, C_0, map_zero]
    have hz' : AdjoinRoot.of (poly K ℓ A) p + AdjoinRoot.of _ q * AdjoinRoot.root _ =
        AdjoinRoot.of _ (X - C x₀) * (AdjoinRoot.of _ p' + AdjoinRoot.of _ q' * AdjoinRoot.root _) +
          AdjoinRoot.of _ (C (q.eval x₀)) * (AdjoinRoot.root _ - AdjoinRoot.of _ (C y₀)) := by
      rw [e1, e2]
      linear_combination e3
    rw [hz']
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- **For a point of the curve, `(x - x₀, y - y₀)` is a maximal ideal** (with residue field
`K`, through `evalAt`). -/
theorem pointIdeal_isMaximal (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ ℓ + A) :
    (pointIdeal (ℓ := ℓ) (A := A) x₀ y₀).IsMaximal := by
  rw [pointIdeal_eq_ker x₀ y₀ h]
  exact RingHom.ker_isMaximal_of_surjective _ (evalAt_surjective x₀ y₀ h)

/-- **For a pair that is not on the curve, `(x - x₀, y - y₀)` is the unit ideal.** -/
theorem pointIdeal_eq_top (x₀ y₀ : K) (h : y₀ ^ 2 ≠ x₀ ^ ℓ + A) :
    pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ = ⊤ := by
  have hx : AdjoinRoot.of (poly K ℓ A) (X - C x₀) ∈ pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hy : AdjoinRoot.root (poly K ℓ A) - AdjoinRoot.of (poly K ℓ A) (C y₀) ∈
      pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨g, hg⟩ : (X - C x₀ : K[X]) ∣ X ^ ℓ - C x₀ ^ ℓ := sub_dvd_pow_sub_pow _ _ ℓ
  have e0 : AdjoinRoot.of (poly K ℓ A) (C (y₀ ^ 2 - (x₀ ^ ℓ + A))) =
      AdjoinRoot.of _ (C y₀) ^ 2 - (AdjoinRoot.of _ (C x₀) ^ ℓ + AdjoinRoot.of _ (C A)) := by
    rw [C_sub, C_add, C_pow, C_pow, map_sub, map_add, map_pow, map_pow]
  have e1 : AdjoinRoot.of (poly K ℓ A) (X - C x₀) * AdjoinRoot.of _ g =
      AdjoinRoot.of _ X ^ ℓ - AdjoinRoot.of _ (C x₀) ^ ℓ := by
    rw [← map_mul, ← hg, map_sub, map_pow, map_pow]
  have e2 : AdjoinRoot.root (poly K ℓ A) ^ 2 =
      AdjoinRoot.of _ X ^ ℓ + AdjoinRoot.of _ (C A) := by
    rw [root_sq, map_add, map_pow]
  have e : AdjoinRoot.of (poly K ℓ A) (C (y₀ ^ 2 - (x₀ ^ ℓ + A))) =
      AdjoinRoot.of _ (X - C x₀) * AdjoinRoot.of _ g -
        (AdjoinRoot.root _ - AdjoinRoot.of _ (C y₀)) *
          (AdjoinRoot.root _ + AdjoinRoot.of _ (C y₀)) := by
    rw [e0, e1]
    linear_combination e2
  have hmem : AdjoinRoot.of (poly K ℓ A) (C (y₀ ^ 2 - (x₀ ^ ℓ + A))) ∈
      pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ := by
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_right _ _ hy)
  have hu : IsUnit (AdjoinRoot.of (poly K ℓ A) (C (y₀ ^ 2 - (x₀ ^ ℓ + A)))) :=
    (isUnit_C.mpr (IsUnit.mk0 _ (sub_ne_zero.mpr h))).map _
  exact Ideal.eq_top_of_isUnit_mem _ hmem hu

/-- The class attached to a pair that is not on the curve is `0`: `ofPoint` carries no
information there. -/
theorem ofPoint_eq_zero [Fact (Odd ℓ)] [IsSmooth K ℓ A] (x₀ y₀ : K)
    (h : y₀ ^ 2 ≠ x₀ ^ ℓ + A) : ofPoint (ℓ := ℓ) (A := A) x₀ y₀ = 0 := by
  show Additive.ofMul (ClassGroup.mk0 ⟨pointIdeal x₀ y₀, _⟩) = Additive.ofMul 1
  congr 1
  refine (ClassGroup.mk0_eq_one_iff _).mpr ?_
  rw [pointIdeal_eq_top x₀ y₀ h]
  exact ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩

/-! ### Change of field -/

section Map

variable {K' : Type v} [Field K']

theorem IsSmooth.map (f : K →+* K') (h : IsSmooth K ℓ A) : IsSmooth K' ℓ (f A) :=
  ⟨by
    have h' : (2 : K') * (ℓ : K') * f A = f (2 * (ℓ : K) * A) := by
      rw [map_mul, map_mul, map_ofNat, map_natCast]
    rw [h']
    exact (map_ne_zero f).mpr h.ne_zero⟩

theorem map_poly (f : K →+* K') :
    (poly K ℓ A).map (mapRingHom f) = poly K' ℓ (f A) := by
  rw [poly, poly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    coe_mapRingHom, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

/-- The ring homomorphism of coordinate rings induced by a homomorphism of fields `f : K →+* K'`:
coefficients are mapped by `f`, and `x ↦ x`, `y ↦ y`. -/
noncomputable def CoordRing.map (f : K →+* K') : CoordRing K ℓ A →+* CoordRing K' ℓ (f A) :=
  AdjoinRoot.map (mapRingHom f) (poly K ℓ A) (poly K' ℓ (f A)) (map_poly f).symm.dvd

@[simp]
theorem CoordRing.map_of (f : K →+* K') (p : K[X]) :
    CoordRing.map f (AdjoinRoot.of (poly K ℓ A) p) =
      AdjoinRoot.of (poly K' ℓ (f A)) (p.map f) := by
  simp [CoordRing.map]

@[simp]
theorem CoordRing.map_root (f : K →+* K') :
    CoordRing.map f (AdjoinRoot.root (poly K ℓ A)) = AdjoinRoot.root (poly K' ℓ (f A)) := by
  simp [CoordRing.map]

theorem CoordRing.map_injective (f : K →+* K') :
    Function.Injective (CoordRing.map (ℓ := ℓ) (A := A) f) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨p, q, rfl⟩ := exists_rep z
  rw [map_add, map_mul, CoordRing.map_of, CoordRing.map_of, CoordRing.map_root] at hz
  obtain ⟨hp, hq⟩ := rep_eq_zero hz
  rw [(Polynomial.map_eq_zero_iff f.injective).mp hp,
    (Polynomial.map_eq_zero_iff f.injective).mp hq]
  simp

theorem map_pointIdeal (f : K →+* K') (x₀ y₀ : K) :
    (pointIdeal (ℓ := ℓ) (A := A) x₀ y₀).map (CoordRing.map f) = pointIdeal (f x₀) (f y₀) := by
  have h1 : CoordRing.map f (AdjoinRoot.of (poly K ℓ A) (X - C x₀)) =
      AdjoinRoot.of (poly K' ℓ (f A)) (X - C (f x₀)) := by
    rw [CoordRing.map_of, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have h2 : CoordRing.map f (AdjoinRoot.root (poly K ℓ A) - AdjoinRoot.of (poly K ℓ A) (C y₀)) =
      AdjoinRoot.root (poly K' ℓ (f A)) - AdjoinRoot.of (poly K' ℓ (f A)) (C (f y₀)) := by
    rw [map_sub, CoordRing.map_root, CoordRing.map_of, Polynomial.map_C]
  rw [pointIdeal, pointIdeal, Ideal.map_span, Set.image_pair, h1, h2]

/-- **The map of groups induced by a homomorphism of fields** `f : K →+* K'`: the class of an
ideal goes to the class of the ideal it generates in the larger coordinate ring. -/
noncomputable def J.map [Fact (Odd ℓ)] (f : K →+* K') : J K ℓ A →+ J K' ℓ (f A) :=
  MonoidHom.toAdditive (ClassGroup.map (CoordRing.map f) (CoordRing.map_injective f))

/-- The map of groups sends the class of the point `(x₀, y₀)` to the class of `(f x₀, f y₀)`. -/
theorem J.map_ofPoint [Fact (Odd ℓ)] [IsSmooth K ℓ A] (f : K →+* K') [IsSmooth K' ℓ (f A)]
    (x₀ y₀ : K) :
    J.map f (ofPoint (ℓ := ℓ) (A := A) x₀ y₀) = ofPoint (f x₀) (f y₀) := by
  show Additive.ofMul (ClassGroup.map (CoordRing.map f) (CoordRing.map_injective f)
      (ClassGroup.mk0 ⟨pointIdeal x₀ y₀, _⟩)) =
    Additive.ofMul (ClassGroup.mk0 ⟨pointIdeal (f x₀) (f y₀), _⟩)
  rw [ClassGroup.map_mk0]
  congr 2
  exact Subtype.ext (map_pointIdeal f x₀ y₀)

end Map

/-! ### The action of `ℓ`-th roots of unity on the group -/

theorem span_pair_unit_mul {R : Type*} [CommRing R] {u a b : R} (hu : IsUnit u) :
    Ideal.span {u * a, b} = Ideal.span {a, b} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · obtain ⟨v, hv⟩ := hu.exists_left_inv
      have hmem : v * (u * z) ∈ Ideal.span {u * z, b} :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      rwa [← mul_assoc, hv, one_mul] at hmem
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

theorem map_scaleEquiv_pointIdeal [Fact (Odd ℓ)] (c : K) (hc : c ^ ℓ = 1) (x₀ y₀ : K) :
    (pointIdeal (ℓ := ℓ) (A := A) x₀ y₀).map (scaleEquiv c hc) = pointIdeal (c⁻¹ * x₀) y₀ := by
  have hc0 : c ≠ 0 := ne_zero_of_pow_eq_one hc
  have h1 : scaleEquiv c hc (AdjoinRoot.of (poly K ℓ A) (X - C x₀)) =
      AdjoinRoot.of (poly K ℓ A) (C c) * AdjoinRoot.of (poly K ℓ A) (X - C (c⁻¹ * x₀)) := by
    rw [scaleEquiv_of, ← map_mul]
    congr 1
    simp only [map_sub, aeval_X, aeval_C, Polynomial.algebraMap_eq, map_mul]
    rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have h2 : scaleEquiv c hc (AdjoinRoot.root (poly K ℓ A) - AdjoinRoot.of (poly K ℓ A) (C y₀)) =
      AdjoinRoot.root (poly K ℓ A) - AdjoinRoot.of (poly K ℓ A) (C y₀) := by
    rw [map_sub, scaleEquiv_of, aeval_C, Polynomial.algebraMap_eq]
    congr 1
    exact scaleEquiv_y c hc
  have hu : IsUnit (AdjoinRoot.of (poly K ℓ A) (C c)) :=
    (isUnit_C.mpr (IsUnit.mk0 c hc0)).map _
  rw [pointIdeal, pointIdeal, Ideal.map_span, Set.image_pair, h1, h2, span_pair_unit_mul hu]

/-- **The action of an `ℓ`-th root of unity `ζ` on the group**, normalised so that the class of
the point `(x₀, y₀)` goes to the class of `(ζ * x₀, y₀)` (`J.zeta_ofPoint`). On ideals it is the
image under the ring automorphism `x ↦ ζ⁻¹ * x`: the image of `(x - x₀, y - y₀)` under
`x ↦ c * x` is `(x - c⁻¹ * x₀, y - y₀)`. -/
noncomputable def J.zeta [Fact (Odd ℓ)] (ζ : K) (hζ : ζ ^ ℓ = 1) : J K ℓ A ≃+ J K ℓ A :=
  MulEquiv.toAdditive
    (ClassGroup.mulEquiv (scaleEquiv (A := A) ζ⁻¹ (by rw [inv_pow, hζ, inv_one])))

theorem J.zeta_ofPoint [Fact (Odd ℓ)] [IsSmooth K ℓ A] (ζ : K) (hζ : ζ ^ ℓ = 1) (x₀ y₀ : K) :
    J.zeta ζ hζ (ofPoint (ℓ := ℓ) (A := A) x₀ y₀) = ofPoint (ζ * x₀) y₀ := by
  show Additive.ofMul (ClassGroup.mulEquiv (scaleEquiv (A := A) ζ⁻¹ _)
      (ClassGroup.mk0 ⟨pointIdeal x₀ y₀, _⟩)) =
    Additive.ofMul (ClassGroup.mk0 ⟨pointIdeal (ζ * x₀) y₀, _⟩)
  rw [ClassGroup.mulEquiv_mk0]
  congr 2
  refine Subtype.ext ?_
  have h := map_scaleEquiv_pointIdeal (A := A) ζ⁻¹ (by rw [inv_pow, hζ, inv_one]) x₀ y₀
  rw [inv_inv] at h
  exact h

end GenFermat.OddHyperelliptic
