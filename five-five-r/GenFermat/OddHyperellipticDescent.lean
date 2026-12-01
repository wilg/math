/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.OddHyperelliptic
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# The descent map of the curve `y ^ 2 = x ^ ℓ + A` on ideals: the easy half

Scaffolding: textbook mathematics (the map "`y - √A` evaluated on a divisor"), put into Lean
without divisors: the value on an ideal `I` of the coordinate ring is the monic generator of the
norm of `I` to `K[y]`, read in `L = K[y] / (y ^ 2 - A)`. Every proof in this file is complete.

**What is and is not here.** The map is defined on ideals and proved multiplicative, invariant
under `x ↦ c * x` (`c ^ ℓ = 1`), a unit of `L` on ideals prime to `(x)`, computed on principal
ideals up to the leading coefficient of a norm, and computed on the ideal of a point with `y₀ ≠
0`; every class contains an ideal prime to `(x)`. It is **not** defined on the class group `J K
ℓ A`: that needs a statement that is not proved here (the leading coefficient of a norm to
`K[y]` is an `ℓ`-th power). Nothing here says that the map is the Kummer map of a Jacobian, that
its kernel is `(1 - ζ) J`, or that its values are unramified anywhere.

## Definitions (namespace `GenFermat.OddHyperelliptic`)

* `DescentAlg K A`: the algebra `L = K[y] / (y ^ 2 - A)`; `toL`: the reduction `K[y] → L`;
  `sqrtA`: the class of `y`, a square root of `A`.
* `DescentTarget K A ℓ`: the group `Lˣ` modulo `ℓ`-th powers, written additively; `unitClass`:
  the class of a unit; `DescentTarget.lift`: additive maps out of it.
* `modX`: reduction modulo `x`, the ring homomorphism `x ↦ 0`, `y ↦ √A` to `L`.
* `normY`: the norm of an element to `K[y]`; `normIdealY`: the norm of an ideal to `K[y]`.
* `monicPart p`: `p` divided by its leading coefficient.
* `descentPoly I`: the monic generator of `normIdealY I`; `delta I`: its image in `L`.
* `deltaClass I hI`: for `I` prime to `(x)`, the class of `delta I` in `DescentTarget K A ℓ`.
* `scaleEquivY c hc`: the automorphism `x ↦ c * x` as an automorphism over `K[y]`.
* `J.lam ζ hζ`: the endomorphism `1 - ζ` of the group `J K ℓ A`.

## Results

* `toL_normY`: the norm to `K[y]`, read in `L`, is the `ℓ`-th power of the reduction modulo `x`.
* `norm_of_sub_root`: the norm of `p(y) - x` is `p ^ ℓ - (y ^ 2 - A)`.
* `delta_mul`, `delta_top`: multiplicative. `isUnit_delta`: a unit on ideals prime to `(x)`.
* `delta_map_scaleEquiv`: invariant under `x ↦ c * x`.
* `leadingCoeff_mul_delta_span_singleton`: `lc(N h) * delta (h) = (h mod x) ^ ℓ`.
* `deltaClass_span_singleton`: a principal ideal whose norm has an `ℓ`-th power as leading
  coefficient has trivial class.
* `delta_pointIdeal`: the value at the point `(x₀, y₀)`, `y₀ ≠ 0`, is `√A - y₀`.
* `pointValue_mul_conj`: `(√A - y₀) * (√A + y₀) = -x₀ ^ ℓ`.
* `exists_mk0_eq_and_primeToX`: every class contains an ideal prime to `(x)`.
-/

@[expose] public section

open Polynomial

open scoped nonZeroDivisors

namespace GenFermat.OddHyperelliptic

universe u

/-! ### The algebra `L` and the target group -/

section Target

variable (K : Type u) [Field K] (A : K)

/-- **The algebra `L = K[y] / (y ^ 2 - A)`** in which the descent map takes its values. It is a
field when `A` is not a square in `K`, and `K × K` when `A` is a nonzero square and `2 ≠ 0`. -/
abbrev DescentAlg : Type u := AdjoinRoot (X ^ 2 - C A : K[X])

/-- The reduction `K[y] → L`. -/
noncomputable abbrev toL : K[X] →+* DescentAlg K A := AdjoinRoot.mk (X ^ 2 - C A : K[X])

/-- The class of `y` in `L`: a square root of `A`. -/
noncomputable abbrev sqrtA : DescentAlg K A := AdjoinRoot.root (X ^ 2 - C A : K[X])

theorem sqrtA_sq : sqrtA K A ^ 2 = AdjoinRoot.of (X ^ 2 - C A : K[X]) A := by
  have h : AdjoinRoot.mk (X ^ 2 - C A : K[X]) (X ^ 2 - C A) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

/-- **The target of the descent map**: the units of `L` modulo `ℓ`-th powers, written
additively. The quotient is the one Mathlib's `IsDedekindDomain.selmerGroup` is a subgroup of. -/
abbrev DescentTarget (ℓ : ℕ) : Type u :=
  Additive ((DescentAlg K A)ˣ ⧸ (powMonoidHom ℓ : (DescentAlg K A)ˣ →* (DescentAlg K A)ˣ).range)

variable {K A}

/-- The class of a unit of `L` modulo `ℓ`-th powers. -/
noncomputable def unitClass (ℓ : ℕ) (u : (DescentAlg K A)ˣ) : DescentTarget K A ℓ :=
  Additive.ofMul (QuotientGroup.mk u)

theorem unitClass_mul (ℓ : ℕ) (u v : (DescentAlg K A)ˣ) :
    unitClass ℓ (u * v) = unitClass ℓ u + unitClass ℓ v := rfl

theorem unitClass_pow (ℓ : ℕ) (u : (DescentAlg K A)ˣ) : unitClass ℓ (u ^ ℓ) = 0 :=
  congrArg Additive.ofMul ((QuotientGroup.eq_one_iff (u ^ ℓ)).mpr ⟨u, rfl⟩)

/-- The class of a unit is trivial exactly when the unit is an `ℓ`-th power in `Lˣ`. -/
theorem unitClass_eq_zero_iff (ℓ : ℕ) (u : (DescentAlg K A)ˣ) :
    unitClass ℓ u = 0 ↔ ∃ v : (DescentAlg K A)ˣ, v ^ ℓ = u := by
  have h : unitClass ℓ u = 0 ↔ (QuotientGroup.mk u : (DescentAlg K A)ˣ ⧸
      (powMonoidHom ℓ : (DescentAlg K A)ˣ →* (DescentAlg K A)ˣ).range) = 1 := Iff.rfl
  exact h.trans ((QuotientGroup.eq_one_iff u).trans MonoidHom.mem_range)

theorem unitClass_surjective (ℓ : ℕ) :
    Function.Surjective (unitClass (K := K) (A := A) ℓ) := by
  intro t
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul t)
  exact ⟨u, congrArg Additive.ofMul hu⟩

/-- **The target is killed by `ℓ`**: it is a vector space over the field with `ℓ` elements when
`ℓ` is prime. -/
theorem nsmul_descentTarget (ℓ : ℕ) (t : DescentTarget K A ℓ) : ℓ • t = 0 := by
  obtain ⟨u, rfl⟩ := unitClass_surjective ℓ t
  exact unitClass_pow ℓ u

/-- If `a ^ ℓ * u = b ^ ℓ` in `L` with `a`, `b`, `u` units, the class of `u` is trivial. -/
theorem unitClass_eq_zero_of_pow_mul {ℓ : ℕ} {u a b : (DescentAlg K A)ˣ}
    (h : (a : DescentAlg K A) ^ ℓ * u = (b : DescentAlg K A) ^ ℓ) : unitClass ℓ u = 0 := by
  have h' : a ^ ℓ * u = b ^ ℓ := Units.ext h
  have hu : u = (a⁻¹ * b) ^ ℓ := by
    rw [mul_pow, inv_pow, ← h', inv_mul_cancel_left]
  rw [hu]
  exact unitClass_pow ℓ _

/-- **Additive maps out of the target.** A homomorphism from `Lˣ` to an additive group that
kills `ℓ`-th powers factors through the target. This is the form in which a functional with
values in the field with `ℓ` elements (a Fermat quotient, for instance) is applied to a descent
value. -/
noncomputable def DescentTarget.lift {M : Type*} [AddCommGroup M] (ℓ : ℕ)
    (f : (DescentAlg K A)ˣ →* Multiplicative M) (hf : ∀ u, f (u ^ ℓ) = 1) :
    DescentTarget K A ℓ →+ M where
  toFun t := Multiplicative.toAdd (QuotientGroup.lift _ f
    (by rintro _ ⟨u, rfl⟩; exact MonoidHom.mem_ker.mpr (hf u)) (Additive.toMul t))
  map_zero' := by simp
  map_add' s t := by simp

theorem DescentTarget.lift_unitClass {M : Type*} [AddCommGroup M] (ℓ : ℕ)
    (f : (DescentAlg K A)ˣ →* Multiplicative M) (hf : ∀ u, f (u ^ ℓ) = 1)
    (u : (DescentAlg K A)ˣ) :
    DescentTarget.lift ℓ f hf (unitClass ℓ u) = Multiplicative.toAdd (f u) := rfl

end Target

variable {K : Type u} [Field K] {ℓ : ℕ} {A : K}

/-! ### The monic associate of a polynomial -/

/-- `p` divided by its leading coefficient: the monic associate of `p` (and `0` for `p = 0`). -/
noncomputable def monicPart (p : K[X]) : K[X] := C p.leadingCoeff⁻¹ * p

theorem leadingCoeff_mul_monicPart (p : K[X]) : C p.leadingCoeff * monicPart p = p := by
  by_cases hp : p = 0
  · simp [monicPart, hp]
  · rw [monicPart, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hp), C_1,
      one_mul]

theorem monicPart_monic {p : K[X]} (hp : p ≠ 0) : (monicPart p).Monic := by
  rw [Monic, monicPart, leadingCoeff_mul, leadingCoeff_C,
    inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)]

theorem monicPart_mul (p q : K[X]) : monicPart (p * q) = monicPart p * monicPart q := by
  simp only [monicPart, leadingCoeff_mul, mul_inv, C_mul]
  ring

theorem monicPart_C {a : K} (ha : a ≠ 0) : monicPart (C a) = 1 := by
  rw [monicPart, leadingCoeff_C, ← C_mul, inv_mul_cancel₀ ha, C_1]

theorem monicPart_eq_of_associated {p q : K[X]} (h : Associated p q) :
    monicPart p = monicPart q := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [monicPart_mul, ← hau, monicPart_C ha.ne_zero, mul_one]

theorem monicPart_generator {I : Ideal K[X]} {g : K[X]} (h : I = Ideal.span {g}) :
    monicPart (Submodule.IsPrincipal.generator I) = monicPart g := by
  apply monicPart_eq_of_associated
  rw [← Ideal.span_singleton_eq_span_singleton, Ideal.span_singleton_generator, h]

theorem monicPart_generator_dvd {I : Ideal K[X]} {n : K[X]} (hn : n ∈ I) :
    monicPart (Submodule.IsPrincipal.generator I) ∣ n := by
  have h2 : n ∈ Ideal.span {Submodule.IsPrincipal.generator I} := by
    rw [Ideal.span_singleton_generator]; exact hn
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp h2
  refine ⟨C (Submodule.IsPrincipal.generator I).leadingCoeff * c, ?_⟩
  conv_lhs => rw [← leadingCoeff_mul_monicPart (Submodule.IsPrincipal.generator I)]
  ring

/-! ### Reduction modulo `x` and the norm to `K[y]` -/

section Norm

variable [Fact (Odd ℓ)]

/-- Reduction modulo `x` on the second presentation: `x ↦ 0`, `y ↦ √A`. -/
noncomputable def modXY : CoordRingY K ℓ A →+* DescentAlg K A :=
  AdjoinRoot.lift (toL K A) 0 (by
    rw [eval₂_polyY, zero_pow (Fact.out : Odd ℓ).pos.ne', zero_sub, neg_eq_zero]
    exact AdjoinRoot.mk_self)

/-- **Reduction modulo `x`**: the ring homomorphism from the coordinate ring to `L` with
`x ↦ 0`, `y ↦ √A`. On paper: the value of a function at the pair of points above `x = 0`. -/
noncomputable def modX : CoordRing K ℓ A →+* DescentAlg K A :=
  modXY.comp (swap : CoordRing K ℓ A ≃+* CoordRingY K ℓ A).toRingHom

theorem modXY_mk (p : K[X][X]) :
    modXY (AdjoinRoot.mk (polyY K ℓ A) p) = toL K A (p.coeff 0) := by
  rw [modXY, AdjoinRoot.lift_mk, eval₂_at_zero]

theorem modX_x : modX (CoordRing.x K ℓ A) = 0 := by
  show modXY (swap (CoordRing.x K ℓ A)) = 0
  rw [swap_x, modXY, AdjoinRoot.lift_root]

theorem modX_y : modX (CoordRing.y K ℓ A) = sqrtA K A := by
  show modXY (swap (CoordRing.y K ℓ A)) = _
  rw [swap_y, modXY, AdjoinRoot.lift_of]
  exact AdjoinRoot.mk_X

theorem coeff_modByMonic_X_pow {R : Type*} [CommRing R] (r : R[X]) {n k : ℕ} (hk : k < n) :
    (r %ₘ X ^ n).coeff k = r.coeff k := by
  have h := congrArg (fun q => q.coeff k) (modByMonic_add_div r (X ^ n : R[X]))
  simp only [coeff_add, coeff_X_pow_mul', not_le.mpr hk, ↓reduceIte, add_zero] at h
  exact h

omit [Fact (Odd ℓ)] in
/-- The matrix of multiplication by an element in the basis `1, x, …, x ^ (ℓ - 1)` over `K[y]`,
read in `L`: the entry `(i, j)` is the coefficient of `x ^ (i - j)` for `j ≤ i`, and `0` above
the diagonal (there every entry is a multiple of `x ^ ℓ = y ^ 2 - A`). -/
theorem toL_leftMulMatrix (hm : (polyY K ℓ A).Monic) (p : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hm).dim) :
    toL K A (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis
        (AdjoinRoot.mk (polyY K ℓ A) p) i j) =
      if (j : ℕ) ≤ (i : ℕ) then toL K A (p.coeff (i - j)) else 0 := by
  have hi : (i : ℕ) < ℓ :=
    lt_of_lt_of_eq i.isLt ((AdjoinRoot.powerBasis'_dim hm).trans natDegree_polyY)
  have hmap : (polyY K ℓ A).map (toL K A) = X ^ ℓ := by
    have h0 : toL K A (X ^ 2 - C A) = 0 := AdjoinRoot.mk_self
    show (X ^ ℓ - C (X ^ 2 - C A) : K[X][X]).map (toL K A) = X ^ ℓ
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, h0, C_0, sub_zero]
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    ← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  change toL K A ((AdjoinRoot.modByMonicHom hm
    (AdjoinRoot.mk (polyY K ℓ A) (p * X ^ (j : ℕ)))).coeff (i : ℕ)) = _
  rw [AdjoinRoot.modByMonicHom_mk, ← coeff_map, Polynomial.map_modByMonic _ hm, hmap,
    coeff_modByMonic_X_pow _ hi, Polynomial.map_mul, Polynomial.map_pow, map_X,
    coeff_mul_X_pow', coeff_map]

/-- **The norm to `K[y]`, read in `L`, is the `ℓ`-th power of the reduction modulo `x`.** The
ring modulo `y ^ 2 - A` is `L[x] / (x ^ ℓ)`, where multiplication by an element is triangular
with its constant term on the diagonal. -/
theorem toL_norm (z : CoordRingY K ℓ A) : toL K A (Algebra.norm K[X] z) = modXY z ^ ℓ := by
  classical
  have hm : (polyY K ℓ A).Monic := polyY_monic (Fact.out : Odd ℓ).pos.ne'
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis, RingHom.map_det,
    Matrix.det_of_isLowerTriangular]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Finset.prod_congr rfl (fun i _ => toL_leftMulMatrix hm p i i)]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, AdjoinRoot.powerBasis'_dim, natDegree_polyY, modXY_mk]
  · intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [toL_leftMulMatrix hm p i j]
    simp only [not_le.mpr hij', ↓reduceIte]

/-- The norm of an element of the coordinate ring to `K[y]` (a polynomial in the variable
`y`). The coordinate ring is free of rank `ℓ` over `K[y]`. -/
noncomputable def normY (h : CoordRing K ℓ A) : K[X] := Algebra.norm K[X] (swap h)

omit [Fact (Odd ℓ)] in
theorem normY_mul (h₁ h₂ : CoordRing K ℓ A) : normY (h₁ * h₂) = normY h₁ * normY h₂ := by
  rw [normY, map_mul, map_mul]
  rfl

omit [Fact (Odd ℓ)] in
theorem normY_one : normY (1 : CoordRing K ℓ A) = 1 := by
  rw [normY, map_one, map_one]

/-- **The norm to `K[y]` of `h`, read in `L`, is `(h mod x) ^ ℓ`.** -/
theorem toL_normY (h : CoordRing K ℓ A) : toL K A (normY h) = modX h ^ ℓ :=
  toL_norm (swap h)

theorem minpoly_rootY : minpoly K[X] (AdjoinRoot.root (polyY K ℓ A)) = polyY K ℓ A := by
  have hm : (polyY K ℓ A).Monic := polyY_monic (Fact.out : Odd ℓ).pos.ne'
  refine (minpoly.unique' K[X] _ hm ?_ ?_).symm
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  · intro q hq
    by_cases hq1 : aeval (AdjoinRoot.root (polyY K ℓ A)) q = 0
    · left
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hq1
      exact Polynomial.eq_zero_of_dvd_of_degree_lt hq1 hq
    · exact Or.inr hq1

/-- **The norm to `K[y]` of `p(y) - x`** is `p ^ ℓ - (y ^ 2 - A)`: the defining polynomial
`x ^ ℓ - (y ^ 2 - A)` of the coordinate ring over `K[y]`, evaluated at `x = p`. -/
theorem norm_of_sub_root (p : K[X]) :
    Algebra.norm K[X] (AdjoinRoot.of (polyY K ℓ A) p - AdjoinRoot.root (polyY K ℓ A)) =
      p ^ ℓ - (X ^ 2 - C A) := by
  classical
  have hm : (polyY K ℓ A).Monic := polyY_monic (Fact.out : Odd ℓ).pos.ne'
  have h := Matrix.eval_charpoly (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis
    (AdjoinRoot.powerBasis' hm).gen) p
  rw [charpoly_leftMulMatrix, AdjoinRoot.powerBasis'_gen, minpoly_rootY, ← eval₂_id,
    eval₂_polyY, RingHom.id_apply] at h
  have hsc : Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis
      (AdjoinRoot.of (polyY K ℓ A) p) = Matrix.scalar _ p := by
    rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  rw [h, Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis, map_sub, hsc]

end Norm

/-! ### The descent map on ideals -/

section Delta

variable [Fact (Odd ℓ)] [IsSmooth K ℓ A]

/-- The norm of an ideal of the coordinate ring to `K[y]`: Mathlib's relative norm, taken in the
presentation of the ring over `K[y]`. -/
noncomputable def normIdealY (I : Ideal (CoordRing K ℓ A)) : Ideal K[X] :=
  Ideal.relNorm K[X] (I.map (swap : CoordRing K ℓ A ≃+* CoordRingY K ℓ A))

/-- The monic generator of the norm to `K[y]` of an ideal (`0` for the zero ideal). -/
noncomputable def descentPoly (I : Ideal (CoordRing K ℓ A)) : K[X] :=
  monicPart (Submodule.IsPrincipal.generator (normIdealY I))

/-- **The descent map on ideals**: the monic generator of the norm of `I` to `K[y]`, read in
`L = K[y] / (y ^ 2 - A)`. On paper, for `I` prime to `(x)`: the function `y - √A` evaluated on
the divisor of `I`, up to the sign `(-1) ^ deg`. -/
noncomputable def delta (I : Ideal (CoordRing K ℓ A)) : DescentAlg K A :=
  toL K A (descentPoly I)

theorem normIdealY_mul (I J : Ideal (CoordRing K ℓ A)) :
    normIdealY (I * J) = normIdealY I * normIdealY J := by
  unfold normIdealY
  rw [Ideal.map_mul, map_mul]

theorem normIdealY_top : normIdealY (⊤ : Ideal (CoordRing K ℓ A)) = ⊤ := by
  unfold normIdealY
  rw [Ideal.map_top, Ideal.relNorm_top]

theorem normIdealY_span_singleton (h : CoordRing K ℓ A) :
    normIdealY (Ideal.span {h}) = Ideal.span {normY h} := by
  unfold normIdealY normY
  rw [Ideal.map_span, Set.image_singleton, Ideal.relNorm_singleton, Algebra.intNorm_eq_norm]

theorem descentPoly_mul (I J : Ideal (CoordRing K ℓ A)) :
    descentPoly (I * J) = descentPoly I * descentPoly J := by
  unfold descentPoly
  rw [← monicPart_mul]
  apply monicPart_generator
  rw [normIdealY_mul, ← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_generator, Ideal.span_singleton_generator]

/-- **The descent map is multiplicative.** -/
theorem delta_mul (I J : Ideal (CoordRing K ℓ A)) : delta (I * J) = delta I * delta J := by
  unfold delta
  rw [descentPoly_mul, map_mul]

theorem descentPoly_top : descentPoly (⊤ : Ideal (CoordRing K ℓ A)) = 1 := by
  have h : normIdealY (⊤ : Ideal (CoordRing K ℓ A)) = Ideal.span {(1 : K[X])} := by
    rw [normIdealY_top, Ideal.span_singleton_one]
  have h1 : monicPart (1 : K[X]) = 1 := by
    simpa using monicPart_C (one_ne_zero (α := K))
  unfold descentPoly
  rw [monicPart_generator h, h1]

theorem delta_top : delta (⊤ : Ideal (CoordRing K ℓ A)) = 1 := by
  unfold delta
  rw [descentPoly_top, map_one]

theorem descentPoly_span_singleton (h : CoordRing K ℓ A) :
    descentPoly (Ideal.span {h}) = monicPart (normY h) :=
  monicPart_generator (normIdealY_span_singleton h)

/-- **The descent map on a principal ideal**: the leading coefficient of the norm of `h` to
`K[y]`, times `delta (h)`, is the `ℓ`-th power of `h mod x`. -/
theorem leadingCoeff_mul_delta_span_singleton (h : CoordRing K ℓ A) :
    toL K A (C (normY h).leadingCoeff) * delta (Ideal.span {h}) = modX h ^ ℓ := by
  unfold delta
  rw [descentPoly_span_singleton, ← map_mul, leadingCoeff_mul_monicPart, toL_normY]

/-- **On an ideal prime to `(x)` the descent map takes a unit of `L` as value.** -/
theorem isUnit_delta {I : Ideal (CoordRing K ℓ A)}
    (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) : IsUnit (delta I) := by
  have hℓ : ℓ ≠ 0 := (Fact.out : Odd ℓ).pos.ne'
  have h1 : I ⊔ Ideal.span {CoordRing.x K ℓ A ^ ℓ} = ⊤ := by
    rw [← Ideal.span_singleton_pow]
    exact Ideal.sup_pow_eq_top hI
  have h2 : (1 : CoordRing K ℓ A) ∈ I ⊔ Ideal.span {CoordRing.x K ℓ A ^ ℓ} := by
    rw [h1]
    exact Submodule.mem_top
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp h2
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  have hmod : modX a = 1 := by
    have h3 := congrArg modX hac
    rwa [map_add, map_mul, map_pow, modX_x, zero_pow hℓ, mul_zero, add_zero, map_one] at h3
  have hmem : normY a ∈ normIdealY I :=
    Ideal.norm_mem_relNorm K[X] _ (Ideal.mem_map_of_mem _ ha)
  have hdvd : delta I ∣ toL K A (normY a) :=
    map_dvd (toL K A) (monicPart_generator_dvd hmem)
  rw [toL_normY, hmod, one_pow] at hdvd
  exact isUnit_of_dvd_one hdvd

/-! ### Invariance under `x ↦ c * x` -/

omit [IsSmooth K ℓ A] in
theorem swap_scale_symm_of (c : K) (hc : c ^ ℓ = 1) :
    (swap : CoordRing K ℓ A ≃+* CoordRingY K ℓ A).toRingHom.comp
      ((scaleEquiv c hc).toRingHom.comp
        ((swap (K := K) (ℓ := ℓ) (A := A)).symm.toRingHom.comp
          (AdjoinRoot.of (polyY K ℓ A)))) = AdjoinRoot.of (polyY K ℓ A) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [swap, AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
  · simp [swap]

/-- The automorphism `x ↦ c * x`, `y ↦ y` (`c ^ ℓ = 1`) in the second presentation: an
automorphism of the coordinate ring **over `K[y]`**. -/
noncomputable def scaleEquivY (c : K) (hc : c ^ ℓ = 1) :
    CoordRingY K ℓ A ≃ₐ[K[X]] CoordRingY K ℓ A :=
  AlgEquiv.ofRingEquiv
    (f := ((swap (K := K) (ℓ := ℓ) (A := A)).symm.trans (scaleEquiv c hc)).trans swap)
    (fun p => congrArg (fun φ : K[X] →+* CoordRingY K ℓ A => φ p) (swap_scale_symm_of c hc))

omit [IsSmooth K ℓ A] in
theorem scaleEquivY_swap (c : K) (hc : c ^ ℓ = 1) (z : CoordRing K ℓ A) :
    scaleEquivY c hc (swap z) = swap (scaleEquiv c hc z) := by
  show swap (scaleEquiv c hc (swap.symm (swap z))) = _
  rw [RingEquiv.symm_apply_apply]

theorem normIdealY_map_scaleEquiv (c : K) (hc : c ^ ℓ = 1) (I : Ideal (CoordRing K ℓ A)) :
    normIdealY (I.map (scaleEquiv c hc)) = normIdealY I := by
  have h : (I.map (scaleEquiv c hc)).map (swap : CoordRing K ℓ A ≃+* CoordRingY K ℓ A) =
      (I.map (swap : CoordRing K ℓ A ≃+* CoordRingY K ℓ A)).map (scaleEquivY c hc) := by
    ext z
    simp only [Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨swap v, ⟨v, hv, rfl⟩, scaleEquivY_swap c hc v⟩
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨scaleEquiv c hc v, ⟨v, hv, rfl⟩, (scaleEquivY_swap c hc v).symm⟩
  unfold normIdealY
  rw [h, Ideal.relNorm_map_algEquiv]

/-- **The descent map is invariant under the automorphism `x ↦ c * x`** (`c ^ ℓ = 1`): the
automorphism fixes `K[y]`, so it preserves norms to `K[y]`. With `c = ζ⁻¹` this is
`δ(ζ · I) = δ(I)` for the action `J.zeta` on classes. -/
theorem delta_map_scaleEquiv (c : K) (hc : c ^ ℓ = 1) (I : Ideal (CoordRing K ℓ A)) :
    delta (I.map (scaleEquiv c hc)) = delta I := by
  have h : descentPoly (I.map (scaleEquiv c hc)) = descentPoly I := by
    unfold descentPoly
    apply monicPart_generator
    rw [normIdealY_map_scaleEquiv, Ideal.span_singleton_generator]
  unfold delta
  rw [h]

/-! ### The value at a point -/

/-- The norm to `K[y]` of the ideal of a point `(x₀, y₀)` of the curve with `y₀ ≠ 0` is
`(y - y₀)`. -/
theorem normIdealY_pointIdeal (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ ℓ + A) (hy : y₀ ≠ 0) :
    normIdealY (pointIdeal (ℓ := ℓ) (A := A) x₀ y₀) = Ideal.span {X - C y₀} := by
  have hℓ : ℓ ≠ 0 := (Fact.out : Odd ℓ).pos.ne'
  have h2 : (2 : K) ≠ 0 := (inferInstance : IsSmooth K ℓ A).two_ne_zero
  have hmax : (Ideal.span {(X - C y₀ : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C y₀)
  have hPtop : (pointIdeal (ℓ := ℓ) (A := A) x₀ y₀).map
      (swap : CoordRing K ℓ A ≃+* CoordRingY K ℓ A) ≠ ⊤ := by
    intro htop
    have h1 : (1 : CoordRingY K ℓ A) ∈ (pointIdeal (ℓ := ℓ) (A := A) x₀ y₀).map
        (swap : CoordRing K ℓ A ≃+* CoordRingY K ℓ A) := by
      rw [htop]
      exact Submodule.mem_top
    rw [Ideal.mem_map_of_equiv] at h1
    obtain ⟨w, hw, hw1⟩ := h1
    have hw' : w = 1 :=
      (swap (K := K) (ℓ := ℓ) (A := A)).injective (hw1.trans (map_one swap).symm)
    exact (pointIdeal_isMaximal x₀ y₀ h).ne_top ((Ideal.eq_top_iff_one _).mpr (hw' ▸ hw))
  have hP := map_swap_pointIdeal (ℓ := ℓ) (A := A) x₀ y₀
  unfold normIdealY
  generalize (pointIdeal (ℓ := ℓ) (A := A) x₀ y₀).map
    (swap : CoordRing K ℓ A ≃+* CoordRingY K ℓ A) = P at hP hPtop ⊢
  have hne : Ideal.relNorm K[X] P ≠ ⊤ := by
    intro htop
    have h1 : (1 : K[X]) ∈ Ideal.relNorm K[X] P := by
      rw [htop]
      exact Submodule.mem_top
    have h3 := Ideal.relNorm_le_comap K[X] P h1
    rw [Ideal.mem_comap, map_one] at h3
    exact hPtop ((Ideal.eq_top_iff_one _).mpr h3)
  have hle : Ideal.span {(X - C y₀ : K[X])} ≤ Ideal.relNorm K[X] P := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hmem1 : AdjoinRoot.of (polyY K ℓ A) (X - C y₀) ∈ P := by
      rw [hP]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hmem2 : AdjoinRoot.of (polyY K ℓ A) (C x₀) - AdjoinRoot.root (polyY K ℓ A) ∈ P := by
      have e : AdjoinRoot.of (polyY K ℓ A) (C x₀) - AdjoinRoot.root (polyY K ℓ A) =
          -(AdjoinRoot.root (polyY K ℓ A) - AdjoinRoot.of (polyY K ℓ A) (C x₀)) :=
        (neg_sub _ _).symm
      rw [hP, e]
      exact neg_mem (Ideal.subset_span (Set.mem_insert _ _))
    have hn1 : (X - C y₀ : K[X]) ^ ℓ ∈ Ideal.relNorm K[X] P := by
      have h3 := Ideal.norm_mem_relNorm K[X] P hmem1
      rwa [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap, finrank_coordRingY hℓ] at h3
    have hn2 : (X - C y₀ : K[X]) * (-(X + C y₀)) ∈ Ideal.relNorm K[X] P := by
      have h3 := Ideal.norm_mem_relNorm K[X] P hmem2
      rw [norm_of_sub_root] at h3
      have e : (C x₀ : K[X]) ^ ℓ - (X ^ 2 - C A) = (X - C y₀) * (-(X + C y₀)) := by
        have h4 : (C (y₀ ^ 2) : K[X]) = C (x₀ ^ ℓ + A) := by rw [h]
        simp only [C_add, C_pow] at h4
        linear_combination (-1 : K[X]) * h4
      rwa [e] at h3
    have hk : (C (2⁻¹ * y₀⁻¹) : K[X]) * (C y₀ + C y₀) = 1 := by
      rw [← C_add, ← C_mul]
      have h5 : 2⁻¹ * y₀⁻¹ * (y₀ + y₀) = (1 : K) := by
        field_simp
        ring
      rw [h5, C_1]
    have hcop : IsCoprime ((X - C y₀ : K[X]) ^ ℓ) (-(X + C y₀)) := by
      refine IsCoprime.pow_left ⟨-C (2⁻¹ * y₀⁻¹), -C (2⁻¹ * y₀⁻¹), ?_⟩
      linear_combination hk
    obtain ⟨u, v, huv⟩ := hcop
    have e2 : (X - C y₀ : K[X]) =
        u * (X - C y₀) * (X - C y₀) ^ ℓ + v * ((X - C y₀) * (-(X + C y₀))) := by
      linear_combination (-(X - C y₀ : K[X])) * huv
    rw [e2]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hn1) (Ideal.mul_mem_left _ _ hn2)
  exact (hmax.eq_of_le hne hle).symm

/-- **The value of the descent map at a point**: for a point `(x₀, y₀)` of the curve with
`y₀ ≠ 0`, the value on the ideal `(x - x₀, y - y₀)` is `√A - y₀`. (The function `y - √A` at the
point is `y₀ - √A`; the two differ by the sign `-1`, an `ℓ`-th power for odd `ℓ`.) -/
theorem delta_pointIdeal (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ ℓ + A) (hy : y₀ ≠ 0) :
    delta (pointIdeal (ℓ := ℓ) (A := A) x₀ y₀) =
      sqrtA K A - AdjoinRoot.of (X ^ 2 - C A : K[X]) y₀ := by
  have hmon : monicPart (X - C y₀ : K[X]) = X - C y₀ := by
    rw [monicPart, (monic_X_sub_C y₀).leadingCoeff, inv_one, C_1, one_mul]
  unfold delta descentPoly
  rw [monicPart_generator (normIdealY_pointIdeal x₀ y₀ h hy), hmon, map_sub, AdjoinRoot.mk_X,
    AdjoinRoot.mk_C]

end Delta

/-- **The two conjugate values at a point multiply to an `ℓ`-th power**: for a point
`(x₀, y₀)` of the curve, `(√A - y₀) * (√A + y₀) = -x₀ ^ ℓ` in `L`; their difference is
`-2 * y₀`. This is the algebraic identity behind "the value is unramified away from `2 A`". -/
theorem pointValue_mul_conj (x₀ y₀ : K) (h : y₀ ^ 2 = x₀ ^ ℓ + A) :
    (sqrtA K A - AdjoinRoot.of (X ^ 2 - C A : K[X]) y₀) *
        (sqrtA K A + AdjoinRoot.of (X ^ 2 - C A : K[X]) y₀) =
      -AdjoinRoot.of (X ^ 2 - C A : K[X]) (x₀ ^ ℓ) := by
  have hs := sqrtA_sq K A
  have h4 := congrArg (AdjoinRoot.of (X ^ 2 - C A : K[X])) h
  rw [map_pow, map_add] at h4
  linear_combination hs - h4

/-! ### The class of the value, and the endomorphism `1 - ζ` -/

section DeltaClass

variable [Fact (Odd ℓ)] [IsSmooth K ℓ A]

/-- **The descent map on ideals prime to `(x)`, with values in `Lˣ` modulo `ℓ`-th powers.** -/
noncomputable def deltaClass (I : Ideal (CoordRing K ℓ A))
    (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) : DescentTarget K A ℓ :=
  unitClass ℓ (isUnit_delta hI).unit

theorem deltaClass_congr {I I' : Ideal (CoordRing K ℓ A)}
    (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (hI' : I' ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) (h : delta I = delta I') :
    deltaClass I hI = deltaClass I' hI' := by
  unfold deltaClass
  congr 1
  exact Units.ext h

theorem deltaClass_mul {I I' : Ideal (CoordRing K ℓ A)}
    (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (hI' : I' ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (hII' : I * I' ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) :
    deltaClass (I * I') hII' = deltaClass I hI + deltaClass I' hI' := by
  unfold deltaClass
  rw [← unitClass_mul]
  congr 1
  exact Units.ext (delta_mul I I')

theorem deltaClass_map_scaleEquiv (c : K) (hc : c ^ ℓ = 1) {I : Ideal (CoordRing K ℓ A)}
    (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (hI' : I.map (scaleEquiv c hc) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) :
    deltaClass (I.map (scaleEquiv c hc)) hI' = deltaClass I hI :=
  deltaClass_congr hI' hI (delta_map_scaleEquiv c hc I)

/-- **A principal ideal prime to `(x)` has trivial class, if the leading coefficient of the norm
of its generator to `K[y]` is an `ℓ`-th power in `K`.** (On paper that coefficient is always an
`ℓ`-th power; that is not proved in this file.) -/
theorem deltaClass_span_singleton {h : CoordRing K ℓ A}
    (hh : Ideal.span {h} ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) (c : Kˣ)
    (hc : (normY h).leadingCoeff = (c : K) ^ ℓ) : deltaClass (Ideal.span {h}) hh = 0 := by
  have hℓ : ℓ ≠ 0 := (Fact.out : Odd ℓ).pos.ne'
  have key : (AdjoinRoot.of (X ^ 2 - C A : K[X]) (c : K)) ^ ℓ * delta (Ideal.span {h}) =
      modX h ^ ℓ := by
    rw [← leadingCoeff_mul_delta_span_singleton h, hc, AdjoinRoot.mk_C, map_pow]
  have huc : IsUnit (AdjoinRoot.of (X ^ 2 - C A : K[X]) (c : K)) := c.isUnit.map _
  have hm : IsUnit (modX h) := by
    rw [← isUnit_pow_iff hℓ, ← key]
    exact (huc.pow ℓ).mul (isUnit_delta hh)
  exact unitClass_eq_zero_of_pow_mul (a := huc.unit) (b := hm.unit) key

/-- **Every class contains an ideal prime to `(x)`**: Mathlib's
`ClassGroup.exists_mk0_eq_and_isCoprime` for the ideal `(x)` of the coordinate ring. So every
element of `J K ℓ A` is the class of an ideal on which `deltaClass` is defined. -/
theorem exists_mk0_eq_and_primeToX (D : J K ℓ A) :
    ∃ I : (Ideal (CoordRing K ℓ A))⁰,
      (I : Ideal (CoordRing K ℓ A)) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤ ∧
        Additive.ofMul (ClassGroup.mk0 I) = D := by
  have hx : Ideal.span {CoordRing.x K ℓ A} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h0
    exact X_ne_zero (of_injective (h0.trans (map_zero _).symm))
  obtain ⟨I, hI, hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (Additive.toMul D) hx
  exact ⟨I, Ideal.isCoprime_iff_sup_eq.mp hcop, congrArg Additive.ofMul hI⟩

end DeltaClass

/-- **The endomorphism `1 - ζ` of the group**, `D ↦ D - ζ · D`, for an `ℓ`-th root of unity `ζ`
of `K` acting through `J.zeta`. -/
noncomputable def J.lam [Fact (Odd ℓ)] (ζ : K) (hζ : ζ ^ ℓ = 1) : J K ℓ A →+ J K ℓ A :=
  AddMonoidHom.id _ - (J.zeta ζ hζ).toAddMonoidHom

theorem J.lam_apply [Fact (Odd ℓ)] (ζ : K) (hζ : ζ ^ ℓ = 1) (D : J K ℓ A) :
    J.lam ζ hζ D = D - J.zeta ζ hζ D := rfl

theorem J.lam_ofPoint [Fact (Odd ℓ)] [IsSmooth K ℓ A] (ζ : K) (hζ : ζ ^ ℓ = 1) (x₀ y₀ : K) :
    J.lam ζ hζ (ofPoint (ℓ := ℓ) (A := A) x₀ y₀) = ofPoint x₀ y₀ - ofPoint (ζ * x₀) y₀ := by
  rw [J.lam_apply, J.zeta_ofPoint]

end GenFermat.OddHyperelliptic
