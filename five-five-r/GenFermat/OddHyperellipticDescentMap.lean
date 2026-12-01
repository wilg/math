/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.OddHyperellipticNorm
import Mathlib.Tactic

/-!
# The descent map of the curve `y ^ 2 = x ^ ℓ + A` on its group `J`

Scaffolding: textbook mathematics. Every proof in this file is complete.

`GenFermat/OddHyperellipticDescent.lean` defines the descent map `deltaClass` on ideals prime to `(x)`.
Here it is defined on the group `J K ℓ A` (the class group of the coordinate ring): the value on
a class is `deltaClass` of any ideal of the class prime to `(x)`. It is well defined because a
non-zero principal ideal prime to `(x)` has trivial `deltaClass` (`C01`, through
`deltaClass_span_singleton_eq_zero`).

## Definitions (namespace `GenFermat.OddHyperelliptic`)

* `J.descent`: the descent map `J K ℓ A →+ DescentTarget K A ℓ`.

## Results

* `deltaClass_eq_of_mk0_eq`: two ideals of one class, both prime to `(x)`, have the same value.
* `J.descent_of_eq`, `J.descent_mk0`: the value on the class of an ideal prime to `(x)` is its
  `deltaClass`.
* `J.descent_ofPoint`: on the class of a point `(x₀, y₀)` with `x₀ ≠ 0`, `y₀ ≠ 0`, the value is
  the class of `√A - y₀`.
* `J.descent_zeta`, `J.descent_lam` (`KillsLam`): the map is invariant under the action of an
  `ℓ`-th root of unity `ζ`, so it vanishes on `(1 - ζ) J`.
* `J.descent_nsmul`: it vanishes on `ℓ J`.
* `norm_coordRingY_map`, `normY_map`, `normIdealY_map`: the norm to `K[y]` (of an element, of a
  non-zero ideal) commutes with a homomorphism of fields `f : K →+* K'`.
* `delta_map`, `deltaClass_map`, `J.descent_map`: so do the descent maps on ideals and on `J`:
  `Φ(J.map f D) = f_* Φ(D)`, with `f_*` the map `DescentTarget.map f ℓ` induced on targets.

## Further definitions

* `CoordRingY.map f`, `DescentAlg.map f`, `DescentTarget.map f ℓ`: the maps induced by `f`.
-/

@[expose] public section

open Polynomial

open scoped nonZeroDivisors

namespace GenFermat.OddHyperelliptic

universe u

variable {K : Type u} [Field K] {ℓ : ℕ} {A : K}

/-- Cancellation in the target (stated once, to avoid an instance search that does not
terminate). -/
theorem descentTarget_add_right_cancel {s t u : DescentTarget K A ℓ} (h : s + u = t + u) :
    s = t := by
  have h1 : s = s + u - u := (add_sub_cancel_right s u).symm
  have h2 : t + u - u = t := add_sub_cancel_right t u
  rw [h1, h]
  exact h2

section DescentMap

variable [Fact (Odd ℓ)] [IsSmooth K ℓ A]

omit [Fact (Odd ℓ)] [IsSmooth K ℓ A] in
/-- A product of two ideals prime to `(x)` is prime to `(x)`. -/
theorem primeToX_mul {I I' : Ideal (CoordRing K ℓ A)}
    (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (hI' : I' ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) :
    I * I' ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤ := by
  rw [← Ideal.isCoprime_iff_sup_eq] at hI hI' ⊢
  exact hI.mul_left hI'

/-- A principal ideal of the class `1`, prime to `(x)`, has trivial `deltaClass` (`C01`). -/
theorem deltaClass_eq_zero_of_mk0_eq_one {I : (Ideal (CoordRing K ℓ A))⁰}
    (hI : (I : Ideal (CoordRing K ℓ A)) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (h : ClassGroup.mk0 I = 1) : deltaClass (I : Ideal (CoordRing K ℓ A)) hI = 0 := by
  have h1 : ClassGroup.mk0 (⟨(I : Ideal (CoordRing K ℓ A)), I.property⟩ :
      (Ideal (CoordRing K ℓ A))⁰) = 1 := h
  obtain ⟨⟨g, hg⟩⟩ := (ClassGroup.mk0_eq_one_iff I.property).mp h1
  rw [Ideal.submodule_span_eq] at hg
  have hg' : Ideal.span {g} ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤ := hg ▸ hI
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hg
    exact (mem_nonZeroDivisors_iff_ne_zero.mp I.property) hg
  rw [deltaClass_congr hI hg' (by rw [hg])]
  exact deltaClass_span_singleton_eq_zero hg' hg0

/-- **Well defined on classes**: two non-zero ideals of one class, both prime to `(x)`, have the
same `deltaClass`. -/
theorem deltaClass_eq_of_mk0_eq {I I' : (Ideal (CoordRing K ℓ A))⁰}
    (hI : (I : Ideal (CoordRing K ℓ A)) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (hI' : (I' : Ideal (CoordRing K ℓ A)) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (h : ClassGroup.mk0 I = ClassGroup.mk0 I') :
    deltaClass (I : Ideal (CoordRing K ℓ A)) hI = deltaClass (I' : Ideal (CoordRing K ℓ A)) hI' := by
  obtain ⟨I'', hI'', hcl⟩ := exists_mk0_eq_and_primeToX
    (Additive.ofMul (ClassGroup.mk0 I')⁻¹ : J K ℓ A)
  have hcl' : ClassGroup.mk0 I'' = (ClassGroup.mk0 I')⁻¹ := congrArg Additive.toMul hcl
  have hP : ∀ P : (Ideal (CoordRing K ℓ A))⁰,
      (hP : (P : Ideal (CoordRing K ℓ A)) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) →
      ClassGroup.mk0 P = ClassGroup.mk0 I' →
      deltaClass (P : Ideal (CoordRing K ℓ A)) hP + deltaClass (I'' : Ideal (CoordRing K ℓ A)) hI''
        = 0 := by
    intro P hP hPc
    have hm := primeToX_mul hP hI''
    rw [← deltaClass_mul hP hI'' hm]
    have hcoe : (P : Ideal (CoordRing K ℓ A)) * (I'' : Ideal (CoordRing K ℓ A)) =
        ((P * I'' : (Ideal (CoordRing K ℓ A))⁰) : Ideal (CoordRing K ℓ A)) := rfl
    have hm' : ((P * I'' : (Ideal (CoordRing K ℓ A))⁰) : Ideal (CoordRing K ℓ A))
        ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤ := hcoe ▸ hm
    rw [deltaClass_congr hm hm' (by rw [hcoe])]
    apply deltaClass_eq_zero_of_mk0_eq_one
    rw [map_mul, hPc, hcl', mul_inv_cancel]
  exact descentTarget_add_right_cancel ((hP I hI h).trans (hP I' hI' rfl).symm)

/-- The value of the descent map on a class: `deltaClass` of a chosen ideal of the class prime to
`(x)`. Use `J.descent`. -/
noncomputable def J.descentFun (D : J K ℓ A) : DescentTarget K A ℓ :=
  deltaClass _ (exists_mk0_eq_and_primeToX D).choose_spec.1

theorem J.descentFun_of_eq {D : J K ℓ A} {I : (Ideal (CoordRing K ℓ A))⁰}
    (hI : (I : Ideal (CoordRing K ℓ A)) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (hD : Additive.ofMul (ClassGroup.mk0 I) = D) :
    J.descentFun D = deltaClass (I : Ideal (CoordRing K ℓ A)) hI := by
  have hs := (exists_mk0_eq_and_primeToX D).choose_spec
  exact deltaClass_eq_of_mk0_eq hs.1 hI
    (congrArg Additive.toMul (hs.2.trans hD.symm))

/-- A homomorphism of groups. -/
noncomputable def J.descent : J K ℓ A →+ DescentTarget K A ℓ :=
  AddMonoidHom.mk' J.descentFun (by
    intro D D'
    obtain ⟨I, hI, rfl⟩ := exists_mk0_eq_and_primeToX D
    obtain ⟨I', hI', rfl⟩ := exists_mk0_eq_and_primeToX D'
    have hm := primeToX_mul hI hI'
    have hcoe : (I : Ideal (CoordRing K ℓ A)) * (I' : Ideal (CoordRing K ℓ A)) =
        ((I * I' : (Ideal (CoordRing K ℓ A))⁰) : Ideal (CoordRing K ℓ A)) := rfl
    have hm' : ((I * I' : (Ideal (CoordRing K ℓ A))⁰) : Ideal (CoordRing K ℓ A))
        ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤ := hcoe ▸ hm
    have hD : Additive.ofMul (ClassGroup.mk0 I) + Additive.ofMul (ClassGroup.mk0 I') =
        (Additive.ofMul (ClassGroup.mk0 (I * I')) : J K ℓ A) := by
      rw [map_mul]; rfl
    rw [hD, J.descentFun_of_eq hm' rfl, J.descentFun_of_eq hI rfl, J.descentFun_of_eq hI' rfl,
      ← deltaClass_mul hI hI' hm]
    exact deltaClass_congr hm' hm (by rw [hcoe]))

/-- **The value of the descent map on a class** is `deltaClass` of any ideal of the class prime
to `(x)`. -/
theorem J.descent_of_eq {D : J K ℓ A} {I : (Ideal (CoordRing K ℓ A))⁰}
    (hI : (I : Ideal (CoordRing K ℓ A)) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤)
    (hD : Additive.ofMul (ClassGroup.mk0 I) = D) :
    J.descent D = deltaClass (I : Ideal (CoordRing K ℓ A)) hI :=
  J.descentFun_of_eq hI hD

theorem J.descent_mk0 (I : (Ideal (CoordRing K ℓ A))⁰)
    (hI : (I : Ideal (CoordRing K ℓ A)) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) :
    J.descent (Additive.ofMul (ClassGroup.mk0 I) : J K ℓ A) =
      deltaClass (I : Ideal (CoordRing K ℓ A)) hI :=
  J.descent_of_eq hI rfl

/-- **The descent map vanishes on `ℓ J`**: its target is killed by `ℓ`. -/
theorem J.descent_nsmul (D : J K ℓ A) : J.descent (ℓ • D) = 0 := by
  rw [map_nsmul]
  exact nsmul_descentTarget ℓ _

/-! ### The value on the class of a point -/

omit [Fact (Odd ℓ)] [IsSmooth K ℓ A] in
/-- For a point `(x₀, y₀)` of the curve with `x₀ ≠ 0`, the value `√A - y₀` is a unit of `L`. -/
theorem isUnit_pointValue {x₀ y₀ : K} (h : y₀ ^ 2 = x₀ ^ ℓ + A) (hx : x₀ ≠ 0) :
    IsUnit (sqrtA K A - AdjoinRoot.of (X ^ 2 - C A : K[X]) y₀) := by
  have hu : IsUnit (-AdjoinRoot.of (X ^ 2 - C A : K[X]) (x₀ ^ ℓ)) :=
    ((IsUnit.mk0 _ (pow_ne_zero ℓ hx)).map (AdjoinRoot.of (X ^ 2 - C A : K[X]))).neg
  rw [← pointValue_mul_conj x₀ y₀ h] at hu
  exact isUnit_of_mul_isUnit_left hu

omit [Fact (Odd ℓ)] [IsSmooth K ℓ A] in
/-- The ideal of a point with `x₀ ≠ 0` is prime to `(x)`. -/
theorem pointIdeal_primeToX {x₀ : K} (y₀ : K) (hx : x₀ ≠ 0) :
    pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤ := by
  have h1 : AdjoinRoot.of (poly K ℓ A) (X - C x₀) ∈
      pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ ⊔ Ideal.span {CoordRing.x K ℓ A} :=
    Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
  have h2 : CoordRing.x K ℓ A ∈
      pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ ⊔ Ideal.span {CoordRing.x K ℓ A} :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have h3 : AdjoinRoot.of (poly K ℓ A) (C x₀) ∈
      pointIdeal (ℓ := ℓ) (A := A) x₀ y₀ ⊔ Ideal.span {CoordRing.x K ℓ A} := by
    have e : AdjoinRoot.of (poly K ℓ A) (C x₀) =
        CoordRing.x K ℓ A - AdjoinRoot.of (poly K ℓ A) (X - C x₀) := by
      rw [map_sub]; ring
    rw [e]
    exact Ideal.sub_mem _ h2 h1
  exact Ideal.eq_top_of_isUnit_mem _ h3 ((isUnit_C.mpr (IsUnit.mk0 _ hx)).map _)

/-- **The descent map on the class of a point** `(x₀, y₀)` of the curve with `x₀ ≠ 0` and
`y₀ ≠ 0`: the class of `√A - y₀` in `Lˣ` modulo `ℓ`-th powers. (On paper: `y - √A` at the point,
up to the sign `-1`, an `ℓ`-th power.) -/
theorem J.descent_ofPoint {x₀ y₀ : K} (h : y₀ ^ 2 = x₀ ^ ℓ + A) (hx : x₀ ≠ 0) (hy : y₀ ≠ 0) :
    J.descent (ofPoint (ℓ := ℓ) (A := A) x₀ y₀) = unitClass ℓ (isUnit_pointValue h hx).unit := by
  refine (J.descent_of_eq (I := ⟨pointIdeal x₀ y₀,
    mem_nonZeroDivisors_iff_ne_zero.mpr (pointIdeal_ne_bot x₀ y₀)⟩)
    (pointIdeal_primeToX (ℓ := ℓ) (A := A) y₀ hx) rfl).trans ?_
  unfold deltaClass
  congr 1
  exact Units.ext (delta_pointIdeal x₀ y₀ h hy)

/-! ### `KillsLam`: invariance under `ζ`, vanishing on `(1 - ζ) J` -/

omit [IsSmooth K ℓ A] in
/-- The image of an ideal prime to `(x)` under `x ↦ c * x` is prime to `(x)`. -/
theorem map_scaleEquiv_primeToX (c : K) (hc : c ^ ℓ = 1) {I : Ideal (CoordRing K ℓ A)}
    (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) :
    I.map (scaleEquiv c hc) ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤ := by
  have hu : IsUnit (algebraMap K (CoordRing K ℓ A) c) :=
    (IsUnit.mk0 c (ne_zero_of_pow_eq_one hc)).map _
  have hx : (Ideal.span {CoordRing.x K ℓ A}).map (scaleEquiv c hc) =
      Ideal.span {CoordRing.x K ℓ A} := by
    rw [Ideal.map_span, Set.image_singleton, scaleEquiv_x,
      Ideal.span_singleton_mul_left_unit hu]
  have h := congrArg (Ideal.map (scaleEquiv (A := A) c hc)) hI
  rwa [Ideal.map_sup, hx, Ideal.map_top] at h

/-- **The descent map commutes with the action of `ζ`**, which on its target is trivial:
`Φ(ζ · D) = Φ(D)` (Lemma 8.2; the automorphism `x ↦ ζ⁻¹ x` fixes `K[y]`). -/
theorem J.descent_zeta (ζ : K) (hζ : ζ ^ ℓ = 1) (D : J K ℓ A) :
    J.descent (J.zeta ζ hζ D) = J.descent D := by
  obtain ⟨I, hI, rfl⟩ := exists_mk0_eq_and_primeToX D
  have hc : ζ⁻¹ ^ ℓ = 1 := by rw [inv_pow, hζ, inv_one]
  have hI' := map_scaleEquiv_primeToX (A := A) ζ⁻¹ hc hI
  have hz : J.zeta ζ hζ (Additive.ofMul (ClassGroup.mk0 I) : J K ℓ A) =
      Additive.ofMul (ClassGroup.mk0 ⟨(I : Ideal (CoordRing K ℓ A)).map (scaleEquiv ζ⁻¹ hc),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective (scaleEquiv (A := A) ζ⁻¹ hc).injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.property)⟩) := by
    show Additive.ofMul (ClassGroup.mulEquiv (scaleEquiv (A := A) ζ⁻¹ _) (ClassGroup.mk0 I)) = _
    rw [ClassGroup.mulEquiv_mk0]
  rw [hz, J.descent_mk0 _ hI', J.descent_mk0 _ hI]
  exact deltaClass_map_scaleEquiv ζ⁻¹ hc hI hI'

/-- Auxiliary declaration. -/
theorem J.descent_lam (ζ : K) (hζ : ζ ^ ℓ = 1) (D : J K ℓ A) :
    J.descent (J.lam ζ hζ D) = 0 := by
  rw [J.lam_apply, map_sub, J.descent_zeta]
  exact sub_self (J.descent D)

end DescentMap

/-! ### Compatibility with a change of field -/

section BaseChange

universe v

variable {K' : Type v} [Field K']

theorem map_polyY (f : K →+* K') :
    (polyY K ℓ A).map (mapRingHom f) = polyY K' ℓ (f A) := by
  simp [polyY, Polynomial.map_sub, Polynomial.map_pow]

/-- The map of the second presentations induced by `f`. -/
noncomputable def CoordRingY.map (f : K →+* K') : CoordRingY K ℓ A →+* CoordRingY K' ℓ (f A) :=
  AdjoinRoot.map (mapRingHom f) (polyY K ℓ A) (polyY K' ℓ (f A)) (map_polyY f).symm.dvd

theorem swap_map (f : K →+* K') (h : CoordRing K ℓ A) :
    swap (CoordRing.map f h) = CoordRingY.map f (swap h) := by
  have e : (swap (K := K') (ℓ := ℓ) (A := f A)).toRingHom.comp (CoordRing.map f) =
      (CoordRingY.map f).comp (swap (K := K) (ℓ := ℓ) (A := A)).toRingHom := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
    · simp [CoordRingY.map, swap, toY, AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
    · simp [CoordRingY.map, swap, toY]
    · simp [CoordRingY.map, swap, toY]
  exact congrArg (fun φ : CoordRing K ℓ A →+* CoordRingY K' ℓ (f A) => φ h) e

variable [Fact (Odd ℓ)]

theorem repr_map (f : K →+* K') (p : K[X][X]) (i : ℕ) :
    ((AdjoinRoot.modByMonicHom (polyY_monic (Fact.out : Odd ℓ).pos.ne' : (polyY K' ℓ (f A)).Monic)
      (CoordRingY.map f (AdjoinRoot.mk (polyY K ℓ A) p))).coeff i) =
      ((AdjoinRoot.modByMonicHom (polyY_monic (Fact.out : Odd ℓ).pos.ne' : (polyY K ℓ A).Monic)
        (AdjoinRoot.mk (polyY K ℓ A) p)).coeff i).map f := by
  have hm : (polyY K ℓ A).Monic := polyY_monic (Fact.out : Odd ℓ).pos.ne'
  have hmk : CoordRingY.map f (AdjoinRoot.mk (polyY K ℓ A) p) =
      AdjoinRoot.mk (polyY K' ℓ (f A)) (p.map (mapRingHom f)) := by
    have e : (CoordRingY.map f).comp (AdjoinRoot.mk (polyY K ℓ A)) =
        (AdjoinRoot.mk (polyY K' ℓ (f A))).comp (mapRingHom (mapRingHom f)) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp [CoordRingY.map, AdjoinRoot.mk_C]
      · simp [CoordRingY.map]
    exact congrArg (fun φ : K[X][X] →+* CoordRingY K' ℓ (f A) => φ p) e
  rw [hmk, AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk, ← map_polyY f,
    ← Polynomial.map_modByMonic _ hm, coeff_map, coe_mapRingHom]

omit [Fact (Odd ℓ)] in
theorem repr_powerBasis' {R : Type*} [CommRing R] {g : R[X]} (hg : g.Monic) (w : AdjoinRoot g)
    (i : Fin (AdjoinRoot.powerBasis' hg).dim) :
    (AdjoinRoot.powerBasis' hg).basis.repr w i = (AdjoinRoot.modByMonicHom hg w).coeff i := rfl

/-- **The norm to `K[y]` commutes with a change of field.** -/
theorem norm_coordRingY_map (f : K →+* K') (z : CoordRingY K ℓ A) :
    Algebra.norm K'[X] (CoordRingY.map f z) = (Algebra.norm K[X] z).map f := by
  classical
  have hm : (polyY K ℓ A).Monic := polyY_monic (Fact.out : Odd ℓ).pos.ne'
  have hm' : (polyY K' ℓ (f A)).Monic := polyY_monic (Fact.out : Odd ℓ).pos.ne'
  have hd : (AdjoinRoot.powerBasis' hm).dim = (AdjoinRoot.powerBasis' hm').dim := by
    rw [AdjoinRoot.powerBasis'_dim, AdjoinRoot.powerBasis'_dim, natDegree_polyY, natDegree_polyY]
  let e := finCongr hd
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm').basis, ← coe_mapRingHom,
    RingHom.map_det]
  have hM : Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm').basis (CoordRingY.map f z) =
      Matrix.reindex e e ((mapRingHom f).mapMatrix
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis z)) := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    have hj : ((e.symm j : Fin _) : ℕ) = (j : ℕ) := rfl
    have hi : ((e.symm i : Fin _) : ℕ) = (i : ℕ) := rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
      AdjoinRoot.powerBasis'_gen, hj, repr_powerBasis', repr_powerBasis', hi]
    have hx : AdjoinRoot.root (polyY K' ℓ (f A)) ^ (j : ℕ) =
        CoordRingY.map f (AdjoinRoot.root (polyY K ℓ A) ^ (j : ℕ)) := by
      simp [CoordRingY.map]
    rw [hx, ← map_mul, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul, repr_map, coe_mapRingHom]
  rw [hM, Matrix.det_reindex_self]

theorem normY_map (f : K →+* K') (h : CoordRing K ℓ A) :
    normY (CoordRing.map f h) = (normY h).map f := by
  rw [normY, normY, swap_map, norm_coordRingY_map]

omit [Fact (Odd ℓ)] in
theorem monicPart_map (f : K →+* K') (p : K[X]) : monicPart (p.map f) = (monicPart p).map f := by
  simp [monicPart, Polynomial.map_mul, leadingCoeff_map, map_inv₀]

/-- The map `L → L'` induced by `f`: `√A ↦ √(f A)`. -/
noncomputable def DescentAlg.map (f : K →+* K') : DescentAlg K A →+* DescentAlg K' (f A) :=
  AdjoinRoot.map f (X ^ 2 - C A) (X ^ 2 - C (f A))
    (by rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C])

omit [Fact (Odd ℓ)] in
theorem DescentAlg.map_toL (f : K →+* K') (p : K[X]) :
    DescentAlg.map f (toL K A p) = toL K' (f A) (p.map f) := by
  have e : (DescentAlg.map (A := A) f).comp (toL K A) = (toL K' (f A)).comp (mapRingHom f) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [DescentAlg.map, AdjoinRoot.mk_C]
    · simp [DescentAlg.map]
  exact congrArg (fun φ : K[X] →+* DescentAlg K' (f A) => φ p) e

omit [Fact (Odd ℓ)] in
theorem DescentAlg.map_sqrtA (f : K →+* K') :
    DescentAlg.map f (sqrtA K A) = sqrtA K' (f A) := by
  simp [DescentAlg.map]

/-- **The map of descent targets induced by `f`**: the class of a unit `u` goes to the class of
its image. -/
noncomputable def DescentTarget.map (f : K →+* K') (ℓ : ℕ) :
    DescentTarget K A ℓ →+ DescentTarget K' (f A) ℓ :=
  DescentTarget.lift ℓ
    { toFun := fun u => Multiplicative.ofAdd
        (unitClass ℓ (Units.map (DescentAlg.map (A := A) f : DescentAlg K A →* DescentAlg K' (f A)) u))
      map_one' := by rw [map_one]; rfl
      map_mul' := fun u v => by rw [map_mul]; rfl }
    (fun u => by
      show Multiplicative.ofAdd (unitClass ℓ (Units.map _ (u ^ ℓ))) = 1
      rw [map_pow, unitClass_pow]; rfl)

omit [Fact (Odd ℓ)] in
theorem DescentTarget.map_unitClass (f : K →+* K') (ℓ : ℕ) (u : (DescentAlg K A)ˣ) :
    DescentTarget.map f ℓ (unitClass ℓ u) =
      unitClass ℓ (Units.map (DescentAlg.map (A := A) f : DescentAlg K A →* DescentAlg K' (f A)) u) :=
  rfl

section Ideals

variable [IsSmooth K ℓ A]

theorem normIdealY_map_le (f : K →+* K') [IsSmooth K' ℓ (f A)] (I : Ideal (CoordRing K ℓ A)) :
    (normIdealY I).map (mapRingHom f) ≤ normIdealY (I.map (CoordRing.map f)) := by
  unfold normIdealY
  rw [Ideal.relNorm_apply, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_map_of_equiv] at hz
  obtain ⟨h, hh, rfl⟩ := hz
  rw [Algebra.intNorm_eq_norm]
  show mapRingHom f (normY h) ∈ _
  rw [coe_mapRingHom, ← normY_map]
  exact Ideal.norm_mem_relNorm K'[X] _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hh))

theorem normIdealY_ne_bot {I : Ideal (CoordRing K ℓ A)} (hI : I ≠ ⊥) : normIdealY I ≠ ⊥ := by
  unfold normIdealY
  rw [Ne, Ideal.relNorm_eq_bot_iff, Ideal.map_eq_bot_iff_of_injective swap.injective]
  exact hI

/-- **The norm of an ideal to `K[y]` commutes with a change of field** (for a non-zero ideal). -/
theorem normIdealY_map (f : K →+* K') [IsSmooth K' ℓ (f A)] {I : Ideal (CoordRing K ℓ A)}
    (hI : I ≠ ⊥) :
    normIdealY (I.map (CoordRing.map f)) = (normIdealY I).map (mapRingHom f) := by
  let I0 : (Ideal (CoordRing K ℓ A))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  obtain ⟨I'', -, hcl⟩ := exists_mk0_eq_and_primeToX
    (Additive.ofMul (ClassGroup.mk0 I0)⁻¹ : J K ℓ A)
  have hcl' : ClassGroup.mk0 I'' = (ClassGroup.mk0 I0)⁻¹ := congrArg Additive.toMul hcl
  have h1 : ClassGroup.mk0 (⟨I * I'', (I0 * I'').property⟩ : (Ideal (CoordRing K ℓ A))⁰) = 1 := by
    show ClassGroup.mk0 (I0 * I'') = 1
    rw [map_mul, hcl', mul_inv_cancel]
  obtain ⟨⟨h, hh⟩⟩ := (ClassGroup.mk0_eq_one_iff _).mp h1
  rw [Ideal.submodule_span_eq] at hh
  have hI''0 : (I'' : Ideal (CoordRing K ℓ A)) ≠ ⊥ :=
    mem_nonZeroDivisors_iff_ne_zero.mp I''.property
  have hinj := CoordRing.map_injective (ℓ := ℓ) (A := A) f
  have ha' : normIdealY (I''.val.map (CoordRing.map f)) ≠ ⊥ :=
    normIdealY_ne_bot ((Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hI''0)
  have hab : normIdealY (I.map (CoordRing.map f)) * normIdealY (I''.val.map (CoordRing.map f)) =
      (normIdealY I).map (mapRingHom f) * (normIdealY I''.val).map (mapRingHom f) := by
    rw [← normIdealY_mul, ← Ideal.map_mul, ← Ideal.map_mul, ← normIdealY_mul, hh, Ideal.map_span,
      Set.image_singleton, normIdealY_span_singleton, normIdealY_span_singleton, Ideal.map_span,
      Set.image_singleton, normY_map, coe_mapRingHom]
  have h2 : (normIdealY I).map (mapRingHom f) * normIdealY (I''.val.map (CoordRing.map f)) =
      normIdealY (I.map (CoordRing.map f)) * normIdealY (I''.val.map (CoordRing.map f)) :=
    le_antisymm (Ideal.mul_mono_left (normIdealY_map_le f I))
      (hab ▸ Ideal.mul_mono_right (normIdealY_map_le f I''.val))
  exact (mul_right_cancel₀ ha' h2).symm

theorem descentPoly_map (f : K →+* K') [IsSmooth K' ℓ (f A)] {I : Ideal (CoordRing K ℓ A)}
    (hI : I ≠ ⊥) : descentPoly (I.map (CoordRing.map f)) = (descentPoly I).map f := by
  unfold descentPoly
  have e : (normIdealY I).map (mapRingHom f) =
      Ideal.span {(Submodule.IsPrincipal.generator (normIdealY I)).map f} := by
    conv_lhs => rw [← Ideal.span_singleton_generator (normIdealY I)]
    rw [Ideal.map_span, Set.image_singleton, coe_mapRingHom]
  rw [monicPart_generator ((normIdealY_map f hI).trans e), monicPart_map]

/-- **The descent map on ideals commutes with a change of field.** -/
theorem delta_map (f : K →+* K') [IsSmooth K' ℓ (f A)] {I : Ideal (CoordRing K ℓ A)}
    (hI : I ≠ ⊥) : delta (I.map (CoordRing.map f)) = DescentAlg.map f (delta I) := by
  unfold delta
  rw [descentPoly_map f hI, DescentAlg.map_toL]

omit [IsSmooth K ℓ A] [Fact (Odd ℓ)] in
theorem map_primeToX (f : K →+* K') {I : Ideal (CoordRing K ℓ A)}
    (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) :
    I.map (CoordRing.map f) ⊔ Ideal.span {CoordRing.x K' ℓ (f A)} = ⊤ := by
  have h := congrArg (Ideal.map (CoordRing.map (ℓ := ℓ) (A := A) f)) hI
  rwa [Ideal.map_sup, Ideal.map_span, Set.image_singleton, CoordRing.map_of, Polynomial.map_X,
    Ideal.map_top] at h

theorem deltaClass_map (f : K →+* K') [IsSmooth K' ℓ (f A)] {I : Ideal (CoordRing K ℓ A)}
    (hI0 : I ≠ ⊥) (hI : I ⊔ Ideal.span {CoordRing.x K ℓ A} = ⊤) :
    deltaClass (I.map (CoordRing.map f)) (map_primeToX f hI) =
      DescentTarget.map f ℓ (deltaClass I hI) := by
  unfold deltaClass
  rw [DescentTarget.map_unitClass]
  congr 1
  exact Units.ext (delta_map f hI0)

/-- **The descent map on `J` commutes with a change of field** `f : K →+* K'`: `Φ' ∘ J.map f`
is `f` applied to `Φ` (section 8.2: evaluation on one `K`-rational divisor). -/
theorem J.descent_map (f : K →+* K') [IsSmooth K' ℓ (f A)] (D : J K ℓ A) :
    J.descent (J.map f D) = DescentTarget.map f ℓ (J.descent D) := by
  obtain ⟨I, hI, rfl⟩ := exists_mk0_eq_and_primeToX D
  have hI0 : (I : Ideal (CoordRing K ℓ A)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  have hJ : J.map f (Additive.ofMul (ClassGroup.mk0 I) : J K ℓ A) =
      Additive.ofMul (ClassGroup.mk0 ⟨(I : Ideal (CoordRing K ℓ A)).map (CoordRing.map f),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective (CoordRing.map_injective f)).not.mpr hI0⟩) := by
    show Additive.ofMul (ClassGroup.map (CoordRing.map f) (CoordRing.map_injective f)
      (ClassGroup.mk0 I)) = _
    exact congrArg Additive.ofMul
      (ClassGroup.map_mk0 (CoordRing.map (ℓ := ℓ) (A := A) f) (CoordRing.map_injective f) I)
  rw [hJ, J.descent_mk0 _ hI]
  refine (J.descent_mk0 (A := f A) _ (map_primeToX f hI)).trans ?_
  exact deltaClass_map f hI0 hI

end Ideals

end BaseChange

end GenFermat.OddHyperelliptic
