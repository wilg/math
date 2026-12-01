/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeLogData
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic

/-!
# Base change `J(ℚ_r) → J(K_λ)` for the logarithm of the fifth-powers bridge

Complete proofs of the base-change properties for the class group `J` of
`y ^ 2 = x ^ r + A` (`r` odd) along `ℚ_r → K_λ = ℚ_r(ζ_r)`; nothing here proves any case of `GenFermat.Conjecture`.

For any finite Galois extension of fields `L / k`, odd `ℓ`, and smooth curve `y ^ 2 = x ^ ℓ + a`:

1. **Weighted polynomial and units (`CoordRing.isUnit_iff`).** Sending `p(x) + q(x) y` to
   `p(X ^ 2) + X ^ ℓ q(X ^ 2)` in `K[X]` gives a non-zero polynomial whose top-degree term is
   multiplicative (`ℓ` odd separates even powers from odd powers, and `X ^ ℓ + a` is monic). Hence
   every unit of `CoordRing K ℓ a` is a constant in `Kˣ`, and the leading coefficient `lc` splits
   `Kˣ ↪ Frac(CoordRing K ℓ a)ˣ` Galois-equivariantly.
2. **Injectivity (`J.map_injective_of_isGalois`, `LOGp1_inj`).** If an ideal `I` of `CoordRing k ℓ a`
   becomes principal in `CoordRing L ℓ a`, its generator normalized to `lc = 1` is fixed by every
   `τ ∈ Gal(L/k)`, hence lies in `CoordRing k ℓ a`; contracting back along the Galois trace shows
   `I` is already principal.
3. **Surjectivity onto Galois invariants (`LOGp2_surj`).** If a class `[J]` over `L` is fixed by
   `Gal(L/k)`, choosing relations `(u_τ) τ(J) = (v_τ) J` normalized to `lc(u_τ) = lc(v_τ) = 1`
   produces an exact `1`-cocycle `τ ↦ v_τ / u_τ` in `Frac(CoordRing L ℓ a)ˣ`. Dedekind's linear
   independence of characters (Noether's Hilbert 90) trivializes this cocycle, yielding a
   `Gal(L/k)`-stable ideal `(ε) J` in the same class, and trace-dual Galois descent writes `(ε) J`
   as the extension of its contraction to `CoordRing k ℓ a`.
-/

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false

open Finset Polynomial GenFermat.OddHyperelliptic
open scoped nonZeroDivisors

/-! ### Private machinery: weighted degree, leading coefficient, and Galois descent -/

section Weight

variable {K K' : Type*} [Field K] [Field K'] {ℓ : ℕ} [hℓ : Fact (Odd ℓ)] {a : K}

private noncomputable def repP (z : CoordRing K ℓ a) : K[X] :=
  Classical.choose (exists_rep z)

private noncomputable def repQ (z : CoordRing K ℓ a) : K[X] :=
  Classical.choose (Classical.choose_spec (exists_rep z))

private theorem rep_spec (z : CoordRing K ℓ a) :
    z = AdjoinRoot.of (poly K ℓ a) (repP z) +
      AdjoinRoot.of (poly K ℓ a) (repQ z) * AdjoinRoot.root (poly K ℓ a) :=
  Classical.choose_spec (Classical.choose_spec (exists_rep z))

private theorem rep_eq_of {z : CoordRing K ℓ a} {p q : K[X]}
    (h : z = AdjoinRoot.of (poly K ℓ a) p +
      AdjoinRoot.of (poly K ℓ a) q * AdjoinRoot.root (poly K ℓ a)) :
    repP z = p ∧ repQ z = q :=
  rep_ext ((rep_spec z).symm.trans h)

private theorem repP_algebraMap (c : K) :
    repP (algebraMap K (CoordRing K ℓ a) c) = C c := by
  refine (rep_eq_of (q := 0) ?_).1
  simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]

private theorem repQ_algebraMap (c : K) :
    repQ (algebraMap K (CoordRing K ℓ a) c) = 0 := by
  refine (rep_eq_of (p := C c) ?_).2
  simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]

private theorem repP_zero : repP (0 : CoordRing K ℓ a) = 0 := by
  simpa using repP_algebraMap (ℓ := ℓ) (a := a) (0 : K)

private theorem repQ_zero : repQ (0 : CoordRing K ℓ a) = 0 := by
  simpa using repQ_algebraMap (ℓ := ℓ) (a := a) (0 : K)

private theorem rep_mul (z₁ z₂ : CoordRing K ℓ a) :
    repP (z₁ * z₂) = repP z₁ * repP z₂ + repQ z₁ * repQ z₂ * (X ^ ℓ + C a) ∧
      repQ (z₁ * z₂) = repP z₁ * repQ z₂ + repQ z₁ * repP z₂ := by
  refine rep_eq_of ?_
  conv_lhs => rw [rep_spec z₁, rep_spec z₂]
  have hr := root_sq (K := K) (ℓ := ℓ) (A := a)
  rw [map_add] at hr
  simp only [map_add, map_mul]
  linear_combination (AdjoinRoot.of (poly K ℓ a) (repQ z₁) *
    AdjoinRoot.of (poly K ℓ a) (repQ z₂)) * hr

private theorem rep_map (f : K →+* K') (z : CoordRing K ℓ a) :
    repP (CoordRing.map f z) = (repP z).map f ∧ repQ (CoordRing.map f z) = (repQ z).map f := by
  refine rep_eq_of ?_
  conv_lhs => rw [rep_spec z]
  simp [map_add, map_mul]

/-- The weighted polynomial `p(X ^ 2) + X ^ ℓ q(X ^ 2)` in `K[X]`, encoding pole order and leading
coefficient at `∞`. -/
private noncomputable def wPoly (z : CoordRing K ℓ a) : K[X] :=
  expand K 2 (repP z) + X ^ ℓ * expand K 2 (repQ z)

private theorem coeff_expand_two_of_odd (p : K[X]) {n : ℕ} (hn : Odd n) :
    (expand K 2 p).coeff n = 0 := by
  rw [coeff_expand (by norm_num : 0 < 2)]
  split_ifs with hdvd
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hdvd)
  · rfl

private theorem wPoly_coeff_even (z : CoordRing K ℓ a) (i : ℕ) :
    (wPoly z).coeff (2 * i) = (repP z).coeff i := by
  unfold wPoly
  rw [coeff_add, coeff_expand_mul' (by norm_num : 0 < 2)]
  have h0 : (X ^ ℓ * expand K 2 (repQ z)).coeff (2 * i) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · apply coeff_expand_two_of_odd
      obtain ⟨k, hk⟩ := hℓ.out
      exact ⟨i - k - 1, by omega⟩
    · rfl
  rw [h0, add_zero]

private theorem wPoly_coeff_odd (z : CoordRing K ℓ a) (j : ℕ) :
    (wPoly z).coeff (2 * j + ℓ) = (repQ z).coeff j := by
  unfold wPoly
  have hodd : Odd (2 * j + ℓ) := by
    obtain ⟨k, hk⟩ := hℓ.out
    exact ⟨j + k, by omega⟩
  rw [coeff_add, coeff_expand_two_of_odd _ hodd, zero_add,
    coeff_X_pow_mul, coeff_expand_mul' (by norm_num : 0 < 2)]

private theorem wPoly_eq_zero_iff (z : CoordRing K ℓ a) : wPoly z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hp : repP z = 0 := by
      ext i
      rw [← wPoly_coeff_even z i, h, coeff_zero, coeff_zero]
    have hq : repQ z = 0 := by
      ext j
      rw [← wPoly_coeff_odd z j, h, coeff_zero, coeff_zero]
    rw [rep_spec z, hp, hq]
    simp
  · rintro rfl
    unfold wPoly
    rw [repP_zero, repQ_zero, map_zero, mul_zero, add_zero]

private theorem wPoly_algebraMap (c : K) :
    wPoly (algebraMap K (CoordRing K ℓ a) c) = C c := by
  unfold wPoly
  rw [repP_algebraMap, repQ_algebraMap, expand_C, map_zero, mul_zero, add_zero]

private theorem natDegree_wPoly_ge_of_repQ_ne_zero {z : CoordRing K ℓ a} (hq : repQ z ≠ 0) :
    2 * (repQ z).natDegree + ℓ ≤ (wPoly z).natDegree := by
  apply le_natDegree_of_ne_zero
  rw [wPoly_coeff_odd]
  exact leadingCoeff_ne_zero.mpr hq

private theorem wPoly_mul_decomp (z₁ z₂ : CoordRing K ℓ a) :
    wPoly (z₁ * z₂) =
      wPoly z₁ * wPoly z₂ + C a * expand K 2 (repQ z₁) * expand K 2 (repQ z₂) := by
  obtain ⟨hp, hq⟩ := rep_mul z₁ z₂
  unfold wPoly
  rw [hp, hq]
  simp only [map_add, map_mul, map_pow, expand_X, expand_C, ← pow_mul]
  ring

private theorem degree_err_lt_mul {z₁ z₂ : CoordRing K ℓ a} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    (C a * expand K 2 (repQ z₁) * expand K 2 (repQ z₂)).degree <
      (wPoly z₁ * wPoly z₂).degree := by
  have hw₁ : wPoly z₁ ≠ 0 := (wPoly_eq_zero_iff z₁).not.mpr h₁
  have hw₂ : wPoly z₂ ≠ 0 := (wPoly_eq_zero_iff z₂).not.mpr h₂
  have hP : wPoly z₁ * wPoly z₂ ≠ 0 := mul_ne_zero hw₁ hw₂
  set E := C a * expand K 2 (repQ z₁) * expand K 2 (repQ z₂)
  by_cases hE : E = 0
  · rw [hE, degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hP)
  · have hq₁ : repQ z₁ ≠ 0 := by
      intro h0; apply hE; simp [E, h0]
    have hq₂ : repQ z₂ ≠ 0 := by
      intro h0; apply hE; simp [E, h0]
    rw [degree_eq_natDegree hE, degree_eq_natDegree hP, Nat.cast_lt]
    have hd₁ := natDegree_wPoly_ge_of_repQ_ne_zero hq₁
    have hd₂ := natDegree_wPoly_ge_of_repQ_ne_zero hq₂
    have hdP : (wPoly z₁ * wPoly z₂).natDegree = (wPoly z₁).natDegree + (wPoly z₂).natDegree :=
      natDegree_mul hw₁ hw₂
    have hdE : E.natDegree ≤ 2 * (repQ z₁).natDegree + 2 * (repQ z₂).natDegree := by
      calc E.natDegree
          ≤ (C a * expand K 2 (repQ z₁)).natDegree + (expand K 2 (repQ z₂)).natDegree :=
            natDegree_mul_le
        _ ≤ (C a).natDegree + (expand K 2 (repQ z₁)).natDegree +
              (expand K 2 (repQ z₂)).natDegree :=
            Nat.add_le_add_right natDegree_mul_le _
        _ = 2 * (repQ z₁).natDegree + 2 * (repQ z₂).natDegree := by
            rw [natDegree_C, natDegree_expand, natDegree_expand]; omega
    have hℓpos : 0 < ℓ := hℓ.out.pos
    omega

private theorem natDegree_wPoly_mul {z₁ z₂ : CoordRing K ℓ a} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    (wPoly (z₁ * z₂)).natDegree = (wPoly z₁).natDegree + (wPoly z₂).natDegree := by
  have hw₁ : wPoly z₁ ≠ 0 := (wPoly_eq_zero_iff z₁).not.mpr h₁
  have hw₂ : wPoly z₂ ≠ 0 := (wPoly_eq_zero_iff z₂).not.mpr h₂
  have hlt := degree_err_lt_mul h₁ h₂
  have hdeg := congrArg natDegree (wPoly_mul_decomp z₁ z₂)
  rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt),
    natDegree_mul hw₁ hw₂] at hdeg
  exact hdeg

/-- The leading coefficient at `∞` of an element of `CoordRing K ℓ a`. -/
private noncomputable def lc (z : CoordRing K ℓ a) : K := (wPoly z).leadingCoeff

private theorem lc_eq_zero_iff (z : CoordRing K ℓ a) : lc z = 0 ↔ z = 0 :=
  leadingCoeff_eq_zero.trans (wPoly_eq_zero_iff z)

private theorem lc_ne_zero {z : CoordRing K ℓ a} (hz : z ≠ 0) : lc z ≠ 0 :=
  (lc_eq_zero_iff z).not.mpr hz

private theorem lc_algebraMap (c : K) : lc (algebraMap K (CoordRing K ℓ a) c) = c := by
  unfold lc
  rw [wPoly_algebraMap, leadingCoeff_C]

private theorem lc_mul (z₁ z₂ : CoordRing K ℓ a) : lc (z₁ * z₂) = lc z₁ * lc z₂ := by
  by_cases h₁ : z₁ = 0
  · subst h₁; simp [lc, (wPoly_eq_zero_iff 0).mpr rfl]
  by_cases h₂ : z₂ = 0
  · subst h₂; simp [lc, (wPoly_eq_zero_iff 0).mpr rfl]
  unfold lc
  rw [wPoly_mul_decomp, leadingCoeff_add_of_degree_lt' (degree_err_lt_mul h₁ h₂), leadingCoeff_mul]

private theorem wPoly_map (f : K →+* K') (z : CoordRing K ℓ a) :
    wPoly (CoordRing.map f z) = (wPoly z).map f := by
  obtain ⟨hp, hq⟩ := rep_map f z
  unfold wPoly
  rw [hp, hq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    map_expand, map_expand]

private theorem lc_map (f : K →+* K') (z : CoordRing K ℓ a) :
    lc (CoordRing.map f z) = f (lc z) := by
  unfold lc
  rw [wPoly_map, leadingCoeff_map_of_injective f.injective]

end Weight

/-! ### Coordinate-ring maps with rewritten constant, and Galois descent -/

section GaloisDescent

variable {K K' : Type} [Field K] [Field K'] {ℓ : ℕ} [hℓ : Fact (Odd ℓ)]

private noncomputable def coordMapEq (f : K →+* K') (b : K) (b' : K') (hf : f b = b') :
    CoordRing K ℓ b →+* CoordRing K' ℓ b' :=
  AdjoinRoot.map (mapRingHom f) (poly K ℓ b) (poly K' ℓ b')
    ((map_poly f).trans (congrArg (poly K' ℓ) hf)).symm.dvd

private theorem coordMapEq_of (f : K →+* K') (b : K) (b' : K') (hf : f b = b') (p : K[X]) :
    coordMapEq (ℓ := ℓ) f b b' hf (AdjoinRoot.of (poly K ℓ b) p) =
      AdjoinRoot.of (poly K' ℓ b') (p.map f) := by
  simp [coordMapEq]

private theorem coordMapEq_root (f : K →+* K') (b : K) (b' : K') (hf : f b = b') :
    coordMapEq (ℓ := ℓ) f b b' hf (AdjoinRoot.root (poly K ℓ b)) =
      AdjoinRoot.root (poly K' ℓ b') := by
  simp [coordMapEq]

private theorem coordMapEq_injective (f : K →+* K') (b : K) (b' : K') (hf : f b = b') :
    Function.Injective (coordMapEq (ℓ := ℓ) f b b' hf) := by
  subst hf
  exact CoordRing.map_injective f

private theorem lc_coordMapEq (f : K →+* K') (b : K) (b' : K') (hf : f b = b')
    (z : CoordRing K ℓ b) :
    lc (coordMapEq (ℓ := ℓ) f b b' hf z) = f (lc z) := by
  subst hf
  exact lc_map f z

private theorem JmapEq_apply_coordMapEq (f : K →+* K') (b : K) (b' : K') (hf : f b = b')
    (x : J K ℓ b) :
    JmapEq (ℓ := ℓ) f b b' hf x =
      Additive.ofMul (ClassGroup.map (coordMapEq (ℓ := ℓ) f b b' hf)
        (coordMapEq_injective f b b' hf) (Additive.toMul x)) := by
  subst hf
  rfl

private theorem JmapEq_injective_of_map {f : K →+* K'} {b : K} {b' : K'} (hf : f b = b')
    (hinj : Function.Injective (J.map (ℓ := ℓ) (A := b) f)) :
    Function.Injective (JmapEq (ℓ := ℓ) f b b' hf) := by
  subst hf
  exact hinj

end GaloisDescent

section GaloisExt

variable {k L : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
  {ℓ : ℕ} [hℓ : Fact (Odd ℓ)] {a : k}

private noncomputable def coordAutHom (τ : Gal(L/k)) :
    CoordRing L ℓ (algebraMap k L a) →+* CoordRing L ℓ (algebraMap k L a) :=
  coordMapEq (ℓ := ℓ) (τ : L →+* L) (algebraMap k L a) (algebraMap k L a) (τ.commutes a)

private theorem coordAutHom_of (τ : Gal(L/k)) (p : L[X]) :
    coordAutHom (ℓ := ℓ) (a := a) τ (AdjoinRoot.of _ p) =
      AdjoinRoot.of _ (p.map (τ : L →+* L)) :=
  coordMapEq_of _ _ _ _ p

private theorem coordAutHom_root (τ : Gal(L/k)) :
    coordAutHom (ℓ := ℓ) (a := a) τ (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  coordMapEq_root _ _ _ _

private theorem coordAutHom_one :
    coordAutHom (ℓ := ℓ) (a := a) (1 : Gal(L/k)) = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
  · simp [coordAutHom_of]
  · simp [coordAutHom_of]
  · simp [coordAutHom_root]

private theorem coordAutHom_mul (σ τ : Gal(L/k)) :
    (coordAutHom (ℓ := ℓ) (a := a) σ).comp (coordAutHom (ℓ := ℓ) (a := a) τ) =
      coordAutHom (ℓ := ℓ) (a := a) (σ * τ) := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
  · simp [coordAutHom_of, AlgEquiv.mul_apply]
  · simp [coordAutHom_of]
  · simp [coordAutHom_root]

private noncomputable def coordAut (τ : Gal(L/k)) :
    CoordRing L ℓ (algebraMap k L a) ≃+* CoordRing L ℓ (algebraMap k L a) :=
  RingEquiv.ofRingHom (coordAutHom τ) (coordAutHom τ⁻¹)
    (by rw [coordAutHom_mul, mul_inv_cancel, coordAutHom_one])
    (by rw [coordAutHom_mul, inv_mul_cancel, coordAutHom_one])

private theorem coordAut_apply_mul (σ τ : Gal(L/k)) (z : CoordRing L ℓ (algebraMap k L a)) :
    coordAut σ (coordAut τ z) = coordAut (σ * τ) z :=
  RingHom.congr_fun (coordAutHom_mul σ τ) z

private theorem coordAut_one_apply (z : CoordRing L ℓ (algebraMap k L a)) :
    coordAut (1 : Gal(L/k)) z = z :=
  RingHom.congr_fun coordAutHom_one z

private theorem coordAut_algebraMap (τ : Gal(L/k)) (c : L) :
    coordAut (ℓ := ℓ) (a := a) τ (algebraMap L _ c) = algebraMap L _ (τ c) := by
  simp [coordAut, AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq, coordAutHom_of]

private theorem coordAut_coordMap (τ : Gal(L/k)) (r₀ : CoordRing k ℓ a) :
    coordAut τ (CoordRing.map (algebraMap k L) r₀) = CoordRing.map (algebraMap k L) r₀ := by
  have hcomp : (coordAutHom (ℓ := ℓ) (a := a) τ).comp (CoordRing.map (algebraMap k L)) =
      CoordRing.map (algebraMap k L) := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
    · simp [coordAutHom_of, τ.commutes c]
    · simp [coordAutHom_of]
    · simp [coordAutHom_root]
  exact RingHom.congr_fun hcomp r₀

private theorem lc_coordAut (τ : Gal(L/k)) (z : CoordRing L ℓ (algebraMap k L a)) :
    lc (coordAut τ z) = τ (lc z) :=
  lc_coordMapEq (τ : L →+* L) _ _ (τ.commutes a) z

private theorem exists_poly_map_eq {P : L[X]}
    (hP : ∀ n, P.coeff n ∈ Set.range (algebraMap k L)) :
    ∃ p : k[X], p.map (algebraMap k L) = P := by
  choose f hf using hP
  refine ⟨∑ n ∈ P.support, C (f n) * X ^ n, ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hf n]

private theorem mem_range_coordMap_of_fixed {z : CoordRing L ℓ (algebraMap k L a)}
    (hz : ∀ τ : Gal(L/k), coordAut τ z = z) :
    ∃ r₀ : CoordRing k ℓ a, CoordRing.map (algebraMap k L) r₀ = z := by
  have hrep : ∀ τ : Gal(L/k),
      (repP z).map (τ : L →+* L) = repP z ∧ (repQ z).map (τ : L →+* L) = repQ z := by
    intro τ
    refine rep_ext (K := L) (ℓ := ℓ) (A := algebraMap k L a) ?_
    have h1 : coordAut τ z =
        AdjoinRoot.of _ ((repP z).map (τ : L →+* L)) +
          AdjoinRoot.of _ ((repQ z).map (τ : L →+* L)) * AdjoinRoot.root _ := by
      conv_lhs => rw [rep_spec z]
      simp [coordAut, map_add, map_mul, coordAutHom_of, coordAutHom_root]
    exact h1.symm.trans ((hz τ).trans (rep_spec z))
  have hp_fix : ∀ n, (repP z).coeff n ∈ Set.range (algebraMap k L) := fun n =>
    (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ => by
      have := congrArg (fun q => q.coeff n) (hrep τ).1
      simpa using this
  have hq_fix : ∀ n, (repQ z).coeff n ∈ Set.range (algebraMap k L) := fun n =>
    (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ => by
      have := congrArg (fun q => q.coeff n) (hrep τ).2
      simpa using this
  obtain ⟨p, hp⟩ := exists_poly_map_eq hp_fix
  obtain ⟨q, hq⟩ := exists_poly_map_eq hq_fix
  refine ⟨AdjoinRoot.of _ p + AdjoinRoot.of _ q * AdjoinRoot.root _, ?_⟩
  rw [map_add, map_mul, CoordRing.map_of, CoordRing.map_of, CoordRing.map_root, hp, hq,
    ← rep_spec z]

private theorem sum_coordAut_mem_range (z : CoordRing L ℓ (algebraMap k L a)) :
    ∃ r₀ : CoordRing k ℓ a,
      CoordRing.map (algebraMap k L) r₀ = ∑ τ : Gal(L/k), coordAut τ z := by
  apply mem_range_coordMap_of_fixed
  intro σ
  rw [map_sum]
  simp_rw [coordAut_apply_mul]
  exact Fintype.sum_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ) _ _ fun _ => rfl

/-- The Galois trace `CoordRing L ℓ a → CoordRing k ℓ a`. -/
private noncomputable def coordTrace (z : CoordRing L ℓ (algebraMap k L a)) : CoordRing k ℓ a :=
  Classical.choose (sum_coordAut_mem_range z)

private theorem coordMap_coordTrace (z : CoordRing L ℓ (algebraMap k L a)) :
    CoordRing.map (algebraMap k L) (coordTrace z) = ∑ τ : Gal(L/k), coordAut τ z :=
  Classical.choose_spec (sum_coordAut_mem_range z)

private theorem coordTrace_zero :
    coordTrace (0 : CoordRing L ℓ (algebraMap k L a)) = 0 := by
  apply CoordRing.map_injective (algebraMap k L)
  rw [coordMap_coordTrace, map_zero]
  simp

private theorem coordTrace_add (z₁ z₂ : CoordRing L ℓ (algebraMap k L a)) :
    coordTrace (z₁ + z₂) = coordTrace z₁ + coordTrace z₂ := by
  apply CoordRing.map_injective (algebraMap k L)
  rw [coordMap_coordTrace, map_add, coordMap_coordTrace, coordMap_coordTrace,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun τ _ => map_add _ _ _

private theorem coordTrace_sum {ι : Type*} (s : Finset ι)
    (f : ι → CoordRing L ℓ (algebraMap k L a)) :
    coordTrace (∑ i ∈ s, f i) = ∑ i ∈ s, coordTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordTrace_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coordTrace_add, ih]

private theorem coordTrace_coordMap_mul (r₀ : CoordRing k ℓ a)
    (z : CoordRing L ℓ (algebraMap k L a)) :
    coordTrace (CoordRing.map (algebraMap k L) r₀ * z) = r₀ * coordTrace z := by
  apply CoordRing.map_injective (algebraMap k L)
  rw [coordMap_coordTrace, map_mul, coordMap_coordTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, coordAut_coordMap]

private theorem coordTrace_algebraMap (c : L) :
    coordTrace (algebraMap L (CoordRing L ℓ (algebraMap k L a)) c) =
      algebraMap k (CoordRing k ℓ a) (Algebra.trace k L c) := by
  apply CoordRing.map_injective (algebraMap k L)
  rw [coordMap_coordTrace]
  have h1 : ∑ τ : Gal(L/k), coordAut (ℓ := ℓ) (a := a) τ (algebraMap L _ c) =
      algebraMap L _ (∑ τ : Gal(L/k), τ c) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun τ _ => coordAut_algebraMap τ c
  rw [h1, ← trace_eq_sum_automorphisms]
  simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]

/-- Contracting the extension of an ideal `I` of `CoordRing k ℓ a` recovers `I`. -/
private theorem comap_map_coordMap (I : Ideal (CoordRing k ℓ a)) :
    (I.map (CoordRing.map (algebraMap k L))).comap (CoordRing.map (algebraMap k L)) = I := by
  apply le_antisymm
  · intro w hw
    rw [Ideal.mem_comap] at hw
    have hmem : ∀ z ∈ I.map (CoordRing.map (algebraMap k L)),
        ∀ t : CoordRing L ℓ (algebraMap k L a), coordTrace (t * z) ∈ I := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨r₀, hr₀, rfl⟩ := hx
        intro t
        rw [mul_comm, coordTrace_coordMap_mul]
        exact Ideal.mul_mem_right _ _ hr₀
      | zero =>
        intro t
        rw [mul_zero, coordTrace_zero]
        exact Ideal.zero_mem _
      | add x y _ _ ihx ihy =>
        intro t
        rw [mul_add, coordTrace_add]
        exact Ideal.add_mem _ (ihx t) (ihy t)
      | smul s x _ ih =>
        intro t
        rw [smul_eq_mul, ← mul_assoc]
        exact ih (t * s)
    obtain ⟨a₀, ha₀⟩ := Algebra.trace_surjective k L 1
    have key := hmem _ hw (algebraMap L _ a₀)
    rw [mul_comm, coordTrace_coordMap_mul, coordTrace_algebraMap, ha₀, map_one, mul_one] at key
    exact key
  · exact Ideal.le_comap_map

private theorem exists_basis_decomp {ι : Type*} [Fintype ι] (b : Module.Basis ι k L)
    (z : CoordRing L ℓ (algebraMap k L a)) :
    ∃ r : ι → CoordRing k ℓ a,
      z = ∑ i, algebraMap L _ (b i) * CoordRing.map (algebraMap k L) (r i) := by
  have hpoly : ∀ P : L[X], ∃ p : ι → k[X],
      P = ∑ i, C (b i) * (p i).map (algebraMap k L) := by
    intro P
    refine ⟨fun i => ∑ n ∈ P.support, C (b.repr (P.coeff n) i) * X ^ n, ?_⟩
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    have hexp : ∑ i, C (b i) *
        (∑ n ∈ P.support, C (b.repr (P.coeff n) i) * X ^ n).map (algebraMap k L) =
          ∑ n ∈ P.support, (∑ i, C (algebraMap k L (b.repr (P.coeff n) i) * b i)) * X ^ n := by
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← C_mul, mul_comm (b i)]
    rw [hexp]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_sum]
    simp_rw [← Algebra.smul_def]
    rw [b.sum_repr]
  obtain ⟨p, hp⟩ := hpoly (repP z)
  obtain ⟨q, hq⟩ := hpoly (repQ z)
  refine ⟨fun i => AdjoinRoot.of _ (p i) + AdjoinRoot.of _ (q i) * AdjoinRoot.root _, ?_⟩
  conv_lhs => rw [rep_spec z, hp, hq]
  simp only [map_sum, map_add, map_mul, Finset.sum_mul, CoordRing.map_of, CoordRing.map_root,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : AdjoinRoot.of (poly L ℓ (algebraMap k L a)) (C (b i)) = algebraMap L _ (b i) := by
    simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
  rw [hc]
  ring

/-- A `Gal(L/k)`-stable ideal of `CoordRing L ℓ a` is the extension of its contraction to
`CoordRing k ℓ a`. -/
private theorem map_comap_of_galois_stable {I : Ideal (CoordRing L ℓ (algebraMap k L a))}
    (hI : ∀ τ : Gal(L/k), ∀ z ∈ I, coordAut τ z ∈ I) :
    (I.comap (CoordRing.map (algebraMap k L))).map (CoordRing.map (algebraMap k L)) = I := by
  classical
  apply le_antisymm Ideal.map_comap_le
  intro z hz
  let b := Module.finBasis k L
  obtain ⟨r, hr⟩ := exists_basis_decomp b z
  rw [hr]
  refine Submodule.sum_mem _ fun j _ => ?_
  suffices hj : r j ∈ I.comap (CoordRing.map (algebraMap k L)) by
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hj)
  rw [Ideal.mem_comap]
  set w : CoordRing L ℓ (algebraMap k L a) := algebraMap L _ (b.traceDual j) * z
  have hw_mem : w ∈ I := Ideal.mul_mem_left _ _ hz
  have htr_mem : CoordRing.map (algebraMap k L) (coordTrace w) ∈ I := by
    rw [coordMap_coordTrace]
    exact Submodule.sum_mem _ fun τ _ => hI τ w hw_mem
  have htr_eq : coordTrace w = r j := by
    have hw_sum : w = ∑ i, CoordRing.map (algebraMap k L) (r i) *
        algebraMap L _ (b.traceDual j * b i) := by
      simp only [w, hr, Finset.mul_sum, map_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hw_sum, coordTrace_sum]
    have hterm : ∀ i, coordTrace (CoordRing.map (algebraMap k L) (r i) *
        algebraMap L _ (b.traceDual j * b i)) = if i = j then r j else 0 := by
      intro i
      rw [coordTrace_coordMap_mul, coordTrace_algebraMap, b.trace_traceDual_mul]
      split_ifs with hij
      · subst hij; simp
      · simp
    simp_rw [hterm]
    simp
  rwa [← htr_eq]

private abbrev CoordL (k L : Type) [Field k] [Field L] [Algebra k L] (ℓ : ℕ) (a : k) : Type :=
  CoordRing L ℓ (algebraMap k L a)

private abbrev FracCoordL (k L : Type) [Field k] [Field L] [Algebra k L] (ℓ : ℕ)
    [Fact (Odd ℓ)] (a : k) : Type :=
  FractionRing (CoordL k L ℓ a)

/-- Dedekind-Noether Hilbert 90 for `Gal(L/k)` acting on the fraction field of `CoordRing L ℓ a`. -/
private theorem exists_hilbert90_coord {u v : Gal(L/k) → CoordL k L ℓ a}
    (hu : ∀ τ, u τ ≠ 0)
    (hcoc : ∀ σ τ : Gal(L/k),
      u (σ * τ) * v σ * coordAut σ (v τ) = v (σ * τ) * u σ * coordAut σ (u τ))
    (hv1 : v 1 ≠ 0) :
    ∃ ε : CoordL k L ℓ a, ε ≠ 0 ∧
      ∀ σ : Gal(L/k), v σ * coordAut σ ε = u σ * ε := by
  classical
  have hinjS : Function.Injective (algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a)) :=
    IsFractionRing.injective (CoordL k L ℓ a) (FracCoordL k L ℓ a)
  let fracAut : Gal(L/k) → (FracCoordL k L ℓ a ≃+* FracCoordL k L ℓ a) := fun τ =>
    IsFractionRing.ringEquivOfRingEquiv (coordAut (ℓ := ℓ) (a := a) τ)
  have hfrac_alg : ∀ (τ : Gal(L/k)) (s : CoordL k L ℓ a),
      fracAut τ (algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) s) =
        algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (coordAut τ s) :=
    fun τ s => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ s
  have hfrac_mul : ∀ (σ τ : Gal(L/k)) (x : FracCoordL k L ℓ a),
      fracAut σ (fracAut τ x) = fracAut (σ * τ) x := by
    intro σ τ x
    have hhom : (fracAut σ).toRingHom.comp (fracAut τ).toRingHom =
        (fracAut (σ * τ)).toRingHom := by
      apply IsLocalization.ringHom_ext (CoordL k L ℓ a)⁰
      refine RingHom.ext fun s => ?_
      simp [RingHom.comp_apply, hfrac_alg, coordAut_apply_mul]
    exact RingHom.congr_fun hhom x
  have hfrac_inj : Function.Injective
      (fun τ : Gal(L/k) => (fracAut τ : FracCoordL k L ℓ a →* FracCoordL k L ℓ a)) := by
    intro σ τ hστ
    apply AlgEquiv.ext
    intro c
    have h1 : fracAut σ (algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a)
        (algebraMap L (CoordL k L ℓ a) c)) =
      fracAut τ (algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a)
        (algebraMap L (CoordL k L ℓ a) c)) :=
      DFunLike.congr_fun hστ _
    rw [hfrac_alg, hfrac_alg, coordAut_algebraMap, coordAut_algebraMap] at h1
    have h2 : algebraMap L (CoordL k L ℓ a) (σ c) = algebraMap L (CoordL k L ℓ a) (τ c) :=
      hinjS h1
    have hinjL : Function.Injective (algebraMap L (CoordL k L ℓ a)) := by
      intro x y hxy
      have : AdjoinRoot.of (poly L ℓ (algebraMap k L a)) (C x) =
          AdjoinRoot.of (poly L ℓ (algebraMap k L a)) (C y) := by
        simpa [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq] using hxy
      exact C_injective (of_injective this)
    exact hinjL h2
  have huE : ∀ τ, algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (u τ) ≠ 0 :=
    fun τ h => hu τ (hinjS (h.trans (map_zero _).symm))
  let φ : Gal(L/k) → FracCoordL k L ℓ a := fun τ =>
    algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (v τ) /
      algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (u τ)
  have hφ1 : φ 1 ≠ 0 := div_ne_zero (fun h => hv1 (hinjS (h.trans (map_zero _).symm))) (huE 1)
  have hφ_coc : ∀ σ τ : Gal(L/k), φ (σ * τ) = φ σ * fracAut σ (φ τ) := by
    intro σ τ
    simp only [φ, map_div₀, hfrac_alg]
    have hσu_ne : algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (coordAut σ (u τ)) ≠ 0 := by
      intro h0
      have h1 : coordAut σ (u τ) = 0 := hinjS (h0.trans (map_zero _).symm)
      exact hu τ ((coordAut σ).injective (h1.trans (map_zero _).symm))
    rw [div_mul_div_comm, div_eq_div_iff (huE (σ * τ)) (mul_ne_zero (huE σ) hσu_ne)]
    have hc := congrArg (algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a)) (hcoc σ τ)
    simp only [map_mul] at hc
    linear_combination -hc
  have hli := (linearIndependent_monoidHom (FracCoordL k L ℓ a) (FracCoordL k L ℓ a)).comp
    (fun τ : Gal(L/k) => (fracAut τ : FracCoordL k L ℓ a →* FracCoordL k L ℓ a)) hfrac_inj
  have hex : ∃ z : FracCoordL k L ℓ a, (∑ τ : Gal(L/k), φ τ * fracAut τ z) ≠ 0 := by
    by_contra h
    have h' : ∀ z : FracCoordL k L ℓ a, (∑ τ : Gal(L/k), φ τ * fracAut τ z) = 0 :=
      fun z => Classical.not_not.mp fun hz => h ⟨z, hz⟩
    have hzero := Fintype.linearIndependent_iff.mp hli φ (funext fun z => by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h' z) 1
    exact hφ1 hzero
  obtain ⟨z, hz⟩ := hex
  set α : FracCoordL k L ℓ a := ∑ τ : Gal(L/k), φ τ * fracAut τ z
  have hα_rel : ∀ σ : Gal(L/k), φ σ * fracAut σ α = α := by
    intro σ
    have hsum : φ σ * fracAut σ α = ∑ τ : Gal(L/k), φ (σ * τ) * fracAut (σ * τ) z := by
      simp only [α, map_sum, map_mul, Finset.mul_sum, hfrac_mul]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← mul_assoc, ← hφ_coc]
    rw [hsum]
    exact Fintype.sum_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ) _ _ fun _ => rfl
  obtain ⟨a₀, b₀, hb₀, hα_div⟩ := IsFractionRing.div_surjective (A := CoordL k L ℓ a) α
  have hb₀0 : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
  have ha₀0 : a₀ ≠ 0 := by
    intro h0
    apply hz
    rw [← hα_div, h0, map_zero, zero_div]
  set d : CoordL k L ℓ a := ∏ τ ∈ (Finset.univ : Finset Gal(L/k)).erase 1, coordAut τ b₀
  set B : CoordL k L ℓ a := ∏ τ : Gal(L/k), coordAut τ b₀
  have hb_mul_d : b₀ * d = B := by
    have h1 : coordAut (1 : Gal(L/k)) b₀ * d = B :=
      Finset.mul_prod_erase Finset.univ (fun τ : Gal(L/k) => coordAut τ b₀) (Finset.mem_univ 1)
    rwa [coordAut_one_apply] at h1
  have hB_inv : ∀ σ : Gal(L/k), coordAut σ B = B := by
    intro σ
    simp only [B, map_prod, coordAut_apply_mul]
    exact Fintype.prod_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ) _ _ fun _ => rfl
  have hcb_ne : ∀ τ : Gal(L/k), coordAut τ b₀ ≠ 0 := fun τ h =>
    hb₀0 ((coordAut τ).injective (h.trans (map_zero _).symm))
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ => hcb_ne τ
  have hb₀E : algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) b₀ ≠ 0 :=
    fun h => hb₀0 (hinjS (h.trans (map_zero _).symm))
  set ε : CoordL k L ℓ a := a₀ * d with hε_def
  have hε0 : ε ≠ 0 := mul_ne_zero ha₀0 hd0
  have hεE : algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) ε =
      α * algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) B := by
    rw [hε_def, ← hb_mul_d, map_mul, map_mul, ← hα_div, div_mul_eq_mul_div, eq_div_iff hb₀E]
    ring
  refine ⟨ε, hε0, fun σ => hinjS ?_⟩
  have hσ_εE : algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (coordAut σ ε) =
      fracAut σ α * algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) B := by
    rw [← hfrac_alg, hεE, map_mul, hfrac_alg, hB_inv]
  have hrel' : algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (v σ) * fracAut σ α =
      algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (u σ) * α := by
    have h := hα_rel σ
    simp only [φ] at h
    rwa [div_mul_eq_mul_div, div_eq_iff (huE σ), mul_comm α] at h
  calc algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (v σ * coordAut σ ε)
      = algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (v σ) *
          algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (coordAut σ ε) := map_mul _ _ _
    _ = (algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (v σ) * fracAut σ α) *
          algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) B := by rw [hσ_εE, mul_assoc]
    _ = algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (u σ) *
          (α * algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) B) := by rw [hrel', mul_assoc]
    _ = algebraMap (CoordL k L ℓ a) (FracCoordL k L ℓ a) (u σ * ε) := by rw [← hεE, ← map_mul]

end GaloisExt

/-! ### Public declarations and main theorems -/

@[expose] public section

/-- **Units of the odd hyperelliptic coordinate ring.** Over any field `K` and for any odd `ℓ`,
every unit of `K[x, y] / (y ^ 2 - (x ^ ℓ + a))` is a constant in `Kˣ`. -/
theorem CoordRing.isUnit_iff {K : Type*} [Field K] {ℓ : ℕ} [Fact (Odd ℓ)] {a : K}
    (z : CoordRing K ℓ a) :
    IsUnit z ↔ ∃ c : Kˣ, algebraMap K (CoordRing K ℓ a) c = z := by
  refine ⟨fun hu => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hu
    have hu0 : (u : CoordRing K ℓ a) ≠ 0 := u.ne_zero
    have hinv0 : (↑u⁻¹ : CoordRing K ℓ a) ≠ 0 := u⁻¹.ne_zero
    have hdeg := natDegree_wPoly_mul hu0 hinv0
    rw [Units.mul_inv, show (1 : CoordRing K ℓ a) = algebraMap K _ 1 from (map_one _).symm,
      wPoly_algebraMap, natDegree_C, eq_comm, Nat.add_eq_zero_iff] at hdeg
    have hd0 : (wPoly (u : CoordRing K ℓ a)).natDegree = 0 := hdeg.1
    have hq0 : repQ (u : CoordRing K ℓ a) = 0 := by
      by_contra hq
      have := natDegree_wPoly_ge_of_repQ_ne_zero hq
      have hℓpos : 0 < ℓ := (Fact.out : Odd ℓ).pos
      omega
    have hp_deg : (repP (u : CoordRing K ℓ a)).natDegree = 0 := by
      have hw : wPoly (u : CoordRing K ℓ a) = expand K 2 (repP (u : CoordRing K ℓ a)) := by
        simp [wPoly, hq0]
      rw [hw, natDegree_expand] at hd0
      omega
    have hpC : repP (u : CoordRing K ℓ a) = C ((repP (u : CoordRing K ℓ a)).coeff 0) :=
      eq_C_of_natDegree_eq_zero hp_deg
    set c : K := (repP (u : CoordRing K ℓ a)).coeff 0
    have huc : algebraMap K (CoordRing K ℓ a) c = (u : CoordRing K ℓ a) := by
      conv_rhs => rw [rep_spec (u : CoordRing K ℓ a), hpC, hq0]
      simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
    have hc0 : c ≠ 0 := by
      intro h0
      apply hu0
      rw [← huc, h0, map_zero]
    exact ⟨Units.mk0 c hc0, huc⟩
  · rintro ⟨c, rfl⟩
    exact c.isUnit.map (algebraMap K (CoordRing K ℓ a))

/-- **Base-change injectivity of `J` along any finite Galois extension.** -/
theorem J.map_injective_of_isGalois (k L : Type) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] {ℓ : ℕ} [Fact (Odd ℓ)] {a : k} [IsSmooth k ℓ a] :
    Function.Injective (J.map (ℓ := ℓ) (A := a) (algebraMap k L)) := by
  have : IsSmooth L ℓ (algebraMap k L a) := IsSmooth.map (algebraMap k L) inferInstance
  let ι := CoordRing.map (ℓ := ℓ) (A := a) (algebraMap k L)
  have hι : Function.Injective ι := CoordRing.map_injective (algebraMap k L)
  suffices hinj : Function.Injective (ClassGroup.map ι hι) by
    intro x y hxy
    exact Additive.toMul.injective (hinj (Additive.ofMul.injective hxy))
  rw [injective_iff_map_eq_one]
  intro c hc
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.map_mk0, ClassGroup.mk0_eq_one_iff] at hc
  obtain ⟨z, hz⟩ := hc
  have hmap_ne : I.val.map ι ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hι).not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
  have hz0 : z ≠ 0 := by
    intro h0
    apply hmap_ne
    rw [hz, Ideal.submodule_span_eq, h0, Ideal.span_singleton_eq_bot]
  have hlc0 : lc z ≠ 0 := lc_ne_zero hz0
  set z' : CoordRing L ℓ (algebraMap k L a) := algebraMap L _ (lc z)⁻¹ * z
  have hspan_z' : I.val.map ι = Ideal.span {z'} := by
    rw [hz, Ideal.submodule_span_eq]
    symm
    refine Ideal.span_singleton_eq_span_singleton.mpr
      ⟨((Units.mk0 (lc z) hlc0).isUnit.map (algebraMap L _)).unit, ?_⟩
    simp only [z', IsUnit.unit_spec, Units.val_mk0]
    rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc0, map_one, one_mul]
  have hlcz' : lc z' = 1 := by
    simp [z', lc_mul, lc_algebraMap, inv_mul_cancel₀ hlc0]
  have hfix : ∀ τ : Gal(L/k), coordAut τ z' = z' := by
    intro τ
    have hmap_τ : (I.val.map ι).map (coordAut τ) = I.val.map ι := by
      rw [← Ideal.map_coe (coordAut τ), Ideal.map_map]
      have hcomp : (coordAut (ℓ := ℓ) (a := a) τ : _ →+* _).comp ι = ι :=
        RingHom.ext (coordAut_coordMap τ)
      rw [hcomp]
    rw [hspan_z', Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_eq_span_singleton] at hmap_τ
    obtain ⟨w, hw⟩ := hmap_τ
    obtain ⟨α, hα⟩ := (CoordRing.isUnit_iff (w : CoordRing L ℓ (algebraMap k L a))).mp w.isUnit
    have hlc_eq := congrArg lc hw
    rw [lc_mul, lc_coordAut, hlcz', map_one, one_mul, ← hα, lc_algebraMap] at hlc_eq
    calc coordAut τ z' = coordAut τ z' * (w : CoordRing L ℓ (algebraMap k L a)) := by
          rw [← hα, hlc_eq, map_one, mul_one]
      _ = z' := hw
  obtain ⟨r₀, hr₀⟩ := mem_range_coordMap_of_fixed hfix
  have hI_prin : I.val = Ideal.span {r₀} := by
    have hmap_eq : I.val.map ι = (Ideal.span {r₀}).map ι := by
      rw [hspan_z', ← hr₀, Ideal.map_span, Set.image_singleton]
    have := congrArg (Ideal.comap ι) hmap_eq
    rwa [comap_map_coordMap (L := L), comap_map_coordMap (L := L)] at this
  exact (ClassGroup.mk0_eq_one_iff I.property).mpr
    ⟨⟨r₀, hI_prin.trans Ideal.submodule_span_eq.symm⟩⟩

/-- **Galois-invariant classes in `J` descend along any finite Galois extension.** -/
theorem J.exists_map_eq_of_isGalois (k L : Type) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] {ℓ : ℕ} [Fact (Odd ℓ)] {a : k} [IsSmooth k ℓ a]
    (x : J L ℓ (algebraMap k L a))
    (hx : ∀ τ : Gal(L/k),
      JmapEq (ℓ := ℓ) (τ : L →+* L) (algebraMap k L a) (algebraMap k L a) (τ.commutes a) x = x) :
    ∃ D : J k ℓ a, J.map (ℓ := ℓ) (A := a) (algebraMap k L) D = x := by
  classical
  have : IsSmooth L ℓ (algebraMap k L a) := IsSmooth.map (algebraMap k L) inferInstance
  let ι := CoordRing.map (ℓ := ℓ) (A := a) (algebraMap k L)
  have hι : Function.Injective ι := CoordRing.map_injective (algebraMap k L)
  set C : ClassGroup (CoordL k L ℓ a) := Additive.toMul x with hC_def
  obtain ⟨J₀, hJ₀⟩ := ClassGroup.mk0_surjective C
  have hJ0 : (J₀ : Ideal (CoordL k L ℓ a)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp J₀.property
  have hC_fix : ∀ τ : Gal(L/k), ClassGroup.mulEquiv (coordAut τ) C = C := by
    intro τ
    have h1 := (JmapEq_apply_coordMapEq (ℓ := ℓ) (τ : L →+* L) (algebraMap k L a)
      (algebraMap k L a) (τ.commutes a) x).symm.trans (hx τ)
    have h2 := congrArg Additive.toMul h1
    rw [toMul_ofMul] at h2
    exact h2
  have hex_uv : ∀ τ : Gal(L/k), ∃ u v : CoordL k L ℓ a, u ≠ 0 ∧ v ≠ 0 ∧ lc u = 1 ∧ lc v = 1 ∧
      Ideal.span {u} * J₀.val.map (coordAut τ) = Ideal.span {v} * J₀.val := by
    intro τ
    have hm := hC_fix τ
    rw [← hJ₀, ClassGroup.mulEquiv_mk0] at hm
    obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ := ClassGroup.mk0_eq_mk0_iff.mp hm
    have hlcu₀ : lc u₀ ≠ 0 := lc_ne_zero hu₀
    have hlcv₀ : lc v₀ ≠ 0 := lc_ne_zero hv₀
    set u : CoordL k L ℓ a := algebraMap L (CoordL k L ℓ a) (lc u₀)⁻¹ * u₀ with hu_def
    set v : CoordL k L ℓ a := algebraMap L (CoordL k L ℓ a) (lc v₀)⁻¹ * v₀ with hv_def
    have hu_span : Ideal.span {u} = Ideal.span {u₀} := by
      refine Ideal.span_singleton_eq_span_singleton.mpr
        ⟨((Units.mk0 (lc u₀) hlcu₀).isUnit.map (algebraMap L (CoordL k L ℓ a))).unit, ?_⟩
      simp only [hu_def, IsUnit.unit_spec, Units.val_mk0]
      rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlcu₀, map_one, one_mul]
    have hv_span : Ideal.span {v} = Ideal.span {v₀} := by
      refine Ideal.span_singleton_eq_span_singleton.mpr
        ⟨((Units.mk0 (lc v₀) hlcv₀).isUnit.map (algebraMap L (CoordL k L ℓ a))).unit, ?_⟩
      simp only [hv_def, IsUnit.unit_spec, Units.val_mk0]
      rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlcv₀, map_one, one_mul]
    have hlcu : lc u = 1 := by
      rw [hu_def, lc_mul, lc_algebraMap]
      exact inv_mul_cancel₀ hlcu₀
    have hlcv : lc v = 1 := by
      rw [hv_def, lc_mul, lc_algebraMap]
      exact inv_mul_cancel₀ hlcv₀
    refine ⟨u, v, fun h => zero_ne_one ((lc_eq_zero_iff u).mpr h ▸ hlcu),
      fun h => zero_ne_one ((lc_eq_zero_iff v).mpr h ▸ hlcv), hlcu, hlcv, ?_⟩
    rw [hu_span, hv_span]
    exact huv₀
  choose u v hu hv hlcu hlcv huv using hex_uv
  have hcoc : ∀ σ τ : Gal(L/k),
      u (σ * τ) * v σ * coordAut σ (v τ) = v (σ * τ) * u σ * coordAut σ (u τ) := by
    intro σ τ
    have hmap_mul : J₀.val.map (coordAut (σ * τ)) = (J₀.val.map (coordAut τ)).map (coordAut σ) := by
      rw [← Ideal.map_coe (coordAut σ), ← Ideal.map_coe (coordAut τ), Ideal.map_map,
        ← Ideal.map_coe (coordAut (σ * τ))]
      congr 1
      exact (coordAutHom_mul σ τ).symm
    have hστ_eq : Ideal.span {coordAut σ (u τ)} * J₀.val.map (coordAut (σ * τ)) =
        Ideal.span {coordAut σ (v τ)} * J₀.val.map (coordAut σ) := by
      have h := congrArg (Ideal.map (coordAut σ)) (huv τ)
      rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Ideal.map_span, Set.image_singleton,
        Set.image_singleton, ← hmap_mul] at h
      exact h
    have hspan_eq : Ideal.span {u (σ * τ) * v σ * coordAut σ (v τ)} =
        Ideal.span {v (σ * τ) * u σ * coordAut σ (u τ)} := by
      refine mul_right_cancel₀ hJ0 ?_
      calc Ideal.span {u (σ * τ) * v σ * coordAut σ (v τ)} * J₀.val
          = Ideal.span {u (σ * τ)} * Ideal.span {coordAut σ (v τ)} *
              (Ideal.span {v σ} * J₀.val) := by
            rw [← Ideal.span_singleton_mul_span_singleton,
              ← Ideal.span_singleton_mul_span_singleton]
            ring
        _ = Ideal.span {u (σ * τ)} * Ideal.span {coordAut σ (v τ)} *
              (Ideal.span {u σ} * J₀.val.map (coordAut σ)) := by rw [← huv σ]
        _ = Ideal.span {u (σ * τ)} * Ideal.span {u σ} *
              (Ideal.span {coordAut σ (v τ)} * J₀.val.map (coordAut σ)) := by ring
        _ = Ideal.span {u (σ * τ)} * Ideal.span {u σ} *
              (Ideal.span {coordAut σ (u τ)} * J₀.val.map (coordAut (σ * τ))) := by rw [← hστ_eq]
        _ = Ideal.span {u σ} * Ideal.span {coordAut σ (u τ)} *
              (Ideal.span {u (σ * τ)} * J₀.val.map (coordAut (σ * τ))) := by ring
        _ = Ideal.span {u σ} * Ideal.span {coordAut σ (u τ)} *
              (Ideal.span {v (σ * τ)} * J₀.val) := by rw [huv (σ * τ)]
        _ = Ideal.span {v (σ * τ) * u σ * coordAut σ (u τ)} * J₀.val := by
            rw [← Ideal.span_singleton_mul_span_singleton,
              ← Ideal.span_singleton_mul_span_singleton]
            ring
    obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq
    obtain ⟨α, hα⟩ := (CoordRing.isUnit_iff (w : CoordL k L ℓ a)).mp w.isUnit
    have hlc_lhs : lc (u (σ * τ) * v σ * coordAut σ (v τ)) = 1 := by
      rw [lc_mul, lc_mul, hlcu, hlcv, lc_coordAut, hlcv, map_one, one_mul, one_mul]
    have hlc_rhs : lc (v (σ * τ) * u σ * coordAut σ (u τ)) = 1 := by
      rw [lc_mul, lc_mul, hlcv, hlcu, lc_coordAut, hlcu, map_one, one_mul, one_mul]
    have hlc_w := congrArg lc hw
    rw [hlc_rhs, lc_mul, hlc_lhs, one_mul, ← hα, lc_algebraMap] at hlc_w
    rw [← hw, ← hα, hlc_w, map_one, mul_one]
  obtain ⟨ε, hε0, hε⟩ := exists_hilbert90_coord hu hcoc (hv 1)
  have hspanε0 : Ideal.span ({ε} : Set (CoordL k L ℓ a)) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hε0
  set IS : Ideal (CoordL k L ℓ a) := Ideal.span {ε} * J₀.val
  have hIS0 : IS ≠ 0 := mul_ne_zero hspanε0 hJ0
  have hIS_stable : ∀ σ : Gal(L/k), ∀ z ∈ IS, coordAut σ z ∈ IS := by
    intro σ
    have hspanu0 : Ideal.span ({u σ} : Set (CoordL k L ℓ a)) ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hu σ
    have hmap_eq : IS.map (coordAut σ) = IS := by
      refine mul_left_cancel₀ hspanu0 ?_
      rw [show IS.map (coordAut σ) = Ideal.span {coordAut σ ε} * J₀.val.map (coordAut σ) by
        simp [IS, Ideal.map_mul, Ideal.map_span]]
      calc Ideal.span {u σ} * (Ideal.span {coordAut σ ε} * J₀.val.map (coordAut σ))
          = Ideal.span {coordAut σ ε} * (Ideal.span {u σ} * J₀.val.map (coordAut σ)) := by ring
        _ = Ideal.span {coordAut σ ε} * (Ideal.span {v σ} * J₀.val) := by rw [huv σ]
        _ = Ideal.span {v σ * coordAut σ ε} * J₀.val := by
              rw [← Ideal.span_singleton_mul_span_singleton]; ring
        _ = Ideal.span {u σ * ε} * J₀.val := by rw [hε σ]
        _ = Ideal.span {u σ} * IS := by
              simp only [IS, ← Ideal.span_singleton_mul_span_singleton]; ring
    intro z hz
    rw [← hmap_eq]
    exact Ideal.mem_map_of_mem _ hz
  set IR : Ideal (CoordRing k ℓ a) := IS.comap ι
  have hIR_map : IR.map ι = IS := map_comap_of_galois_stable hIS_stable
  have hIR0 : IR ≠ ⊥ := by
    intro h0
    apply hIS0
    rw [Ideal.zero_eq_bot, ← hIR_map, h0, Ideal.map_bot]
  let IR' : (Ideal (CoordRing k ℓ a))⁰ := ⟨IR, mem_nonZeroDivisors_iff_ne_zero.mpr hIR0⟩
  let IS' : (Ideal (CoordL k L ℓ a))⁰ := ⟨IS, mem_nonZeroDivisors_iff_ne_zero.mpr hIS0⟩
  have hIS_cls : ClassGroup.mk0 IS' = C := by
    rw [← hJ₀]
    exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨1, ε, one_ne_zero, hε0, by simp [IS', IS]⟩
  refine ⟨Additive.ofMul (ClassGroup.mk0 IR'), ?_⟩
  show Additive.ofMul (ClassGroup.map ι hι (ClassGroup.mk0 IR')) = x
  rw [ClassGroup.map_mk0, ← ofMul_toMul x, ← hC_def, ← hIS_cls]
  exact congrArg (fun J => Additive.ofMul (ClassGroup.mk0 J)) (Subtype.ext hIR_map)

section Classes

variable (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- The base change `J(ℚ_r) → J(K_λ)`. -/
noncomputable def bc (A : ℤ) : J ℚ_[r] r (A : ℚ_[r]) →+ J (Kl r) r (A : Kl r) :=
  JmapInt r A (algebraMap ℚ_[r] (Kl r))

/-- Every class coming from `J(ℚ_r)` is fixed by `Gal(K_λ / ℚ_r)` (the easy converse to
`LOGp2_surj`). -/
theorem gL_bc (A : ℤ) (σ : (ZMod r)ˣ) (D : J ℚ_[r] r (A : ℚ_[r])) :
    gL r A σ (bc r A D) = bc r A D := by
  simp only [gL, bc, JmapInt_eq]
  rw [JmapEq_comp]
  have hcomp : ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r).comp (algebraMap ℚ_[r] (Kl r)) =
      algebraMap ℚ_[r] (Kl r) :=
    RingHom.ext fun c => (autL r σ).commutes c
  exact DFunLike.congr_fun (JmapEq_congr hcomp _ _ _ _) D

/-- **LOG-p1 (ours, algebra).** `J(ℚ_r) → J(K_λ)` is injective. -/
theorem LOGp1_inj (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) : Function.Injective (bc r A) := by
  have : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (by omega) hA0
  have : FiniteDimensional ℚ_[r] (Kl r) :=
    IsCyclotomicExtension.finite_of_singleton r ℚ_[r] (Kl r)
  have : IsGalois ℚ_[r] (Kl r) := IsCyclotomicExtension.isGalois {r} ℚ_[r] (Kl r)
  exact JmapEq_injective_of_map (map_intCast (algebraMap ℚ_[r] (Kl r)) A)
    (J.map_injective_of_isGalois ℚ_[r] (Kl r))

private theorem JmapEq_surj_of_isGalois {k L : Type} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] {ℓ : ℕ} [Fact (Odd ℓ)] {a : k} [IsSmooth k ℓ a]
    {a' : L} (ha' : algebraMap k L a = a') (x : J L ℓ a')
    (hx : ∀ τ : Gal(L/k),
      JmapEq (ℓ := ℓ) (τ : L →+* L) a' a' (by rw [← ha']; exact τ.commutes a) x = x) :
    ∃ D : J k ℓ a, JmapEq (ℓ := ℓ) (algebraMap k L) a a' ha' D = x := by
  subst ha'
  exact J.exists_map_eq_of_isGalois k L x hx

/-- **LOG-p2 (ours, algebra; the requirement does not state).** A class of `J(K_λ)`
fixed by the Galois group comes from `J(ℚ_r)`. -/
theorem LOGp2_surj (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (x : J (Kl r) r (A : Kl r))
    (hx : ∀ σ : (ZMod r)ˣ, gL r A σ x = x) : ∃ D, bc r A D = x := by
  have : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (by omega) hA0
  have : FiniteDimensional ℚ_[r] (Kl r) :=
    IsCyclotomicExtension.finite_of_singleton r ℚ_[r] (Kl r)
  have : IsGalois ℚ_[r] (Kl r) := IsCyclotomicExtension.isGalois {r} ℚ_[r] (Kl r)
  refine JmapEq_surj_of_isGalois (map_intCast (algebraMap ℚ_[r] (Kl r)) A) x fun τ => ?_
  let σ : (ZMod r)ˣ := IsCyclotomicExtension.autEquivPow (Kl r) (irreducible_cyclotomic_padic r) τ
  have hτσ : (τ : Kl r →+* Kl r) = ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r) := by
    have h : autL r σ = τ :=
      (IsCyclotomicExtension.autEquivPow (Kl r) (irreducible_cyclotomic_padic r)).symm_apply_apply τ
    rw [h]
    rfl
  exact (DFunLike.congr_fun (JmapEq_congr hτσ _ _ _ _) x).trans (hx σ)

end Classes

end

end GenFermat.Bridge
