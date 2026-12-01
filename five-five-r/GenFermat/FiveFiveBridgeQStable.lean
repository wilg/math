/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeEigen
public import GenFermat.FiveFiveTests
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-!
# Gap G08 of the bridge: `𝒬` is stable under the Galois action

Skeleton the bridge specification;

Every proof in this file is complete. This file proves it and then G08 itself, with the
skeleton's statement.

* A. `valuation_transport`, `intValuation_transport`, `valuationOfNeZero_transport`,
  `valuationOfNeZeroMod_transport`: for a Dedekind domain `R` with fraction field `K`, a ring
  automorphism `e` of `R` and an automorphism `σ` of `K` extending it, the valuation of `σ x` at
  the image prime `e v` equals the valuation of `x` at `v`. The engine is Tau Ceti's
  `HeightOneSpectrum.valuation_ringEquivOfRingEquiv` (Mathlib has no such lemma); what is added
  here is the form with an arbitrary extension `σ` and the forms for `valuationOfNeZero` and
  `valuationOfNeZeroMod`, the valuation `inQStd` uses.
* B. `norm_map_ringEquiv`: `N(f x) = g(N x)` when `f` is semilinear over `g` (from Mathlib's
  `Algebra.norm_eq_of_equiv_equiv`).
* C. `galAutEquiv`, `inQStd_galAut`: the automorphisms `galAut` of `F` are ring isomorphisms, and
  `𝒬 = inQStd` is stable under them.
* D. `DescentData.Anchor.inQ_stable`, `G08_eigen_decomposition`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

/-! ### A. Valuations transported along a ring automorphism of a Dedekind domain -/

section Transport

open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

omit [IsDedekindDomain R] in
/-- The ideal of the image prime `e v` is the image of the ideal of `v`. -/
theorem asIdeal_equivOfRingEquiv_eq_map (e : R ≃+* R) (v : HeightOneSpectrum R) :
    (equivOfRingEquiv e v).asIdeal = Ideal.map e v.asIdeal :=
  (Ideal.comap_symm e).trans rfl

/-- **Valuations on `R` transported.** `|e x|_{e v} = |x|_v`. -/
theorem intValuation_transport (e : R ≃+* R) (v : HeightOneSpectrum R) (x : R) :
    (equivOfRingEquiv e v).intValuation (e x) = v.intValuation x :=
  intValuation_ringEquiv e (asIdeal_equivOfRingEquiv_eq_map e v) x

/-- **Valuations on the fraction field transported.** For any automorphism `σ` of `K` extending
the ring automorphism `e` of `R`: `|σ x|_{e v} = |x|_v`. -/
theorem valuation_transport (e : R ≃+* R) (σ : K ≃+* K)
    (hσ : ∀ x : R, σ (algebraMap R K x) = algebraMap R K (e x)) (v : HeightOneSpectrum R)
    (x : K) : (equivOfRingEquiv e v).valuation K (σ x) = v.valuation K x := by
  have h : σ = IsFractionRing.ringEquivOfRingEquiv e := by
    apply RingEquiv.toRingHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext y
    simp [hσ]
  subst h
  exact valuation_ringEquivOfRingEquiv e (asIdeal_equivOfRingEquiv_eq_map e v) x

/-- The same for `valuationOfNeZero` on `Kˣ`. -/
theorem valuationOfNeZero_transport (e : R ≃+* R) (σ : K ≃+* K)
    (hσ : ∀ x : R, σ (algebraMap R K x) = algebraMap R K (e x)) (v : HeightOneSpectrum R)
    (x : Kˣ) :
    (equivOfRingEquiv e v).valuationOfNeZero (Units.map (σ : K →* K) x) = v.valuationOfNeZero x := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq, valuationOfNeZero_eq, Units.coe_map]
  exact valuation_transport e σ hσ v x

/-- The same for `valuationOfNeZeroMod n` on `Kˣ / (Kˣ) ^ n` (the valuation of `inQStd`). -/
theorem valuationOfNeZeroMod_transport (e : R ≃+* R) (σ : K ≃+* K)
    (hσ : ∀ x : R, σ (algebraMap R K x) = algebraMap R K (e x)) (v : HeightOneSpectrum R)
    (n : ℕ) (x : Kˣ) :
    (equivOfRingEquiv e v).valuationOfNeZeroMod n
        (QuotientGroup.mk (Units.map (σ : K →* K) x) : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      v.valuationOfNeZeroMod n
        (QuotientGroup.mk x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) := by
  have h := valuationOfNeZero_transport e σ hσ v x
  erw [valuationOfNeZeroMod, valuationOfNeZeroMod, MonoidHom.comp_apply, MonoidHom.comp_apply,
    ← QuotientGroup.coe_mk',
    QuotientGroup.map_mk' (G := Kˣ) (N := MonoidHom.range (powMonoidHom n)), h]
  · rfl
  · rintro _ ⟨y, rfl⟩
    exact ⟨(equivOfRingEquiv e v).valuationOfNeZero y, by
      simp only [powMonoidHom_apply, map_pow, Int.toAdd_pow]; rfl⟩

end Transport

/-! ### B. The norm along a semilinear automorphism -/

/-- `N_{L/K}(f x) = g(N_{L/K} x)` for ring automorphisms `f` of `L` and `g` of `K` with
`f ∘ algebraMap = algebraMap ∘ g`. -/
theorem norm_map_ringEquiv {K L : Type*} [CommRing K] [Ring L] [Algebra K L] (g : K ≃+* K)
    (f : L ≃+* L) (h : ∀ c, f (algebraMap K L c) = algebraMap K L (g c)) (x : L) :
    Algebra.norm K (f x) = g (Algebra.norm K x) := by
  rw [Algebra.norm_eq_of_equiv_equiv g f (by ext c; simp [h]) x, RingEquiv.apply_symm_apply]

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-! ### C. `𝒬` is stable under the automorphisms `galAut` of `F` -/

section Q

variable {A : ℤ}

omit [Fact (Odd r)] in
/-- `galAut` restricted to `K` is `galK`. -/
theorem galAut_algebraMap (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (x : (ZMod r)ˣ) (c : Kg r) :
    galAut (A := A) ζ hζ x (algebraMap (Kg r) (Fg r A) c)
      = algebraMap (Kg r) (Fg r A) (galK ζ hζ x c) := by
  show galAut (A := A) ζ hζ x (AdjoinRoot.of _ c) = AdjoinRoot.of _ (galK ζ hζ x c)
  rw [galAut, AdjoinRoot.lift_of, RingHom.comp_apply]
  rfl

omit hr [Fact (Odd r)] in
/-- The class of `φ u` in `Fˣ / (Fˣ) ^ r` depends only on the class of `u`. -/
theorem unitClass_map_congr (φ : Fg r A →* Fg r A) {u v : (Fg r A)ˣ}
    (h : unitClass r u = unitClass r v) :
    unitClass r (Units.map φ u) = unitClass r (Units.map φ v) := by
  have h' := congrArg Additive.toMul h
  simp only [unitClass, toMul_ofMul] at h'
  rw [QuotientGroup.eq] at h'
  obtain ⟨w, hw⟩ := h'
  apply congrArg Additive.ofMul
  rw [QuotientGroup.eq]
  refine ⟨Units.map φ w, ?_⟩
  simp only [powMonoidHom_apply] at hw ⊢
  rw [← map_pow, hw, map_mul, map_inv]

variable [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)]

omit [Fact (Odd r)] in
/-- `galAut` as a ring isomorphism of the number field `F` (a field endomorphism of a finite
extension of `ℚ` is bijective). -/
noncomputable def galAutEquiv (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (x : (ZMod r)ˣ) :
    Fg r A ≃+* Fg r A :=
  RingEquiv.ofBijective (galAut ζ hζ x)
    (Algebra.IsAlgebraic.algHom_bijective (galAut (A := A) ζ hζ x).toRatAlgHom)

omit [Fact (Odd r)] in
theorem galAutEquiv_apply (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (x : (ZMod r)ˣ) (y : Fg r A) :
    galAutEquiv ζ hζ x y = galAut ζ hζ x y := rfl

omit [Fact (Odd r)] in
/-- **`𝒬` is stable under `galAut`**: if the class of `u` is in `inQStd`, so is the class of
`galAut u`. Norm: `N(f u') = galK(N u') = galK(c) ^ r`. Valuations: at a prime `𝔔 = f 𝔔'` the
valuation of `f u` is that of `u` at `𝔔'`. -/
theorem inQStd_galAut (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (x : (ZMod r)ˣ) (u : (Fg r A)ˣ)
    (h : inQStd r A (unitClass r u)) :
    inQStd r A (unitClass r
      (Units.map ((galAut (A := A) ζ hζ x : Fg r A →+* Fg r A) : Fg r A →* Fg r A) u)) := by
  obtain ⟨⟨u', c, hu', hc⟩, hv⟩ := h
  set f := galAutEquiv (A := A) ζ hζ x
  set g : Kg r ≃+* Kg r := (galK ζ hζ x).toRingEquiv
  have hfg : ∀ c, f (algebraMap (Kg r) (Fg r A) c) = algebraMap (Kg r) (Fg r A) (g c) :=
    fun c => galAut_algebraMap ζ hζ x c
  refine ⟨⟨Units.map ((galAut (A := A) ζ hζ x : Fg r A →+* Fg r A) : Fg r A →* Fg r A) u', g c,
    unitClass_map_congr _ hu', ?_⟩, fun 𝔔 => ?_⟩
  · rw [Units.coe_map]
    change Algebra.norm (Kg r) (f (u' : Fg r A)) = _
    rw [norm_map_ringEquiv g f hfg, hc, map_pow]
  · set e := RingOfIntegers.mapRingEquiv f
    have hσ : ∀ y : 𝓞 (Fg r A), f (algebraMap (𝓞 (Fg r A)) (Fg r A) y)
        = algebraMap (𝓞 (Fg r A)) (Fg r A) (e y) := fun y => rfl
    obtain ⟨𝔔', rfl⟩ := (HeightOneSpectrum.equivOfRingEquiv e).surjective 𝔔
    exact (valuationOfNeZeroMod_transport e f hσ 𝔔' r u).trans (hv 𝔔')

end Q

/-! ### D. `inQ` is stable under `sT`; G08 -/

section Anchor

variable {A : ℤ} {S : Setting r A} {a : S.Anchor} {𝔇 : DescentData S}

/-- **`inQ` is stable under every `sT σ`**, for every anchored descent datum over an anchored
`Setting`, whenever `X ^ 2 - A` is irreducible over `K` (the instance of `inQ_tie`). -/
theorem DescentData.Anchor.inQ_stable_of_irreducible (b : 𝔇.Anchor a)
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] :
    ∀ σ t, 𝔇.inQ t → 𝔇.inQ (𝔇.sT σ t) := by
  have : NumberField (Fg r A) := numberField_Fg A
  intro σ t ht
  obtain ⟨u, rfl⟩ := b.exists_eq t
  rw [b.sT_eT_symm σ (galAut a.ζK a.ζK_prim (a.gal σ)) (galAut_of _ _ _) (galAut_sqrtA _ _ _)]
  rw [b.inQ_tie, AddEquiv.apply_symm_apply] at ht ⊢
  exact inQStd_galAut _ _ _ u ht

end Anchor

/-- **`hQs` of `G08_of_inQ_stable`**, for `A = A_r` (irreducibility from C05). -/
theorem DescentData.Anchor.inQ_stable (h7 : 7 ≤ r) {S : Setting r (Ar r)} {a : S.Anchor}
    {𝔇 : DescentData S} (b : 𝔇.Anchor a) : ∀ σ t, 𝔇.inQ t → 𝔇.inQ (𝔇.sT σ t) := by
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X])) :=
    ⟨C05_irreducible_global' r h7⟩
  exact b.inQ_stable_of_irreducible

/-- **G08 (kind O).** The kernel of `𝒬 → F_𝔩ˣ / (F_𝔩ˣ) ^ r` is the sum of its eigenspaces.
proof of Proposition 8.7, `k = 1` ("`𝔩` is the only prime above `r`"), and the
preamble of section 8 (the order of `Gal(F/ℚ)` is prime to `r`). Depends on: nothing.

Proved from `G08_of_inQ_stable` and `DescentData.Anchor.inQ_stable`.
`hC2` is not used. -/
theorem G08_eigen_decomposition (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.EigDecomp :=
  G08_of_inQ_stable h7 S a 𝔇 b (b.inQ_stable h7)

end GenFermat.Bridge

end
