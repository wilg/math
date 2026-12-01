/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeAnchor
public import GenFermat.OddHyperellipticDescentMap
public import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Tactic

/-!
# The bridge of the fifth-powers theorem: the gaps that follow from the descent map on `J`

Gaps of the bridge specification, proved here under the skeleton's names and with its statements
word for word:

* `G05_descent_kills_lam_local`: for every anchored instance, the local descent map kills
  `lam JL`.
* `G06_descent_equivariant`: for every anchored instance (`A = A_r`), `Φ(σ D) = σ̃ Φ(D)`.
* `G04_descent_localises`: for every anchored instance, `Φ_λ(ι D) = res(Φ(D))`.

`D02_descent` (an anchored `DescentData` exists) is not proved here; the note lists what it
needs.

Scaffolding. Nothing here proves any case of `GenFermat.Conjecture`.

The argument. An additive map out of the `r`-adic completion of a group `M` that kills `r` and
vanishes on the image of `M` is zero (`Compl.addHom_eq_zero`), because every element of the
completion is the image of an element of `M` plus `r` times an element of the completion
(Mathlib's `AdicCompletion.pow_smul_top_eq_ker_eval`). The anchor fixes the descent maps on the
image of the class group; there they are `J.descent` (`GenFermat/OddHyperellipticDescentMap.lean`).
For G04 and G06 the descent map on `J` commutes with the change of field (`J.descent_map`), and
the automorphism of `ℚ(ζ_r)` with `ζ ↦ ζ ^ k` exists (`exists_ringHom_pow`), so the anchor's
ties `eK_sK`, `sT_tie`, `eL_ι`, `res_tie` apply.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag
open Polynomial GenFermat.OddHyperelliptic
open scoped nonZeroDivisors

/-! ### The completion modulo `r` -/

/-- **Every element of the `r`-adic completion is the image of an element of the group plus `r`
times an element of the completion.** -/
theorem Compl.exists_eq_of_add_smul (r : ℕ) {M : Type} [AddCommGroup M] (x : Compl r M) :
    ∃ (m : M) (y : Compl r M), x = Compl.of r M m + (r : ℤ) • y := by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {(r : ℤ)}) M 1 x)
  have hker : x - AdicCompletion.of (Ideal.span {(r : ℤ)}) M m ∈
      (AdicCompletion.eval (Ideal.span {(r : ℤ)}) M 1).ker := by
    rw [LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, ← hm]
    exact sub_self _
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), pow_one,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hker
  obtain ⟨y, -, hy⟩ := hker
  refine ⟨m, y, ?_⟩
  rw [hy]
  show x = AdicCompletion.of (Ideal.span {(r : ℤ)}) M m + (x - _)
  abel

/-- **An additive map out of the completion that kills `r` and vanishes on the image of the
group is zero.** -/
theorem Compl.addHom_eq_zero (r : ℕ) {M T : Type} [AddCommGroup M] [AddCommGroup T]
    (f : Compl r M →+ T) (h1 : ∀ m, f (Compl.of r M m) = 0)
    (h2 : ∀ y, f ((r : ℤ) • y) = 0) (x : Compl r M) : f x = 0 := by
  obtain ⟨m, y, rfl⟩ := Compl.exists_eq_of_add_smul r x
  rw [map_add, h1, h2, add_zero]

theorem Compl.map_of (r : ℕ) {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (m : M) : Compl.map r f (Compl.of r M m) = Compl.of r N (f m) := rfl

/-! ### The target is killed by `r` -/

theorem descentTarget_zsmul_eq_zero {K : Type} [Field K] (A : K) (r : ℕ)
    (t : DescentTarget K A r) : (r : ℤ) • t = 0 := by
  rw [natCast_zsmul]
  exact nsmul_descentTarget r t

/-! ### Maps of descent targets for an integer `A` -/

section Cast

variable {K K' : Type} [Field K] [Field K'] (ℓ : ℕ) [Fact (Odd ℓ)]

/-- The map `K[y] / (y ^ 2 - A) → K'[y] / (y ^ 2 - B)` induced by `f`, for `f A = B`. -/
noncomputable def descentAlgMap (f : K →+* K') {A : K} {B : K'} (h : f A = B) :
    DescentAlg K A →+* DescentAlg K' B :=
  AdjoinRoot.map f (X ^ 2 - C A) (X ^ 2 - C B)
    (by rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, h])

theorem descentAlgMap_of (f : K →+* K') {A : K} {B : K'} (h : f A = B) (c : K) :
    descentAlgMap f h (AdjoinRoot.of _ c) = AdjoinRoot.of _ (f c) := by
  simp [descentAlgMap]

theorem descentAlgMap_sqrtA (f : K →+* K') {A : K} {B : K'} (h : f A = B) :
    descentAlgMap f h (sqrtA K A) = sqrtA K' B := by
  simp [descentAlgMap]

/-- The map of descent targets induced by `f`, for `f A = B`. -/
noncomputable def descentTargetMap (f : K →+* K') {A : K} {B : K'} (h : f A = B) :
    DescentTarget K A ℓ →+ DescentTarget K' B ℓ :=
  DescentTarget.lift ℓ
    { toFun := fun u => Multiplicative.ofAdd
        (unitClass ℓ (Units.map (descentAlgMap f h : DescentAlg K A →* DescentAlg K' B) u))
      map_one' := by rw [map_one]; rfl
      map_mul' := fun u v => by rw [map_mul]; rfl }
    (fun u => by
      show Multiplicative.ofAdd (unitClass ℓ (Units.map _ (u ^ ℓ))) = 1
      rw [map_pow, unitClass_pow]; rfl)

omit [Fact (Odd ℓ)] in
theorem descentTargetMap_unitClass (f : K →+* K') {A : K} {B : K'} (h : f A = B)
    (u : (DescentAlg K A)ˣ) :
    descentTargetMap ℓ f h (unitClass ℓ u) =
      unitClass ℓ (Units.map (descentAlgMap f h : DescentAlg K A →* DescentAlg K' B) u) := rfl

theorem descent_cast (f : K →+* K') {A : K} {B : K'} (h : f A = B) [IsSmooth K ℓ A]
    [IsSmooth K' ℓ B] (D : J K ℓ A) :
    J.descent ((h ▸ (J.map f : J K ℓ A →+ J K' ℓ (f A)) : J K ℓ A →+ J K' ℓ B) D) =
      descentTargetMap ℓ f h (J.descent D) := by
  subst h
  exact J.descent_map f D

/-- **The descent map commutes with `JmapInt`**, the map of class groups for an integer `A`. -/
theorem descent_JmapInt (f : K →+* K') (A : ℤ) [IsSmooth K ℓ (A : K)] [IsSmooth K' ℓ (A : K')]
    (D : J K ℓ (A : K)) :
    J.descent (JmapInt ℓ A f D) = descentTargetMap ℓ f (map_intCast f A) (J.descent D) :=
  descent_cast ℓ f (map_intCast f A) D

end Cast

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-! ### What the anchor says on classes -/

/-- The local descent map on the image of a class `D` of `J(K_λ)` is `J.descent D`. -/
theorem DescentData.Anchor.Φloc_J {A : ℤ} {S : Setting r A} {𝔇 : DescentData S}
    {a : S.Anchor} (b : 𝔇.Anchor a) [IsSmooth (Kl r) r (A : Kl r)]
    (D : J (Kl r) r (A : Kl r)) :
    b.eTloc (𝔇.Φloc (a.eL.symm (Compl.of r _ D))) = J.descent D := by
  obtain ⟨I, hI, rfl⟩ := exists_mk0_eq_and_primeToX D
  rw [b.Φloc_tie I hI, J.descent_mk0 I hI]

/-- The global descent map on the image of a class `D` of `J(K)` is `J.descent D`. -/
theorem DescentData.Anchor.Φ_J {A : ℤ} {S : Setting r A} {𝔇 : DescentData S}
    {a : S.Anchor} (b : 𝔇.Anchor a) [IsSmooth (Kg r) r (A : Kg r)]
    (D : J (Kg r) r (A : Kg r)) :
    b.eT (𝔇.Φ (a.eK.symm (Compl.of r _ D))) = J.descent D := by
  obtain ⟨I, hI, rfl⟩ := exists_mk0_eq_and_primeToX D
  rw [b.Φ_tie I hI, J.descent_mk0 I hI]

theorem DescentData.Anchor.zsmul_Tloc {A : ℤ} {S : Setting r A} {𝔇 : DescentData S}
    {a : S.Anchor} (b : 𝔇.Anchor a) (t : 𝔇.Tloc) : (r : ℤ) • t = 0 := by
  apply b.eTloc.injective
  rw [map_zsmul, map_zero]
  exact descentTarget_zsmul_eq_zero _ r _

theorem DescentData.Anchor.zsmul_T {A : ℤ} {S : Setting r A} {𝔇 : DescentData S}
    {a : S.Anchor} (b : 𝔇.Anchor a) (t : 𝔇.T) : (r : ℤ) • t = 0 := by
  apply b.eT.injective
  rw [map_zsmul, map_zero]
  exact descentTarget_zsmul_eq_zero _ r _

/-! ### G05 -/

/-- Two additive maps out of the completion that kill `r` and agree on the image of the group
agree. -/
theorem Compl.addHom_eq (r : ℕ) {M T : Type} [AddCommGroup M] [AddCommGroup T]
    (f g : Compl r M →+ T) (h1 : ∀ m, f (Compl.of r M m) = g (Compl.of r M m))
    (hf : ∀ y, f ((r : ℤ) • y) = 0) (hg : ∀ y, g ((r : ℤ) • y) = 0) (x : Compl r M) :
    f x = g x := by
  have h := Compl.addHom_eq_zero r (f - g) (fun m => by
    rw [AddMonoidHom.sub_apply, h1, sub_self]) (fun y => by
    rw [AddMonoidHom.sub_apply, hf, hg, sub_self]) x
  rwa [AddMonoidHom.sub_apply, sub_eq_zero] at h

/-- The local descent map is invariant under `ζ`. -/
theorem DescentData.Anchor.Φloc_ζ {A : ℤ} (hA0 : A ≠ 0) {S : Setting r A} {𝔇 : DescentData S}
    {a : S.Anchor} (b : 𝔇.Anchor a) (y : S.JL) : 𝔇.Φloc (a.ζ • y) = 𝔇.Φloc y := by
  have : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  set Z : J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r) :=
    (J.zeta (A := (A : Kl r)) a.ζL a.ζL_prim.pow_eq_one).toAddMonoidHom with hZ
  have hζ : a.ζ • y = a.eL.symm (Compl.map r Z (a.eL y)) := by
    rw [← a.eL_ζ, AddEquiv.symm_apply_apply]
  have key := Compl.addHom_eq r ((𝔇.Φloc.comp a.eL.symm.toAddMonoidHom).comp (Compl.map r Z))
    (𝔇.Φloc.comp a.eL.symm.toAddMonoidHom) (fun D => by
      apply b.eTloc.injective
      have e1 : ((𝔇.Φloc.comp a.eL.symm.toAddMonoidHom).comp (Compl.map r Z))
          (Compl.of r _ D) = 𝔇.Φloc (a.eL.symm (Compl.of r _ (Z D))) := rfl
      have e2 : (𝔇.Φloc.comp a.eL.symm.toAddMonoidHom) (Compl.of r _ D) =
          𝔇.Φloc (a.eL.symm (Compl.of r _ D)) := rfl
      have e3 : Z D = J.zeta (A := (A : Kl r)) a.ζL a.ζL_prim.pow_eq_one D := rfl
      rw [e1, e2, b.Φloc_J, b.Φloc_J, e3, J.descent_zeta])
    (fun w => b.zsmul_Tloc _ |> fun h => by rw [map_zsmul]; exact h)
    (fun w => b.zsmul_Tloc _ |> fun h => by rw [map_zsmul]; exact h) (a.eL y)
  have e4 : ((𝔇.Φloc.comp a.eL.symm.toAddMonoidHom).comp (Compl.map r Z)) (a.eL y) =
      𝔇.Φloc (a.eL.symm (Compl.map r Z (a.eL y))) := rfl
  have e5 : (𝔇.Φloc.comp a.eL.symm.toAddMonoidHom) (a.eL y) = 𝔇.Φloc y := by
    show 𝔇.Φloc (a.eL.symm (a.eL y)) = _
    rw [AddEquiv.symm_apply_apply]
  rw [hζ, ← e4, key, e5]

/-- **G05 (kind O, small).** The local descent map kills `lam J(K_λ)`. The easy half: from
`GenFermat.OddHyperelliptic.deltaClass_map_scaleEquiv`. Lemma 9.3, last sentence. General
`A`. Depends on: C01. -/
theorem G05_descent_kills_lam_local (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (S : Setting r A)
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.PhilocLam := by
  intro y
  rw [a.lam_eq, sub_smul, one_smul, map_sub, b.Φloc_ζ hA0, sub_self]

/-! ### The automorphisms of `ℚ(ζ_r)` -/


omit [Fact r.Prime] [Fact (Odd r)] in
/-- `ℚ(ζ_r)` is a cyclotomic extension of `ℚ`, for the `ℚ`-algebra structure found by instance
search (Mathlib's instance is stated for another, equal, structure). -/
theorem isCyclotomicExtension_Kg : IsCyclotomicExtension {r} ℚ (Kg r) := by
  have h : CyclotomicField.algebra r ℚ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have i : @IsCyclotomicExtension {r} ℚ (CyclotomicField r ℚ) _ _ (CyclotomicField.algebra r ℚ) :=
    inferInstance
  rw [h] at i
  exact i

omit [Fact r.Prime] [Fact (Odd r)] in
/-- An automorphism of `ℚ(ζ_r)` with `ζ ↦ ζ ^ k` exists for every `k` prime to `r`. -/
theorem exists_ringHom_pow {ζ : Kg r} (hζ : IsPrimitiveRoot ζ r) (k : ℕ) (hk : k.Coprime r) :
    ∃ f : Kg r →+* Kg r, f ζ = ζ ^ k := by
  have := isCyclotomicExtension_Kg (r := r)
  have hk' : IsPrimitiveRoot (ζ ^ k) r := hζ.pow_of_coprime k hk
  let pb := hζ.powerBasis ℚ
  have hroot : aeval (ζ ^ k) (minpoly ℚ pb.gen) = 0 := by
    rw [IsPrimitiveRoot.powerBasis_gen, ← cyclotomic_eq_minpoly_rat hζ (NeZero.pos r)]
    have := hk'.isRoot_cyclotomic (NeZero.pos r)
    rw [← map_cyclotomic r (algebraMap ℚ (Kg r)), IsRoot, eval_map] at this
    rwa [aeval_def]
  refine ⟨(pb.lift (ζ ^ k) hroot).toRingHom, ?_⟩
  show pb.lift (ζ ^ k) hroot ζ = ζ ^ k
  have hg : pb.gen = ζ := IsPrimitiveRoot.powerBasis_gen ℚ hζ
  exact (congrArg (pb.lift (ζ ^ k) hroot) hg.symm).trans (PowerBasis.lift_gen _ _ _)

/-! ### G06 and G04 -/

/-- **G06 (kind O, small).** `Φ(σ D) = σ̃ Φ(D)`. Lemma 8.3(b). Depends on: C01. -/
theorem G06_descent_equivariant (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.PhiEquivariant := by
  have : IsSmooth (Kg r) r ((Ar r : ℤ) : Kg r) :=
    isSmooth_intCast (Kg r) (NeZero.ne r) (Ar_ne_zero r)
  intro σ D
  obtain ⟨f, hf⟩ := exists_ringHom_pow a.ζK_prim ((a.gal σ : (ZMod r)ˣ) : ZMod r).val
    (ZMod.val_coe_unit_coprime _)
  have hF1 : descentAlgMap f (map_intCast f (Ar r)) (AdjoinRoot.of _ a.ζK) =
      AdjoinRoot.of _ a.ζK ^ ((a.gal σ : (ZMod r)ˣ) : ZMod r).val := by
    rw [descentAlgMap_of, hf, map_pow]
  have hF2 := descentAlgMap_sqrtA f (map_intCast f (Ar r))
  have key := Compl.addHom_eq r ((𝔇.Φ.toAddMonoidHom.comp (S.sK σ)).comp a.eK.symm.toAddMonoidHom)
    (((𝔇.sT σ).comp 𝔇.Φ.toAddMonoidHom).comp a.eK.symm.toAddMonoidHom) (fun D' => by
      apply b.eT.injective
      have hs : S.sK σ (a.eK.symm (Compl.of r _ D')) =
          a.eK.symm (Compl.of r _ (JmapInt r (Ar r) f D')) := by
        apply a.eK.injective
        rw [a.eK_sK σ f hf, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        rfl
      obtain ⟨u, hu⟩ := unitClass_surjective r (J.descent D')
      have hΦ : 𝔇.Φ (a.eK.symm (Compl.of r _ D')) = b.eT.symm (unitClass r u) := by
        rw [hu, ← b.Φ_J, AddEquiv.symm_apply_apply]
      show b.eT (𝔇.Φ (S.sK σ (a.eK.symm (Compl.of r _ D')))) =
        b.eT (𝔇.sT σ (𝔇.Φ (a.eK.symm (Compl.of r _ D'))))
      rw [hs, b.Φ_J, descent_JmapInt, hΦ, b.sT_tie σ _ hF1 hF2 u, ← hu,
        descentTargetMap_unitClass])
    (fun w => by rw [map_zsmul]; exact b.zsmul_T _)
    (fun w => by rw [map_zsmul]; exact b.zsmul_T _) (a.eK D)
  have e1 : ((𝔇.Φ.toAddMonoidHom.comp (S.sK σ)).comp a.eK.symm.toAddMonoidHom) (a.eK D) =
      𝔇.Φ (S.sK σ D) := by
    show 𝔇.Φ (S.sK σ (a.eK.symm (a.eK D))) = _
    rw [AddEquiv.symm_apply_apply]
  have e2 : (((𝔇.sT σ).comp 𝔇.Φ.toAddMonoidHom).comp a.eK.symm.toAddMonoidHom) (a.eK D) =
      𝔇.sT σ (𝔇.Φ D) := by
    show 𝔇.sT σ (𝔇.Φ (a.eK.symm (a.eK D))) = _
    rw [AddEquiv.symm_apply_apply]
  rw [← e1, ← e2, key]

/-- **G04 (kind O, small).** `Φ_λ(D)` is the image of `Φ(D)`. section 8.2, first
paragraph ("evaluate on one `K`-rational divisor"). General `A`. Depends on: C01. -/
theorem G04_descent_localises (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (S : Setting r A)
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.PhiRes := by
  have : IsSmooth (Kg r) r (A : Kg r) := isSmooth_intCast (Kg r) (NeZero.ne r) hA0
  have : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA0
  intro D
  have hG1 : ∀ c : Kg r, descentAlgMap a.emb (map_intCast a.emb A) (AdjoinRoot.of _ c) =
      AdjoinRoot.of _ (a.emb c) := descentAlgMap_of _ _
  have hG2 := descentAlgMap_sqrtA a.emb (map_intCast a.emb A)
  have key := Compl.addHom_eq r ((𝔇.Φloc.comp S.ι.toAddMonoidHom).comp a.eK.symm.toAddMonoidHom)
    ((𝔇.res.comp 𝔇.Φ.toAddMonoidHom).comp a.eK.symm.toAddMonoidHom) (fun D' => by
      apply b.eTloc.injective
      have hι : S.ι (a.eK.symm (Compl.of r _ D')) =
          a.eL.symm (Compl.of r _ (JmapInt r A a.emb D')) := by
        apply a.eL.injective
        rw [a.eL_ι, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        rfl
      obtain ⟨u, hu⟩ := unitClass_surjective r (J.descent D')
      have hΦ : 𝔇.Φ (a.eK.symm (Compl.of r _ D')) = b.eT.symm (unitClass r u) := by
        rw [hu, ← b.Φ_J, AddEquiv.symm_apply_apply]
      show b.eTloc (𝔇.Φloc (S.ι (a.eK.symm (Compl.of r _ D')))) =
        b.eTloc (𝔇.res (𝔇.Φ (a.eK.symm (Compl.of r _ D'))))
      rw [hι, b.Φloc_J, descent_JmapInt, hΦ, b.res_tie _ hG1 hG2 u, ← hu,
        descentTargetMap_unitClass])
    (fun w => by rw [map_zsmul]; exact b.zsmul_Tloc _)
    (fun w => by rw [map_zsmul]; exact b.zsmul_Tloc _) (a.eK D)
  have e1 : ((𝔇.Φloc.comp S.ι.toAddMonoidHom).comp a.eK.symm.toAddMonoidHom) (a.eK D) =
      𝔇.Φloc (S.ι D) := by
    show 𝔇.Φloc (S.ι (a.eK.symm (a.eK D))) = _
    rw [AddEquiv.symm_apply_apply]
  have e2 : ((𝔇.res.comp 𝔇.Φ.toAddMonoidHom).comp a.eK.symm.toAddMonoidHom) (a.eK D) =
      𝔇.res (𝔇.Φ D) := by
    show 𝔇.res (𝔇.Φ (a.eK.symm (a.eK D))) = _
    rw [AddEquiv.symm_apply_apply]
  rw [← e1, ← e2, key]

end GenFermat.Bridge

end
