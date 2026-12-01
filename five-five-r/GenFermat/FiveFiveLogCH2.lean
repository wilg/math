/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogCH
import GenFermat.FiveFiveLogCI
import GenFermat.FiveFiveLogCM2
import GenFermat.FiveFiveLogCJ
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# LOG-h closed: `LagrangeBurmannMod`, `TubeWeierstrassMod`, and `LOGh_abel_proved`

Skeleton the logarithm specification, statement `LOGh_abel` (Abel's theorem on the tube, trace
form); reduction `GenFermat/FiveFiveLogCH.lean`;

Every proof in this file is complete.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open Finset
open scoped Polynomial

namespace LogCH2

/-! ## 1. Base change of traces and universal splitting algebra of a monic polynomial -/

private theorem padic_pow_dvd_iff_toZModPow {r : ℕ} [Fact r.Prime] (n : ℕ) (x : ℤ_[r]) :
    (r : ℤ_[r]) ^ n ∣ x ↔ PadicInt.toZModPow n x = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

private theorem monic_mul_left_cancel {R : Type*} [CommRing R] {L A B : R[X]}
    (hL : L.Monic) (h : L * A = L * B) : A = B := by
  have hsub : L * (A - B) = 0 := by linear_combination h
  have hu : IsUnit L.leadingCoeff := by rw [hL.leadingCoeff]; exact isUnit_one
  exact sub_eq_zero.mp ((Polynomial.isUnit_leadingCoeff_mul_right_eq_zero_iff hu).mp hsub)

private theorem finsupp_sum_apply {ι κ B : Type*} [AddCommMonoid B] (s : Finset ι)
    (h : ι → κ →₀ B) (i : κ) : (∑ k ∈ s, h k) i = ∑ k ∈ s, h k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private theorem map_trace_of_basis {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : A →+* B) (g : M →+ N) (bM : Module.Basis ι A M) (bN : Module.Basis ι B N)
    (hg_smul : ∀ (a : A) (m : M), g (a • m) = f a • g m)
    (hg_b : ∀ i : ι, g (bM i) = bN i)
    (T : M →ₗ[A] M) (T' : N →ₗ[B] N) (hT : ∀ m : M, g (T m) = T' (g m)) :
    f (LinearMap.trace A M T) = LinearMap.trace B N T' := by
  rw [LinearMap.trace_eq_matrix_trace A bM T, LinearMap.trace_eq_matrix_trace B bN T']
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.toMatrix_apply]
  have hsum := congrArg g (bM.sum_repr (T (bM i)))
  rw [map_sum, hT] at hsum
  simp only [hg_smul, hg_b] at hsum
  have hrepr := congrArg (fun v => bN.repr v i) hsum
  rw [map_sum, finsupp_sum_apply] at hrepr
  simp only [map_smul, bN.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply] at hrepr
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ i) h] at hrepr
  exact hrepr

private theorem map_trace_adjoinRoot {A B : Type*} [CommRing A] [CommRing B]
    [Nontrivial A] [Nontrivial B] (f : A →+* B) {W : A[X]} (hW : W.Monic) (P : A[X]) :
    f (Algebra.trace A (AdjoinRoot W) (AdjoinRoot.mk W P))
      = Algebra.trace B (AdjoinRoot (W.map f)) (AdjoinRoot.mk (W.map f) (P.map f)) := by
  set W' : B[X] := W.map f
  have hW' : W'.Monic := hW.map f
  have hdeg : W'.natDegree = W.natDegree := hW.natDegree_map f
  let pbA := AdjoinRoot.powerBasis' hW
  let pbB := AdjoinRoot.powerBasis' hW'
  have hdimA : pbA.dim = W.natDegree := AdjoinRoot.powerBasis'_dim hW
  have hdimB : pbB.dim = W'.natDegree := AdjoinRoot.powerBasis'_dim hW'
  let eIdx : Fin pbB.dim ≃ Fin pbA.dim := finCongr (hdimB.trans (hdeg.trans hdimA.symm))
  let bA : Module.Basis (Fin pbA.dim) A (AdjoinRoot W) := pbA.basis
  let bB : Module.Basis (Fin pbA.dim) B (AdjoinRoot W') := pbB.basis.reindex eIdx
  let g : AdjoinRoot W →+* AdjoinRoot W' := AdjoinRoot.map f W W' (dvd_refl _)
  have hg_alg : ∀ a : A, g (algebraMap A (AdjoinRoot W) a) = algebraMap B (AdjoinRoot W') (f a) := by
    intro a
    simp [g, AdjoinRoot.algebraMap_eq]
  have hg_of : ∀ a : A, g (AdjoinRoot.of W a) = AdjoinRoot.of W' (f a) := fun a => by
    simp [g]
  have hg_mk : ∀ Q : A[X], g (AdjoinRoot.mk W Q) = AdjoinRoot.mk W' (Q.map f) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        map_mul, map_pow, hg_of, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      simp [g]
  refine map_trace_of_basis f g.toAddMonoidHom bA bB ?_ ?_
    (Algebra.lmul A (AdjoinRoot W) (AdjoinRoot.mk W P))
    (Algebra.lmul B (AdjoinRoot W') (AdjoinRoot.mk W' (P.map f))) ?_
  · intro a m
    rw [Algebra.smul_def, Algebra.smul_def]
    change g (algebraMap A (AdjoinRoot W) a * m) = algebraMap B (AdjoinRoot W') (f a) * g m
    rw [map_mul, hg_alg]
  · intro i
    simp only [bA, bB, Module.Basis.reindex_apply, eIdx, finCongr_symm, finCongr_apply,
      PowerBasis.coe_basis, Fin.val_cast]
    change g (AdjoinRoot.root W ^ (i : ℕ)) = AdjoinRoot.root W' ^ (i : ℕ)
    rw [map_pow]
    simp [g]
  · intro m
    change g (AdjoinRoot.mk W P * m) = AdjoinRoot.mk W' (P.map f) * g m
    rw [map_mul, hg_mk]

private theorem trace_adjoinRoot_of_mul_X_sub_C {R : Type*} [CommRing R] [Nontrivial R]
    {W' : R[X]} (hW' : W'.Monic) (θ : R) (P : R[X]) :
    Algebra.trace R (AdjoinRoot ((Polynomial.X - Polynomial.C θ) * W'))
        (AdjoinRoot.mk ((Polynomial.X - Polynomial.C θ) * W') P)
      = Algebra.trace R (AdjoinRoot W') (AdjoinRoot.mk W' P) + P.eval θ := by
  set L : R[X] := Polynomial.X - Polynomial.C θ
  have hLm : L.Monic := Polynomial.monic_X_sub_C θ
  set W₁ : R[X] := L * W'
  have hW₁m : W₁.Monic := hLm.mul hW'
  let pb₁ := AdjoinRoot.powerBasis' hW₁m
  let pb' := AdjoinRoot.powerBasis' hW'
  have : Module.Finite R (AdjoinRoot W₁) := Module.Finite.of_basis pb₁.basis
  have : Module.Free R (AdjoinRoot W') := Module.Free.of_basis pb'.basis
  let i₀ : R[X] →ₗ[R] AdjoinRoot W₁ :=
    { toFun := fun Q => AdjoinRoot.mk W₁ (L * Q)
      map_add' := fun Q₁ Q₂ => by rw [mul_add, map_add]
      map_smul' := fun c Q => by
        change AdjoinRoot.mk W₁ (L * (c • Q)) = c • AdjoinRoot.mk W₁ (L * Q)
        rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq,
          AdjoinRoot.algebraMap_eq, mul_left_comm L (Polynomial.C c) Q, map_mul,
          AdjoinRoot.mk_C] }
  have hker_i₀ : (Ideal.span {W'}).restrictScalars R ≤ LinearMap.ker i₀ := by
    intro Q hQ
    change Q ∈ Ideal.span {W'} at hQ
    rw [Ideal.mem_span_singleton] at hQ
    obtain ⟨H, rfl⟩ := hQ
    change AdjoinRoot.mk W₁ (L * (W' * H)) = 0
    rw [← mul_assoc, show L * W' = W₁ from rfl, map_mul, AdjoinRoot.mk_self, zero_mul]
  let i : AdjoinRoot W' →ₗ[R] AdjoinRoot W₁ :=
    Submodule.liftQ ((Ideal.span {W'}).restrictScalars R) i₀ hker_i₀
  have hi_mk : ∀ Q : R[X], i (AdjoinRoot.mk W' Q) = AdjoinRoot.mk W₁ (L * Q) := fun _ => rfl
  have hroot₁ : Polynomial.eval₂ (Algebra.ofId R R).toRingHom θ W₁ = 0 := by
    simp [W₁, L]
  let πₐ : AdjoinRoot W₁ →ₐ[R] R := AdjoinRoot.liftAlgHom W₁ (Algebra.ofId R R) θ hroot₁
  have hπ_mk : ∀ Q : R[X], πₐ (AdjoinRoot.mk W₁ Q) = Q.eval θ := by
    intro Q
    simp [πₐ, AdjoinRoot.liftAlgHom_mk, Polynomial.eval₂_eq_eval_map]
  let π : AdjoinRoot W₁ →ₗ[R] R := πₐ.toLinearMap
  have hi_inj : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective q
    rw [hi_mk, AdjoinRoot.mk_eq_zero] at hq
    obtain ⟨H, hH⟩ := hq
    have hmul : L * Q = L * (W' * H) := by rw [← mul_assoc]; exact hH
    have hQ : Q = W' * H := monic_mul_left_cancel hLm hmul
    exact AdjoinRoot.mk_eq_zero.mpr ⟨H, hQ⟩
  have hπ_surj : Function.Surjective π := fun c =>
    ⟨algebraMap R (AdjoinRoot W₁) c, by
      change πₐ (AdjoinRoot.mk W₁ (Polynomial.C c)) = c
      rw [hπ_mk, Polynomial.eval_C]⟩
  have hex : Function.Exact i π := by
    intro x
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective x
    constructor
    · intro hx
      change πₐ (AdjoinRoot.mk W₁ Q) = 0 at hx
      rw [hπ_mk, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot] at hx
      obtain ⟨H, rfl⟩ := hx
      exact ⟨AdjoinRoot.mk W' H, rfl⟩
    · rintro ⟨q, hq⟩
      obtain ⟨H, rfl⟩ := AdjoinRoot.mk_surjective q
      rw [← hq, hi_mk]
      change πₐ (AdjoinRoot.mk W₁ (L * H)) = 0
      rw [hπ_mk, Polynomial.eval_mul]
      simp [L]
  have htr := trace_eq_add_of_exact hi_inj hπ_surj hex
    (f := Algebra.lmul R (AdjoinRoot W₁) (AdjoinRoot.mk W₁ P))
    (fN := Algebra.lmul R (AdjoinRoot W') (AdjoinRoot.mk W' P))
    (fQ := Algebra.lmul R R (P.eval θ)) ?_ ?_
  · have htrR : LinearMap.trace R R (Algebra.lmul R R (P.eval θ)) = P.eval θ := by
      change Algebra.trace R R (P.eval θ) = P.eval θ
      exact Algebra.trace_self_apply (P.eval θ)
    rw [← htrR]
    exact htr
  · refine LinearMap.ext fun q => ?_
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective q
    change AdjoinRoot.mk W₁ P * AdjoinRoot.mk W₁ (L * Q)
      = i (AdjoinRoot.mk W' P * AdjoinRoot.mk W' Q)
    rw [← map_mul, ← map_mul, hi_mk, mul_left_comm]
  · refine LinearMap.ext fun x => ?_
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective x
    change πₐ (AdjoinRoot.mk W₁ P * AdjoinRoot.mk W₁ Q)
      = P.eval θ * πₐ (AdjoinRoot.mk W₁ Q)
    rw [← map_mul, hπ_mk, hπ_mk, Polynomial.eval_mul]

private theorem eval₂_comp_apply {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (x : B) (P : A[X]) :
    g (P.eval₂ f x) = P.eval₂ (g.comp f) (g x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial k c => simp [Polynomial.eval₂_monomial]

private theorem exists_splitting_trace :
    ∀ (M : ℕ) {R : Type} [CommRing R] [Nontrivial R] (W : R[X]),
      W.Monic → W.natDegree = M →
      ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Nontrivial S)
        (ρ : S →ₗ[R] R) (α : Fin M → S),
        (∀ c : R, ρ (algebraMap R S c) = c) ∧
        W.map (algebraMap R S) = ∏ i : Fin M, (Polynomial.X - Polynomial.C (α i)) ∧
        ∀ P : R[X],
          algebraMap R S (Algebra.trace R (AdjoinRoot W) (AdjoinRoot.mk W P))
            = ∑ i : Fin M, P.eval₂ (algebraMap R S) (α i)
  | 0, R, _, _, W, hWm, hWd => by
    have hW1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hWm hWd
    refine ⟨R, inferInstance, inferInstance, inferInstance, LinearMap.id, Fin.elim0,
      fun _ => rfl, ?_, fun P => ?_⟩
    · simp [hW1]
    · have htop : Ideal.span ({W} : Set R[X]) = ⊤ := by rw [hW1]; exact Ideal.span_singleton_one
      have : Subsingleton (AdjoinRoot W) := Ideal.Quotient.subsingleton_iff.mpr htop
      let b0 : Module.Basis (Fin 0) R (AdjoinRoot W) := Module.Basis.empty (AdjoinRoot W)
      have htr0 : Algebra.trace R (AdjoinRoot W) (AdjoinRoot.mk W P) = 0 := by
        rw [Algebra.trace_eq_matrix_trace b0]
        simp [Matrix.trace]
      simp [htr0]
  | m + 1, R, _, _, W, hWm, hWd => by
    let R₁ : Type := AdjoinRoot W
    let pb := AdjoinRoot.powerBasis' hWm
    have hdim : 0 < pb.dim := by rw [AdjoinRoot.powerBasis'_dim hWm, hWd]; omega
    let coord₀ : R₁ →ₗ[R] R := pb.basis.coord ⟨0, hdim⟩
    have hcoord₀ : ∀ c : R, coord₀ (algebraMap R R₁ c) = c := by
      intro c
      have h1 : (algebraMap R R₁ c) = c • pb.basis ⟨0, hdim⟩ := by
        rw [PowerBasis.coe_basis]
        dsimp only
        rw [pow_zero, Algebra.smul_def, mul_one]
      rw [h1, map_smul, Module.Basis.coord_apply, pb.basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have : Nontrivial R₁ :=
      ⟨⟨1, 0, fun h10 => one_ne_zero (by
        have := congrArg coord₀ h10
        rw [← map_one (algebraMap R R₁), hcoord₀ 1, map_zero] at this
        exact this)⟩⟩
    set θ : R₁ := AdjoinRoot.root W
    set W₁ : R₁[X] := W.map (algebraMap R R₁)
    have hW₁m : W₁.Monic := hWm.map (algebraMap R R₁)
    have hW₁d : W₁.natDegree = m + 1 := (hWm.natDegree_map (algebraMap R R₁)).trans hWd
    have hroot : W₁.IsRoot θ := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact AdjoinRoot.eval₂_root W
    set W' : R₁[X] := W₁ /ₘ (Polynomial.X - Polynomial.C θ)
    have hfac : (Polynomial.X - Polynomial.C θ) * W' = W₁ :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
    have hLm : (Polynomial.X - Polynomial.C θ).Monic := Polynomial.monic_X_sub_C θ
    have hW'm : W'.Monic := by
      rw [Polynomial.Monic, ← Polynomial.leadingCoeff_monic_mul hLm, hfac]
      exact hW₁m.leadingCoeff
    have hW'd : W'.natDegree = m := by
      have hd := congrArg Polynomial.natDegree hfac
      rw [hLm.natDegree_mul hW'm, Polynomial.natDegree_X_sub_C, hW₁d] at hd
      omega
    obtain ⟨S, hSRing, hSAlg₁, hSNt, ρ₁, β, hρ₁, hW'_split, htr'⟩ :=
      exists_splitting_trace m W' hW'm hW'd
    letI : CommRing S := hSRing
    letI : Algebra R₁ S := hSAlg₁
    letI : Algebra R S := ((algebraMap R₁ S).comp (algebraMap R R₁)).toAlgebra
    have hcomp_alg : algebraMap R S = (algebraMap R₁ S).comp (algebraMap R R₁) := rfl
    let ρ : S →ₗ[R] R :=
      { toFun := fun s => coord₀ (ρ₁ s)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun c x => by
          have hsm₁ : c • x = (algebraMap R R₁ c) • x := by
            rw [Algebra.smul_def, Algebra.smul_def, hcomp_alg, RingHom.comp_apply]
          have hsm₂ : (algebraMap R R₁ c) • ρ₁ x = c • ρ₁ x := by
            rw [smul_eq_mul, Algebra.smul_def]
          rw [hsm₁, map_smul, hsm₂, map_smul]
          rfl }
    let α : Fin (m + 1) → S := Fin.cons (algebraMap R₁ S θ) β
    refine ⟨S, hSRing, _, hSNt, ρ, α, ?_, ?_, ?_⟩
    · intro c
      change coord₀ (ρ₁ (algebraMap R₁ S (algebraMap R R₁ c))) = c
      rw [hρ₁, hcoord₀]
    · have hmap_eq : W.map (algebraMap R S) = W₁.map (algebraMap R₁ S) := by
        rw [hcomp_alg, ← Polynomial.map_map]
      rw [hmap_eq, ← hfac, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, hW'_split, Fin.prod_univ_succ]
      simp [α]
    · intro P
      set P₁ : R₁[X] := P.map (algebraMap R R₁)
      have htr_step1 : Algebra.trace R₁ (AdjoinRoot W₁) (AdjoinRoot.mk W₁ P₁)
          = Algebra.trace R₁ (AdjoinRoot W') (AdjoinRoot.mk W' P₁) + P₁.eval θ := by
        rw [← hfac]
        exact trace_adjoinRoot_of_mul_X_sub_C hW'm θ P₁
      have htr_base : algebraMap R R₁ (Algebra.trace R (AdjoinRoot W) (AdjoinRoot.mk W P))
          = Algebra.trace R₁ (AdjoinRoot W₁) (AdjoinRoot.mk W₁ P₁) :=
        map_trace_adjoinRoot (algebraMap R R₁) hWm P
      change algebraMap R₁ S (algebraMap R R₁ (Algebra.trace R (AdjoinRoot W) (AdjoinRoot.mk W P)))
        = ∑ i : Fin (m + 1), P.eval₂ (algebraMap R S) (α i)
      rw [htr_base, htr_step1, map_add, htr' P₁, Fin.sum_univ_succ, add_comm]
      congr 1
      · simp only [α, Fin.cons_zero, P₁, Polynomial.eval_map, hcomp_alg]
        exact eval₂_comp_apply (algebraMap R R₁) (algebraMap R₁ S) θ P
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [α, P₁, hcomp_alg, Polynomial.eval₂_map]

/-! ## 2. Polynomial algebra for Lagrange–Bürmann over a ring with nilpotent ideal -/

private noncomputable def geomPoly {S : Type*} [CommRing S] (α : S) : ℕ → S[X]
  | 0 => 0
  | N + 1 => Polynomial.X ^ N + Polynomial.C α * geomPoly α N

private theorem X_sub_C_mul_geomPoly {S : Type*} [CommRing S] (α : S) :
    ∀ N : ℕ, (Polynomial.X - Polynomial.C α) * geomPoly α N
      = Polynomial.X ^ N - Polynomial.C (α ^ N)
  | 0 => by simp [geomPoly]
  | N + 1 => by
    unfold geomPoly
    have hC : Polynomial.C (α ^ (N + 1)) = Polynomial.C α * Polynomial.C (α ^ N) := by
      rw [pow_succ', map_mul]
    rw [mul_add, ← mul_assoc, mul_comm (Polynomial.X - Polynomial.C α) (Polynomial.C α),
      mul_assoc, X_sub_C_mul_geomPoly α N, pow_succ', hC]
    ring

private theorem coeff_geomPoly {S : Type*} [CommRing S] (α : S) :
    ∀ N j : ℕ, (geomPoly α N).coeff j = if j < N then α ^ (N - 1 - j) else 0
  | 0, j => by simp [geomPoly]
  | N + 1, j => by
    unfold geomPoly
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, coeff_geomPoly α N]
    rcases lt_trichotomy j N with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h => by omega, ite_eq_left_iff.mpr fun h => absurd hlt h,
        ite_eq_left_iff.mpr fun h => by omega, zero_add,
        show N + 1 - 1 - j = (N - 1 - j) + 1 by omega, pow_succ']
    · simp
    · rw [ite_eq_right_iff.mpr fun h => by omega, ite_eq_right_iff.mpr fun h => by omega,
        ite_eq_right_iff.mpr fun h => by omega, mul_zero, add_zero]

private theorem coeff_mul_X_geomPoly {S : Type*} [CommRing S] (α : S) {L : ℕ} (P : S[X])
    (hP0 : P.coeff 0 = 0) (hPL : P.natDegree < L) :
    (P * Polynomial.X * geomPoly α L).coeff L = P.eval α := by
  have hP_sum := P.as_sum_range_C_mul_X_pow
  conv_lhs => rw [mul_assoc, hP_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun m _ => by rw [mul_assoc]), Polynomial.eval_eq_sum_range]
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → S[X]),
      (∑ m ∈ s, f m).coeff L = ∑ m ∈ s, (f m).coeff L := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  rw [hcoeff_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hP0]
  · rw [Polynomial.coeff_C_mul, ← mul_assoc, ← pow_succ, Polynomial.coeff_X_pow_mul']
    have hm1_le : m + 1 ≤ L := by omega
    rw [ite_eq_left_iff.mpr fun h => absurd hm1_le h, coeff_geomPoly,
      ite_eq_left_iff.mpr fun h => by omega, show L - 1 - (L - (m + 1)) = m by omega]

private theorem coeff_eq_zero_of_gt {S : Type*} [CommRing S] {P Q : S[X]} {N₁ N₂ : ℕ}
    (hP : ∀ d > N₁, P.coeff d = 0) (hQ : ∀ d > N₂, Q.coeff d = 0) :
    ∀ d > N₁ + N₂, (P * Q).coeff d = 0 := by
  intro d hd
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases hi : N₁ < ij.1
  · rw [hP ij.1 hi, zero_mul]
  · rw [hQ ij.2 (by omega), mul_zero]

private theorem coeff_pow_eq_zero_of_gt {S : Type*} [CommRing S] {P : S[X]} {N : ℕ}
    (hP : ∀ d > N, P.coeff d = 0) :
    ∀ (m : ℕ), ∀ d > m * N, (P ^ m).coeff d = 0
  | 0, d, hd => by
    rw [pow_zero, ← Polynomial.C_1, Polynomial.coeff_C]
    exact ite_eq_right_iff.mpr fun h => by omega
  | m + 1, d, hd => by
    rw [pow_succ]
    exact coeff_eq_zero_of_gt (coeff_pow_eq_zero_of_gt hP m) hP d
      (by rw [Nat.succ_mul] at hd; exact hd)

private theorem coeff_phi_pow_eq_zero {S : Type*} [CommRing S] {a b : S[X]} {ε : S}
    {M₁ D_B n : ℕ} (hM₁ : M₁ ≤ D_B) (hε : ε ^ n = 0)
    (ha : ∀ d > M₁, a.coeff d = 0) (hb : ∀ d > D_B, b.coeff d = 0) (K : ℕ) :
    ∀ d > K * M₁ + n * D_B, ((a + Polynomial.C ε * b) ^ K).coeff d = 0 := by
  intro d hd
  rw [add_pow]
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → S[X]),
      (∑ j ∈ s, f j).coeff d = ∑ j ∈ s, (f j).coeff d := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Polynomial.coeff_add, ih, Finset.sum_insert hx]
  rw [hcoeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hjn : n ≤ K - j
  · have hεj : ε ^ (K - j) = 0 := by
      obtain ⟨t, ht⟩ : ∃ t, K - j = n + t := ⟨K - j - n, by omega⟩
      rw [ht, pow_add, hε, zero_mul]
    have hCb : (Polynomial.C ε * b) ^ (K - j) = 0 := by
      rw [mul_pow, ← Polynomial.C_pow, hεj, Polynomial.C_0, zero_mul]
    rw [hCb, mul_zero, zero_mul, Polynomial.coeff_zero]
  · have h1 := coeff_pow_eq_zero_of_gt ha j
    have hCb : ∀ t > D_B, (Polynomial.C ε * b).coeff t = 0 := by
      intro t ht; rw [Polynomial.coeff_C_mul, hb t ht, mul_zero]
    have h2 := coeff_pow_eq_zero_of_gt hCb (K - j)
    have hprod := coeff_eq_zero_of_gt h1 h2 d (by
      have hj_le : j ≤ K := by omega
      have hsub : j * M₁ + (K - j) * M₁ = K * M₁ := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hj_le]
      nlinarith)
    rw [← Polynomial.C_eq_natCast, mul_comm _ (Polynomial.C (K.choose j : S)),
      Polynomial.coeff_C_mul, hprod, mul_zero]

private theorem geom_sum_sub_pow {S : Type*} [CommRing S] (M : ℕ) (ϕ : S[X]) :
    ∀ K : ℕ, (Polynomial.X ^ M - ϕ) *
        (∑ j ∈ range K, Polynomial.X ^ ((K - 1 - j) * M) * ϕ ^ j)
      = Polynomial.X ^ (K * M) - ϕ ^ K
  | 0 => by simp
  | K + 1 => by
    have hsplit : (∑ j ∈ range (K + 1), Polynomial.X ^ ((K - j) * M) * ϕ ^ j)
        = Polynomial.X ^ M * (∑ j ∈ range K, Polynomial.X ^ ((K - 1 - j) * M) * ϕ ^ j) + ϕ ^ K := by
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.zero_mul, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp : M + (K - 1 - j) * M = (K - j) * M := by
        have h1 : 1 + (K - 1 - j) = K - j := by omega
        calc M + (K - 1 - j) * M = (1 + (K - 1 - j)) * M := by ring
          _ = (K - j) * M := by rw [h1]
      rw [← mul_assoc, ← pow_add, hexp]
    simp only [Nat.add_sub_cancel]
    rw [hsplit, mul_add, mul_left_comm, geom_sum_sub_pow M ϕ K, Nat.succ_mul, pow_add]
    ring

private theorem mul_inv_nilpotent {S : Type*} [CommRing S] (Z : S[X]) {n : ℕ} (hZ : Z ^ n = 0) :
    (1 + Z) * (∑ j ∈ range n, (-Z) ^ j) = 1 := by
  have hgeom : ∀ m : ℕ, (1 + Z) * (∑ j ∈ range m, (-Z) ^ j) = 1 - (-Z) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [hgeom n, neg_pow, hZ, mul_zero, sub_zero]

private theorem derivative_finset_prod {ι S : Type*} [DecidableEq ι] [CommRing S]
    (s : Finset ι) (f : ι → S[X]) :
    (∏ i ∈ s, f i).derivative = ∑ i ∈ s, (f i).derivative * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.erase_insert_of_ne (fun h : a = i => ha (h ▸ hi)),
      Finset.prod_insert (by rw [Finset.mem_erase]; exact fun h => ha h.2)]
    ring

private theorem coeff_divByMonic_X_sub_C_eq_zero {S : Type*} [CommRing S] [Nontrivial S]
    (E : S[X]) (α : S) {D : ℕ} (hE : ∀ d > D, E.coeff d = 0) :
    ∀ d > D, (E /ₘ (Polynomial.X - Polynomial.C α)).coeff d = 0 := by
  intro d hd
  have hle : (E /ₘ (Polynomial.X - Polynomial.C α)).degree ≤ E.degree :=
    Polynomial.degree_divByMonic_le E (Polynomial.X - Polynomial.C α)
  have hEd : E.natDegree ≤ D := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hE
  have hdegE : E.degree ≤ (D : WithBot ℕ) := Polynomial.degree_le_of_natDegree_le hEd
  exact Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_le_of_lt (le_trans hle hdegE) (WithBot.coe_lt_coe.mpr hd))

private theorem trace_eq_lb_sum_of_nilpotent {R : Type} [CommRing R] [Nontrivial R]
    {M n : ℕ} (hM : 1 ≤ M) {ε : R} (hε : ε ^ n = 0)
    {w v p : R[X]} (hwm : w.Monic) (hwd : w.natDegree = M) (hp0 : p.coeff 0 = 0) :
    let u : R[X] := 1 + Polynomial.C ε * v
    let ϕ : R[X] := Polynomial.X ^ M - u * w
    ∃ K : ℕ, Algebra.trace R (AdjoinRoot w) (AdjoinRoot.mk w p)
      = ∑ k ∈ Icc 1 K,
          (p * ϕ ^ (k - 1) * (Polynomial.C (M : R) * ϕ - Polynomial.X * ϕ.derivative)).coeff
            (k * M) := by
  intro u ϕ
  obtain ⟨S, hSRing, hSAlg, hSNt, ρ, α, hρ, hw_split, htr_split⟩ :=
    exists_splitting_trace M w hwm hwd
  letI : CommRing S := hSRing
  letI : Algebra R S := hSAlg
  letI : Nontrivial S := hSNt
  set fRS : R →+* S := algebraMap R S
  set εS : S := fRS ε
  have hεS : εS ^ n = 0 := by rw [← map_pow, hε, map_zero]
  set wS : S[X] := w.map fRS
  set vS : S[X] := v.map fRS
  set pS : S[X] := p.map fRS
  set uS : S[X] := u.map fRS
  set ϕS : S[X] := ϕ.map fRS
  have hpS0 : pS.coeff 0 = 0 := by simp [pS, hp0]
  have huS_eq : uS = 1 + Polynomial.C εS * vS := by
    simp [uS, u, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, εS, vS]
  have hϕS_eq : Polynomial.X ^ M - ϕS = uS * wS := by
    simp [ϕS, ϕ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      uS, wS]
  set Z : S[X] := Polynomial.C εS * vS
  have hZn : Z ^ n = 0 := by
    rw [mul_pow, ← Polynomial.C_pow, hεS, Polynomial.C_0, zero_mul]
  set uInv : S[X] := ∑ j ∈ range n, (-Z) ^ j
  have hu_inv : uS * uInv = 1 := by rw [huS_eq]; exact mul_inv_nilpotent Z hZn
  set aS : S[X] := Polynomial.X ^ M - wS
  set bS : S[X] := -(vS * wS)
  have hϕS_ab : ϕS = aS + Polynomial.C εS * bS := by
    have h1 : ϕS = Polynomial.X ^ M - uS * wS := by linear_combination -hϕS_eq
    rw [h1, huS_eq]
    simp only [aS, bS]
    ring
  have hwSm : wS.Monic := hwm.map fRS
  have hwSd : wS.natDegree = M := (hwm.natDegree_map fRS).trans hwd
  have haS_gt : ∀ d > M - 1, aS.coeff d = 0 := by
    intro d hd
    have hdM : M ≤ d := by omega
    simp only [aS, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hdM with rfl | hlt
    · have hwM : wS.coeff M = 1 := by rw [← hwSd, ← Polynomial.leadingCoeff, hwSm.leadingCoeff]
      simp [hwM]
    · rw [ite_eq_right_iff.mpr fun h => by omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  set D_B : ℕ := max (M - 1) bS.natDegree
  have hbS_gt : ∀ d > D_B, bS.coeff d = 0 := fun d hd =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hd)
  set L₁ : S[X] := pS * Polynomial.X * uS.derivative * uInv
  set K : ℕ := pS.natDegree + L₁.natDegree + n * D_B + 2
  refine ⟨K, ?_⟩
  set D_E : ℕ := K * (M - 1) + n * D_B
  set E : S[X] := ϕS ^ K
  have hE_gt : ∀ d > D_E, E.coeff d = 0 := by
    rw [show E = (aS + Polynomial.C εS * bS) ^ K by rw [← hϕS_ab]]
    exact coeff_phi_pow_eq_zero (le_max_left _ _) hεS haS_gt hbS_gt K
  have hKM_sub : K * M = D_E + pS.natDegree + L₁.natDegree + 2 := by
    have hM' : M = (M - 1) + 1 := by omega
    calc K * M = K * ((M - 1) + 1) := by rw [← hM']
      _ = K * (M - 1) + K := by ring
      _ = D_E + pS.natDegree + L₁.natDegree + 2 := by simp only [D_E, K]; omega
  set Q_K : S[X] := ∑ j ∈ range K, Polynomial.X ^ ((K - 1 - j) * M) * ϕS ^ j
  set H_K : S[X] := uS * Q_K
  have hgeom : (Polynomial.X ^ M - ϕS) * Q_K = Polynomial.X ^ (K * M) - E :=
    geom_sum_sub_pow M ϕS K
  have hwH : wS * H_K = Polynomial.X ^ (K * M) - E := by
    calc wS * H_K = (uS * wS) * Q_K := by simp only [H_K]; ring
      _ = (Polynomial.X ^ M - ϕS) * Q_K := by rw [← hϕS_eq]
      _ = Polynomial.X ^ (K * M) - E := hgeom
  -- Derivative identity: `M X ^ M - X ϕS' = X uS' wS + X uS wS'`.
  have hderiv_id : Polynomial.C (M : S) * Polynomial.X ^ M - Polynomial.X * ϕS.derivative
      = Polynomial.X * uS.derivative * wS + Polynomial.X * uS * wS.derivative := by
    have hd := congrArg Polynomial.derivative hϕS_eq
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_mul] at hd
    have hXM : Polynomial.X * (Polynomial.C (M : S) * Polynomial.X ^ (M - 1))
        = Polynomial.C (M : S) * Polynomial.X ^ M := by
      calc Polynomial.X * (Polynomial.C (M : S) * Polynomial.X ^ (M - 1))
          = Polynomial.C (M : S) * (Polynomial.X ^ (M - 1) * Polynomial.X) := by ring
        _ = Polynomial.C (M : S) * Polynomial.X ^ M := by
            rw [← pow_succ, Nat.sub_add_cancel hM]
    linear_combination Polynomial.X * hd - hXM
  -- Compare `.coeff (K * M)` of `pS * (M X^M - X ϕS') * Q_K` in two ways.
  set LHS_pol : S[X] :=
    pS * (Polynomial.C (M : S) * Polynomial.X ^ M - Polynomial.X * ϕS.derivative) * Q_K
  -- First evaluation (RHS: sum of LB coefficients):
  have hrhs_eq : LHS_pol.coeff (K * M) = fRS (∑ k ∈ Icc 1 K,
      (p * ϕ ^ (k - 1) * (Polynomial.C (M : R) * ϕ - Polynomial.X * ϕ.derivative)).coeff
        (k * M)) := by
    set Δϕ : S[X] := Polynomial.C (M : S) * ϕS - Polynomial.X * ϕS.derivative
    have hsplit : LHS_pol = pS * Polynomial.C (M : S) * Polynomial.X ^ (K * M)
        - pS * Polynomial.C (M : S) * E
        + ∑ j ∈ range K, pS * Polynomial.X ^ ((K - 1 - j) * M) * ϕS ^ j * Δϕ := by
      have h1 : LHS_pol = pS * Polynomial.C (M : S) * ((Polynomial.X ^ M - ϕS) * Q_K)
          + pS * Δϕ * Q_K := by
        simp only [LHS_pol, Δϕ]
        ring
      rw [h1, hgeom, mul_sub]
      congr 1
      simp only [Q_K, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have ht1 : (pS * Polynomial.C (M : S) * Polynomial.X ^ (K * M)).coeff (K * M) = 0 := by
      rw [Polynomial.coeff_mul_X_pow', ite_eq_left_iff.mpr fun h => absurd le_rfl h,
        Nat.sub_self, Polynomial.coeff_mul_C, hpS0, zero_mul]
    have ht2 : (pS * Polynomial.C (M : S) * E).coeff (K * M) = 0 := by
      have hpM_gt : ∀ d > pS.natDegree, (pS * Polynomial.C (M : S)).coeff d = 0 := fun d hd => by
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_mul]
      exact coeff_eq_zero_of_gt hpM_gt hE_gt (K * M) (by omega)
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_sub, ht1, ht2, sub_zero, zero_add]
    have hcoeff_sum : ∀ (s : Finset ℕ) (g : ℕ → S[X]),
        (∑ j ∈ s, g j).coeff (K * M) = ∑ j ∈ s, (g j).coeff (K * M) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [Finset.sum_insert hx, Polynomial.coeff_add, ih, Finset.sum_insert hx]
    rw [hcoeff_sum, map_sum]
    have hbij : (∑ j ∈ range K,
          (pS * Polynomial.X ^ ((K - 1 - j) * M) * ϕS ^ j * Δϕ).coeff (K * M))
        = ∑ k ∈ Icc 1 K, (pS * ϕS ^ (k - 1) * Δϕ).coeff (k * M) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ _ j₂ _ h; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Nat.add_sub_cancel]
        have hcomm : pS * Polynomial.X ^ ((K - 1 - j) * M) * ϕS ^ j * Δϕ
            = Polynomial.X ^ ((K - 1 - j) * M) * (pS * ϕS ^ j * Δϕ) := by ring
        have hle : (K - 1 - j) * M ≤ K * M := Nat.mul_le_mul_right M (by omega)
        have hsub : K * M - (K - 1 - j) * M = (j + 1) * M := by
          have hK1 : K = (K - 1 - j) + (j + 1) := by omega
          calc K * M - (K - 1 - j) * M
              = ((K - 1 - j) + (j + 1)) * M - (K - 1 - j) * M := by rw [← hK1]
            _ = (K - 1 - j) * M + (j + 1) * M - (K - 1 - j) * M := by rw [Nat.add_mul]
            _ = (j + 1) * M := Nat.add_sub_cancel_left _ _
        rw [hcomm, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h => absurd hle h, hsub]
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmap_pol : (p * ϕ ^ (k - 1)
          * (Polynomial.C (M : R) * ϕ - Polynomial.X * ϕ.derivative)).map fRS
        = pS * ϕS ^ (k - 1) * Δϕ := by
      simp [pS, ϕS, Δϕ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.derivative_map]
    rw [← Polynomial.coeff_map, hmap_pol]
  -- Second evaluation (LHS: trace via splitting of `wS`):
  have hlhs_eq : LHS_pol.coeff (K * M)
      = fRS (Algebra.trace R (AdjoinRoot w) (AdjoinRoot.mk w p)) := by
    have hsplitL : LHS_pol = (L₁ * Polynomial.X ^ (K * M) - L₁ * E)
        + pS * Polynomial.X * wS.derivative * H_K := by
      have hwQ : wS * Q_K = uInv * (Polynomial.X ^ (K * M) - E) := by
        calc wS * Q_K = (uS * uInv) * wS * Q_K := by rw [hu_inv, one_mul]
          _ = uInv * (wS * (uS * Q_K)) := by ring
          _ = uInv * (Polynomial.X ^ (K * M) - E) := by rw [hwH]
      dsimp only [LHS_pol, L₁, H_K]
      rw [hderiv_id]
      linear_combination (pS * Polynomial.X * uS.derivative) * hwQ
    have hL₁_1 : (L₁ * Polynomial.X ^ (K * M)).coeff (K * M) = 0 := by
      rw [Polynomial.coeff_mul_X_pow', ite_eq_left_iff.mpr fun h => absurd le_rfl h, Nat.sub_self]
      have hL₁0 : L₁ = Polynomial.X * (pS * uS.derivative * uInv) := by simp only [L₁]; ring
      rw [hL₁0, Polynomial.coeff_X_mul_zero]
    have hL₁_2 : (L₁ * E).coeff (K * M) = 0 := by
      have hL₁_gt : ∀ d > L₁.natDegree, L₁.coeff d = 0 := fun d hd =>
        Polynomial.coeff_eq_zero_of_natDegree_lt hd
      exact coeff_eq_zero_of_gt hL₁_gt hE_gt (K * M) (by omega)
    rw [hsplitL, Polynomial.coeff_add, Polynomial.coeff_sub, hL₁_1, hL₁_2, sub_zero, zero_add]
    have hwS_deriv : wS.derivative = ∑ i : Fin M,
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j)) := by
      rw [hw_split, derivative_finset_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd1 : (Polynomial.X - Polynomial.C (α i)).derivative = 1 := by simp
      rw [hd1, one_mul]
    rw [hwS_deriv, Finset.mul_sum, Finset.sum_mul]
    have hcoeff_sum : ∀ (f : Fin M → S[X]),
        (∑ i : Fin M, f i).coeff (K * M) = ∑ i : Fin M, (f i).coeff (K * M) := by
      intro f
      simp
    rw [hcoeff_sum, htr_split p]
    refine Finset.sum_congr rfl fun i _ => ?_
    set w_i : S[X] := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))
    have hfac_i : (Polynomial.X - Polynomial.C (α i)) * w_i = wS := by
      rw [hw_split]
      exact Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (α j))
        (Finset.mem_univ i)
    have hmul_i : (Polynomial.X - Polynomial.C (α i)) * (w_i * H_K)
        = Polynomial.X ^ (K * M) - E := by
      rw [← mul_assoc, hfac_i, hwH]
    have heval_i : E.eval (α i) = (α i) ^ (K * M) := by
      have hev := congrArg (Polynomial.eval (α i)) hmul_i
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, sub_self, zero_mul] at hev
      exact (sub_eq_zero.mp hev.symm).symm
    have hE_div : (Polynomial.X - Polynomial.C (α i)) * (E /ₘ (Polynomial.X - Polynomial.C (α i)))
        = E - Polynomial.C ((α i) ^ (K * M)) := by
      rw [Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic,
        Polynomial.modByMonic_X_sub_C_eq_C_eval, heval_i]
    have hwH_i : w_i * H_K = geomPoly (α i) (K * M) - E /ₘ (Polynomial.X - Polynomial.C (α i)) := by
      refine monic_mul_left_cancel (Polynomial.monic_X_sub_C (α i)) ?_
      rw [hmul_i, mul_sub, X_sub_C_mul_geomPoly, hE_div]
      ring
    rw [mul_assoc (pS * Polynomial.X) w_i H_K, hwH_i, mul_sub, Polynomial.coeff_sub]
    have hrem0 : (pS * Polynomial.X * (E /ₘ (Polynomial.X - Polynomial.C (α i)))).coeff (K * M)
        = 0 := by
      have hpX_gt : ∀ d > pS.natDegree + 1, (pS * Polynomial.X).coeff d = 0 := by
        intro d hd
        rcases d with _ | d'
        · omega
        · rw [Polynomial.coeff_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact coeff_eq_zero_of_gt hpX_gt
        (coeff_divByMonic_X_sub_C_eq_zero E (α i) hE_gt) (K * M) (by omega)
    rw [hrem0, sub_zero, coeff_mul_X_geomPoly (α i) pS hpS0 (by omega)]
    simp [pS, Polynomial.eval_map]
  have heqS : fRS (Algebra.trace R (AdjoinRoot w) (AdjoinRoot.mk w p))
      = fRS (∑ k ∈ Icc 1 K,
          (p * ϕ ^ (k - 1) * (Polynomial.C (M : R) * ϕ - Polynomial.X * ϕ.derivative)).coeff
            (k * M)) := hlhs_eq.symm.trans hrhs_eq
  have hρ_eq := congrArg ρ heqS
  rwa [hρ, hρ] at hρ_eq

/-! ## 3. Proof of `LagrangeBurmannMod` -/

private theorem dv_mul_left_any {r : ℕ} [Fact r.Prime] {n : ℕ} (P : PowerSeries ℤ_[r])
    {Q : PowerSeries ℤ_[r]} (hQ : LogSeries.Dv r n Q) : LogSeries.Dv r n (P * Q) := by
  simpa using LogSeries.dv_mul (LogSeries.dv_zero P) hQ

private theorem dv_mul_right_any {r : ℕ} [Fact r.Prime] {n : ℕ} {P : PowerSeries ℤ_[r]}
    (hP : LogSeries.Dv r n P) (Q : PowerSeries ℤ_[r]) : LogSeries.Dv r n (P * Q) := by
  simpa using LogSeries.dv_mul hP (LogSeries.dv_zero Q)

private theorem dv_pow_sub_pow {r : ℕ} [Fact r.Prime] {n : ℕ} {P Q : PowerSeries ℤ_[r]}
    (h : LogSeries.Dv r n (P - Q)) : ∀ m : ℕ, LogSeries.Dv r n (P ^ m - Q ^ m)
  | 0 => fun k => by simp
  | m + 1 => fun k => by
    have hsplit : P ^ (m + 1) - Q ^ (m + 1) = (P ^ m - Q ^ m) * P + Q ^ m * (P - Q) := by ring
    rw [hsplit, map_add]
    exact dvd_add (dv_mul_right_any (dv_pow_sub_pow h m) P k) (dv_mul_left_any (Q ^ m) h k)

private theorem dv_lbCoeff_congr {r : ℕ} [Fact r.Prime] (M k n : ℕ)
    {F₁ F₂ Ψ₁ Ψ₂ : PowerSeries ℤ_[r]}
    (hF : LogSeries.Dv r n (F₁ - F₂)) (hΨ : LogSeries.Dv r n (Ψ₁ - Ψ₂)) :
    (r : ℤ_[r]) ^ n ∣ lbCoeff M k F₁ Ψ₁ - lbCoeff M k F₂ Ψ₂ := by
  unfold lbCoeff
  rw [← map_sub]
  set L₁ : PowerSeries ℤ_[r] := (M : PowerSeries ℤ_[r]) * Ψ₁ - PowerSeries.X * PowerSeries.derivative Ψ₁
  set L₂ : PowerSeries ℤ_[r] := (M : PowerSeries ℤ_[r]) * Ψ₂ - PowerSeries.X * PowerSeries.derivative Ψ₂
  have hL : LogSeries.Dv r n (L₁ - L₂) := by
    intro d
    have h1 : L₁ - L₂ = PowerSeries.C (M : ℤ_[r]) * (Ψ₁ - Ψ₂)
        - PowerSeries.X * PowerSeries.derivative (Ψ₁ - Ψ₂) := by
      simp only [L₁, L₂, map_sub, map_natCast]
      ring
    rw [h1, map_sub, PowerSeries.coeff_C_mul]
    refine dvd_sub ((hΨ d).mul_left _) ?_
    rcases d with _ | d'
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      exact (hΨ (d' + 1)).mul_right _
  have htot : F₁ * Ψ₁ ^ (k - 1) * L₁ - F₂ * Ψ₂ ^ (k - 1) * L₂
      = (F₁ - F₂) * (Ψ₁ ^ (k - 1) * L₁)
        + F₂ * (Ψ₁ ^ (k - 1) - Ψ₂ ^ (k - 1)) * L₁
        + F₂ * Ψ₂ ^ (k - 1) * (L₁ - L₂) := by ring
  rw [htot, map_add, map_add]
  exact dvd_add
    (dvd_add (dv_mul_right_any hF _ (k * M))
      (dv_mul_right_any (dv_mul_left_any F₂ (dv_pow_sub_pow hΨ (k - 1))) L₁ (k * M)))
    (dv_mul_left_any (F₂ * Ψ₂ ^ (k - 1)) hL (k * M))

private theorem lbCoeff_scale {r : ℕ} [Fact r.Prime] (M : ℕ) {k : ℕ} (hk : 1 ≤ k) (c' : ℤ_[r])
    (F Ψ : PowerSeries ℤ_[r]) :
    c' ^ k * lbCoeff M k F Ψ = lbCoeff M k F (PowerSeries.C c' * Ψ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold lbCoeff
  rw [Nat.add_sub_cancel]
  have hderiv : PowerSeries.derivative (PowerSeries.C c' * Ψ)
      = PowerSeries.C c' * PowerSeries.derivative Ψ := by
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
  have hpow : (PowerSeries.C c' * Ψ) ^ m = PowerSeries.C (c' ^ m) * Ψ ^ m := by
    rw [mul_pow, ← map_pow]
  have hprod : F * (PowerSeries.C c' * Ψ) ^ m
        * ((M : PowerSeries ℤ_[r]) * (PowerSeries.C c' * Ψ)
          - PowerSeries.X * PowerSeries.derivative (PowerSeries.C c' * Ψ))
      = PowerSeries.C (c' ^ (m + 1))
        * (F * Ψ ^ m
          * ((M : PowerSeries ℤ_[r]) * Ψ - PowerSeries.X * PowerSeries.derivative Ψ)) := by
    have hc : PowerSeries.C (c' ^ (m + 1)) = PowerSeries.C (c' ^ m) * PowerSeries.C c' := by
      rw [pow_succ, map_mul]
    rw [hpow, hderiv, hc]
    ring
  rw [hprod, PowerSeries.coeff_C_mul]

private theorem lbCoeff_coe_pol {r : ℕ} [Fact r.Prime] (M k : ℕ) (P Φ : ℤ_[r][X]) :
    lbCoeff M k (P : PowerSeries ℤ_[r]) (Φ : PowerSeries ℤ_[r])
      = (P * Φ ^ (k - 1) * (Polynomial.C (M : ℤ_[r]) * Φ - Polynomial.X * Φ.derivative)).coeff
          (k * M) := by
  unfold lbCoeff
  have hder : PowerSeries.derivative (Φ : PowerSeries ℤ_[r])
      = ((Φ.derivative : ℤ_[r][X]) : PowerSeries ℤ_[r]) := by
    ext d
    simp [Polynomial.coeff_coe, Polynomial.coeff_derivative, PowerSeries.coeff_derivative]
  have hM_coe : ((Polynomial.C (M : ℤ_[r]) : ℤ_[r][X]) : PowerSeries ℤ_[r])
      = (M : PowerSeries ℤ_[r]) := by
    rw [Polynomial.coe_C, map_natCast]
  have hcoe : (P : PowerSeries ℤ_[r]) * (Φ : PowerSeries ℤ_[r]) ^ (k - 1)
        * ((M : PowerSeries ℤ_[r]) * (Φ : PowerSeries ℤ_[r])
          - PowerSeries.X * PowerSeries.derivative (Φ : PowerSeries ℤ_[r]))
      = ((P * Φ ^ (k - 1) * (Polynomial.C (M : ℤ_[r]) * Φ - Polynomial.X * Φ.derivative) :
          ℤ_[r][X]) : PowerSeries ℤ_[r]) := by
    rw [hder, ← hM_coe]
    push_cast
    rfl
  rw [hcoe, Polynomial.coeff_coe]

end LogCH2

/-- **Smaller statement 2 (`LagrangeBurmannMod`), proved unconditionally for every prime `r`.** -/
theorem lagrangeBurmannMod_proved (r : ℕ) [Fact r.Prime] : LagrangeBurmannMod r := by
  intro M n hM c' F Ψ hF0 hFr hΨr hΨdeg P U W hFP ⟨hWm, hWd, ⟨V, hUV⟩, hUW⟩
  rcases n with _ | n'
  · refine ⟨0, ?_⟩
    rw [pow_zero]
    exact one_dvd _
  · set n := n' + 1
    have hp : r.Prime := Fact.out
    have h1lt : 1 < r ^ n := Nat.one_lt_pow (Nat.succ_ne_zero n') hp.one_lt
    have : Fact (1 < r ^ n) := ⟨h1lt⟩
    set R := ZMod (r ^ n)
    set π : ℤ_[r] →+* R := PadicInt.toZModPow n
    set P₀ : ℤ_[r][X] := P - Polynomial.C (P.coeff 0)
    set Φ : ℤ_[r][X] := Polynomial.X ^ M - U * W
    have hP₀_0 : P₀.coeff 0 = 0 := by simp [P₀]
    have hP0_dvd : (r : ℤ_[r]) ^ n ∣ P.coeff 0 := by
      have h0 := hFP 0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hF0, zero_sub, dvd_neg] at h0
      exact h0
    have hFP₀ : LogSeries.Dv r n (F - (P₀ : PowerSeries ℤ_[r])) := by
      intro k
      rw [map_sub, Polynomial.coeff_coe]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, hF0, hP₀_0, sub_self]
        exact dvd_zero _
      · simp only [P₀, Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero hk0, sub_zero]
        exact hFP k
    have hΨΦ : LogSeries.Dv r n (PowerSeries.C c' * Ψ - (Φ : PowerSeries ℤ_[r])) := by
      intro k
      rw [map_sub, Polynomial.coeff_coe]
      have hk := (hUW k).neg_right
      convert hk using 1
      simp only [Φ, map_sub, PowerSeries.coeff_X_pow, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      ring
    set ε : R := (r : R)
    have hε : ε ^ n = 0 := by
      simp only [ε]
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hwRm : (W.map π).Monic := hWm.map π
    have hwRd : (W.map π).natDegree = M := (hWm.natDegree_map π).trans hWd
    have hpR0 : (P₀.map π).coeff 0 = 0 := by simp [hP₀_0]
    obtain ⟨K, hK_eq⟩ := LogCH2.trace_eq_lb_sum_of_nilpotent hM hε hwRm hwRd
      (v := V.map π) hpR0
    refine ⟨K, ?_⟩
    have htr_diff : (r : ℤ_[r]) ^ n ∣
        Algebra.trace ℤ_[r] (AdjoinRoot W) (AdjoinRoot.mk W P)
          - Algebra.trace ℤ_[r] (AdjoinRoot W) (AdjoinRoot.mk W P₀) := by
      have hmk : AdjoinRoot.mk W P - AdjoinRoot.mk W P₀
          = algebraMap ℤ_[r] (AdjoinRoot W) (P.coeff 0) := by
        rw [← map_sub, show P - P₀ = Polynomial.C (P.coeff 0) by simp [P₀]]
        rfl
      rw [← map_sub, hmk,
        Algebra.trace_algebraMap_of_basis (AdjoinRoot.powerBasis' hWm).basis, nsmul_eq_mul]
      exact hP0_dvd.mul_left _
    have hsum_diff : (r : ℤ_[r]) ^ n ∣
        (∑ k ∈ Icc 1 K, c' ^ k * lbCoeff M k F Ψ)
          - (∑ k ∈ Icc 1 K, lbCoeff M k (P₀ : PowerSeries ℤ_[r]) (Φ : PowerSeries ℤ_[r])) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [LogCH2.lbCoeff_scale M hk.1 c' F Ψ]
      exact LogCH2.dv_lbCoeff_congr M k n hFP₀ hΨΦ
    have hcore : (r : ℤ_[r]) ^ n ∣
        Algebra.trace ℤ_[r] (AdjoinRoot W) (AdjoinRoot.mk W P₀)
          - ∑ k ∈ Icc 1 K, lbCoeff M k (P₀ : PowerSeries ℤ_[r]) (Φ : PowerSeries ℤ_[r]) := by
      rw [LogCH2.padic_pow_dvd_iff_toZModPow, map_sub, sub_eq_zero]
      change π (Algebra.trace ℤ_[r] (AdjoinRoot W) (AdjoinRoot.mk W P₀))
        = π (∑ k ∈ Icc 1 K, lbCoeff M k (P₀ : PowerSeries ℤ_[r]) (Φ : PowerSeries ℤ_[r]))
      rw [LogCH2.map_trace_adjoinRoot π hWm P₀, map_sum]
      have hϕ_map : Polynomial.X ^ M - (1 + Polynomial.C ε * V.map π) * W.map π = Φ.map π := by
        simp [Φ, hUV, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_mul, Polynomial.map_add, ε, π]
      rw [hϕ_map] at hK_eq
      rw [hK_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LogCH2.lbCoeff_coe_pol, ← Polynomial.coeff_map]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.derivative_map]
    have htot := dvd_sub (dvd_add htr_diff hcore) hsum_diff
    convert htot using 1
    ring

/-! ## 4. Helpers for `TubeWeierstrassMod` -/

namespace LogCH2

open GenFermat.OddHyperelliptic

private theorem norm_poly_validLift {r : ℕ} [Fact r.Prime] [Fact (Odd r)] (h7 : 7 ≤ r) (A : ℤ)
    {φ : OInt r A} (hφ : IsTubeIdeal r A (Ideal.span {φ}))
    (hnt : Nontrivial (OInt r A ⧸ Ideal.span {φ}))
    {p q : ℤ_[r][X]} (hrep : φ = AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A) :
    let Nφ : ℤ_[r][X] := p ^ 2 - q ^ 2 * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r]))
    Nφ ≠ 0 ∧ 1 ≤ Nφ.natDegree ∧ ValidLift Nφ.natDegree p q := by
  intro Nφ
  have hu_cusp : IsUnit (p.eval (-(A : ℤ_[r]))) :=
    LogCH.isUnit_eval_neg_of_isTubeIdeal A hφ hrep
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, Polynomial.eval_zero] at hu_cusp
    exact not_isUnit_zero hu_cusp
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  have hp2_deg : (p ^ 2).natDegree = 2 * p.natDegree := Polynomial.natDegree_pow p 2
  have hnv : Nφ ≠ 0 ∧ ValidLift Nφ.natDegree p q := by
    rcases eq_or_ne q 0 with rfl | hq_ne
    · have hN : Nφ = p ^ 2 := by simp [Nφ]
      rw [hN]
      exact ⟨hp2_ne, hp2_deg ▸ le_rfl, Or.inl rfl⟩
    · set f₀ : ℤ_[r][X] := Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])
      have hf₀_monic : f₀.Monic := Polynomial.monic_X_pow_add_C (A : ℤ_[r]) (by omega)
      have hf₀_deg : f₀.natDegree = r := Polynomial.natDegree_X_pow_add_C
      have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
      have hqf_ne : q ^ 2 * f₀ ≠ 0 := mul_ne_zero hq2_ne hf₀_monic.ne_zero
      have hqf_deg : (q ^ 2 * f₀).natDegree = 2 * q.natDegree + r := by
        rw [Polynomial.natDegree_mul hq2_ne hf₀_monic.ne_zero, Polynomial.natDegree_pow, hf₀_deg]
      have hne_deg : 2 * p.natDegree ≠ 2 * q.natDegree + r := by
        obtain ⟨g, hg⟩ := (Fact.out : Odd r)
        omega
      rcases lt_or_gt_of_ne hne_deg with hlt | hgt
      · have hdeg : Nφ.natDegree = 2 * q.natDegree + r := by
          have hN_eq : Nφ = p ^ 2 + -(q ^ 2 * f₀) := by simp [Nφ, f₀, sub_eq_add_neg]
          rw [hN_eq, Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_neg,
            hqf_deg]
          rw [Polynomial.natDegree_neg, hp2_deg, hqf_deg]
          exact hlt
        refine ⟨fun h0 => ?_, by omega, Or.inr (by omega)⟩
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega
      · have hdeg : Nφ.natDegree = 2 * p.natDegree := by
          have hN_eq : Nφ = p ^ 2 - q ^ 2 * f₀ := rfl
          rw [hN_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt, hp2_deg]
          rw [hp2_deg, hqf_deg]
          exact hgt
        refine ⟨fun h0 => ?_, by omega, Or.inr (by omega)⟩
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega
  refine ⟨hnv.1, ?_, hnv.2⟩
  by_contra hlt1
  have hM0 : Nφ.natDegree = 0 := by omega
  have hv0 : ValidLift 0 p q := hM0 ▸ hnv.2
  have hp_deg0 : p.natDegree = 0 := by have := hv0.1; omega
  have hq0 : q = 0 := by
    rcases hv0.2 with h0 | hq_le
    · exact h0
    · omega
  let c₀ := p.coeff 0
  have hpC : p = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hp_deg0
  have hev : p.eval (-(A : ℤ_[r])) = c₀ := by
    rw [hpC, Polynomial.eval_C]
  have hu_c0 : IsUnit c₀ := hev ▸ hu_cusp
  have hφ_eq : φ = algebraMap ℤ_[r] (OInt r A) c₀ := by
    rw [hrep, hpC, hq0, map_zero (AdjoinRoot.of _), zero_mul, add_zero, AdjoinRoot.algebraMap_eq',
      RingHom.comp_apply, Polynomial.algebraMap_eq]
  have hu_φ : IsUnit φ := by
    rw [hφ_eq]
    exact hu_c0.map (algebraMap ℤ_[r] (OInt r A))
  have htop : Ideal.span ({φ} : Set (OInt r A)) = ⊤ := Ideal.span_singleton_eq_top.mpr hu_φ
  exact (not_subsingleton_iff_nontrivial.mpr hnt) (Ideal.Quotient.subsingleton_iff.mpr htop)

private noncomputable def polyLiftPol (r : ℕ) [Fact r.Prime] (A : ℤ) (K : ℕ)
    (f : ℤ_[r][X]) : ℤ_[r][X] :=
  f.sum fun i c => Polynomial.C c * Polynomial.X ^ (K - 2 * i)
    * (1 - Polynomial.C (A : ℤ_[r]) * Polynomial.X ^ 2) ^ i

private theorem coe_polyLiftPol {r : ℕ} [Fact r.Prime] (A : ℤ) (K : ℕ) (f : ℤ_[r][X]) :
    ((polyLiftPol r A K f : ℤ_[r][X]) : PowerSeries ℤ_[r]) = polyLift r A K f := by
  unfold polyLiftPol polyLift
  rw [Polynomial.sum_def, Polynomial.sum_def]
  change (Polynomial.coeToPowerSeries.ringHom (R := ℤ_[r]))
      (∑ i ∈ f.support, Polynomial.C (f.coeff i) * Polynomial.X ^ (K - 2 * i)
        * (1 - Polynomial.C (A : ℤ_[r]) * Polynomial.X ^ 2) ^ i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X,
    LogSeries.intCast_eq_C]

private theorem aeval_polyLiftPol {r : ℕ} [Fact r.Prime] (A : ℤ) {K : ℕ} {f : ℤ_[r][X]}
    (hf : 2 * f.natDegree ≤ K) {B : Type*} [CommRing B] [Algebra ℤ_[r] B]
    {w xB : B} (hw : w ^ 2 * (xB + (A : B)) = 1) :
    Polynomial.aeval w (polyLiftPol r A K f) = w ^ K * Polynomial.aeval xB f := by
  have h1Aw : 1 - (A : B) * w ^ 2 = w ^ 2 * xB := by linear_combination -hw
  unfold polyLiftPol
  rw [Polynomial.sum_def, map_sum]
  conv_rhs => rw [f.as_sum_support_C_mul_X_pow, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ f.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have hexp : (K - 2 * i) + 2 * i = K := by omega
  simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
  have hCA : (algebraMap ℤ_[r] B) (A : ℤ_[r]) = (A : B) := map_intCast (algebraMap ℤ_[r] B) A
  rw [hCA, h1Aw, mul_pow, ← pow_mul]
  calc (algebraMap ℤ_[r] B) (f.coeff i) * w ^ (K - 2 * i) * (w ^ (2 * i) * xB ^ i)
      = (algebraMap ℤ_[r] B) (f.coeff i) * (w ^ (K - 2 * i) * w ^ (2 * i)) * xB ^ i := by ring
    _ = (algebraMap ℤ_[r] B) (f.coeff i) * w ^ K * xB ^ i := by rw [← pow_add, hexp]
    _ = w ^ K * ((algebraMap ℤ_[r] B) (f.coeff i) * xB ^ i) := by ring

private theorem aeval_x_algHom {r : ℕ} [Fact r.Prime] (A : ℤ)
    {B : Type*} [CommRing B] [Algebra ℤ_[r] B] (e : OInt r A →ₐ[ℤ_[r]] B) (f : ℤ_[r][X]) :
    Polynomial.aeval (e (OInt.x r A)) f = e (AdjoinRoot.of _ f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (Polynomial.aeval _), map_add (AdjoinRoot.of _), map_add e, hp, hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (Polynomial.aeval _),
      map_pow (Polynomial.aeval _), Polynomial.aeval_C, Polynomial.aeval_X,
      map_mul (AdjoinRoot.of _), map_pow (AdjoinRoot.of _), map_mul e, map_pow e]
    congr 1
    have hof : AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C
        (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])) : (ℤ_[r][X])[X]) (Polynomial.C c)
        = algebraMap ℤ_[r] (OInt r A) c := by
      rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]
    rw [hof, AlgHom.commutes]

private theorem aeval_trunc_eq_sum {r : ℕ} [Fact r.Prime] {B : Type*} [CommRing B]
    [Algebra ℤ_[r] B] (F : PowerSeries ℤ_[r]) (w : B) (N' : ℕ) :
    Polynomial.aeval w (PowerSeries.trunc N' F)
      = ∑ k ∈ range N', PowerSeries.coeff k F • w ^ k := by
  rcases N' with _ | m
  · have ht0 : PowerSeries.trunc 0 F = 0 := by ext d; simp
    simp [ht0]
  · rw [Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt F m)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h => absurd hk h]

private theorem aeval_dvd_of_dv_pol {r : ℕ} [Fact r.Prime] {B : Type*} [CommRing B]
    [Algebra ℤ_[r] B] (w : B) {m : ℕ} {Q : ℤ_[r][X]}
    (hQ : ∀ k : ℕ, (r : ℤ_[r]) ^ m ∣ Q.coeff k) :
    (r : B) ^ m ∣ Polynomial.aeval w Q := by
  rw [Q.as_sum_range_C_mul_X_pow, map_sum]
  refine Finset.dvd_sum fun k _ => ?_
  obtain ⟨d, hd⟩ := hQ k
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [hd, map_mul, map_pow, map_natCast, mul_assoc]
  exact dvd_mul_right _ _

private theorem dvd_aeval_weierstrass_alg {r : ℕ} [Fact r.Prime] [Fact (Odd r)] (h7 : 7 ≤ r)
    (A : ℤ) {S : PowerSeries ℤ_[r]} (hS0 : PowerSeries.constantCoeff S = 1)
    (hSQ : S ^ 2 * tubeQ r A = 1)
    {B : Type*} [CommRing B] [Algebra ℤ_[r] B] [Module.Free ℤ_[r] B] [Module.Finite ℤ_[r] B]
    (e : OInt r A →ₐ[ℤ_[r]] B) {φ : OInt r A} (hφ0 : e φ = 0) {w : B}
    (hw1 : w ^ 2 * e (OInt.x r A + (A : OInt r A)) = 1)
    (hw2 : ∃ c : B, w * e (OInt.x r A + (A : OInt r A)) ^ ((r - 1) / 2 + 1)
      = e (OInt.y r A) + (r : B) * c)
    {M : ℕ} {p q : ℤ_[r][X]} (hrep : φ = AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A)
    (hv : ValidLift M p q) {n : ℕ} {c' : ℤ_[r]} (hc' : c' * p.eval (-(A : ℤ_[r])) = -1)
    {U W : ℤ_[r][X]}
    (hUW : IsWeierstrassFactorMod r M n c'
      (tubeLift r A M (p - Polynomial.C (p.eval (-(A : ℤ_[r])))) q (S * tubeQ r A)) U W) :
    (r : B) ^ n ∣ Polynomial.aeval w W := by
  set xB : B := e (OInt.x r A)
  set yB : B := e (OInt.y r A)
  set uB : B := e (OInt.x r A + (A : OInt r A))
  have huB_eq : uB = xB + (A : B) := by simp [uB, xB]
  have hw1' : w ^ 2 * (xB + (A : B)) = 1 := by rw [← huB_eq]; exact hw1
  have hyB_sq : yB ^ 2 = xB ^ r + (A : B) := by
    have hy_o : OInt.y r A ^ 2 = OInt.x r A ^ r + (A : OInt r A) := by
      refine (OInt.y_sq r A).trans ?_
      rw [map_add (AdjoinRoot.of _), map_pow (AdjoinRoot.of _), ← OInt.x]
      simp
    simpa only [yB, xB, map_pow, map_add, map_intCast] using congrArg e hy_o
  set R_ser : PowerSeries ℤ_[r] := S * tubeQ r A
  have hRr : Restricted r R_ser :=
    LogCH.restricted_mul (LogCH.restricted_of_sq_mul_tubeQ h7 hS0 hSQ)
      (LogCH.restricted_of_van (LogCH.van_tubeQ A))
  have hR_sq : R_ser ^ 2 = tubeQ r A := by
    calc R_ser ^ 2 = (S ^ 2 * tubeQ r A) * tubeQ r A := by simp only [R_ser]; ring
      _ = tubeQ r A := by rw [hSQ, one_mul]
  let basisB := Module.Free.chooseBasis ℤ_[r] B
  obtain ⟨rB, hrB_lim⟩ := LogCI.exists_series_lim R_ser hRr basisB w
  -- Step 1: Identify `rB = w ^ r * yB` in `B`.
  have hrB_sq : rB ^ 2 = (w ^ r * yB) ^ 2 := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_pow_smul r _ fun m => ?_
    obtain ⟨N₁, hN₁⟩ := hrB_lim m
    obtain ⟨N₂, hN₂⟩ := hRr m
    set N := max N₁ N₂
    set T : ℤ_[r][X] := PowerSeries.trunc N R_ser
    obtain ⟨c₁, hc₁⟩ := hN₁ N (le_max_left _ _)
    have h_rB_T : (r : B) ^ m ∣ rB - Polynomial.aeval w T :=
      ⟨c₁, by rw [aeval_trunc_eq_sum]; exact hc₁⟩
    have h_sq1 : (r : B) ^ m ∣ rB ^ 2 - (Polynomial.aeval w T) ^ 2 :=
      h_rB_T.trans (sub_dvd_pow_sub_pow _ _ 2)
    have hE_dv : LogSeries.Dv r m (R_ser - (T : PowerSeries ℤ_[r])) := by
      intro k
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hk
      · simp
      · rw [sub_zero]
        exact hN₂ k (le_trans (le_max_right _ _) (Nat.not_lt.mp hk))
    set Q_pol : ℤ_[r][X] := polyLiftPol r A (2 * r) (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r]))
    have hQ_coe : (Q_pol : PowerSeries ℤ_[r]) = tubeQ r A :=
      (coe_polyLiftPol A (2 * r) _).trans (LogCH.polyLift_curve_eq_tubeQ A)
    have hTQ_dv : ∀ k : ℕ, (r : ℤ_[r]) ^ m ∣ (T ^ 2 - Q_pol).coeff k := by
      intro k
      rw [← Polynomial.coeff_coe]
      have hcoe_eq : ((T ^ 2 - Q_pol : ℤ_[r][X]) : PowerSeries ℤ_[r])
          = -(R_ser - (T : PowerSeries ℤ_[r])) * (R_ser + (T : PowerSeries ℤ_[r])) := by
        push_cast
        rw [hQ_coe, ← hR_sq]
        ring
      rw [hcoe_eq, neg_mul, map_neg, dvd_neg]
      exact dv_mul_right_any hE_dv _ k
    have h_sq2 : (r : B) ^ m ∣ (Polynomial.aeval w T) ^ 2 - (w ^ r * yB) ^ 2 := by
      have hf_deg : 2 * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r])).natDegree ≤ 2 * r := by
        rw [Polynomial.natDegree_X_pow_add_C]
      have hQ_ev : Polynomial.aeval w Q_pol = (w ^ r * yB) ^ 2 := by
        rw [aeval_polyLiftPol A hf_deg hw1']
        simp only [map_add, map_pow, Polynomial.aeval_X, map_intCast, ← hyB_sq, xB]
        ring
      rw [← hQ_ev, ← map_pow, ← map_sub]
      exact aeval_dvd_of_dv_pol w hTQ_dv
    obtain ⟨z, hz⟩ := dvd_add h_sq1 h_sq2
    refine ⟨z, ?_⟩
    rw [Algebra.smul_def, map_pow, map_natCast]
    linear_combination hz
  have hrB_eq : rB = w ^ r * yB := by
    obtain ⟨N₁, hN₁⟩ := hrB_lim 1
    obtain ⟨c₁, hc₁⟩ := hN₁ (max N₁ 1) (le_max_left _ _)
    have hR1 : LogSeries.Dv r 1 (R_ser - 1) := LogCH.dv_R_sub_one h7 hS0 hSQ
    have hT1_dvd : (r : B) ∣ Polynomial.aeval w (PowerSeries.trunc (max N₁ 1) R_ser) - 1 := by
      have h1pol : Polynomial.aeval w (PowerSeries.trunc (max N₁ 1) R_ser - 1)
          = Polynomial.aeval w (PowerSeries.trunc (max N₁ 1) R_ser) - 1 := by simp
      rw [← h1pol, ← pow_one (r : B)]
      refine aeval_dvd_of_dv_pol w fun k => ?_
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [ite_eq_left_iff.mpr fun h => absurd (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) h,
          ← Polynomial.C_1, Polynomial.coeff_C_zero]
        have h0 := hR1 0
        rwa [map_sub, PowerSeries.coeff_one, ite_eq_left_iff.mpr fun h => absurd rfl h] at h0
      · rw [← Polynomial.C_1, Polynomial.coeff_C_of_ne_zero hk0, sub_zero]
        split_ifs with hk
        · have hhk := hR1 k
          rwa [map_sub, PowerSeries.coeff_one,
            ite_eq_right_iff.mpr fun h => False.elim (hk0 h), sub_zero] at hhk
        · exact dvd_zero _
    have hrB_mod : (r : B) ∣ rB - 1 := by
      have hd1 : (r : B) ∣ rB - Polynomial.aeval w (PowerSeries.trunc (max N₁ 1) R_ser) :=
        ⟨c₁, by rw [aeval_trunc_eq_sum, ← pow_one (r : B)]; exact hc₁⟩
      convert dvd_add hd1 hT1_dvd using 1
      ring
    obtain ⟨c₂, hc₂⟩ := hw2
    have hwy_mod : (r : B) ∣ w ^ r * yB - 1 := by
      have h2g : r + 1 = 2 * ((r - 1) / 2 + 1) := by
        obtain ⟨g, hg⟩ := (Fact.out : Odd r)
        omega
      have hwy_eq : w ^ r * yB + (r : B) * (w ^ r * c₂) = 1 := by
        calc w ^ r * yB + (r : B) * (w ^ r * c₂)
            = w ^ r * (yB + (r : B) * c₂) := by ring
          _ = w ^ r * (w * uB ^ ((r - 1) / 2 + 1)) := by rw [← hc₂]
          _ = w ^ (r + 1) * uB ^ ((r - 1) / 2 + 1) := by rw [← mul_assoc, ← pow_succ]
          _ = 1 := by rw [h2g, pow_mul, ← mul_pow, hw1, one_pow]
      exact ⟨-(w ^ r * c₂), by linear_combination hwy_eq⟩
    obtain ⟨d_sum, hd_sum⟩ := dvd_add hrB_mod hwy_mod
    have hsum_2 : rB + w ^ r * yB = 2 + (r : B) * d_sum := by linear_combination hd_sum
    obtain ⟨neg_half, h_nh⟩ := LogSeries.exists_half (r := r) h7
    set inv2 : B := -algebraMap ℤ_[r] B neg_half
    have h2inv : (2 : B) * inv2 = 1 := by
      have h1 := congrArg (algebraMap ℤ_[r] B) h_nh
      rw [map_mul, map_ofNat, map_neg, map_one] at h1
      simp only [inv2]
      linear_combination -h1
    have hprod0 : (rB - w ^ r * yB) * (rB + w ^ r * yB) = 0 := by
      linear_combination hrB_sq
    rw [hsum_2] at hprod0
    set q₀ : B := -inv2 * d_sum
    have hrec : rB - w ^ r * yB = (r : B) * (q₀ * (rB - w ^ r * yB)) := by
      simp only [q₀]
      linear_combination inv2 * hprod0 - (rB - w ^ r * yB) * h2inv
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_pow_smul r _ fun m => ?_
    have hm_dvd : (r : B) ^ m ∣ rB - w ^ r * yB := by
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨z, hz⟩ := ih
        refine ⟨q₀ * z, ?_⟩
        calc rB - w ^ r * yB = (r : B) * (q₀ * (rB - w ^ r * yB)) := hrec
          _ = (r : B) * (q₀ * ((r : B) ^ m * z)) := by rw [hz]
          _ = (r : B) ^ (m + 1) * (q₀ * z) := by rw [pow_succ']; ring
    obtain ⟨z, hz⟩ := hm_dvd
    exact ⟨z, by rw [Algebra.smul_def, map_pow, map_natCast, hz]⟩
  -- Step 2: Evaluate `U * W` and cancel `U` modulo `(r : B) ^ n`.
  obtain ⟨hWm, hWd, ⟨V, hUV⟩, hUW_coeff⟩ := hUW
  obtain ⟨N₁, hN₁⟩ := hrB_lim n
  obtain ⟨N₂, hN₂⟩ := hRr n
  set N := max N₁ N₂
  set T : ℤ_[r][X] := PowerSeries.trunc N R_ser
  obtain ⟨c₁, hc₁⟩ := hN₁ N (le_max_left _ _)
  have hT_mod : (r : B) ^ n ∣ w ^ r * yB - Polynomial.aeval w T := by
    rw [← hrB_eq, aeval_trunc_eq_sum]
    exact ⟨c₁, hc₁⟩
  have hE_dv : LogSeries.Dv r n (R_ser - (T : PowerSeries ℤ_[r])) := by
    intro k
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · simp
    · rw [sub_zero]
      exact hN₂ k (le_trans (le_max_right _ _) (Nat.not_lt.mp hk))
  set T_lift : ℤ_[r][X] := polyLiftPol r A M p + polyLiftPol r A (M - r) q * T
  have hdiff_pol : ∀ k : ℕ, (r : ℤ_[r]) ^ n ∣ (Polynomial.C (-c') * T_lift - U * W).coeff k := by
    intro k
    rw [← Polynomial.coeff_coe]
    have hcoe_eq : ((Polynomial.C (-c') * T_lift - U * W : ℤ_[r][X]) : PowerSeries ℤ_[r])
        = ((PowerSeries.X ^ M
              - PowerSeries.C c'
                * tubeLift r A M (p - Polynomial.C (p.eval (-(A : ℤ_[r])))) q R_ser)
            - ((U * W : ℤ_[r][X]) : PowerSeries ℤ_[r]))
          - PowerSeries.C (-c') * polyLift r A (M - r) q * (R_ser - (T : PowerSeries ℤ_[r])) := by
      have hid := LogCH.X_pow_sub_C_mul_tubeLift A M p q R_ser hc'
      rw [hid]
      unfold tubeLift
      simp only [T_lift, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_add,
        Polynomial.coe_C, coe_polyLiftPol]
      ring
    rw [hcoe_eq, map_sub]
    refine dvd_sub ?_ (dv_mul_left_any _ hE_dv k)
    rw [map_sub, Polynomial.coeff_coe]
    exact hUW_coeff k
  have haev_diff : (r : B) ^ n ∣
      algebraMap ℤ_[r] B (-c') * Polynomial.aeval w T_lift - Polynomial.aeval w (U * W) := by
    have := aeval_dvd_of_dv_pol w hdiff_pol
    simpa [map_sub, map_mul] using this
  have haev_Tlift : (r : B) ^ n ∣ Polynomial.aeval w T_lift := by
    have hφ_xy : Polynomial.aeval xB p + Polynomial.aeval xB q * yB = 0 := by
      simp only [xB, yB]
      rw [aeval_x_algHom A e p, aeval_x_algHom A e q, ← map_mul, ← map_add, ← hrep, hφ0]
    have hexact : Polynomial.aeval w (polyLiftPol r A M p)
        + Polynomial.aeval w (polyLiftPol r A (M - r) q) * (w ^ r * yB) = 0 := by
      rcases hv.2 with rfl | hq_deg
      · have hp0_pol : polyLiftPol r A (M - r) 0 = 0 := by simp [polyLiftPol]
        have hq0_ev : Polynomial.aeval xB (0 : ℤ_[r][X]) = 0 := map_zero _
        rw [hq0_ev, zero_mul, add_zero] at hφ_xy
        rw [hp0_pol, map_zero, zero_mul, add_zero, aeval_polyLiftPol A hv.1 hw1', hφ_xy, mul_zero]
      · rw [aeval_polyLiftPol A hv.1 hw1',
          aeval_polyLiftPol A (by omega : 2 * q.natDegree ≤ M - r) hw1']
        have hexp : (M - r) + r = M := by omega
        calc w ^ M * Polynomial.aeval xB p + (w ^ (M - r) * Polynomial.aeval xB q) * (w ^ r * yB)
            = (w ^ (M - r) * w ^ r) * (Polynomial.aeval xB q * yB)
              + w ^ M * Polynomial.aeval xB p := by ring
          _ = w ^ M * (Polynomial.aeval xB p + Polynomial.aeval xB q * yB) := by
              rw [← pow_add, hexp]; ring
          _ = 0 := by rw [hφ_xy, mul_zero]
    have hsub_T : Polynomial.aeval w T_lift
        = (Polynomial.aeval w (polyLiftPol r A M p)
            + Polynomial.aeval w (polyLiftPol r A (M - r) q) * (w ^ r * yB))
          - Polynomial.aeval w (polyLiftPol r A (M - r) q)
            * (w ^ r * yB - Polynomial.aeval w T) := by
      simp only [T_lift, map_add, map_mul]
      ring
    rw [hsub_T, hexact, zero_sub, dvd_neg]
    exact hT_mod.mul_left _
  have haev_UW : (r : B) ^ n ∣ Polynomial.aeval w (U * W) := by
    have h1 := haev_Tlift.mul_left (algebraMap ℤ_[r] B (-c'))
    have h2 := dvd_sub h1 haev_diff
    convert h2 using 1
    ring
  rw [map_mul, hUV, map_add, map_one, map_mul, Polynomial.aeval_C, map_natCast] at haev_UW
  let z : B := (r : B) * Polynomial.aeval w V
  change (r : B) ^ n ∣ (1 + z) * Polynomial.aeval w W at haev_UW
  have hinv_z : ∀ m : ℕ, (1 + z) * (∑ j ∈ range m, (-z) ^ j) = 1 - (-z) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hmul_inv : (r : B) ^ n ∣ (1 - (-z) ^ n) * Polynomial.aeval w W := by
    have h1 := haev_UW.mul_left (∑ j ∈ range n, (-z) ^ j)
    have heq : (∑ j ∈ range n, (-z) ^ j) * ((1 + z) * Polynomial.aeval w W)
        = (1 - (-z) ^ n) * Polynomial.aeval w W := by
      calc (∑ j ∈ range n, (-z) ^ j) * ((1 + z) * Polynomial.aeval w W)
          = ((1 + z) * (∑ j ∈ range n, (-z) ^ j)) * Polynomial.aeval w W := by ring
        _ = (1 - (-z) ^ n) * Polynomial.aeval w W := by rw [hinv_z n]
    rwa [heq] at h1
  have hzn_dvd : (r : B) ^ n ∣ (-z) ^ n * Polynomial.aeval w W := by
    have hzn : (-z) ^ n = (r : B) ^ n * (-Polynomial.aeval w V) ^ n := by
      dsimp only [z]
      rw [neg_mul_eq_mul_neg, mul_pow]
    rw [hzn, mul_assoc]
    exact dvd_mul_right _ _
  convert dvd_add hmul_inv hzn_dvd using 1
  ring

private theorem aeval_w_surjective_alg {r : ℕ} [Fact r.Prime] [Fact (Odd r)] (A : ℤ)
    {B : Type*} [CommRing B] [Algebra ℤ_[r] B] [Module.Free ℤ_[r] B] [Module.Finite ℤ_[r] B]
    (e : OInt r A →ₐ[ℤ_[r]] B) (he_surj : Function.Surjective e) {w : B}
    (hw1 : w ^ 2 * e (OInt.x r A + (A : OInt r A)) = 1)
    (hw2 : ∃ c : B, w * e (OInt.x r A + (A : OInt r A)) ^ ((r - 1) / 2 + 1)
      = e (OInt.y r A) + (r : B) * c) :
    Function.Surjective (Polynomial.aeval w : ℤ_[r][X] → B) := by
  haveI : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  let basisB := Module.Free.chooseBasis ℤ_[r] B
  set B₁ := B ⧸ Ideal.span {(r : B)}
  set mk₁ : B →+* B₁ := Ideal.Quotient.mk (Ideal.span {(r : B)})
  have hr_mk₁ : mk₁ (r : B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  -- `B₁` is finite since `(ι → ZMod r)` surjects onto `B₁`.
  let toB₁ : (_ → ZMod r) → B₁ := fun v => mk₁ (∑ i, ((v i).val : ℤ_[r]) • basisB i)
  have htoB₁_surj : Function.Surjective toB₁ := by
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    let v := fun i => PadicInt.toZMod (basisB.repr b i)
    refine ⟨v, ?_⟩
    dsimp only [toB₁]
    have hb_sum := (basisB.sum_repr b).symm
    rw [hb_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdvd : (r : ℤ_[r]) ∣ basisB.repr b i - ((v i).val : ℤ_[r]) := by
      rw [padic_dvd_iff_toZMod, map_sub, map_natCast, ZMod.natCast_zmod_val]
      exact sub_self (v i)
    obtain ⟨d, hd⟩ := hdvd
    have hc : basisB.repr b i = ((v i).val : ℤ_[r]) + (r : ℤ_[r]) * d := by
      linear_combination hd
    rw [hc, add_smul, map_add, Algebra.smul_def ((r : ℤ_[r]) * d), map_mul (algebraMap ℤ_[r] B),
      map_natCast (algebraMap ℤ_[r] B), mul_assoc, map_mul mk₁, hr_mk₁, zero_mul, add_zero]
  haveI : Finite B₁ := Finite.of_surjective toB₁ htoB₁_surj
  set C : Subalgebra ℤ_[r] B := (Polynomial.aeval w).range
  set C₁ : Set B₁ := mk₁ '' (C : Set B)
  haveI : Finite C₁ := Set.toFinite C₁
  have hw_C : w ∈ C := ⟨Polynomial.X, Polynomial.aeval_X w⟩
  have h1_C₁ : (1 : B₁) ∈ C₁ := ⟨1, C.one_mem, map_one mk₁⟩
  have hmul_C₁ : ∀ {z₁ z₂ : B₁}, z₁ ∈ C₁ → z₂ ∈ C₁ → z₁ * z₂ ∈ C₁ := by
    rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ * a₂, C.mul_mem ha₁ ha₂, map_mul mk₁ a₁ a₂⟩
  have hadd_C₁ : ∀ {z₁ z₂ : B₁}, z₁ ∈ C₁ → z₂ ∈ C₁ → z₁ + z₂ ∈ C₁ := by
    rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ + a₂, C.add_mem ha₁ ha₂, map_add mk₁ a₁ a₂⟩
  have hsub_C₁ : ∀ {z₁ z₂ : B₁}, z₁ ∈ C₁ → z₂ ∈ C₁ → z₁ - z₂ ∈ C₁ := by
    rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ - a₂, C.sub_mem ha₁ ha₂, map_sub mk₁ a₁ a₂⟩
  have hw_C₁ : mk₁ w ∈ C₁ := ⟨w, hw_C, rfl⟩
  let mulW : C₁ → C₁ := fun z => ⟨mk₁ w * z.1, hmul_C₁ hw_C₁ z.2⟩
  set uB : B := e (OInt.x r A + (A : OInt r A))
  have hmulW_inj : Function.Injective mulW := by
    intro z₁ z₂ h
    ext
    have heq : mk₁ w * z₁.1 = mk₁ w * z₂.1 := congrArg Subtype.val h
    have hwu1 : mk₁ (w * uB) * mk₁ w = 1 := by
      rw [← map_mul, show w * uB * w = w ^ 2 * uB by ring, hw1, map_one]
    calc z₁.1 = (mk₁ (w * uB) * mk₁ w) * z₁.1 := by rw [hwu1, one_mul]
      _ = mk₁ (w * uB) * (mk₁ w * z₁.1) := by ring
      _ = mk₁ (w * uB) * (mk₁ w * z₂.1) := by rw [heq]
      _ = (mk₁ (w * uB) * mk₁ w) * z₂.1 := by ring
      _ = z₂.1 := by rw [hwu1, one_mul]
  have hmulW_surj : Function.Surjective mulW := Finite.surjective_of_injective hmulW_inj
  obtain ⟨⟨v₁, hv₁_mem⟩, hv₁_eq⟩ := hmulW_surj ⟨1, h1_C₁⟩
  have hwv₁ : mk₁ w * v₁ = 1 := congrArg Subtype.val hv₁_eq
  have huB_C₁ : mk₁ uB ∈ C₁ := by
    have hwu : mk₁ w ^ 2 * mk₁ uB = 1 := by rw [← map_pow, ← map_mul, hw1, map_one]
    have hu_eq : mk₁ uB = v₁ * v₁ := by
      calc mk₁ uB = mk₁ uB * (mk₁ w * v₁) * (mk₁ w * v₁) := by rw [hwv₁, mul_one, mul_one]
        _ = (mk₁ w ^ 2 * mk₁ uB) * (v₁ * v₁) := by ring
        _ = v₁ * v₁ := by rw [hwu, one_mul]
    rw [hu_eq]
    exact hmul_C₁ hv₁_mem hv₁_mem
  have hx_C₁ : mk₁ (e (OInt.x r A)) ∈ C₁ := by
    have hx_eq : mk₁ (e (OInt.x r A)) = mk₁ uB - mk₁ (algebraMap ℤ_[r] B (A : ℤ_[r])) := by
      rw [← map_sub]
      congr 1
      simp only [uB, map_add, map_intCast]
      ring
    rw [hx_eq]
    exact hsub_C₁ huB_C₁ ⟨algebraMap ℤ_[r] B (A : ℤ_[r]), C.algebraMap_mem _, rfl⟩
  have hy_C₁ : mk₁ (e (OInt.y r A)) ∈ C₁ := by
    obtain ⟨c₂, hc₂⟩ := hw2
    have hy_eq : mk₁ (e (OInt.y r A)) = mk₁ w * mk₁ uB ^ ((r - 1) / 2 + 1) := by
      have hm := congrArg mk₁ hc₂
      rw [map_mul, map_pow, map_add, map_mul, hr_mk₁, zero_mul, add_zero] at hm
      exact hm.symm
    have hpow_C₁ : ∀ k : ℕ, mk₁ uB ^ k ∈ C₁ := by
      intro k
      induction k with
      | zero => rw [pow_zero]; exact h1_C₁
      | succ k ih => rw [pow_succ]; exact hmul_C₁ ih huB_C₁
    rw [hy_eq]
    exact hmul_C₁ hw_C₁ (hpow_C₁ _)
  have hall_C₁ : ∀ b : B, mk₁ b ∈ C₁ := by
    intro b
    obtain ⟨z, rfl⟩ := he_surj b
    refine OInt.induction r A (P := fun z => mk₁ (e z) ∈ C₁)
      ?_ hx_C₁ hy_C₁ ?_ ?_ z
    · intro c
      rw [AlgHom.commutes]
      exact ⟨algebraMap ℤ_[r] B c, C.algebraMap_mem c, rfl⟩
    · intro z₁ z₂ hz₁ hz₂
      rw [map_add e, map_add mk₁]
      exact hadd_C₁ hz₁ hz₂
    · intro z₁ z₂ hz₁ hz₂
      rw [map_mul e, map_mul mk₁]
      exact hmul_C₁ hz₁ hz₂
  -- Nakayama over `ℤ_[r]` lifts modulo-`r` surjectivity to `B`.
  have hjac : Ideal.span {(r : ℤ_[r])} ≤ Ring.jacobson ℤ_[r] := by
    rw [Ideal.span_singleton_le_iff_mem, Ring.mem_jacobson_iff]
    intro y
    rw [padic_isUnit_iff_toZMod, map_add, map_mul, map_natCast,
      CharP.cast_eq_zero (ZMod r) r, zero_mul, zero_add, map_one]
    exact one_ne_zero
  have htop_le : (⊤ : Submodule ℤ_[r] B) ≤
      C.toSubmodule ⊔ Ideal.span {(r : ℤ_[r])} • (⊤ : Submodule ℤ_[r] B) := by
    intro b _
    obtain ⟨a, ha, hab⟩ := hall_C₁ b
    have hmem : b - a ∈ Ideal.span {(r : B)} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hab, sub_self])
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hmem
    have hsm : b = a + (r : ℤ_[r]) • d := by
      rw [Algebra.smul_def, map_natCast]
      linear_combination -hd
    rw [hsm]
    exact Submodule.add_mem_sup ha
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (r : ℤ_[r])) Submodule.mem_top)
  have hC_top : (⊤ : Submodule ℤ_[r] B) ≤ C.toSubmodule :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hjac htop_le
  intro b
  exact @hC_top b Submodule.mem_top

private noncomputable def zmodPowToQuot {r : ℕ} [Fact r.Prime] (n : ℕ) (h1 : 1 < r ^ n)
    {B : Type*} [CommRing B] : ZMod (r ^ n) →+* B ⧸ Ideal.span {(r : B) ^ n} :=
  letI : NeZero (r ^ n) := ⟨by omega⟩
  let mk_n : B →+* B ⧸ Ideal.span {(r : B) ^ n} := Ideal.Quotient.mk _
  have hrn0 : (r : B ⧸ Ideal.span {(r : B) ^ n}) ^ n = 0 := by
    change mk_n ((r : B) ^ n) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hmod : ∀ k : ℕ, (((k % (r ^ n) : ℕ) : B ⧸ Ideal.span {(r : B) ^ n})) = (k : _) := by
    intro k
    conv_rhs => rw [← Nat.div_add_mod k (r ^ n)]
    push_cast
    rw [hrn0, zero_mul, zero_add]
  { toFun := fun z => (z.val : B ⧸ Ideal.span {(r : B) ^ n})
    map_zero' := by simp
    map_one' := by rw [ZMod.val_one'' (by omega), Nat.cast_one]
    map_add' := fun z₁ z₂ => by
      rw [ZMod.val_add, hmod, Nat.cast_add]
    map_mul' := fun z₁ z₂ => by
      rw [ZMod.val_mul, hmod, Nat.cast_mul] }

private theorem zmodPowToQuot_toZModPow {r : ℕ} [Fact r.Prime] (n : ℕ) (h1 : 1 < r ^ n)
    {B : Type*} [CommRing B] [Algebra ℤ_[r] B] (c : ℤ_[r]) :
    zmodPowToQuot n h1 (B := B) (PadicInt.toZModPow n c)
      = Ideal.Quotient.mk (Ideal.span {(r : B) ^ n}) (algebraMap ℤ_[r] B c) := by
  letI : NeZero (r ^ n) := ⟨by omega⟩
  set z := PadicInt.toZModPow n c
  have hdvd : (r : ℤ_[r]) ^ n ∣ c - (z.val : ℤ_[r]) := by
    rw [padic_pow_dvd_iff_toZModPow, map_sub, map_natCast, ZMod.natCast_zmod_val]
    exact sub_self z
  obtain ⟨d, hd⟩ := hdvd
  have hc : algebraMap ℤ_[r] B c = (z.val : B) + (r : B) ^ n * algebraMap ℤ_[r] B d := by
    have := congrArg (algebraMap ℤ_[r] B) hd
    rw [map_sub, map_natCast, map_mul, map_pow, map_natCast] at this
    linear_combination this
  rw [hc, map_add, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul, add_zero]
  rfl

private theorem card_le_of_dvd_aeval {r : ℕ} [Fact r.Prime]
    {B : Type*} [CommRing B] [Algebra ℤ_[r] B] {w : B}
    (hsurj_w : Function.Surjective (Polynomial.aeval w : ℤ_[r][X] → B))
    {M : ℕ} {W₁ : ℤ_[r][X]} (hW₁m : W₁.Monic) (hW₁d : W₁.natDegree = M)
    (hW₁_dvd : (r : B) ^ 1 ∣ Polynomial.aeval w W₁)
    {ι : Type*} [Fintype ι] (basisB : Module.Basis ι ℤ_[r] B) :
    Fintype.card ι ≤ M := by
  classical
  have hp : r.Prime := Fact.out
  have h1lt : 1 < r ^ 1 := by rw [pow_one]; exact hp.one_lt
  haveI : NeZero (r ^ 1) := ⟨by omega⟩
  have : Fact (1 < r ^ 1) := ⟨h1lt⟩
  set I₁ := Ideal.span {(r : B) ^ 1}
  set B₁ := B ⧸ I₁
  set mk₁ : B →+* B₁ := Ideal.Quotient.mk I₁
  let α₁ : ZMod (r ^ 1) →+* B₁ := zmodPowToQuot 1 h1lt
  letI : Algebra (ZMod (r ^ 1)) B₁ := α₁.toAlgebra
  let π₁ : ℤ_[r] →+* ZMod (r ^ 1) := PadicInt.toZModPow 1
  have hα_comp : α₁.comp π₁ = mk₁.comp (algebraMap ℤ_[r] B) :=
    RingHom.ext (zmodPowToQuot_toZModPow 1 h1lt)
  have hsmul₁ : ∀ (c : ℤ_[r]) (b : B), mk₁ (c • b) = π₁ c • mk₁ b := by
    intro c b
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    change mk₁ (algebraMap ℤ_[r] B c) * mk₁ b = α₁ (π₁ c) * mk₁ b
    rw [zmodPowToQuot_toZModPow]
  let v₁ : ι → B₁ := fun i => mk₁ (basisB i)
  have hli₁ : LinearIndependent (ZMod (r ^ 1)) v₁ := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro z hz
    have hsum : mk₁ (∑ i : ι, ((z i).val : ℤ_[r]) • basisB i) = 0 := by
      rw [map_sum]
      convert hz using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsmul₁, map_natCast, ZMod.natCast_zmod_val]
    have hmem : ∑ i : ι, ((z i).val : ℤ_[r]) • basisB i ∈ I₁ :=
      Ideal.Quotient.eq_zero_iff_mem.mp hsum
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmem
    intro i
    have hrepr := congrArg (fun u => basisB.repr u i) hd
    have hd_smul : (r : B) ^ 1 * d = ((r : ℤ_[r]) ^ 1) • d := by
      rw [Algebra.smul_def, map_pow, map_natCast]
    rw [hd_smul, map_smul, map_sum, finsupp_sum_apply] at hrepr
    simp only [map_smul, basisB.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Finsupp.coe_smul, Pi.smul_apply] at hrepr
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ i) h] at hrepr
    have hdvd : (r : ℤ_[r]) ^ 1 ∣ ((z i).val : ℤ_[r]) := ⟨basisB.repr d i, hrepr⟩
    rw [padic_pow_dvd_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val] at hdvd
    exact hdvd
  have hspan₁ : ⊤ ≤ Submodule.span (ZMod (r ^ 1)) (Set.range v₁) := by
    intro q _
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hb_sum := (basisB.sum_repr b).symm
    rw [hb_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hsmul₁]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let basisB₁ : Module.Basis ι (ZMod (r ^ 1)) B₁ := Module.Basis.mk hli₁ hspan₁
  set wR₁ : (ZMod (r ^ 1))[X] := W₁.map π₁
  have hwR₁m : wR₁.Monic := hW₁m.map π₁
  have hwR₁d : wR₁.natDegree = M := (hW₁m.natDegree_map π₁).trans hW₁d
  have haev_map : ∀ Q : ℤ_[r][X],
      Polynomial.eval₂ α₁ (mk₁ w) (Q.map π₁) = mk₁ (Polynomial.aeval w Q) := by
    intro Q
    rw [Polynomial.eval₂_map, hα_comp]
    exact (Polynomial.hom_eval₂ Q (algebraMap ℤ_[r] B) mk₁ w).symm
  have hroot₁ : Polynomial.eval₂ α₁ (mk₁ w) wR₁ = 0 := by
    rw [haev_map]
    obtain ⟨d, hd⟩ := hW₁_dvd
    rw [hd, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      zero_mul]
  let Ψ₁ : AdjoinRoot wR₁ →+* B₁ := AdjoinRoot.lift α₁ (mk₁ w) hroot₁
  have hΨ₁_surj : Function.Surjective Ψ₁ := by
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨P, rfl⟩ := hsurj_w b
    exact ⟨AdjoinRoot.mk wR₁ (P.map π₁), haev_map P⟩
  let pb₁ := AdjoinRoot.powerBasis' hwR₁m
  have hdim₁ : pb₁.dim = M := (AdjoinRoot.powerBasis'_dim hwR₁m).trans hwR₁d
  let eDom : (Fin M → ZMod (r ^ 1)) ≃ AdjoinRoot wR₁ :=
    (Equiv.arrowCongr (finCongr hdim₁.symm) (Equiv.refl _)).trans pb₁.basis.equivFun.toEquiv.symm
  let eCod : B₁ ≃ (ι → ZMod (r ^ 1)) := basisB₁.equivFun.toEquiv
  have hcomp_surj : Function.Surjective (eCod ∘ Ψ₁ ∘ eDom) :=
    eCod.surjective.comp (hΨ₁_surj.comp eDom.surjective)
  have hcard := Fintype.card_le_of_surjective _ hcomp_surj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one] at hcard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard

private theorem trace_congr_of_surj_card {r : ℕ} [Fact r.Prime]
    {B : Type*} [CommRing B] [Algebra ℤ_[r] B] {w : B}
    (hsurj_w : Function.Surjective (Polynomial.aeval w : ℤ_[r][X] → B))
    {ι : Type*} [Fintype ι] (basisB : Module.Basis ι ℤ_[r] B)
    {M n : ℕ} (hn : 1 ≤ n) (hcard_eq : Fintype.card ι = M)
    {W : ℤ_[r][X]} (hWm : W.Monic) (hWd : W.natDegree = M)
    (hW_dvd : (r : B) ^ n ∣ Polynomial.aeval w W) (P : ℤ_[r][X]) :
    (r : ℤ_[r]) ^ n ∣
      Algebra.trace ℤ_[r] B (Polynomial.aeval w P)
        - Algebra.trace ℤ_[r] (AdjoinRoot W) (AdjoinRoot.mk W P) := by
  classical
  have hp : r.Prime := Fact.out
  have h1lt : 1 < r ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  haveI : NeZero (r ^ n) := ⟨by omega⟩
  have : Fact (1 < r ^ n) := ⟨h1lt⟩
  let R_n := ZMod (r ^ n)
  let π : ℤ_[r] →+* R_n := PadicInt.toZModPow n
  set I_n := Ideal.span {(r : B) ^ n}
  set B_n := B ⧸ I_n
  set mk_n : B →+* B_n := Ideal.Quotient.mk I_n
  let α_n : R_n →+* B_n := zmodPowToQuot n h1lt
  letI : Algebra R_n B_n := α_n.toAlgebra
  have hα_comp : α_n.comp π = mk_n.comp (algebraMap ℤ_[r] B) :=
    RingHom.ext (zmodPowToQuot_toZModPow n h1lt)
  have hsmul_n : ∀ (c : ℤ_[r]) (b : B), mk_n (c • b) = π c • mk_n b := by
    intro c b
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    change mk_n (algebraMap ℤ_[r] B c) * mk_n b = α_n (π c) * mk_n b
    rw [zmodPowToQuot_toZModPow]
  let v_n := fun i => mk_n (basisB i)
  have hli_n : LinearIndependent R_n v_n := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro z hz
    have hsum : mk_n (∑ i, ((z i).val : ℤ_[r]) • basisB i) = 0 := by
      rw [map_sum]
      convert hz using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsmul_n, map_natCast, ZMod.natCast_zmod_val]
    have hmem : ∑ i, ((z i).val : ℤ_[r]) • basisB i ∈ I_n :=
      Ideal.Quotient.eq_zero_iff_mem.mp hsum
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmem
    intro i
    have hrepr := congrArg (fun u => basisB.repr u i) hd
    have hd_smul : (r : B) ^ n * d = ((r : ℤ_[r]) ^ n) • d := by
      rw [Algebra.smul_def, map_pow, map_natCast]
    rw [hd_smul, map_smul, map_sum, finsupp_sum_apply] at hrepr
    simp only [map_smul, basisB.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Finsupp.coe_smul, Pi.smul_apply] at hrepr
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ i) h] at hrepr
    have hdvd : (r : ℤ_[r]) ^ n ∣ ((z i).val : ℤ_[r]) := ⟨basisB.repr d i, hrepr⟩
    rw [padic_pow_dvd_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val] at hdvd
    exact hdvd
  have hspan_n : ⊤ ≤ Submodule.span R_n (Set.range v_n) := by
    intro q _
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hb_sum := (basisB.sum_repr b).symm
    rw [hb_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hsmul_n]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let basisB_n : Module.Basis ι R_n B_n := Module.Basis.mk hli_n hspan_n
  have hbasisB_n_apply : ∀ i, basisB_n i = mk_n (basisB i) := fun i => by
    simp [basisB_n, v_n]
  have htr_B : π (Algebra.trace ℤ_[r] B (Polynomial.aeval w P))
      = Algebra.trace R_n B_n (mk_n (Polynomial.aeval w P)) := by
    classical
    exact map_trace_of_basis π mk_n.toAddMonoidHom basisB basisB_n hsmul_n
      (fun i => (hbasisB_n_apply i).symm)
      (Algebra.lmul ℤ_[r] B (Polynomial.aeval w P))
      (Algebra.lmul R_n B_n (mk_n (Polynomial.aeval w P)))
      (fun m => map_mul mk_n _ m)
  set wR_n : R_n[X] := W.map π
  have hwR_nm : wR_n.Monic := hWm.map π
  have hwR_nd : wR_n.natDegree = M := (hWm.natDegree_map π).trans hWd
  have haev_map : ∀ Q : ℤ_[r][X],
      Polynomial.eval₂ α_n (mk_n w) (Q.map π) = mk_n (Polynomial.aeval w Q) := by
    intro Q
    rw [Polynomial.eval₂_map, hα_comp]
    exact (Polynomial.hom_eval₂ Q (algebraMap ℤ_[r] B) mk_n w).symm
  have hroot_n : Polynomial.eval₂ (Algebra.ofId R_n B_n).toRingHom (mk_n w) wR_n = 0 := by
    change Polynomial.eval₂ α_n (mk_n w) (W.map π) = 0
    rw [haev_map]
    obtain ⟨d, hd⟩ := hW_dvd
    rw [hd, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      zero_mul]
  let Ψ_n : AdjoinRoot wR_n →ₐ[R_n] B_n :=
    AdjoinRoot.liftAlgHom wR_n (Algebra.ofId R_n B_n) (mk_n w) hroot_n
  have hΨ_n_surj : Function.Surjective Ψ_n := by
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨Q, rfl⟩ := hsurj_w b
    exact ⟨AdjoinRoot.mk wR_n (Q.map π), haev_map Q⟩
  let pb_n := AdjoinRoot.powerBasis' hwR_nm
  have hdim_n : pb_n.dim = M := (AdjoinRoot.powerBasis'_dim hwR_nm).trans hwR_nd
  letI : Fintype (AdjoinRoot wR_n) := Fintype.ofEquiv _ pb_n.basis.equivFun.toEquiv.symm
  letI : Fintype B_n := Fintype.ofEquiv _ basisB_n.equivFun.toEquiv.symm
  have hcard_dom_cod : Fintype.card (AdjoinRoot wR_n) = Fintype.card B_n := by
    rw [Fintype.ofEquiv_card, Fintype.ofEquiv_card, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, hdim_n, hcard_eq]
  have hΨ_n_bij : Function.Bijective Ψ_n :=
    (Fintype.bijective_iff_surjective_and_card Ψ_n).mpr ⟨hΨ_n_surj, hcard_dom_cod⟩
  let eAlg : AdjoinRoot wR_n ≃ₐ[R_n] B_n := AlgEquiv.ofBijective Ψ_n hΨ_n_bij
  have heAlg_P : eAlg (AdjoinRoot.mk wR_n (P.map π)) = mk_n (Polynomial.aeval w P) :=
    haev_map P
  rw [padic_pow_dvd_iff_toZModPow, map_sub, sub_eq_zero]
  change π (Algebra.trace ℤ_[r] B (Polynomial.aeval w P))
    = π (Algebra.trace ℤ_[r] (AdjoinRoot W) (AdjoinRoot.mk W P))
  rw [htr_B, map_trace_adjoinRoot π hWm P, ← heAlg_P,
    Algebra.trace_eq_of_algEquiv eAlg]

private theorem norm_deg_le_card {r : ℕ} [Fact r.Prime] [Fact (Odd r)] (A : ℤ)
    {φ : OInt r A} (hφ : IsTubeIdeal r A (Ideal.span {φ}))
    {p q : ℤ_[r][X]} (hrep : φ = AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A)
    {ι : Type*} [Fintype ι] (basisB : Module.Basis ι ℤ_[r] (OInt r A ⧸ Ideal.span {φ})) :
    (p ^ 2 - q ^ 2 * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r]))).natDegree ≤ Fintype.card ι := by
  classical
  set Nφ : ℤ_[r][X] := p ^ 2 - q ^ 2 * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r]))
  set M := Nφ.natDegree
  rcases eq_or_ne M 0 with hM0 | hM_ne
  · omega
  · have hNφ_ne : Nφ ≠ 0 := fun h0 => hM_ne (by simp [M, h0])
    have hu_cusp : IsUnit (p.eval (-(A : ℤ_[r]))) :=
      LogCH.isUnit_eval_neg_of_isTubeIdeal A hφ hrep
    have hp_ne : p ≠ 0 := fun hp0 =>
      not_isUnit_zero (by rw [hp0, Polynomial.eval_zero] at hu_cusp; exact hu_cusp)
    set K := ℚ_[r]
    set RK := CoordRing K r (A : K)
    set φK : RK := iotaO r A φ
    set QK := RK ⧸ Ideal.span {φK}
    -- Part 1: `QK` is spanned over `K` by `ι` vectors, so `finrank K QK ≤ card ι`.
    have hlift_i : ∀ i : ι, ∃ e : OInt r A, Ideal.Quotient.mk (Ideal.span {φ}) e = basisB i :=
      fun i => Ideal.Quotient.mk_surjective (basisB i)
    choose e_i he_i using hlift_i
    let vK : ι → QK := fun i => Ideal.Quotient.mk (Ideal.span {φK}) (iotaO r A (e_i i))
    have hspanK : (⊤ : Submodule K QK) ≤ Submodule.span K (Set.range vK) := by
      intro zbar _
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zbar
      obtain ⟨N, c, hrc⟩ := LogCM2.exists_pow_mul_eq_iotaO r A z
      let q_c := Ideal.Quotient.mk (Ideal.span {φ}) c
      have hdiff_mem : c - ∑ i : ι, algebraMap ℤ_[r] (OInt r A) (basisB.repr q_c i) * e_i i
          ∈ Ideal.span {φ} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        have hqc_sum := (basisB.sum_repr q_c).symm
        change q_c = _
        conv_lhs => rw [hqc_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, he_i, Algebra.smul_def]
        rfl
      obtain ⟨d₀, hd₀⟩ := Ideal.mem_span_singleton.mp hdiff_mem
      have hiota_mem : iotaO r A c
          - ∑ i : ι, algebraMap K RK ((basisB.repr q_c i : ℤ_[r]) : K) * iotaO r A (e_i i)
          ∈ Ideal.span {φK} := by
        rw [Ideal.mem_span_singleton]
        refine ⟨iotaO r A d₀, ?_⟩
        have h1 := congrArg (iotaO r A) hd₀
        rw [map_sub, map_sum, map_mul] at h1
        convert h1 using 1
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, iotaO_algebraMap]
        rfl
      have hmk_c : Ideal.Quotient.mk (Ideal.span {φK}) (iotaO r A c)
          = ∑ i : ι, ((basisB.repr q_c i : ℤ_[r]) : K) • vK i := by
        rw [Ideal.Quotient.eq.mpr hiota_mem, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, Algebra.smul_def]
        rfl
      have hrK0 : ((r : K) ^ N) ≠ 0 :=
        pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero)
      have hz_eq : Ideal.Quotient.mk (Ideal.span {φK}) z
          = ((r : K) ^ N)⁻¹ • Ideal.Quotient.mk (Ideal.span {φK}) (iotaO r A c) := by
        have hmk_mul : ((r : K) ^ N) • Ideal.Quotient.mk (Ideal.span {φK}) z
            = Ideal.Quotient.mk (Ideal.span {φK}) (iotaO r A c) := by
          rw [← hrc, map_mul (Ideal.Quotient.mk (Ideal.span {φK})),
            map_pow (Ideal.Quotient.mk (Ideal.span {φK})),
            map_natCast (Ideal.Quotient.mk (Ideal.span {φK})), Algebra.smul_def,
            map_pow, map_natCast]
        rw [← hmk_mul, inv_smul_smul₀ hrK0]
      rw [hz_eq, hmk_c, Finset.smul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have htopK : Submodule.span K (Set.range vK) = ⊤ := top_unique hspanK
    haveI : Module.Finite K QK := ⟨⟨Finset.univ.image vK, by simpa using htopK⟩⟩
    have hfr_le : Module.finrank K QK ≤ Fintype.card ι := by
      rw [← (Submodule.topEquiv : (⊤ : Submodule K QK) ≃ₗ[K] QK).finrank_eq, ← htopK]
      exact (finrank_span_le_card (Set.range vK)).trans
        (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
    -- Part 2: Exhibit `M` linearly independent elements in `QK`.
    have hinj_coe : Function.Injective (PadicInt.Coe.ringHom : ℤ_[r] →+* K) :=
      Subtype.coe_injective
    set pK : K[X] := p.map PadicInt.Coe.ringHom
    set qK : K[X] := q.map PadicInt.Coe.ringHom
    set fK : K[X] := Polynomial.X ^ r + Polynomial.C (A : K)
    have hNK_eq : Nφ.map PadicInt.Coe.ringHom = pK ^ 2 - qK ^ 2 * fK := by
      simp [Nφ, pK, qK, fK, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_add, Polynomial.map_X]
    have hNK_deg : (pK ^ 2 - qK ^ 2 * fK).natDegree = M := by
      rw [← hNK_eq]
      exact Polynomial.natDegree_map_eq_of_injective hinj_coe Nφ
    have hNK_ne : pK ^ 2 - qK ^ 2 * fK ≠ 0 := by
      rw [← hNK_eq]
      intro h0
      exact hNφ_ne (Polynomial.map_injective _ hinj_coe (h0.trans (Polynomial.map_zero _).symm))
    let g : K[X] := EuclideanDomain.gcd pK qK
    obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left pK qK
    obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right pK qK
    change pK = g * p₁ at hp₁
    change qK = g * q₁ at hq₁
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hpK0 : pK = 0 := by rw [hp₁, hg0, zero_mul]
      exact hp_ne (Polynomial.map_injective _ hinj_coe (hpK0.trans (Polynomial.map_zero _).symm))
    let u₀ : K[X] := EuclideanDomain.gcdA pK qK
    let v₀ : K[X] := EuclideanDomain.gcdB pK qK
    have hbez : u₀ * p₁ + v₀ * q₁ = 1 := by
      have hab : g = pK * u₀ + qK * v₀ := EuclideanDomain.gcd_eq_gcd_ab pK qK
      have hmul : g * 1 = g * (u₀ * p₁ + v₀ * q₁) := by
        calc g * 1 = pK * u₀ + qK * v₀ := by rw [mul_one]; exact hab
          _ = (g * p₁) * u₀ + (g * q₁) * v₀ := by rw [← hp₁, ← hq₁]
          _ = g * (u₀ * p₁ + v₀ * q₁) := by ring
      exact (mul_right_inj' hg_ne).mp hmul.symm
    set Δ₁ : K[X] := p₁ ^ 2 - q₁ ^ 2 * fK
    have hfac_NK : pK ^ 2 - qK ^ 2 * fK = g ^ 2 * Δ₁ := by
      rw [hp₁, hq₁]
      ring
    have hΔ₁_ne : Δ₁ ≠ 0 := fun h0 => hNK_ne (by rw [hfac_NK, h0, mul_zero])
    have hgΔ_ne : g * Δ₁ ≠ 0 := mul_ne_zero hg_ne hΔ₁_ne
    have hM_sum : M = (g * Δ₁).natDegree + g.natDegree := by
      rw [← hNK_deg, hfac_NK, show g ^ 2 * Δ₁ = (g * Δ₁) * g by ring,
        Polynomial.natDegree_mul hgΔ_ne hg_ne]
    let u_ind : Fin (g * Δ₁).natDegree ⊕ Fin g.natDegree → QK :=
      Sum.elim
        (fun i => Ideal.Quotient.mk (Ideal.span {φK})
          (AdjoinRoot.of (poly K r (A : K)) (Polynomial.X ^ (i : ℕ))))
        (fun j => Ideal.Quotient.mk (Ideal.span {φK})
          (AdjoinRoot.of (poly K r (A : K)) (Polynomial.X ^ (j : ℕ)) * CoordRing.y K r (A : K)))
    have hli_u : LinearIndependent K u_ind := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_sum_type] at hc
      set h : K[X] := ∑ i : Fin (g * Δ₁).natDegree, Polynomial.C (c (Sum.inl i)) * Polynomial.X ^ (i : ℕ)
      set k : K[X] := ∑ j : Fin g.natDegree, Polynomial.C (c (Sum.inr j)) * Polynomial.X ^ (j : ℕ)
      have hmem_span : AdjoinRoot.of (poly K r (A : K)) h
          + AdjoinRoot.of (poly K r (A : K)) k * CoordRing.y K r (A : K) ∈ Ideal.span {φK} := by
        have hof_C : ∀ x : K, AdjoinRoot.of (poly K r (A : K)) (Polynomial.C x)
            = algebraMap K RK x := fun x => by
          rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        convert hc using 1
        simp only [h, k, map_add, map_sum, Finset.sum_mul, u_ind, Sum.elim_inl, Sum.elim_inr]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul (AdjoinRoot.of _), hof_C, map_mul (Ideal.Quotient.mk _), Algebra.smul_def]
          rfl
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul (AdjoinRoot.of _), mul_assoc, hof_C, map_mul (Ideal.Quotient.mk _),
            Algebra.smul_def]
          rfl
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem_span
      obtain ⟨a, b, rfl⟩ := exists_rep z
      have hφK_rep : φK = AdjoinRoot.of (poly K r (A : K)) pK
          + AdjoinRoot.of (poly K r (A : K)) qK * AdjoinRoot.root (poly K r (A : K)) := by
        rw [show φK = iotaO r A φ from rfl, hrep]
        exact LogCM2.iotaO_rep r A p q
      have hy2 : CoordRing.y K r (A : K) ^ 2 = AdjoinRoot.of (poly K r (A : K)) fK :=
        adjoinRoot_root_sq fK
      have hprod_rep : (AdjoinRoot.of (poly K r (A : K)) pK
            + AdjoinRoot.of _ qK * AdjoinRoot.root (poly K r (A : K)))
          * (AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _)
          = AdjoinRoot.of (poly K r (A : K)) (pK * a + qK * b * fK)
            + AdjoinRoot.of _ (pK * b + qK * a) * AdjoinRoot.root _ := by
        have hy2' : AdjoinRoot.root (poly K r (A : K)) ^ 2 = AdjoinRoot.of _ fK := hy2
        simp only [map_add, map_mul]
        linear_combination (AdjoinRoot.of (poly K r (A : K)) qK
          * AdjoinRoot.of (poly K r (A : K)) b) * hy2'
      rw [hφK_rep, hprod_rep] at hz
      obtain ⟨hh_eq, hk_eq⟩ := rep_ext hz
      have hk_dvd : g ∣ k := ⟨a * q₁ + b * p₁, by rw [hk_eq, hp₁, hq₁]; ring⟩
      have hk_coeff : ∀ m : ℕ, k.coeff m =
          if hm : m < g.natDegree then c (Sum.inr ⟨m, hm⟩) else 0 := by
        intro m
        have hcs : ∀ (s : Finset (Fin g.natDegree)) (F : Fin g.natDegree → K[X]),
            (∑ j ∈ s, F j).coeff m = ∑ j ∈ s, (F j).coeff m := by
          intro s F
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ih => rw [Finset.sum_insert hx, Polynomial.coeff_add, ih, Finset.sum_insert hx]
        simp only [k, hcs, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hm
        · rw [Finset.sum_eq_single ⟨m, hm⟩
            (fun j _ hj => by
              rw [ite_eq_right_iff.mpr fun heq => False.elim (hj (Fin.ext heq.symm)), mul_zero])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
        · refine Finset.sum_eq_zero fun j _ => ?_
          rw [ite_eq_right_iff.mpr fun heq => by have := j.isLt; omega, mul_zero]
      have hk0 : k = 0 := by
        by_contra hk_ne
        have hle := Polynomial.natDegree_le_of_dvd hk_dvd hk_ne
        have hlt : k.natDegree < g.natDegree := by
          have h0 : k.coeff k.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hk_ne
          rw [hk_coeff] at h0
          by_contra hnlt
          rw [dite_eq_right_iff.mpr fun h => absurd h hnlt] at h0
          exact h0 rfl
        omega
      have haq_bp : a * q₁ + b * p₁ = 0 := by
        have h1 : g * (a * q₁ + b * p₁) = 0 := by
          calc g * (a * q₁ + b * p₁) = pK * b + qK * a := by rw [hp₁, hq₁]; ring
            _ = k := hk_eq.symm
            _ = 0 := hk0
        exact (mul_eq_zero.mp h1).resolve_left hg_ne
      have hap_bqf : a * p₁ + b * q₁ * fK = (u₀ * a - v₀ * b) * Δ₁ := by
        simp only [Δ₁]
        linear_combination -(a * p₁ + b * q₁ * fK) * hbez
          + (u₀ * q₁ * fK + v₀ * p₁) * haq_bp
      have hh_dvd : g * Δ₁ ∣ h := ⟨u₀ * a - v₀ * b, by
        have h1 : h = g * (a * p₁ + b * q₁ * fK) := by rw [hh_eq, hp₁, hq₁]; ring
        rw [h1, hap_bqf]
        ring⟩
      have hh_coeff : ∀ m : ℕ, h.coeff m =
          if hm : m < (g * Δ₁).natDegree then c (Sum.inl ⟨m, hm⟩) else 0 := by
        intro m
        have hcs : ∀ (s : Finset (Fin (g * Δ₁).natDegree)) (F : Fin (g * Δ₁).natDegree → K[X]),
            (∑ i ∈ s, F i).coeff m = ∑ i ∈ s, (F i).coeff m := by
          intro s F
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ih => rw [Finset.sum_insert hx, Polynomial.coeff_add, ih, Finset.sum_insert hx]
        simp only [h, hcs, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hm
        · rw [Finset.sum_eq_single ⟨m, hm⟩
            (fun i _ hi => by
              rw [ite_eq_right_iff.mpr fun heq => False.elim (hi (Fin.ext heq.symm)), mul_zero])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
        · refine Finset.sum_eq_zero fun i _ => ?_
          rw [ite_eq_right_iff.mpr fun heq => by have := i.isLt; omega, mul_zero]
      have hh0 : h = 0 := by
        by_contra hh_ne
        have hle := Polynomial.natDegree_le_of_dvd hh_dvd hh_ne
        have hlt : h.natDegree < (g * Δ₁).natDegree := by
          have h0 : h.coeff h.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
          rw [hh_coeff] at h0
          by_contra hnlt
          rw [dite_eq_right_iff.mpr fun h => absurd h hnlt] at h0
          exact h0 rfl
        omega
      rintro (i | j)
      · have hi := congrArg (fun P => P.coeff (i : ℕ)) hh0
        simp only [hh_coeff, i.isLt, ↓reduceDIte, Polynomial.coeff_zero] at hi
        exact hi
      · have hj := congrArg (fun P => P.coeff (j : ℕ)) hk0
        simp only [hk_coeff, j.isLt, ↓reduceDIte, Polynomial.coeff_zero] at hj
        exact hj
    have hM_le_fr : M ≤ Module.finrank K QK := by
      have hcard := hli_u.fintype_card_le_finrank
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard
      omega
    exact le_trans hM_le_fr hfr_le

end LogCH2

/-- **Smaller statement 1 (`TubeWeierstrassMod`), proved unconditionally for `r ≥ 7`.** -/
theorem tubeWeierstrassMod_proved {r : ℕ} [Fact r.Prime] (h7 : 7 ≤ r) (A : ℤ) :
    TubeWeierstrassMod r A := by
  have hp : r.Prime := Fact.out
  haveI : NeZero r := ⟨hp.ne_zero⟩
  have : Fact (Odd r) := ⟨hp.odd_of_ne_two (by omega)⟩
  intro S hS0 hSQ φ hφ hnt w hw1 hw2
  obtain ⟨p, q, hrep⟩ := OInt.exists_rep r A φ
  obtain ⟨hNφ_ne, hM1, hv⟩ := LogCH2.norm_poly_validLift h7 A hφ hnt hrep
  let M := (p ^ 2 - q ^ 2 * (Polynomial.X ^ r + Polynomial.C (A : ℤ_[r]))).natDegree
  haveI : Module.Free ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) := hφ.1
  haveI : Module.Finite ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) := hφ.2.1
  let basisB := Module.Free.chooseBasis ℤ_[r] (OInt r A ⧸ Ideal.span {φ})
  let mkₐ := Ideal.Quotient.mkₐ ℤ_[r] (Ideal.span {φ})
  have hmk_surj : Function.Surjective mkₐ := Ideal.Quotient.mk_surjective
  have hφ0 : mkₐ φ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self φ)
  have hsurj_w : Function.Surjective
      (Polynomial.aeval w : ℤ_[r][X] → OInt r A ⧸ Ideal.span {φ}) :=
    LogCH2.aeval_w_surjective_alg A mkₐ hmk_surj hw1 hw2
  let p₀ : ℤ_[r][X] := p - Polynomial.C (p.eval (-(A : ℤ_[r])))
  let R_ser : PowerSeries ℤ_[r] := S * tubeQ r A
  let Ψ : PowerSeries ℤ_[r] := tubeLift r A M p₀ q R_ser
  have hΨr : Restricted r Ψ := LogCH.restricted_tubeLift h7 A p₀ q hS0 hSQ
  have hΨdeg : ∀ d ≥ M, (r : ℤ_[r]) ∣ PowerSeries.coeff d Ψ :=
    LogCH.dvd_coeff_tubeLift_sub_eval h7 A hS0 hSQ hv
  have hu_cusp : IsUnit (p.eval (-(A : ℤ_[r]))) :=
    LogCH.isUnit_eval_neg_of_isTubeIdeal A hφ hrep
  obtain ⟨u_inv, hu_inv⟩ := hu_cusp.exists_left_inv
  obtain ⟨U₁, W₁, hUW₁⟩ := LogCH.exists_weierstrass_mod M 1 (-u_inv) Ψ hΨr hΨdeg
  have hW₁_dvd : (r : OInt r A ⧸ Ideal.span {φ}) ^ 1 ∣ Polynomial.aeval w W₁ :=
    LogCH2.dvd_aeval_weierstrass_alg h7 A hS0 hSQ mkₐ hφ0 hw1 hw2 hrep hv
      (by rw [neg_mul, hu_inv]) hUW₁
  have hcard_eq :
      Fintype.card (Module.Free.ChooseBasisIndex ℤ_[r] (OInt r A ⧸ Ideal.span {φ})) = M :=
    le_antisymm
      (LogCH2.card_le_of_dvd_aeval hsurj_w hUW₁.1 hUW₁.2.1 hW₁_dvd basisB)
      (LogCH2.norm_deg_le_card A hφ hrep basisB)
  refine ⟨M, p, q, hM1, hrep, hv, fun n c' hc' => ?_⟩
  obtain ⟨U, W, hUW⟩ := LogCH.exists_weierstrass_mod M n c' Ψ hΨr hΨdeg
  refine ⟨U, W, hUW, fun P => ?_⟩
  rcases n with _ | n'
  · rw [pow_zero]
    exact one_dvd _
  · have hW_dvd : (r : OInt r A ⧸ Ideal.span {φ}) ^ (n' + 1) ∣ Polynomial.aeval w W :=
      LogCH2.dvd_aeval_weierstrass_alg h7 A hS0 hSQ mkₐ hφ0 hw1 hw2 hrep hv hc' hUW
    exact LogCH2.trace_congr_of_surj_card hsurj_w basisB (Nat.succ_pos n') hcard_eq
      hUW.1 hUW.2.1 hW_dvd P

/-! ## 5. Closing `LOGh_weierstrass`, `LOGh_lb`, and `LOGh_abel` -/

section Construct

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **LOG-h-W (`LOGh_weierstrass`), proved unconditionally.** -/
theorem LOGh_weierstrass_proved (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) :
    TubeWeierstrassMod r A :=
  tubeWeierstrassMod_proved h7 A

/-- **LOG-h-LB (`LOGh_lb`), proved unconditionally.** -/
theorem LOGh_lb_proved (h7 : 7 ≤ r) : LagrangeBurmannMod r :=
  lagrangeBurmannMod_proved r

/-- **LOG-h (`LOGh_abel`), proved unconditionally.**
Statement copied word for word from the logarithm specification (`LOGh_abel`), with zero
extra hypotheses. For any function `φ` of `y ^ 2 = x ^ r + A` whose zeros all lie on the tube
(`(φ)` is a tube ideal), the trace of `F_m(w)` over `𝒪 / (φ)` is `0` (`1 ≤ m ≤ (r - 1) / 2`). -/
theorem LOGh_abel_proved (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) (m : ℕ)
    (hm : m ∈ Icc 1 ((r - 1) / 2)) (F : PowerSeries ℤ_[r]) (hF : IsTubePrimitive r A m F)
    (hFr : Restricted r F) (φ : OInt r A) (hφ : IsTubeIdeal r A (Ideal.span {φ}))
    (b : OInt r A ⧸ Ideal.span {φ})
    (hb : IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (Ideal.span {φ})) b) :
    Algebra.trace ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) b = 0 :=
  LOGh_abel_of_weierstrass_lb h7 A hA m hm F hF hFr φ hφ b hb
    (tubeWeierstrassMod_proved h7 A) (lagrangeBurmannMod_proved r)

end Construct

end GenFermat.Bridge
