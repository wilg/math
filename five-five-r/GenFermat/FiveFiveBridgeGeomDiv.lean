/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeDescentKernel
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Geometric `r`-divisibility of `J` and unconditional `G03w` and `G13w`

Skeleton targets: `G03w_descent_injective_J` and `G13w_descent_injective_J_local` in the bridge
specification.

This module proves `GenFermat.Bridge.geomDivisible_charZero`: over any field `K` of characteristic `0`,
for any odd prime `r` and smooth parameter `A : K`, the group `J(K̄, r, A)` is `r`-divisible
(`GeomDivisible K r A`). Combining this with `GenFermat.Bridge.descent_injective_of_geomDivisible`
(`GenFermat/FiveFiveBridgeDescentKernel.lean`) yields unconditional proofs of
`G03w_descent_injective_J_proved` and `G13w_descent_injective_J_local_proved`.

Method (elementary, using Hilbert's Nullstellensatz, Krull's height theorem, and Dedekind
factorization):
1. Over an algebraically closed field `F`, `k < n` polynomials in `n` variables that vanish at `0`
   have a common nontrivial zero `v ≠ 0` (`exists_ne_zero_eval_eq_zero_of_lt_card`).
2. Applying (1) to the `r × r` multiplication matrix of `CoordRingY F r a` over `F[X]` gives, for
   every `y₀ : F`, elements `z : CoordRingY F r a` and `w : F[X]` (`w ≠ 0`) with
   `Algebra.norm F[X] z = (X - C y₀) * w ^ r` (Tsen's norm representation).
3. Every nonzero prime ideal `P` of `CoordRingY F r a` satisfies
   `∏ g : ScaleGrp F r, g • P = Ideal.span {of (X - C y₀)}` for some `y₀ : F`; comparing this
   with (2) and applying an inductive Dedekind-domain orbit cancellation lemma shows that
   `J.lam ζ hζ` is surjective on `J F r a` for every primitive `r`-th root of unity `ζ : F`.
4. Using `∑ j < r, T ^ j = 0` (`J.sum_zeta_iterate`) and the cyclotomic norm identity
   `∏_{1 ≤ k < r} (1 - X ^ k) ≡ r (mod ∑_{j < r} X ^ j)` in `ℤ[X]`, surjectivity of `1 - T ^ k`
   for `1 ≤ k < r` implies surjectivity of `r • ·` on `J F r a`.

Complete proofs; no new public definitions beyond those in
`GenFermat/FiveFiveBridgeDescentKernel.lean`; no case of `GenFermat.Conjecture` follows by itself.
-/

@[expose] public section

open Polynomial GenFermat.OddHyperelliptic
open scoped nonZeroDivisors Pointwise

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GenFermat.Bridge

/-! ## 1. Common nontrivial zero of `k < n` polynomials vanishing at `0` -/

section NullstellensatzZero

private theorem exists_ne_zero_eval_eq_zero_of_lt {F : Type*} [Field F] [IsAlgClosed F]
    {k n : ℕ} (hkn : k < n) (f : Fin k → MvPolynomial (Fin n) F)
    (hf0 : ∀ i, MvPolynomial.eval (0 : Fin n → F) (f i) = 0) :
    ∃ v : Fin n → F, v ≠ 0 ∧ ∀ i, MvPolynomial.eval v (f i) = 0 := by
  classical
  by_contra hnone
  push Not at hnone
  let s : Finset (MvPolynomial (Fin n) F) := Finset.univ.image f
  let I : Ideal (MvPolynomial (Fin n) F) := Ideal.span (s : Set (MvPolynomial (Fin n) F))
  let m0 : Ideal (MvPolynomial (Fin n) F) :=
    MvPolynomial.vanishingIdeal F ({(0 : Fin n → F)} : Set (Fin n → F))
  have haeval_eq : ∀ (x : Fin n → F) (p : MvPolynomial (Fin n) F),
      MvPolynomial.aeval x p = MvPolynomial.eval x p := fun x p => rfl
  have hm0_eq : m0 = RingHom.ker (MvPolynomial.eval (0 : Fin n → F)) := by
    ext p
    simp [m0, MvPolynomial.mem_vanishingIdeal_iff, haeval_eq]
  haveI hm0_prime : m0.IsPrime := by
    rw [hm0_eq]
    exact RingHom.ker_isPrime _
  have hI_le_m0 : I ≤ m0 := by
    rw [Ideal.span_le]
    rintro p hp
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp
    obtain ⟨i, rfl⟩ := hp
    show f i ∈ m0
    rw [hm0_eq, RingHom.mem_ker]
    exact hf0 i
  have hzl : MvPolynomial.zeroLocus F I = {(0 : Fin n → F)} := by
    ext v
    simp only [Set.mem_singleton_iff, MvPolynomial.mem_zeroLocus_iff, haeval_eq]
    constructor
    · intro hv
      by_contra hv0
      obtain ⟨i, hi⟩ := hnone v hv0
      exact hi (hv (f i) (Ideal.subset_span (by simp [s])))
    · rintro rfl p hp
      have hp0 := hI_le_m0 hp
      rw [hm0_eq, RingHom.mem_ker] at hp0
      exact hp0
  have hrad : I.radical = m0 := by
    have hns := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := F) (K := F) I
    rw [hzl] at hns
    exact hns.symm
  have hm0_min : m0 ∈ I.minimalPrimes := by
    refine ⟨⟨hm0_prime, hI_le_m0⟩, fun P hP _ => ?_⟩
    haveI : P.IsPrime := hP.1
    calc m0 = I.radical := hrad.symm
      _ ≤ P.radical := Ideal.radical_mono hP.2
      _ = P := hP.1.radical
  have hht_le : m0.height ≤ (k : ℕ∞) := by
    calc m0.height ≤ (s.card : ℕ∞) :=
          Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm0_min
      _ ≤ (k : ℕ∞) := by
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  -- Lower bound `n ≤ m0.height` via the explicit chain of `n + 1` prime ideals `Q 0 < ... < Q n = m0`:
  let π : ℕ → MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F := fun j =>
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin n => if (i : ℕ) < j then 0 else MvPolynomial.X i)
  let Q : ℕ → Ideal (MvPolynomial (Fin n) F) := fun j => RingHom.ker (π j)
  have hQ_prime : ∀ j, (Q j).IsPrime := fun j => RingHom.ker_isPrime (π j)
  have hπ_comp : ∀ j, (π (j + 1)).comp (π j) = π (j + 1) := by
    intro j
    apply MvPolynomial.ringHom_ext
    · intro c; simp [π]
    · intro i
      simp only [RingHom.comp_apply, π, MvPolynomial.eval₂Hom_X']
      by_cases h1 : (i : ℕ) < j
      · have h2 : (i : ℕ) < j + 1 := by omega
        simp [h1, h2]
      · simp [h1]
  have hQ_lt : ∀ j, j < n → Q j < Q (j + 1) := by
    intro j hj
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      have := congrArg (fun φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F => φ p)
        (hπ_comp j)
      simp only [RingHom.comp_apply] at this
      rw [← this, hp, map_zero]
    · intro heq
      have hmem : MvPolynomial.X ⟨j, hj⟩ ∈ Q (j + 1) := by
        simp [Q, π]
      rw [← heq] at hmem
      have hnot : MvPolynomial.X ⟨j, hj⟩ ∉ Q j := by
        simp [Q, π, MvPolynomial.X_ne_zero]
      exact hnot hmem
  have hQ_height : ∀ j, j ≤ n → (j : ℕ∞) ≤ (Q j).height := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      haveI : (Q j).IsPrime := hQ_prime j
      haveI : (Q (j + 1)).IsPrime := hQ_prime (j + 1)
      have hle := ih (by omega)
      calc ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ (Q j).height + 1 := by gcongr
        _ ≤ (Q (j + 1)).height := Ideal.height_add_one_le_of_lt_of_isPrime (hQ_lt j (by omega))
  have hQn : Q n = m0 := by
    rw [hm0_eq]
    ext p
    have hπn : π n = MvPolynomial.C.comp (MvPolynomial.eval (0 : Fin n → F)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [π]
      · intro i; simp [π]
    simp only [Q, RingHom.mem_ker, hπn, RingHom.comp_apply]
    exact ⟨fun h => MvPolynomial.C_injective (Fin n) F (h.trans (map_zero MvPolynomial.C).symm),
      fun h => by rw [h, map_zero]⟩
  have hn_le_k : (n : ℕ∞) ≤ (k : ℕ∞) := by
    calc (n : ℕ∞) ≤ (Q n).height := hQ_height n le_rfl
      _ = m0.height := by rw [hQn]
      _ ≤ (k : ℕ∞) := hht_le
  have : n ≤ k := by exact_mod_cast hn_le_k
  omega

private theorem exists_ne_zero_eval_eq_zero_of_lt_card {F : Type*} [Field F] [IsAlgClosed F]
    {σ : Type*} [Fintype σ] {k : ℕ} (hk : k < Fintype.card σ)
    (f : Fin k → MvPolynomial σ F)
    (hf0 : ∀ i, MvPolynomial.eval (0 : σ → F) (f i) = 0) :
    ∃ v : σ → F, v ≠ 0 ∧ ∀ i, MvPolynomial.eval v (f i) = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let f' : Fin k → MvPolynomial (Fin (Fintype.card σ)) F :=
    fun i => MvPolynomial.rename e (f i)
  have hf'0 : ∀ i, MvPolynomial.eval (0 : Fin (Fintype.card σ) → F) (f' i) = 0 := by
    intro i
    dsimp only [f']
    rw [MvPolynomial.eval_rename]
    simpa [Function.comp_def] using hf0 i
  obtain ⟨u, hu0, hu⟩ := exists_ne_zero_eval_eq_zero_of_lt hk f' hf'0
  refine ⟨u ∘ e, ?_, ?_⟩
  · intro h
    apply hu0
    ext j
    have := congrFun h (e.symm j)
    simpa [Function.comp_def] using this
  · intro i
    have hi := hu i
    dsimp only [f'] at hi
    rwa [MvPolynomial.eval_rename] at hi

end NullstellensatzZero

/-! ## 2. Tsen norm representation in `CoordRingY F r a` -/

section TsenNorm

private noncomputable def basisY' (F : Type) [Field F] (r : ℕ) [Fact (Odd r)] (a : F) :
    Module.Basis (Fin r) F[X] (CoordRingY F r a) :=
  let hm : (polyY F r a).Monic := polyY_monic (Fact.out : Odd r).pos.ne'
  have hdim : (AdjoinRoot.powerBasis' hm).dim = r :=
    (AdjoinRoot.powerBasis'_dim hm).trans natDegree_polyY
  (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hdim)

private theorem basisY'_apply {F : Type} [Field F] {r : ℕ} [Fact (Odd r)] {a : F} (j : Fin r) :
    basisY' F r a j = AdjoinRoot.root (polyY F r a) ^ (j : ℕ) := by
  simp [basisY', Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]

private theorem of_polyY_injective {F : Type} [Field F] {r : ℕ} [hodd : Fact (Odd r)] {a : F} :
    Function.Injective (AdjoinRoot.of (polyY F r a)) := by
  intro p q hpq
  have h0 : AdjoinRoot.of (polyY F r a) (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have hb0 : basisY' F r a ⟨0, hodd.out.pos⟩ = 1 := by rw [basisY'_apply]; simp
  have hsm : (p - q) • basisY' F r a ⟨0, hodd.out.pos⟩ = 0 := by
    rw [hb0, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]
    exact h0
  have hrepr := congrArg (fun z => (basisY' F r a).repr z ⟨0, hodd.out.pos⟩) hsm
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at hrepr
  exact sub_eq_zero.mp hrepr

private theorem norm_coordRingY_ne_zero'' {F : Type} [Field F] {r : ℕ} [Fact (Odd r)] {a : F}
    {z : CoordRingY F r a} (hz : z ≠ 0) :
    Algebra.norm F[X] z ≠ 0 := by
  have hz' : (swap (K := F) (ℓ := r) (A := a)).symm z ≠ 0 :=
    fun h => hz ((swap (K := F) (ℓ := r) (A := a)).symm.injective (h.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ := leadingCoeff_normY_eq_pow r a (swap.symm z) hz'
  have hc' : (Algebra.norm F[X] z).leadingCoeff = (c : F) ^ r := by simpa [normY] using hc
  exact leadingCoeff_ne_zero.mp (hc' ▸ pow_ne_zero r c.ne_zero)

private theorem exists_norm_eq_X_sub_mul_pow {F : Type} [Field F] [IsAlgClosed F]
    {r : ℕ} [hodd : Fact (Odd r)] (a y₀ : F) :
    ∃ (z : CoordRingY F r a) (w : F[X]), w ≠ 0 ∧
      Algebra.norm F[X] z = (X - C y₀) * w ^ r := by
  classical
  have hr_pos : 0 < r := hodd.out.pos
  obtain ⟨n', rfl⟩ : ∃ n', r = n' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr_pos).symm⟩
  let m : ℕ := n' + 2
  let σ := Fin (n' + 2) × Fin (m + 1)
  let R := MvPolynomial σ F
  let P : Fin (n' + 1) → R[X] := fun j =>
    ∑ d : Fin (m + 1), C (MvPolynomial.X (j.castSucc, d)) * X ^ (d : ℕ)
  let W : R[X] :=
    ∑ d : Fin (m + 1), C (MvPolynomial.X (Fin.last (n' + 1), d)) * X ^ (d : ℕ)
  let polyA : R[X] := X ^ 2 - C (MvPolynomial.C a)
  let M : Matrix (Fin (n' + 1)) (Fin (n' + 1)) R[X] :=
    Matrix.of fun i j => (if j ≤ i then (1 : R[X]) else polyA) * P (i - j)
  let Diff : R[X] := M.det - (X - C (MvPolynomial.C y₀)) * W ^ (n' + 1)
  have hdeg_P : ∀ j : Fin (n' + 1), (P j).natDegree ≤ m := by
    intro j
    refine natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp d.isLt)
  have hdeg_W : W.natDegree ≤ m := by
    refine natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp d.isLt)
  have hdeg_polyA : polyA.natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_X_pow_le 2
    · simp
  have hdeg_M : ∀ i j, (M i j).natDegree ≤ m + 2 := by
    intro i j
    dsimp only [M, Matrix.of_apply]
    refine (natDegree_mul_le).trans ?_
    have h1 : (if j ≤ i then (1 : R[X]) else polyA).natDegree ≤ 2 := by
      split_ifs
      · simp
      · exact hdeg_polyA
    have h2 := hdeg_P (i - j)
    omega
  have hdeg_det : M.det.natDegree ≤ (n' + 1) * (m + 2) := by
    rw [Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun π _ => ?_
    have hsign : (((Equiv.Perm.sign π : ℤˣ) : ℤ) • ∏ i : Fin (n' + 1), M (π i) i).natDegree ≤
        (∏ i : Fin (n' + 1), M (π i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
      · rw [h]; simp
      · rw [h]; simp
    refine hsign.trans ?_
    calc (∏ i : Fin (n' + 1), M (π i) i).natDegree
        ≤ ∑ i : Fin (n' + 1), (M (π i) i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin (n' + 1), (m + 2) := Finset.sum_le_sum fun i _ => hdeg_M (π i) i
      _ = (n' + 1) * (m + 2) := by simp
  have hdeg_rhs : ((X - C (MvPolynomial.C y₀)) * W ^ (n' + 1)).natDegree ≤ (n' + 1) * (m + 2) := by
    refine (natDegree_mul_le).trans ?_
    have h1 : (X - C (MvPolynomial.C y₀) : R[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_X_le
      · simp
    have h2 : (W ^ (n' + 1)).natDegree ≤ (n' + 1) * m :=
      (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hdeg_W)
    nlinarith
  have hdeg_Diff : Diff.natDegree ≤ (n' + 1) * (m + 2) :=
    (natDegree_sub_le _ _).trans (max_le hdeg_det hdeg_rhs)
  let k : ℕ := (n' + 1) * (m + 2) + 1
  have hk_lt : k < Fintype.card σ := by
    simp only [σ, Fintype.card_prod, Fintype.card_fin, k, m]
    nlinarith
  have hmap_P : ∀ (v : σ → F) (j : Fin (n' + 1)),
      (P j).map (MvPolynomial.eval v) =
        ∑ d : Fin (m + 1), C (v (j.castSucc, d)) * X ^ (d : ℕ) := by
    intro v j
    simp [P, Polynomial.map_sum]
  have hmap_W : ∀ (v : σ → F),
      W.map (MvPolynomial.eval v) =
        ∑ d : Fin (m + 1), C (v (Fin.last (n' + 1), d)) * X ^ (d : ℕ) := by
    intro v
    simp [W, Polynomial.map_sum]
  have hmap_Diff0 : Diff.map (MvPolynomial.eval (0 : σ → F)) = 0 := by
    let φ0 : R[X] →+* F[X] := Polynomial.mapRingHom (MvPolynomial.eval (0 : σ → F))
    change φ0 Diff = 0
    dsimp only [Diff]
    rw [map_sub, map_mul, map_pow, RingHom.map_det]
    have hW0 : φ0 W = 0 := by
      change W.map (MvPolynomial.eval (0 : σ → F)) = 0
      rw [hmap_W]
      simp
    have hM0 : φ0.mapMatrix M = 0 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, map_mul,
        Matrix.zero_apply]
      have hP0 : φ0 (P (i - j)) = 0 := by
        change (P (i - j)).map (MvPolynomial.eval (0 : σ → F)) = 0
        rw [hmap_P]
        simp
      rw [hP0, mul_zero]
    rw [hM0, Matrix.det_zero, hW0,
      zero_pow (Nat.succ_ne_zero n'), mul_zero, sub_zero]
  have hf0 : ∀ i : Fin k, MvPolynomial.eval (0 : σ → F) (Diff.coeff (i : ℕ)) = 0 := by
    intro i
    have h1 := congrArg (fun q : F[X] => q.coeff (i : ℕ)) hmap_Diff0
    simpa [Polynomial.coeff_map] using h1
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_eval_eq_zero_of_lt_card hk_lt
    (fun i : Fin k => Diff.coeff (i : ℕ)) hf0
  let φv : R[X] →+* F[X] := Polynomial.mapRingHom (MvPolynomial.eval v)
  have hDiff_v : φv Diff = 0 := by
    ext d
    change (Diff.map (MvPolynomial.eval v)).coeff d = 0
    rw [Polynomial.coeff_map]
    by_cases hd : d < k
    · exact hv ⟨d, hd⟩
    · have hcoeff0 : Diff.coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hcoeff0, map_zero]
  let z_v : CoordRingY F (n' + 1) a := ∑ j : Fin (n' + 1), (φv (P j)) • basisY' F (n' + 1) a j
  let w_v : F[X] := φv W
  have hrepr : ∀ j : Fin (n' + 1), (basisY' F (n' + 1) a).repr z_v j = φv (P j) := by
    intro j
    dsimp only [z_v]
    rw [map_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single j]
    · simp [Module.Basis.repr_self]
    · intro b _ hbj
      simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hbj)]
    · simp
  have hmat_eq : Algebra.leftMulMatrix (basisY' F (n' + 1) a) z_v = φv.mapMatrix M := by
    have hg : AdjoinRoot.root (polyY F (n' + 1) a) ^ (n' + 1) =
        algebraMap F[X] (CoordRingY F (n' + 1) a) (X ^ 2 - C a) := by
      rw [rootY_pow]; rfl
    ext i j
    rw [leftMulMatrix_pow_basis (basisY' F (n' + 1) a) _ (fun t => basisY'_apply t) _ hg z_v i j,
      hrepr (i - j)]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, map_mul]
    congr 1
    split_ifs
    · simp [φv]
    · simp only [φv, polyA, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
      rw [MvPolynomial.eval_C]
  have hnorm_eq : Algebra.norm F[X] z_v = (X - C y₀) * w_v ^ (n' + 1) := by
    have h1 : Algebra.norm F[X] z_v = (φv.mapMatrix M).det := by
      rw [Algebra.norm_eq_matrix_det (basisY' F (n' + 1) a) z_v, hmat_eq]
    have h2 : φv Diff = (φv.mapMatrix M).det - (X - C y₀) * w_v ^ (n' + 1) := by
      dsimp only [Diff, w_v]
      rw [map_sub, map_mul, map_pow, RingHom.map_det]
      congr 2
      simp only [φv, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [MvPolynomial.eval_C]
    rw [h1]
    exact sub_eq_zero.mp (h2.symm.trans hDiff_v)
  have hw_ne : w_v ≠ 0 := by
    intro hw0
    have hnorm0 : Algebra.norm F[X] z_v = 0 := by
      rw [hnorm_eq, hw0, zero_pow (Nat.succ_ne_zero n'), mul_zero]
    have hz0 : z_v = 0 := by
      by_contra hne
      exact norm_coordRingY_ne_zero'' hne hnorm0
    apply hv0
    ext ⟨idx, d⟩
    change v (idx, d) = 0
    refine Fin.lastCases ?_ ?_ idx
    · have hc : w_v.coeff (d : ℕ) = v (Fin.last (n' + 1), d) := by
        change (W.map (MvPolynomial.eval v)).coeff (d : ℕ) = _
        rw [hmap_W, finsetSum_coeff]
        rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hbd
          rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h.symm) hbd)]
        · simp
      rw [← hc, hw0, coeff_zero]
    · intro j
      have hPj0 : φv (P j) = 0 := by
        rw [← hrepr j, hz0, map_zero, Finsupp.zero_apply]
      have hc : (φv (P j)).coeff (d : ℕ) = v (j.castSucc, d) := by
        change ((P j).map (MvPolynomial.eval v)).coeff (d : ℕ) = _
        rw [hmap_P, finsetSum_coeff]
        rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hbd
          rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h.symm) hbd)]
        · simp
      rw [← hc, hPj0, coeff_zero]
  exact ⟨z_v, w_v, hw_ne, hnorm_eq⟩

end TsenNorm

/-! ## 3. Dedekind orbit cancellation and surjectivity of `J.lam` over algebraically closed fields -/

section LamSurjective

private theorem card_scaleGrp_prime' {F : Type} [Field F] {r : ℕ} [hr : Fact r.Prime]
    [Fact (Odd r)] {ζ : F} (hζ : IsPrimitiveRoot ζ r) :
    Fintype.card (ScaleGrp F r) = r ∧
      Function.Bijective (fun i : Fin r => ScaleGrp.mk hζ.toRootsOfUnity ^ (i : ℕ)) := by
  haveI : NeZero r := ⟨hr.out.ne_zero⟩
  let g₀ : ScaleGrp F r := ScaleGrp.mk hζ.toRootsOfUnity
  have hg₀ : g₀.val = ζ := hζ.val_toRootsOfUnity_coe
  have hval_pow : ∀ k : ℕ, (g₀ ^ k).val = ζ ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ScaleGrp.val_mul, ih, hg₀, pow_succ]
  have hbij : Function.Bijective (fun i : Fin r => g₀ ^ (i : ℕ)) := by
    refine ⟨fun i j hij => ?_, fun g => ?_⟩
    · dsimp only at hij
      by_contra hne
      have hpow_ne : ∀ {a b : Fin r}, (a : ℕ) < (b : ℕ) → g₀ ^ (a : ℕ) ≠ g₀ ^ (b : ℕ) := by
        intro a b hlt heq
        have h1 : g₀ ^ (b : ℕ) = g₀ ^ ((b : ℕ) - (a : ℕ)) * g₀ ^ (a : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel hlt.le]
        have hpow1 : g₀ ^ ((b : ℕ) - (a : ℕ)) = 1 :=
          mul_right_cancel (by rw [← h1, heq, one_mul])
        have hv : ζ ^ ((b : ℕ) - (a : ℕ)) = 1 := by
          have := congrArg ScaleGrp.val hpow1
          rwa [hval_pow, ScaleGrp.val_one] at this
        exact hζ.pow_ne_one_of_pos_of_lt (Nat.sub_pos_of_lt hlt).ne' (by omega) hv
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hpow_ne hlt hij
      · exact hpow_ne hlt hij.symm
    · obtain ⟨i, hi, hgi⟩ := hζ.eq_pow_of_pow_eq_one (rou_pow g)
      refine ⟨⟨i, hi⟩, ScaleGrp.ext ?_⟩
      rw [hval_pow, hgi.symm]
  exact ⟨(Fintype.card_of_bijective hbij).symm.trans (Fintype.card_fin r), hbij⟩

private theorem isIntegralClosure_coordRingY'' {F : Type} [Field F] {r : ℕ} [Fact (Odd r)]
    {a : F} [IsSmooth F r a] :
    letI : Algebra (FractionRing F[X]) (FractionRing (CoordRingY F r a)) :=
      FractionRing.liftAlgebra F[X] (FractionRing (CoordRingY F r a))
    IsIntegralClosure (CoordRingY F r a) F[X] (FractionRing (CoordRingY F r a)) := by
  letI : Algebra (FractionRing F[X]) (FractionRing (CoordRingY F r a)) :=
    FractionRing.liftAlgebra F[X] (FractionRing (CoordRingY F r a))
  refine ⟨IsFractionRing.injective (CoordRingY F r a) (FractionRing (CoordRingY F r a)),
    fun {x} => ⟨fun hx => IsIntegrallyClosed.isIntegral_iff.mp hx.tower_top, fun ⟨y, hy⟩ => ?_⟩⟩
  rw [← hy]
  exact (Algebra.IsIntegral.isIntegral (R := F[X]) y).map
    (IsScalarTower.toAlgHom F[X] (CoordRingY F r a) (FractionRing (CoordRingY F r a)))

attribute [local instance] FractionRing.liftAlgebra in
private theorem prod_smul_eq_of_norm' {F : Type} [Field F] {r : ℕ} [hr : Fact r.Prime]
    [Fact (Odd r)] {a : F} [IsSmooth F r a] {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    (z : CoordRingY F r a) :
    ∏ g : ScaleGrp F r, g • z = AdjoinRoot.of (polyY F r a) (Algebra.norm F[X] z) := by
  classical
  have : IsGaloisGroup (ScaleGrp F r) F[X] (CoordRingY F r a) := isGaloisGroup_scale (A := a) hζ
  let : MulSemiringAction (ScaleGrp F r) (FractionRing (CoordRingY F r a)) :=
    IsFractionRing.mulSemiringAction (ScaleGrp F r) (CoordRingY F r a)
      (FractionRing (CoordRingY F r a))
  have : IsGalois (FractionRing F[X]) (FractionRing (CoordRingY F r a)) :=
    IsGaloisGroup.isGalois (ScaleGrp F r) (FractionRing F[X]) (FractionRing (CoordRingY F r a))
  have : FiniteDimensional (FractionRing F[X]) (FractionRing (CoordRingY F r a)) :=
    IsGaloisGroup.finiteDimensional (ScaleGrp F r) (FractionRing F[X])
      (FractionRing (CoordRingY F r a))
  have hsmul_alg : ∀ (g : ScaleGrp F r) (s : CoordRingY F r a),
      g • algebraMap (CoordRingY F r a) (FractionRing (CoordRingY F r a)) s =
        algebraMap (CoordRingY F r a) (FractionRing (CoordRingY F r a)) (g • s) := by
    intro g s; simp [← algebraMap.coe_smul']
  let toGal : ScaleGrp F r →*
      (FractionRing (CoordRingY F r a) ≃ₐ[FractionRing F[X]] FractionRing (CoordRingY F r a)) :=
    MulSemiringAction.toAlgAut (ScaleGrp F r) (FractionRing F[X])
      (FractionRing (CoordRingY F r a))
  have htoGal_inj : Function.Injective toGal := by
    intro g₁ g₂ h
    apply eq_of_smul_eq_smul (α := CoordRingY F r a)
    intro s
    apply IsFractionRing.injective (CoordRingY F r a) (FractionRing (CoordRingY F r a))
    rw [← hsmul_alg, ← hsmul_alg]
    exact congrArg (fun σ => σ (algebraMap (CoordRingY F r a) _ s)) h
  have hcardG : Fintype.card (ScaleGrp F r) = r := (card_scaleGrp_prime' hζ).1
  have hfinrank : Module.finrank (FractionRing F[X]) (FractionRing (CoordRingY F r a)) = r := by
    rw [← IsGaloisGroup.card_eq_finrank (ScaleGrp F r) (FractionRing F[X])
      (FractionRing (CoordRingY F r a)), Nat.card_eq_fintype_card, hcardG]
  have hcardGal : Fintype.card
      (FractionRing (CoordRingY F r a) ≃ₐ[FractionRing F[X]] FractionRing (CoordRingY F r a)) = r := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfinrank]
  have htoGal_bij : Function.Bijective toGal :=
    (Fintype.bijective_iff_injective_and_card toGal).mpr ⟨htoGal_inj, hcardG.trans hcardGal.symm⟩
  have : IsIntegralClosure (CoordRingY F r a) F[X] (FractionRing (CoordRingY F r a)) :=
    isIntegralClosure_coordRingY''
  have : IsLocalization (Algebra.algebraMapSubmonoid (CoordRingY F r a) F[X]⁰)
      (FractionRing (CoordRingY F r a)) :=
    IsIntegralClosure.isLocalization F[X] (FractionRing F[X])
      (FractionRing (CoordRingY F r a)) (CoordRingY F r a)
  apply IsFractionRing.injective (CoordRingY F r a) (FractionRing (CoordRingY F r a))
  rw [map_prod, ← AdjoinRoot.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F[X] (CoordRingY F r a) (FractionRing (CoordRingY F r a)),
    IsScalarTower.algebraMap_apply F[X] (FractionRing F[X]) (FractionRing (CoordRingY F r a)),
    ← Algebra.norm_localization (Rₘ := FractionRing F[X])
      (Sₘ := FractionRing (CoordRingY F r a)) F[X] F[X]⁰ z,
    Algebra.norm_eq_prod_automorphisms]
  exact Fintype.prod_bijective toGal htoGal_bij _ _ fun g => (hsmul_alg g z).symm

/-- Inductive Dedekind-domain orbit cancellation: if `act` is an ideal automorphism of order
dividing `r > 0` and `∏_{j < r} act^[j] A = ∏_{j < r} act^[j] B` for nonzero ideals `A, B`,
then `A * U * act V = B * V * act U` for some nonzero ideals `U, V`. -/
private theorem exists_mul_act_eq_of_prod_act_eq {R : Type*} [CommRing R]
    [IsDedekindDomain R] {r : ℕ} (hr : 0 < r) (act : Ideal R ≃* Ideal R)
    (hact_r : ∀ I : Ideal R, (act^[r]) I = I)
    (hact_ne : ∀ I : Ideal R, I ≠ ⊥ → act I ≠ ⊥) :
    ∀ {A B : Ideal R}, A ≠ ⊥ → B ≠ ⊥ →
      (∏ j : Fin r, (act^[(j : ℕ)]) A) = ∏ j : Fin r, (act^[(j : ℕ)]) B →
      ∃ U V : Ideal R, U ≠ ⊥ ∧ V ≠ ⊥ ∧ A * U * act V = B * V * act U := by
  classical
  haveI : NeZero r := ⟨hr.ne'⟩
  have hact_iter_ne : ∀ (k : ℕ) (I : Ideal R), I ≠ ⊥ → (act^[k]) I ≠ ⊥ := by
    intro k I hI
    induction k with
    | zero => simpa using hI
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hact_ne _ ih
  have hact_iter_mul : ∀ (k : ℕ) (I J : Ideal R),
      (act^[k]) (I * J) = (act^[k]) I * (act^[k]) J := by
    intro k I J
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_mul]
  have hact_iter_one : ∀ (k : ℕ), (act^[k]) (1 : Ideal R) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_one]
  have hact_mod : ∀ (n : ℕ) (I : Ideal R), (act^[n]) I = (act^[n % r]) I := by
    intro n I
    conv_lhs => rw [← Nat.div_add_mod n r]
    generalize n / r = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_assoc, add_comm r, ← add_assoc, Function.iterate_add_apply, hact_r]
      exact ih
  have hact_iter_dvd : ∀ (k : ℕ) {I J : Ideal R}, I ∣ J → (act^[k]) I ∣ (act^[k]) J := by
    intro k I J ⟨C, hC⟩
    exact ⟨(act^[k]) C, by rw [hC, hact_iter_mul]⟩
  have hprod_shift : ∀ (Q : Ideal R) (s : ℕ),
      (∏ j : Fin r, (act^[(j : ℕ)]) ((act^[s]) Q)) = ∏ j : Fin r, (act^[(j : ℕ)]) Q := by
    intro Q s
    let sh : Fin r := ⟨s % r, Nat.mod_lt s hr⟩
    refine Fintype.prod_bijective (fun j : Fin r => j + sh)
      (Equiv.addRight sh).bijective _ _ fun j => ?_
    rw [← Function.iterate_add_apply, hact_mod ((j : ℕ) + s) Q]
    congr 1
    show ((j : ℕ) + s) % r = ((j + sh : Fin r) : ℕ)
    simp [sh, Fin.val_add]
  have htelescope : ∀ (Q' : Ideal R) (k : ℕ),
      (act^[k]) Q' * (∏ i ∈ Finset.range k, (act^[i]) Q') =
        Q' * act (∏ i ∈ Finset.range k, (act^[i]) Q') := by
    intro Q' k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.prod_empty, mul_one,
        map_one]
    | succ k ih =>
      rw [Finset.prod_range_succ, map_mul]
      calc (act^[k + 1]) Q' * ((∏ i ∈ Finset.range k, (act^[i]) Q') * (act^[k]) Q')
          = (act^[k + 1]) Q' * ((act^[k]) Q' * ∏ i ∈ Finset.range k, (act^[i]) Q') := by ring
        _ = (act^[k + 1]) Q' * (Q' * act (∏ i ∈ Finset.range k, (act^[i]) Q')) := by rw [ih]
        _ = Q' * (act (∏ i ∈ Finset.range k, (act^[i]) Q') * act ((act^[k]) Q')) := by
            rw [Function.iterate_succ_apply']; ring
  -- Strong induction on the number of prime factors of `A`:
  suffices hmain : ∀ (m : ℕ) {A B : Ideal R},
      (UniqueFactorizationMonoid.normalizedFactors A).card = m →
      A ≠ ⊥ → B ≠ ⊥ →
      (∏ j : Fin r, (act^[(j : ℕ)]) A) = ∏ j : Fin r, (act^[(j : ℕ)]) B →
      ∃ U V : Ideal R, U ≠ ⊥ ∧ V ≠ ⊥ ∧ A * U * act V = B * V * act U by
    intro A B hA hB hprod
    exact hmain _ rfl hA hB hprod
  intro m
  induction m with
  | zero =>
    intro A B hcard hA hB hprod
    have hA_nf : UniqueFactorizationMonoid.normalizedFactors A = 0 :=
      Multiset.card_eq_zero.mp hcard
    have hA1 : A = 1 := by
      have h1 := Ideal.prod_normalizedFactors_eq_self hA
      rw [hA_nf, Multiset.prod_zero] at h1
      exact h1.symm
    rw [hA1] at hprod
    have hprod1 : ∏ j : Fin r, (act^[(j : ℕ)]) B = 1 := by
      rw [← hprod]
      exact Finset.prod_eq_one fun j _ => hact_iter_one (j : ℕ)
    have hB_dvd : B ∣ 1 := by
      rw [← hprod1]
      have h0 : B = (act^[((0 : Fin r) : ℕ)]) B := by simp
      rw [h0]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin r))
    have hB1 : B = 1 := (Ideal.isUnit_iff.mp (isUnit_of_dvd_one hB_dvd)).trans Ideal.one_eq_top.symm
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    rw [hA1, hB1]
  | succ m ih =>
    intro A B hcard hA hB hprod
    have hnf_ne : UniqueFactorizationMonoid.normalizedFactors A ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; exact Nat.zero_ne_add_one m hcard
    obtain ⟨Q, hQ_mem⟩ := Multiset.exists_mem_of_ne_zero hnf_ne
    have hQ_prime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ_mem
    have hQ_dvd_A : Q ∣ A := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ_mem
    obtain ⟨A', hA_eq⟩ := hQ_dvd_A
    have hQ_ne : Q ≠ ⊥ := hQ_prime.ne_zero
    have hA'_ne : A' ≠ ⊥ := fun h0 => hA (by rw [hA_eq, h0, Ideal.mul_bot])
    have hcard_A' : (UniqueFactorizationMonoid.normalizedFactors A').card = m := by
      have hrel := UniqueFactorizationMonoid.normalizedFactors_mul hQ_ne hA'_ne
      have hcard_eq : (UniqueFactorizationMonoid.normalizedFactors (Q * A')).card =
          (UniqueFactorizationMonoid.normalizedFactors Q).card +
            (UniqueFactorizationMonoid.normalizedFactors A').card := by
        rw [hrel, Multiset.card_add]
      have hQ_card : (UniqueFactorizationMonoid.normalizedFactors Q).card = 1 := by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hQ_prime.irreducible,
          Multiset.card_singleton]
      rw [← hA_eq, hcard, hQ_card] at hcard_eq
      omega
    have hQ_dvd_prodB : Q ∣ ∏ j : Fin r, (act^[(j : ℕ)]) B := by
      rw [← hprod]
      have h0 : Q ∣ (act^[((0 : Fin r) : ℕ)]) A := by simpa using ⟨A', hA_eq⟩
      exact h0.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin r)))
    have hQ_isPrime : Q.IsPrime := Ideal.isPrime_of_prime hQ_prime
    obtain ⟨k, _, hQ_le_kB⟩ := hQ_isPrime.prod_le.mp (Ideal.dvd_iff_le.mp hQ_dvd_prodB)
    have hQ_dvd_kB : Q ∣ (act^[(k : ℕ)]) B := Ideal.dvd_iff_le.mpr hQ_le_kB
    let s : ℕ := r - (k : ℕ)
    let Q' : Ideal R := (act^[s]) Q
    have hks : (k : ℕ) + s = r := Nat.add_sub_of_le (Nat.le_of_lt k.isLt)
    have hsk : s + (k : ℕ) = r := by omega
    have hact_k_Q' : (act^[(k : ℕ)]) Q' = Q := by
      dsimp only [Q']
      rw [← Function.iterate_add_apply, hks, hact_r]
    have hQ'_dvd_B : Q' ∣ B := by
      have h1 := hact_iter_dvd s hQ_dvd_kB
      rw [← Function.iterate_add_apply, hsk, hact_r] at h1
      exact h1
    obtain ⟨B', hB_eq⟩ := hQ'_dvd_B
    have hQ'_ne : Q' ≠ ⊥ := hact_iter_ne s Q hQ_ne
    have hB'_ne : B' ≠ ⊥ := fun h0 => hB (by rw [hB_eq, h0, Ideal.mul_bot])
    have hprod_Q : (∏ j : Fin r, (act^[(j : ℕ)]) Q') = ∏ j : Fin r, (act^[(j : ℕ)]) Q :=
      hprod_shift Q s
    have hprod_Q_ne : (∏ j : Fin r, (act^[(j : ℕ)]) Q) ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hact_iter_ne (j : ℕ) Q hQ_ne
    have hprod_A'B' : (∏ j : Fin r, (act^[(j : ℕ)]) A') = ∏ j : Fin r, (act^[(j : ℕ)]) B' := by
      apply mul_left_cancel₀ hprod_Q_ne
      have hL : (∏ j : Fin r, (act^[(j : ℕ)]) Q) * (∏ j : Fin r, (act^[(j : ℕ)]) A') =
          ∏ j : Fin r, (act^[(j : ℕ)]) A := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hA_eq, hact_iter_mul]
      have hR : (∏ j : Fin r, (act^[(j : ℕ)]) Q) * (∏ j : Fin r, (act^[(j : ℕ)]) B') =
          ∏ j : Fin r, (act^[(j : ℕ)]) B := by
        rw [← hprod_Q, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hB_eq, hact_iter_mul]
      rw [hL, hR, hprod]
    obtain ⟨U', V', hU'_ne, hV'_ne, hUV'⟩ := ih hcard_A' hA'_ne hB'_ne hprod_A'B'
    let W : Ideal R := ∏ i ∈ Finset.range (k : ℕ), (act^[i]) Q'
    have hW_ne : W ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun i _ => hact_iter_ne i Q' hQ'_ne
    have hQW : Q * W = Q' * act W := by
      have ht := htelescope Q' (k : ℕ)
      rwa [hact_k_Q'] at ht
    refine ⟨U' * W, V', mul_ne_zero hU'_ne hW_ne, hV'_ne, ?_⟩
    rw [hA_eq, hB_eq, map_mul]
    calc (Q * A') * (U' * W) * act V'
        = (Q * W) * (A' * U' * act V') := by ring
      _ = (Q' * act W) * (B' * V' * act U') := by rw [hQW, hUV']
      _ = (Q' * B') * V' * (act U' * act W) := by ring

/-- Evaluation ring hom `CoordRingY F r a →+* F` at a point `(x₀, y₀)` with `x₀ ^ r = y₀ ^ 2 - a`. -/
private noncomputable def evalCoordY {F : Type} [Field F] {r : ℕ} {a : F}
    (x₀ y₀ : F) (hxy : x₀ ^ r = y₀ ^ 2 - a) : CoordRingY F r a →+* F :=
  AdjoinRoot.lift (Polynomial.evalRingHom y₀) x₀ (by
    simp only [polyY, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hxy, sub_self])

private theorem evalCoordY_surjective {F : Type} [Field F] {r : ℕ} {a : F}
    (x₀ y₀ : F) (hxy : x₀ ^ r = y₀ ^ 2 - a) : Function.Surjective (evalCoordY (a := a) x₀ y₀ hxy) :=
  fun c => ⟨AdjoinRoot.of (polyY F r a) (C c), by simp [evalCoordY]⟩

private theorem smul_ker_evalCoordY {F : Type} [Field F] {r : ℕ} [Fact (Odd r)] {a : F}
    (g : ScaleGrp F r) (x₀ y₀ : F) (hxy : x₀ ^ r = y₀ ^ 2 - a) :
    g • RingHom.ker (evalCoordY (a := a) x₀ y₀ hxy) =
      RingHom.ker (evalCoordY (a := a) (g⁻¹.val * x₀) y₀ (by
        rw [mul_pow, rou_pow, one_mul, hxy])) := by
  have hcomp : ∀ z : CoordRingY F r a,
      evalCoordY (a := a) x₀ y₀ hxy (g⁻¹ • z) =
        evalCoordY (a := a) (g⁻¹.val * x₀) y₀ (by rw [mul_pow, rou_pow, one_mul, hxy]) z := by
    intro z
    have hhom : (evalCoordY (a := a) x₀ y₀ hxy).comp
        (MulSemiringAction.toRingHom (ScaleGrp F r) (CoordRingY F r a) g⁻¹) =
        evalCoordY (a := a) (g⁻¹.val * x₀) y₀ (by rw [mul_pow, rou_pow, one_mul, hxy]) := by
      refine AdjoinRoot.ringHom_ext (RingHom.ext fun q => ?_) ?_
      · simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply]
        have hfix : g⁻¹ • AdjoinRoot.of (polyY F r a) q = AdjoinRoot.of (polyY F r a) q := by
          rw [scale_smul_def, scaleYHom_of]
        rw [hfix]
        simp [evalCoordY]
      · simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, scale_smul_root,
          map_mul]
        simp [evalCoordY]
    exact congrArg (fun φ : CoordRingY F r a →+* F => φ z) hhom
  have hsurj : Function.Surjective
      (MulSemiringAction.toRingHom (ScaleGrp F r) (CoordRingY F r a) g) :=
    fun z => ⟨g⁻¹ • z, smul_inv_smul g z⟩
  rw [Ideal.pointwise_smul_def]
  ext z
  rw [Ideal.mem_map_iff_of_surjective _ hsurj]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [RingHom.mem_ker] at hw ⊢
    rw [← hcomp, MulSemiringAction.toRingHom_apply, inv_smul_smul]
    exact hw
  · intro hz
    refine ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
    rw [RingHom.mem_ker] at hz ⊢
    rw [hcomp]
    exact hz

private theorem finset_prod_eq_iInf_of_pairwise_coprime {R : Type*} [CommRing R]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (M : ι → Ideal R)
    (hcop : Set.Pairwise (s : Set ι) fun i j => IsCoprime (M i) (M j)) :
    ∏ i ∈ s, M i = ⨅ i ∈ s, M i := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.iInf_insert]
    have ht_cop : Set.Pairwise (t : Set ι) fun i j => IsCoprime (M i) (M j) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
    rw [← ih ht_cop]
    have ha_cop : IsCoprime (M a) (∏ i ∈ t, M i) :=
      IsCoprime.prod_right fun i hi =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) (fun h => hat (h ▸ hi))
    exact Ideal.mul_eq_inf_of_isCoprime ha_cop

private theorem prod_smul_prime_eq_span {F : Type} [Field F] [IsAlgClosed F] [CharZero F]
    {r : ℕ} [hr : Fact r.Prime] [hodd : Fact (Odd r)] {a : F} [hsm : IsSmooth F r a]
    {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    (P : Ideal (CoordRingY F r a)) (hP0 : P ≠ ⊥) (hPp : P.IsPrime) :
    ∃ y₀ : F, ∏ g : ScaleGrp F r, g • P =
      Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} := by
  classical
  haveI : P.IsPrime := hPp
  let IY : Ideal F[X] := P.comap (AdjoinRoot.of (polyY F r a))
  haveI hIY_prime : IY.IsPrime := Ideal.IsPrime.comap _
  have hIY_ne_bot : IY ≠ ⊥ := by
    obtain ⟨z, hzP, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    have hn0 : Algebra.norm F[X] z ≠ 0 := norm_coordRingY_ne_zero'' hz0
    have hn_mem : Algebra.norm F[X] z ∈ IY := by
      rw [Ideal.mem_comap, ← prod_smul_eq_of_norm' hζ z]
      have h1 : (1 : ScaleGrp F r) ∈ (Finset.univ : Finset (ScaleGrp F r)) := Finset.mem_univ 1
      rw [← Finset.mul_prod_erase _ _ h1, one_smul]
      exact P.mul_mem_right _ hzP
    intro hbot
    rw [hbot, Ideal.mem_bot] at hn_mem
    exact hn0 hn_mem
  have hIY_gen_ne : Submodule.IsPrincipal.generator IY ≠ 0 := by
    intro h0
    apply hIY_ne_bot
    rw [← Ideal.span_singleton_generator IY, h0, Ideal.span_singleton_zero]
  have hIY_irred : Irreducible (Submodule.IsPrincipal.generator IY) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mpr
      ((Ideal.span_singleton_prime hIY_gen_ne).mp
        (by rwa [Ideal.span_singleton_generator IY]))
  have hdeg_pos : 0 < (Submodule.IsPrincipal.generator IY).degree := by
    by_contra hle
    have hle0 : (Submodule.IsPrincipal.generator IY).degree ≤ 0 := not_lt.mp hle
    have hnd0 : (Submodule.IsPrincipal.generator IY).natDegree = 0 :=
      natDegree_eq_zero_iff_degree_le_zero.mpr hle0
    have hdeg0 : (Submodule.IsPrincipal.generator IY).degree = 0 := by
      rw [degree_eq_natDegree hIY_gen_ne, hnd0]; rfl
    exact hIY_irred.not_isUnit (isUnit_iff_degree_eq_zero.mpr hdeg0)
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root (Submodule.IsPrincipal.generator IY)
    (ne_of_gt hdeg_pos)
  have hdvd : X - C y₀ ∣ Submodule.IsPrincipal.generator IY := dvd_iff_isRoot.mpr hy₀
  have hX_not_unit : ¬ IsUnit (X - C y₀) := by
    intro hu
    have hdeg := degree_eq_zero_of_isUnit hu
    rw [degree_X_sub_C] at hdeg
    exact one_ne_zero hdeg
  have hassoc : Associated (X - C y₀) (Submodule.IsPrincipal.generator IY) := by
    obtain ⟨u, hu⟩ := hdvd
    have hu_unit : IsUnit u := (hIY_irred.isUnit_or_isUnit hu).resolve_left hX_not_unit
    exact ⟨hu_unit.unit, hu.symm⟩
  have hIY_eq : IY = Ideal.span {X - C y₀} := by
    rw [← Ideal.span_singleton_generator IY]
    exact (Ideal.span_singleton_eq_span_singleton.mpr hassoc).symm
  have hspan_le_P : Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hmem : X - C y₀ ∈ IY := by rw [hIY_eq]; exact Ideal.subset_span rfl
    exact hmem
  refine ⟨y₀, ?_⟩
  by_cases hram : y₀ ^ 2 = a
  · -- Case 1 (ramified): `a = y₀ ^ 2`
    have hy₀_ne : y₀ ≠ 0 := by
      intro h0
      exact hsm.const_ne_zero (by rw [← hram, h0]; ring)
    let Qp : Ideal (CoordRingY F r a) :=
      Ideal.span {AdjoinRoot.root (polyY F r a), AdjoinRoot.of (polyY F r a) (X - C y₀)}
    let Qm : Ideal (CoordRingY F r a) :=
      Ideal.span {AdjoinRoot.root (polyY F r a), AdjoinRoot.of (polyY F r a) (X + C y₀)}
    have hQp_ker : Qp = RingHom.ker (evalCoordY (a := a) 0 y₀ (by
        rw [zero_pow hr.out.ne_zero, hram, sub_self])) := by
      have hle : Qp ≤ RingHom.ker (evalCoordY (a := a) 0 y₀ (by
          rw [zero_pow hr.out.ne_zero, hram, sub_self])) := by
        rw [Ideal.span_le]
        rintro u (rfl | rfl) <;> simp [evalCoordY]
      refine le_antisymm hle fun z hz => ?_
      rw [RingHom.mem_ker] at hz
      have hdecomp : z = ∑ j : Fin r, AdjoinRoot.of (polyY F r a) ((basisY' F r a).repr z j) *
          AdjoinRoot.root (polyY F r a) ^ (j : ℕ) := by
        conv_lhs => rw [← (basisY' F r a).sum_repr z]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [basisY'_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      have hq0_eval : ((basisY' F r a).repr z ⟨0, hr.out.pos⟩).eval y₀ = 0 := by
        have h1 := congrArg (evalCoordY (a := a) 0 y₀ (by
          rw [zero_pow hr.out.ne_zero, hram, sub_self])) hdecomp
        rw [hz, map_sum] at h1
        rw [Finset.sum_eq_single (⟨0, hr.out.pos⟩ : Fin r)] at h1
        · simpa [evalCoordY] using h1.symm
        · intro j _ hj
          have hj_pos : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          simp [evalCoordY, zero_pow hj_pos]
        · simp
      rw [hdecomp]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : (j : ℕ) = 0
      · have hj0 : j = ⟨0, hr.out.pos⟩ := Fin.ext hj
        subst hj0
        rw [pow_zero, mul_one]
        obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr hq0_eval
        rw [hq', map_mul]
        exact Qp.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [hk, pow_succ, ← mul_assoc]
        exact Qp.mul_mem_left _ (Ideal.subset_span (Set.mem_insert (AdjoinRoot.root (polyY F r a)) _))
    have hQp_max : Qp.IsMaximal := by
      rw [hQp_ker]
      exact RingHom.ker_isMaximal_of_surjective _ (evalCoordY_surjective 0 y₀ _)
    have hroot_mem : AdjoinRoot.root (polyY F r a) ∈ P := by
      have hpow_mem : AdjoinRoot.root (polyY F r a) ^ r ∈ P := by
        rw [rootY_pow]
        have hfac : (X ^ 2 - C a : F[X]) = (X - C y₀) * (X + C y₀) := by
          rw [← hram, map_pow]; ring
        rw [hfac, map_mul]
        exact P.mul_mem_right _ (hspan_le_P (Ideal.subset_span rfl))
      exact hPp.mem_of_pow_mem r hpow_mem
    have hP_eq_Qp : P = Qp := by
      have hQp_le_P : Qp ≤ P := by
        rw [Ideal.span_le]
        rintro u (rfl | rfl)
        · exact hroot_mem
        · exact hspan_le_P (Ideal.subset_span rfl)
      exact (hQp_max.eq_of_le hPp.ne_top hQp_le_P).symm
    have hsmul_Qp : ∀ g : ScaleGrp F r, g • Qp = Qp := by
      intro g
      rw [hQp_ker, smul_ker_evalCoordY]
      congr 2
      simp
    -- Prove `Qp ^ r = span {of (X - C y₀)}` via `Qp * Qm = span {rootY}`:
    have hpow_le : ∀ (I J : Ideal (CoordRingY F r a)) (k : ℕ), (I ⊔ J) ^ k ≤ I ^ k ⊔ J := by
      intro I J k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        refine (Ideal.mul_mono_left ih).trans ?_
        rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
        refine sup_le (sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right))
          (sup_le (Ideal.mul_le_right.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))
    have hQp_pow_le : Qp ^ r ≤ Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} := by
      have hpair : Qp = Ideal.span {AdjoinRoot.root (polyY F r a)} ⊔
          Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} := by
        rw [← Ideal.span_union, Set.singleton_union]
      rw [hpair]
      refine (hpow_le _ _ r).trans (sup_le ?_ le_rfl)
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, rootY_pow,
        show (X ^ 2 - C a : F[X]) = (X - C y₀) * (X + C y₀) by rw [← hram, map_pow]; ring,
        map_mul]
      exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    have hQm_pow_le : Qm ^ r ≤ Ideal.span {AdjoinRoot.of (polyY F r a) (X + C y₀)} := by
      have hpair : Qm = Ideal.span {AdjoinRoot.root (polyY F r a)} ⊔
          Ideal.span {AdjoinRoot.of (polyY F r a) (X + C y₀)} := by
        rw [← Ideal.span_union, Set.singleton_union]
      rw [hpair]
      refine (hpow_le _ _ r).trans (sup_le ?_ le_rfl)
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, rootY_pow,
        show (X ^ 2 - C a : F[X]) = (X + C y₀) * (X - C y₀) by rw [← hram, map_pow]; ring,
        map_mul]
      exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    have hQp_mul_Qm : Qp * Qm = Ideal.span {AdjoinRoot.root (polyY F r a)} := by
      apply le_antisymm
      · rw [Ideal.mul_le]
        intro u hu v hv
        rw [Ideal.mem_span_pair] at hu hv
        obtain ⟨c₁, d₁, rfl⟩ := hu
        obtain ⟨c₂, d₂, rfl⟩ := hv
        have hmul_XY : AdjoinRoot.of (polyY F r a) (X - C y₀) *
            AdjoinRoot.of (polyY F r a) (X + C y₀) = AdjoinRoot.root (polyY F r a) ^ r := by
          rw [← map_mul, rootY_pow]
          congr 1; rw [← hram, map_pow]; ring
        have hpow_r : AdjoinRoot.root (polyY F r a) ^ r =
            AdjoinRoot.root (polyY F r a) * AdjoinRoot.root (polyY F r a) ^ (r - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hr.out.pos]
        rw [Ideal.mem_span_singleton]
        refine ⟨c₁ * (c₂ * AdjoinRoot.root (polyY F r a) + d₂ * AdjoinRoot.of (polyY F r a) (X + C y₀)) +
          d₁ * c₂ * AdjoinRoot.of (polyY F r a) (X - C y₀) +
          d₁ * d₂ * AdjoinRoot.root (polyY F r a) ^ (r - 1), ?_⟩
        linear_combination d₁ * d₂ * hmul_XY + d₁ * d₂ * hpow_r
      · rw [Ideal.span_singleton_le_iff_mem]
        have h2y_ne : (2 : F) * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy₀_ne
        have hcomb : AdjoinRoot.of (polyY F r a) (C ((2 * y₀)⁻¹)) *
            (AdjoinRoot.root (polyY F r a) * AdjoinRoot.of (polyY F r a) (X + C y₀) -
              AdjoinRoot.of (polyY F r a) (X - C y₀) * AdjoinRoot.root (polyY F r a)) =
            AdjoinRoot.root (polyY F r a) := by
          have h1 : AdjoinRoot.of (polyY F r a) (X + C y₀) -
              AdjoinRoot.of (polyY F r a) (X - C y₀) =
              AdjoinRoot.of (polyY F r a) (C (2 * y₀)) := by
            rw [← map_sub]
            congr 1
            rw [map_mul, map_ofNat]
            ring
          calc AdjoinRoot.of (polyY F r a) (C ((2 * y₀)⁻¹)) *
                (AdjoinRoot.root (polyY F r a) * AdjoinRoot.of (polyY F r a) (X + C y₀) -
                  AdjoinRoot.of (polyY F r a) (X - C y₀) * AdjoinRoot.root (polyY F r a))
              = AdjoinRoot.of (polyY F r a) (C ((2 * y₀)⁻¹)) *
                  (AdjoinRoot.of (polyY F r a) (X + C y₀) -
                    AdjoinRoot.of (polyY F r a) (X - C y₀)) *
                  AdjoinRoot.root (polyY F r a) := by ring
            _ = AdjoinRoot.of (polyY F r a) (C ((2 * y₀)⁻¹) * C (2 * y₀)) *
                  AdjoinRoot.root (polyY F r a) := by rw [h1, ← map_mul]
            _ = AdjoinRoot.root (polyY F r a) := by
                rw [← map_mul, inv_mul_cancel₀ h2y_ne, map_one, map_one, one_mul]
        rw [← hcomb]
        refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ ?_ ?_)
        · exact Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_insert (AdjoinRoot.root (polyY F r a)) _))
            (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        · exact Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
            (Ideal.subset_span (Set.mem_insert (AdjoinRoot.root (polyY F r a)) _))
    have hprod_eq : Qp ^ r * Qm ^ r =
        Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} *
          Ideal.span {AdjoinRoot.of (polyY F r a) (X + C y₀)} := by
      rw [← mul_pow, hQp_mul_Qm, Ideal.span_singleton_pow, rootY_pow,
        Ideal.span_singleton_mul_span_singleton, ← map_mul]
      congr 2; congr 1
      rw [← hram, map_pow]; ring
    have hQm_ne : Qm ^ r ≠ ⊥ := by
      apply pow_ne_zero
      intro h0
      have hr0 : AdjoinRoot.root (polyY F r a) ∈ Qm :=
        Ideal.subset_span (Set.mem_insert (AdjoinRoot.root (polyY F r a)) _)
      rw [show Qm = ⊥ from h0, Ideal.mem_bot] at hr0
      exact rootY_ne_zero hr0
    have hQp_pow_eq : Qp ^ r = Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} := by
      apply mul_right_cancel₀ hQm_ne
      apply le_antisymm
      · exact Ideal.mul_mono_left hQp_pow_le
      · calc Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} * Qm ^ r
            ≤ Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} *
                Ideal.span {AdjoinRoot.of (polyY F r a) (X + C y₀)} :=
              Ideal.mul_mono_right hQm_pow_le
          _ = Qp ^ r * Qm ^ r := hprod_eq.symm
    rw [hP_eq_Qp, Finset.prod_congr rfl fun g _ => hsmul_Qp g, Finset.prod_const,
      Finset.card_univ, (card_scaleGrp_prime' hζ).1, hQp_pow_eq]
  · -- Case 2 (unramified / split): `y₀ ^ 2 ≠ a`
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_pow_nat_eq (y₀ ^ 2 - a) hr.out.pos
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, zero_pow hr.out.ne_zero] at hx₀
      exact hram (sub_eq_zero.mp hx₀.symm)
    let M : ScaleGrp F r → Ideal (CoordRingY F r a) := fun g =>
      RingHom.ker (evalCoordY (a := a) (g.val * x₀) y₀ (by
        rw [mul_pow, rou_pow, one_mul, hx₀]))
    have hM_max : ∀ g : ScaleGrp F r, (M g).IsMaximal := fun g =>
      RingHom.ker_isMaximal_of_surjective _ (evalCoordY_surjective _ _ _)
    have hM_inj : Function.Injective M := by
      intro g₁ g₂ h
      by_contra hne
      have hv_ne : g₁.val ≠ g₂.val := fun hv => hne (ScaleGrp.ext hv)
      let t : CoordRingY F r a :=
        AdjoinRoot.root (polyY F r a) - AdjoinRoot.of (polyY F r a) (C (g₁.val * x₀))
      have ht1 : t ∈ M g₁ := by
        simp [M, t, evalCoordY]
      rw [h] at ht1
      simp only [M, t, RingHom.mem_ker, map_sub, evalCoordY, AdjoinRoot.lift_root,
        AdjoinRoot.lift_of, coe_evalRingHom, eval_C] at ht1
      have hmul : g₂.val * x₀ = g₁.val * x₀ := sub_eq_zero.mp ht1
      exact hv_ne (mul_right_cancel₀ hx₀_ne hmul.symm)
    have hM_coprime : Set.Pairwise (↑(Finset.univ : Finset (ScaleGrp F r)))
        (fun g₁ g₂ => IsCoprime (M g₁) (M g₂)) := by
      intro g₁ _ g₂ _ hne
      exact Ideal.isCoprime_iff_sup_eq.mpr
        ((hM_max g₁).coprime_of_ne (hM_max g₂) (fun h => hne (hM_inj h)))
    have hprod_eq_inf : ∏ g : ScaleGrp F r, M g = ⨅ g : ScaleGrp F r, M g := by
      rw [finset_prod_eq_iInf_of_pairwise_coprime Finset.univ M hM_coprime]
      simp
    have hinf_eq_span : ⨅ g : ScaleGrp F r, M g =
        Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} := by
      apply le_antisymm
      · intro z hz
        rw [Ideal.mem_iInf] at hz
        have hdecomp : z = ∑ k : Fin r, AdjoinRoot.of (polyY F r a) ((basisY' F r a).repr z k) *
            AdjoinRoot.root (polyY F r a) ^ (k : ℕ) := by
          conv_lhs => rw [← (basisY' F r a).sum_repr z]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [basisY'_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
        let fz : F[X] := ∑ k : Fin r,
          C (((basisY' F r a).repr z k).eval y₀ * x₀ ^ (k : ℕ)) * X ^ (k : ℕ)
        have hfz_eval : ∀ g : ScaleGrp F r, fz.eval g.val = 0 := by
          intro g
          have hzg := hz g
          rw [RingHom.mem_ker] at hzg
          have h1 := congrArg (evalCoordY (a := a) (g.val * x₀) y₀
            (by rw [mul_pow, rou_pow, one_mul, hx₀])) hdecomp
          rw [hzg, map_sum] at h1
          have h2 : fz.eval g.val =
              ∑ k : Fin r, ((basisY' F r a).repr z k).eval y₀ * (g.val * x₀) ^ (k : ℕ) := by
            change (Polynomial.evalRingHom g.val) fz = _
            dsimp only [fz]
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, mul_pow]
            ring
          rw [h2]
          simpa [evalCoordY] using h1.symm
        have hfz_zero : fz = 0 := by
          by_contra hne
          have hdeg : fz.natDegree < r := by
            have hle : fz.natDegree ≤ r - 1 := by
              refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
              exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt k.isLt)
            have := hr.out.pos
            omega
          let S_roots : Finset F := Finset.univ.image (fun g : ScaleGrp F r => g.val)
          have hcard_S : S_roots.card = r := by
            rw [Finset.card_image_of_injective _ (fun g₁ g₂ h => ScaleGrp.ext h),
              Finset.card_univ, (card_scaleGrp_prime' hζ).1]
          have hsub : S_roots.val ⊆ fz.roots := by
            intro c hc
            simp only [S_roots, Finset.mem_val, Finset.mem_image, Finset.mem_univ,
              true_and] at hc
            obtain ⟨g, rfl⟩ := hc
            exact (mem_roots hne).mpr (hfz_eval g)
          have hcard_le : S_roots.card ≤ fz.roots.card := by
            have hnodup : S_roots.val.Nodup := S_roots.nodup
            exact Multiset.card_le_card (Multiset.le_iff_subset hnodup |>.mpr hsub)
          have hroots_le : fz.roots.card ≤ fz.natDegree := card_roots' fz
          omega
        have hcoeff_zero : ∀ k : Fin r, ((basisY' F r a).repr z k).eval y₀ = 0 := by
          intro k
          have hc : fz.coeff (k : ℕ) = ((basisY' F r a).repr z k).eval y₀ * x₀ ^ (k : ℕ) := by
            simp only [fz, finsetSum_coeff]
            rw [Finset.sum_eq_single k]
            · rw [coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
            · intro j _ hjk
              rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h.symm) hjk)]
            · simp
          rw [hfz_zero, coeff_zero] at hc
          exact (mul_eq_zero.mp hc.symm).resolve_right (pow_ne_zero _ hx₀_ne)
        rw [hdecomp]
        refine Submodule.sum_mem _ fun k _ => ?_
        obtain ⟨qk, hqk⟩ := dvd_iff_isRoot.mpr (hcoeff_zero k)
        rw [hqk, map_mul, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_iInf]
        intro g
        simp [M, evalCoordY]
    have hprod_M : ∏ g : ScaleGrp F r, M g =
        Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} :=
      hprod_eq_inf.trans hinf_eq_span
    have hP_ge_prod : ∏ g : ScaleGrp F r, M g ≤ P := hprod_M.symm ▸ hspan_le_P
    obtain ⟨gP, _, hgP_le⟩ := hPp.prod_le.mp hP_ge_prod
    have hP_eq : P = M gP := ((hM_max gP).eq_of_le hPp.ne_top hgP_le).symm
    rw [hP_eq, ← hprod_M]
    have hsmul_M : ∀ g : ScaleGrp F r, g • M gP = M (g⁻¹ * gP) := by
      intro g
      dsimp only [M]
      rw [smul_ker_evalCoordY]
      congr 2
      rw [ScaleGrp.val_mul, mul_assoc]
    rw [Finset.prod_congr rfl fun g _ => hsmul_M g]
    exact Fintype.prod_bijective (fun g : ScaleGrp F r => g⁻¹ * gP)
      ((Equiv.inv (ScaleGrp F r)).trans (Equiv.mulRight gP)).bijective _ _ fun _ => rfl

private theorem classGroup_swap_lam' {F : Type} [Field F] {r : ℕ} [Fact (Odd r)]
    {a : F} [IsSmooth F r a] {ζ : F} (hζ : ζ ^ r = 1) {g₀ : ScaleGrp F r} (hg₀ : g₀.val = ζ⁻¹)
    (M_X : (Ideal (CoordRing F r a))⁰) :
    ClassGroup.mulEquiv (swap (K := F) (ℓ := r) (A := a))
      (Additive.toMul (J.lam ζ hζ (Additive.ofMul (ClassGroup.mk0 M_X)))) =
    ClassGroup.mk0 ⟨M_X.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp M_X.property)⟩ *
      (ClassGroup.mk0 ⟨g₀ • (M_X.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom),
        mem_nonZeroDivisors_iff_ne_zero.mpr <| by
          have hinj : Function.Injective
              (MulSemiringAction.toRingHom (ScaleGrp F r) (CoordRingY F r a) g₀) :=
            fun x y h => by
              have := congrArg (fun u => g₀⁻¹ • u) h
              simpa using this
          rw [Ideal.pointwise_smul_def]
          exact (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr <|
            (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr
              (mem_nonZeroDivisors_iff_ne_zero.mp M_X.property)⟩)⁻¹ := by
  rw [J.lam_apply, toMul_sub, div_eq_mul_inv, map_mul, map_inv, toMul_ofMul,
    ClassGroup.mulEquiv_mk0, J.zeta_ofMul, toMul_ofMul, ClassGroup.mulEquiv_mk0,
    ClassGroup.mulEquiv_mk0]
  congr 2
  refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
  dsimp only
  rw [Ideal.pointwise_smul_def]
  have hcomp : (swap (K := F) (ℓ := r) (A := a)).toRingHom.comp
      (scaleEquiv (A := a) ζ⁻¹ (by rw [inv_pow, hζ, inv_one])).toRingHom =
      (MulSemiringAction.toRingHom (ScaleGrp F r) (CoordRingY F r a) g₀).comp
        (swap (K := F) (ℓ := r) (A := a)).toRingHom := by
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, scale_smul_def]
    change swap (scaleHom (A := a) ζ⁻¹ (by rw [inv_pow, hζ, inv_one]) x) =
      scaleYHom (A := a) g₀.val (rou_pow g₀) (swap x)
    have h1 := congrArg (fun φ : CoordRing F r a →+* CoordRingY F r a => φ x)
      (swap_comp_scaleHom (K := F) (ℓ := r) (A := a) ζ⁻¹ (by rw [inv_pow, hζ, inv_one]))
    change swap (scaleHom (A := a) ζ⁻¹ (by rw [inv_pow, hζ, inv_one]) x) =
      scaleYHom (A := a) ζ⁻¹ (by rw [inv_pow, hζ, inv_one]) (swap x) at h1
    rw [h1]
    exact congrArg (fun φ : CoordRingY F r a →ₐ[F[X]] CoordRingY F r a => φ (swap x))
      (scaleYHom_congr _ _ hg₀.symm)
  change Ideal.map (swap (K := F) (ℓ := r) (A := a)).toRingHom
      (Ideal.map (scaleEquiv (A := a) ζ⁻¹ _).toRingHom M_X.val) =
    Ideal.map (MulSemiringAction.toRingHom (ScaleGrp F r) (CoordRingY F r a) g₀)
      (Ideal.map (swap (K := F) (ℓ := r) (A := a)).toRingHom M_X.val)
  rw [Ideal.map_map, Ideal.map_map, hcomp]

private theorem lam_surjective_algClosed {F : Type} [Field F] [IsAlgClosed F] [CharZero F]
    {r : ℕ} [hr : Fact r.Prime] [hodd : Fact (Odd r)] {a : F} [IsSmooth F r a]
    {ζ : F} (hζ : IsPrimitiveRoot ζ r) :
    Function.Surjective (J.lam (A := a) ζ hζ.pow_eq_one) := by
  classical
  haveI : NeZero r := ⟨hr.out.ne_zero⟩
  have hμ : IsPrimitiveRoot ζ⁻¹ r := hζ.inv
  let g₀ : ScaleGrp F r := ScaleGrp.mk hμ.toRootsOfUnity
  have hg₀_val : g₀.val = ζ⁻¹ := hμ.val_toRootsOfUnity_coe
  have hbij := (card_scaleGrp_prime' hμ).2
  -- Ideal automorphism `act I = g₀ • I`:
  let act : Ideal (CoordRingY F r a) ≃* Ideal (CoordRingY F r a) :=
    { toFun := fun I => g₀ • I
      invFun := fun I => g₀⁻¹ • I
      left_inv := fun I => inv_smul_smul g₀ I
      right_inv := fun I => smul_inv_smul g₀ I
      map_mul' := fun I J => by
        simp only [Ideal.pointwise_smul_def, Ideal.map_mul] }
  have hact_pow : ∀ (k : ℕ) (I : Ideal (CoordRingY F r a)), (act^[k]) I = (g₀ ^ k) • I := by
    intro k I
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
      rfl
  have hact_r : ∀ I : Ideal (CoordRingY F r a), (act^[r]) I = I := by
    intro I
    rw [hact_pow]
    have hg0r : g₀ ^ r = 1 := ScaleGrp.ext (by
      have hval : ∀ k : ℕ, (g₀ ^ k).val = ζ⁻¹ ^ k := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ScaleGrp.val_mul, ih, hg₀_val, pow_succ]
      rw [hval, ScaleGrp.val_one, hμ.pow_eq_one])
    rw [hg0r, one_smul]
  have hact_ne : ∀ I : Ideal (CoordRingY F r a), I ≠ ⊥ → act I ≠ ⊥ := by
    intro I hI h0
    apply hI
    have h1 : g₀⁻¹ • (g₀ • I) = g₀⁻¹ • (⊥ : Ideal (CoordRingY F r a)) := congrArg (g₀⁻¹ • ·) h0
    rw [inv_smul_smul, Ideal.pointwise_smul_def, Ideal.map_bot] at h1
    exact h1
  -- First show every nonzero prime ideal of `CoordRingY F r a` maps into the range of `J.lam`:
  have hprime_mem : ∀ (P : Ideal (CoordRingY F r a)) (hP0 : P ≠ ⊥), P.IsPrime →
      ∃ Q : J F r a,
        ClassGroup.mulEquiv (swap (K := F) (ℓ := r) (A := a))
          (Additive.toMul (J.lam (A := a) ζ hζ.pow_eq_one Q)) =
          ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ := by
    intro P hP0 hPp
    obtain ⟨y₀, hprodP⟩ := prod_smul_prime_eq_span hζ P hP0 hPp
    obtain ⟨z, w, hw0, hnorm⟩ := exists_norm_eq_X_sub_mul_pow (r := r) a y₀
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Algebra.norm_zero] at hnorm
      exact mul_ne_zero (X_sub_C_ne_zero y₀) (pow_ne_zero r hw0) hnorm.symm
    have hspan_smul : ∀ (g : ScaleGrp F r) (s : CoordRingY F r a),
        g • Ideal.span {s} = Ideal.span {g • s} := by
      intro g s
      rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
      rfl
    have hprod_span : ∀ (f : ScaleGrp F r → CoordRingY F r a),
        ∏ g : ScaleGrp F r, Ideal.span {f g} = Ideal.span {∏ g : ScaleGrp F r, f g} := by
      intro f
      induction (Finset.univ : Finset (ScaleGrp F r)) using Finset.induction_on with
      | empty => simp
      | insert g s hg ih =>
        rw [Finset.prod_insert hg, Finset.prod_insert hg, ih, Ideal.span_singleton_mul_span_singleton]
    have hprod_z : ∏ g : ScaleGrp F r, g • Ideal.span {z} =
        Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} *
          Ideal.span {AdjoinRoot.of (polyY F r a) w} ^ r := by
      rw [Finset.prod_congr rfl fun g _ => hspan_smul g z, hprod_span,
        prod_smul_eq_of_norm' hζ z, hnorm, map_mul, map_pow,
        ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow]
    have hsmul_w : ∀ g : ScaleGrp F r,
        g • Ideal.span {AdjoinRoot.of (polyY F r a) w} =
          Ideal.span {AdjoinRoot.of (polyY F r a) w} := by
      intro g
      rw [hspan_smul, scale_smul_def, scaleYHom_of]
    have hprod_B : ∏ g : ScaleGrp F r, g • (P * Ideal.span {AdjoinRoot.of (polyY F r a) w}) =
        Ideal.span {AdjoinRoot.of (polyY F r a) (X - C y₀)} *
          Ideal.span {AdjoinRoot.of (polyY F r a) w} ^ r := by
      have hmul : ∀ g : ScaleGrp F r,
          g • (P * Ideal.span {AdjoinRoot.of (polyY F r a) w}) =
            (g • P) * (g • Ideal.span {AdjoinRoot.of (polyY F r a) w}) := fun g => by
        simp only [Ideal.pointwise_smul_def, Ideal.map_mul]
      rw [Finset.prod_congr rfl fun g _ => hmul g, Finset.prod_mul_distrib, hprodP,
        Finset.prod_congr rfl fun g _ => hsmul_w g, Finset.prod_const, Finset.card_univ,
        (card_scaleGrp_prime' hζ).1]
    have hA_ne : Ideal.span {z} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hz0
    have hw_of_ne : AdjoinRoot.of (polyY F r a) w ≠ 0 :=
      fun h0 => hw0 (of_polyY_injective (h0.trans (map_zero _).symm))
    have hW_ne : Ideal.span {AdjoinRoot.of (polyY F r a) w} ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp hw_of_ne
    have hB_ne : P * Ideal.span {AdjoinRoot.of (polyY F r a) w} ≠ ⊥ := mul_ne_zero hP0 hW_ne
    have hprod_eq : (∏ j : Fin r, (act^[(j : ℕ)]) (Ideal.span {z})) =
        ∏ j : Fin r, (act^[(j : ℕ)]) (P * Ideal.span {AdjoinRoot.of (polyY F r a) w}) := by
      simp_rw [hact_pow]
      have h1 : (∏ j : Fin r, (g₀ ^ (j : ℕ)) • Ideal.span {z}) =
          ∏ g : ScaleGrp F r, g • Ideal.span {z} :=
        Fintype.prod_bijective (fun i : Fin r => g₀ ^ (i : ℕ)) hbij _ _ fun _ => rfl
      have h2 : (∏ j : Fin r, (g₀ ^ (j : ℕ)) • (P * Ideal.span {AdjoinRoot.of (polyY F r a) w})) =
          ∏ g : ScaleGrp F r, g • (P * Ideal.span {AdjoinRoot.of (polyY F r a) w}) :=
        Fintype.prod_bijective (fun i : Fin r => g₀ ^ (i : ℕ)) hbij _ _ fun _ => rfl
      rw [h1, h2, hprod_z, hprod_B]
    obtain ⟨U, V, hU0, hV0, hUV⟩ :=
      exists_mul_act_eq_of_prod_act_eq hr.out.pos act hact_r hact_ne hA_ne hB_ne hprod_eq
    -- Lift `U, V` across `swap.symm` to `CoordRing F r a`:
    let UX : (Ideal (CoordRing F r a))⁰ :=
      ⟨U.map (swap (K := F) (ℓ := r) (A := a)).symm.toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective swap.symm.injective).not.mpr hU0⟩
    let VX : (Ideal (CoordRing F r a))⁰ :=
      ⟨V.map (swap (K := F) (ℓ := r) (A := a)).symm.toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective swap.symm.injective).not.mpr hV0⟩
    have hUX_map : UX.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom = U := by
      dsimp only [UX]
      rw [Ideal.map_map]
      have hid : (swap (K := F) (ℓ := r) (A := a)).toRingHom.comp
          (swap (K := F) (ℓ := r) (A := a)).symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun s => swap.apply_symm_apply s
      rw [hid, Ideal.map_id]
    have hVX_map : VX.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom = V := by
      dsimp only [VX]
      rw [Ideal.map_map]
      have hid : (swap (K := F) (ℓ := r) (A := a)).toRingHom.comp
          (swap (K := F) (ℓ := r) (A := a)).symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun s => swap.apply_symm_apply s
      rw [hid, Ideal.map_id]
    refine ⟨Additive.ofMul (ClassGroup.mk0 UX) - Additive.ofMul (ClassGroup.mk0 VX), ?_⟩
    rw [map_sub, toMul_sub, div_eq_mul_inv, map_mul, map_inv,
      classGroup_swap_lam' hζ.pow_eq_one hg₀_val UX,
      classGroup_swap_lam' hζ.pow_eq_one hg₀_val VX]
    have hA_one : ClassGroup.mk0 (⟨Ideal.span {z}, mem_nonZeroDivisors_iff_ne_zero.mpr hA_ne⟩ :
        (Ideal (CoordRingY F r a))⁰) = 1 :=
      (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨z, rfl⟩⟩
    have hW_one : ClassGroup.mk0 (⟨Ideal.span {AdjoinRoot.of (polyY F r a) w},
        mem_nonZeroDivisors_iff_ne_zero.mpr hW_ne⟩ : (Ideal (CoordRingY F r a))⁰) = 1 :=
      (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨AdjoinRoot.of (polyY F r a) w, rfl⟩⟩
    have hgU0 : g₀ • U ≠ ⊥ := hact_ne U hU0
    have hgV0 : g₀ • V ≠ ⊥ := hact_ne V hV0
    have hcls : ClassGroup.mk0 ⟨Ideal.span {z}, mem_nonZeroDivisors_iff_ne_zero.mpr hA_ne⟩ *
        ClassGroup.mk0 ⟨U, mem_nonZeroDivisors_iff_ne_zero.mpr hU0⟩ *
        ClassGroup.mk0 ⟨g₀ • V, mem_nonZeroDivisors_iff_ne_zero.mpr hgV0⟩ =
        ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ *
        ClassGroup.mk0 ⟨Ideal.span {AdjoinRoot.of (polyY F r a) w},
          mem_nonZeroDivisors_iff_ne_zero.mpr hW_ne⟩ *
        ClassGroup.mk0 ⟨V, mem_nonZeroDivisors_iff_ne_zero.mpr hV0⟩ *
        ClassGroup.mk0 ⟨g₀ • U, mem_nonZeroDivisors_iff_ne_zero.mpr hgU0⟩ := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg ClassGroup.mk0 (Subtype.ext hUV)
    rw [hA_one, one_mul, hW_one, mul_one] at hcls
    have hsimpU : ClassGroup.mk0 ⟨UX.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp UX.property)⟩ =
        ClassGroup.mk0 ⟨U, mem_nonZeroDivisors_iff_ne_zero.mpr hU0⟩ :=
      congrArg ClassGroup.mk0 (Subtype.ext hUX_map)
    have hsimpV : ClassGroup.mk0 ⟨VX.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp VX.property)⟩ =
        ClassGroup.mk0 ⟨V, mem_nonZeroDivisors_iff_ne_zero.mpr hV0⟩ :=
      congrArg ClassGroup.mk0 (Subtype.ext hVX_map)
    have hsimpgU : ∀ h_mem,
        ClassGroup.mk0 ⟨g₀ • (UX.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom), h_mem⟩ =
          ClassGroup.mk0 ⟨g₀ • U, mem_nonZeroDivisors_iff_ne_zero.mpr hgU0⟩ := fun _ =>
      congrArg ClassGroup.mk0 (Subtype.ext (congrArg (g₀ • ·) hUX_map))
    have hsimpgV : ∀ h_mem,
        ClassGroup.mk0 ⟨g₀ • (VX.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom), h_mem⟩ =
          ClassGroup.mk0 ⟨g₀ • V, mem_nonZeroDivisors_iff_ne_zero.mpr hgV0⟩ := fun _ =>
      congrArg ClassGroup.mk0 (Subtype.ext (congrArg (g₀ • ·) hVX_map))
    rw [hsimpU, hsimpV, hsimpgU, hsimpgV]
    apply mul_right_cancel (b := ClassGroup.mk0 ⟨V, mem_nonZeroDivisors_iff_ne_zero.mpr hV0⟩ *
      ClassGroup.mk0 ⟨g₀ • U, mem_nonZeroDivisors_iff_ne_zero.mpr hgU0⟩)
    have hcomm_cancel : ∀ (u gu v gv : ClassGroup (CoordRingY F r a)),
        u * gu⁻¹ * (v * gv⁻¹)⁻¹ * (v * gu) = u * gv := fun u gu v gv => by
      rw [mul_inv, inv_inv]
      calc u * gu⁻¹ * (v⁻¹ * gv) * (v * gu)
          = (u * gv) * (v⁻¹ * v) * (gu⁻¹ * gu) := by ac_rfl
        _ = u * gv := by rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
    calc ClassGroup.mk0 ⟨U, mem_nonZeroDivisors_iff_ne_zero.mpr hU0⟩ *
          (ClassGroup.mk0 ⟨g₀ • U, mem_nonZeroDivisors_iff_ne_zero.mpr hgU0⟩)⁻¹ *
          (ClassGroup.mk0 ⟨V, mem_nonZeroDivisors_iff_ne_zero.mpr hV0⟩ *
            (ClassGroup.mk0 ⟨g₀ • V, mem_nonZeroDivisors_iff_ne_zero.mpr hgV0⟩)⁻¹)⁻¹ *
          (ClassGroup.mk0 ⟨V, mem_nonZeroDivisors_iff_ne_zero.mpr hV0⟩ *
            ClassGroup.mk0 ⟨g₀ • U, mem_nonZeroDivisors_iff_ne_zero.mpr hgU0⟩)
        = ClassGroup.mk0 ⟨U, mem_nonZeroDivisors_iff_ne_zero.mpr hU0⟩ *
            ClassGroup.mk0 ⟨g₀ • V, mem_nonZeroDivisors_iff_ne_zero.mpr hgV0⟩ :=
          hcomm_cancel _ _ _ _
      _ = ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ *
            (ClassGroup.mk0 ⟨V, mem_nonZeroDivisors_iff_ne_zero.mpr hV0⟩ *
              ClassGroup.mk0 ⟨g₀ • U, mem_nonZeroDivisors_iff_ne_zero.mpr hgU0⟩) := by
          rw [hcls, mul_assoc]
  -- Now every nonzero ideal of `CoordRingY F r a` factors into nonzero prime ideals:
  have hideal_mem : ∀ (I : Ideal (CoordRingY F r a)) (hI0 : I ≠ ⊥),
      ∃ Q : J F r a,
        ClassGroup.mulEquiv (swap (K := F) (ℓ := r) (A := a))
          (Additive.toMul (J.lam (A := a) ζ hζ.pow_eq_one Q)) =
          ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩ := by
    intro I hI0
    have hI_eq : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
      Ideal.prod_normalizedFactors_eq_self hI0
    have hmem_prime : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        P ≠ ⊥ ∧ P.IsPrime := fun P hP => by
      have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      exact ⟨hp.ne_zero, Ideal.isPrime_of_prime hp⟩
    suffices hms : ∀ (s : Multiset (Ideal (CoordRingY F r a)))
        (hs : ∀ P ∈ s, P ≠ ⊥ ∧ P.IsPrime),
        ∃ Q : J F r a,
          ClassGroup.mulEquiv (swap (K := F) (ℓ := r) (A := a))
            (Additive.toMul (J.lam (A := a) ζ hζ.pow_eq_one Q)) =
            ClassGroup.mk0 ⟨s.prod, mem_nonZeroDivisors_iff_ne_zero.mpr
              (Multiset.prod_ne_zero fun h0 => (hs ⊥ h0).1 rfl)⟩ by
      obtain ⟨Q, hQ⟩ := hms (UniqueFactorizationMonoid.normalizedFactors I) hmem_prime
      refine ⟨Q, hQ.trans (congrArg ClassGroup.mk0 (Subtype.ext hI_eq))⟩
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      simp only [map_zero, toMul_zero, map_one, Multiset.prod_zero]
      exact ((ClassGroup.mk0_eq_one_iff _).mpr
        ⟨⟨1, Ideal.one_eq_top.trans Ideal.span_singleton_one.symm⟩⟩).symm
    | cons P t iht =>
      have hP := hs P (Multiset.mem_cons_self P t)
      have ht : ∀ Q ∈ t, Q ≠ ⊥ ∧ Q.IsPrime := fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)
      obtain ⟨Q₁, hQ₁⟩ := hprime_mem P hP.1 hP.2
      obtain ⟨Q₂, hQ₂⟩ := iht ht
      refine ⟨Q₁ + Q₂, ?_⟩
      rw [map_add, toMul_add, map_mul, hQ₁, hQ₂, ← map_mul]
      exact congrArg ClassGroup.mk0 (Subtype.ext (Multiset.prod_cons P t).symm)
  -- Finally, every `D : J F r a` comes from a nonzero ideal of `CoordRingY F r a`:
  intro D
  obtain ⟨IX, hIX⟩ := ClassGroup.mk0_surjective (Additive.toMul D)
  have hIY0 : IX.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp IX.property)
  obtain ⟨Q, hQ⟩ := hideal_mem (IX.val.map (swap (K := F) (ℓ := r) (A := a)).toRingHom) hIY0
  refine ⟨Q, ?_⟩
  apply Additive.toMul.injective
  apply (ClassGroup.mulEquiv (swap (K := F) (ℓ := r) (A := a))).injective
  rw [hQ, ← hIX, ClassGroup.mulEquiv_mk0]
  rfl

end LamSurjective

/-! ## 4. Cyclotomic norm identity and `GeomDivisible` over characteristic `0` -/

section GeomDivisibleProof

private theorem cyclotomic_norm_dvd_int {F : Type} [Field F] [CharZero F]
    {r : ℕ} [hr : Fact r.Prime] {ζ : F} (hζ : IsPrimitiveRoot ζ r) :
    (∑ j ∈ Finset.range r, (X : ℤ[X]) ^ j) ∣
      ((∏ k ∈ Finset.Ico 1 r, (1 - (X : ℤ[X]) ^ k)) - C (r : ℤ)) := by
  classical
  have hr_pos : 0 < r := hr.out.pos
  have hr_ge2 : 2 ≤ r := hr.out.two_le
  let Φ : ℤ[X] := ∑ j ∈ Finset.range r, X ^ j
  let P : ℤ[X] := ∏ k ∈ Finset.Ico 1 r, (1 - X ^ k)
  have hΦ_deg : Φ.natDegree = r - 1 := by
    have h1 : Φ = ∑ j ∈ Finset.range (r - 1), X ^ j + X ^ (r - 1) := by
      dsimp only [Φ]
      conv_lhs => rw [← Nat.sub_add_cancel hr_pos, Finset.sum_range_succ]
    have hlt : (∑ j ∈ Finset.range (r - 1), (X : ℤ[X]) ^ j).natDegree < (X ^ (r - 1) : ℤ[X]).natDegree ∨
        (∑ j ∈ Finset.range (r - 1), (X : ℤ[X]) ^ j) = 0 := by
      by_cases h0 : ∑ j ∈ Finset.range (r - 1), (X : ℤ[X]) ^ j = 0
      · exact Or.inr h0
      · left
        rw [natDegree_X_pow]
        have hle : (∑ j ∈ Finset.range (r - 1), (X : ℤ[X]) ^ j).natDegree ≤ r - 2 := by
          refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
          rw [Finset.mem_range] at hj
          exact (natDegree_X_pow_le j).trans (by omega)
        omega
    rw [h1]
    rcases hlt with hlt | h0
    · rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
    · rw [h0, zero_add, natDegree_X_pow]
  have hΦ_monic : Φ.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hΦ_deg]
    simp only [Φ, finsetSum_coeff, coeff_X_pow]
    rw [Finset.sum_eq_single (r - 1)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  -- Divide `P - C r` by monic `Φ`:
  let Q : ℤ[X] := (P - C (r : ℤ)) /ₘ Φ
  let R : ℤ[X] := (P - C (r : ℤ)) %ₘ Φ
  have hdiv : P - C (r : ℤ) = R + Φ * Q := (modByMonic_add_div (P - C (r : ℤ)) Φ).symm
  have hR_deg : R.degree < Φ.degree := degree_modByMonic_lt (P - C (r : ℤ)) hΦ_monic
  -- Show `R = 0` by evaluating over `F` at `ζ ^ 1, ..., ζ ^ (r - 1)`:
  let ι : ℤ →+* F := Int.castRingHom F
  let RF : F[X] := R.map ι
  let ΦF : F[X] := Φ.map ι
  have hΦF_eval_eq : ∀ x : F, ΦF.eval x = ∑ i ∈ Finset.range r, x ^ i := by
    intro x
    change (Polynomial.evalRingHom x) ΦF = _
    simp only [ΦF, Φ, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, map_sum, map_pow,
      coe_evalRingHom, eval_X]
  have hΦF_eval : ∀ j ∈ Finset.Ico 1 r, ΦF.eval (ζ ^ j) = 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hne : ζ ^ j - 1 ≠ 0 :=
      sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) hj.2)
    have hmul : (ζ ^ j - 1) * ΦF.eval (ζ ^ j) = 0 := by
      have hgeom : (ζ ^ j - 1) * (∑ i ∈ Finset.range r, (ζ ^ j) ^ i) = (ζ ^ j) ^ r - 1 := by
        simpa [mul_comm] using geom_sum_mul (ζ ^ j) r
      have hpow1 : (ζ ^ j) ^ r = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [hΦF_eval_eq, hgeom, hpow1, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  -- Factor `ΦF = ∏_{m ∈ Ico 1 r} (X - C (ζ ^ m))` to get `∏_{m ∈ Ico 1 r} (1 - ζ ^ m) = r`:
  let prodLin : F[X] := ∏ m ∈ Finset.Ico 1 r, (X - C (ζ ^ m))
  have hlin_monic : prodLin.Monic :=
    monic_prod_of_monic _ _ fun m _ => monic_X_sub_C (ζ ^ m)
  have hlin_deg : prodLin.natDegree = r - 1 := by
    rw [natDegree_prod_of_monic _ _ fun m _ => monic_X_sub_C (ζ ^ m)]
    rw [Finset.sum_congr rfl fun m _ => natDegree_X_sub_C (ζ ^ m)]
    simp
  have hΦF_monic : ΦF.Monic := hΦ_monic.map ι
  have hΦF_deg : ΦF.natDegree = r - 1 := by
    rw [hΦ_monic.natDegree_map ι, hΦ_deg]
  have hlin_dvd_ΦF : prodLin ∣ ΦF := by
    refine Finset.prod_dvd_of_coprime ?_ fun m hm => dvd_iff_isRoot.mpr (hΦF_eval m hm)
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    refine isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr ?_))
    intro heq
    exact hab (hζ.injOn_pow (by simp; omega) (by simp; omega) heq)
  have hΦF_eq_lin : ΦF = prodLin := by
    obtain ⟨u, hu⟩ := hlin_dvd_ΦF
    have hu_monic : u.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hu
      rw [hΦF_monic.leadingCoeff, leadingCoeff_mul, hlin_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hu_deg : u.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hu
      rw [hΦF_deg, natDegree_mul hlin_monic.ne_zero hu_monic.ne_zero, hlin_deg] at hd
      omega
    have hu1 : u = 1 := eq_one_of_monic_natDegree_zero hu_monic hu_deg
    rw [hu, hu1, mul_one]
  have hprod_one_sub : ∏ m ∈ Finset.Ico 1 r, (1 - ζ ^ m) = (r : F) := by
    have h1 := congrArg (Polynomial.eval (1 : F)) hΦF_eq_lin
    rw [hΦF_eval_eq] at h1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      prodLin, eval_prod, eval_sub, eval_X, eval_C] at h1
    exact h1.symm
  have hRF_eval : ∀ j ∈ Finset.Ico 1 r, RF.eval (ζ ^ j) = 0 := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have h1 := congrArg (fun p : ℤ[X] => (p.map ι).eval (ζ ^ j)) hdiv
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      eval_sub, eval_add, eval_mul, eval_C, show Φ.map ι = ΦF from rfl,
      show R.map ι = RF from rfl, hΦF_eval j hj, zero_mul, add_zero] at h1
    have hP_eval : (P.map ι).eval (ζ ^ j) = ∏ k ∈ Finset.Ico 1 r, (1 - (ζ ^ j) ^ k) := by
      simp [P, Polynomial.map_prod, eval_prod]
    have hperm : ∏ k ∈ Finset.Ico 1 r, (1 - (ζ ^ j) ^ k) =
        ∏ m ∈ Finset.Ico 1 r, (1 - ζ ^ m) := by
      refine Finset.prod_bij (fun k _ => (j * k) % r) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk ⊢
        refine ⟨?_, Nat.mod_lt _ hr_pos⟩
        by_contra h0
        have hdvd : r ∣ j * k := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hr.out.dvd_mul.mp hdvd with hjr | hkr
        · exact absurd (Nat.le_of_dvd (by omega) hjr) (by omega)
        · exact absurd (Nat.le_of_dvd (by omega) hkr) (by omega)
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        have hcong : ((j : ZMod r) * (a : ZMod r)) = ((j : ZMod r) * (b : ZMod r)) := by
          have := congrArg (fun t : ℕ => (t : ZMod r)) hab
          simpa [ZMod.natCast_mod] using this
        have hjz : (j : ZMod r) ≠ 0 := by
          intro hz
          have hd : r ∣ j := (ZMod.natCast_eq_zero_iff j r).mp hz
          exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        haveI : Fact r.Prime := hr
        have habz : (a : ZMod r) = (b : ZMod r) := mul_left_cancel₀ hjz hcong
        have := congrArg ZMod.val habz
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] using this
      · intro m hm
        rw [Finset.mem_Ico] at hm
        haveI : Fact r.Prime := hr
        have hjz : (j : ZMod r) ≠ 0 := by
          intro hz
          have hd : r ∣ j := (ZMod.natCast_eq_zero_iff j r).mp hz
          exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        let k0 : ℕ := ((j : ZMod r)⁻¹ * (m : ZMod r)).val
        have hk0_lt : k0 < r := ZMod.val_lt _
        have hk0_ne : k0 ≠ 0 := by
          intro h0
          have hm0 : (j : ZMod r)⁻¹ * (m : ZMod r) = 0 := by
            have hv := ZMod.natCast_zmod_val ((j : ZMod r)⁻¹ * (m : ZMod r))
            change (k0 : ZMod r) = (j : ZMod r)⁻¹ * (m : ZMod r) at hv
            rw [h0, Nat.cast_zero] at hv
            exact hv.symm
          have : (m : ZMod r) = 0 := (mul_eq_zero.mp hm0).resolve_left (inv_ne_zero hjz)
          have hd : r ∣ m := (ZMod.natCast_eq_zero_iff m r).mp this
          exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        refine ⟨k0, Finset.mem_Ico.mpr ⟨by omega, hk0_lt⟩, ?_⟩
        have hzm : ((j * k0 : ℕ) : ZMod r) = (m : ZMod r) := by
          push_cast
          simp only [k0, ZMod.natCast_zmod_val]
          rw [← mul_assoc, mul_inv_cancel₀ hjz, one_mul]
        have := congrArg ZMod.val hzm
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm.2] at this
        exact this
      · intro k _
        rw [← pow_mul]
        have hpow_eq : ζ ^ (j * k) = ζ ^ ((j * k) % r) := by
          rw [(hζ.isOfFinOrder hr.out.ne_zero).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]
          exact (Nat.mod_modEq (j * k) r).symm
        rw [hpow_eq]
    rw [hP_eval, hperm, hprod_one_sub] at h1
    simp only [ι, eq_intCast, Int.cast_natCast, sub_self] at h1
    exact h1.symm
  have hRF_zero : RF = 0 := by
    by_contra hne
    have hRF_deg : RF.natDegree < r - 1 := by
      have h1 : RF.degree ≤ R.degree := degree_map_le
      have h2 : Φ.degree = ((r - 1 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hΦ_monic.ne_zero, hΦ_deg]
      have h3 : RF.degree < ((r - 1 : ℕ) : WithBot ℕ) := (h1.trans_lt hR_deg).trans_eq h2
      rw [degree_eq_natDegree hne] at h3
      exact WithBot.coe_lt_coe.mp h3
    let S_roots : Finset F := (Finset.Ico 1 r).image (fun j => ζ ^ j)
    have hcard_S : S_roots.card = r - 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
        exact hζ.injOn_pow (by simp; omega) (by simp; omega) hab
    have hsub : S_roots.val ⊆ RF.roots := by
      intro c hc
      simp only [S_roots, Finset.mem_val, Finset.mem_image] at hc
      obtain ⟨j, hj, rfl⟩ := hc
      exact (mem_roots hne).mpr (hRF_eval j hj)
    have hcard_le : S_roots.card ≤ RF.roots.card :=
      Multiset.card_le_card (Multiset.le_iff_subset S_roots.nodup |>.mpr hsub)
    have hroots_le : RF.roots.card ≤ RF.natDegree := card_roots' RF
    omega
  have hR_zero : R = 0 := by
    ext d
    have h1 := congrArg (fun p : F[X] => p.coeff d) hRF_zero
    simp only [RF, coeff_map, coeff_zero] at h1
    exact (Int.cast_injective (α := F)) (h1.trans (map_zero ι).symm)
  rw [hR_zero, zero_add] at hdiv
  exact ⟨Q, hdiv⟩

/-- **Geometric `r`-divisibility of `J` over any characteristic-0 field.**
For every field `K` of characteristic `0`, every odd prime `r`, and every smooth parameter `A : K`,
multiplication by `r` is surjective on `J(K̄, r, A)`. -/
theorem geomDivisible_charZero {K : Type} [Field K] [CharZero K] {r : ℕ}
    [hr : Fact r.Prime] [hodd : Fact (Odd r)] {A : K} [hsm : IsSmooth K r A] :
    GeomDivisible K r A := by
  classical
  let F := AlgebraicClosure K
  let a : F := algebraMap K F A
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  haveI : IsSmooth F r a :=
    ⟨fun h0 => hsm.ne_zero ((algebraMap K F).injective (by
      rw [map_mul, map_mul, map_ofNat, map_natCast, h0, map_zero]))⟩
  haveI : NeZero (r : F) := ⟨Nat.cast_ne_zero.mpr hr.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F r
  let T : Module.End ℤ (J F r a) := (zetaEnd (a := a) ζ hζ.pow_eq_one).toIntLinearMap
  have hT_pow : ∀ (k : ℕ) (x : J F r a),
      (T ^ k) x = J.zeta (A := a) (ζ ^ k)
        (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) x := by
    intro k
    induction k with
    | zero =>
      intro x
      change ((1 : Module.End ℤ (J F r a)) x) = J.zeta (A := a) (ζ ^ 0) _ x
      rw [one_apply_eq_self, J.zeta_congr _ (one_pow r) (pow_zero ζ), J.zeta_one]
    | succ k ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, ih]
      change J.zeta (A := a) ζ hζ.pow_eq_one (J.zeta (A := a) (ζ ^ k) _ x) = _
      rw [J.zeta_zeta]
      exact congrArg (fun f : J F r a ≃+ J F r a => f x)
        (J.zeta_congr (ℓ := r) (a := a) _ _ (show ζ * ζ ^ k = ζ ^ (k + 1) by ring))
  have hT_sum : ∑ j ∈ Finset.range r, T ^ j = 0 := by
    ext x
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have hstep : ∀ j ∈ Finset.range r, (T ^ j) x = (J.zeta (A := a) ζ hζ.pow_eq_one)^[j] x :=
      fun j _ => (hT_pow j x).trans (J.zeta_iterate (ℓ := r) (a := a) ζ hζ.pow_eq_one j x).symm
    rw [Finset.sum_congr rfl hstep]
    exact J.sum_zeta_iterate hζ x
  obtain ⟨Q_poly, hQ_poly⟩ := cyclotomic_norm_dvd_int (F := F) hζ
  let ks : List ℕ := (List.range (r - 1)).map (· + 1)
  have hks_mem : ∀ k ∈ ks, 1 ≤ k ∧ k < r := by
    intro k hk
    simp only [ks, List.mem_map, List.mem_range] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    have := hr.out.pos
    omega
  have hprod_list_eq : (ks.map (fun k => (1 - (X : ℤ[X]) ^ k))).prod =
      ∏ k ∈ Finset.Ico 1 r, (1 - (X : ℤ[X]) ^ k) := by
    have hnodup : ks.Nodup :=
      (List.nodup_range).map (fun a b hab => by omega)
    have htoFinset : ks.toFinset = Finset.Ico 1 r := by
      ext k
      simp only [List.mem_toFinset, Finset.mem_Ico, ks, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; have := hr.out.pos; omega
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    rw [← htoFinset, ← List.prod_toFinset _ hnodup]
  rw [← hprod_list_eq] at hQ_poly
  have haeval := congrArg (Polynomial.aeval T) hQ_poly
  have haeval_Φ : Polynomial.aeval T (∑ j ∈ Finset.range r, (X : ℤ[X]) ^ j) = 0 := by
    simp only [map_sum, map_pow, aeval_X]
    exact hT_sum
  rw [map_sub, map_list_prod, map_mul, haeval_Φ, zero_mul] at haeval
  have hprod_end : (ks.map (fun k => (1 : Module.End ℤ (J F r a)) - T ^ k)).prod =
      (r : ℕ) • (1 : Module.End ℤ (J F r a)) := by
    have h1 : (List.map (Polynomial.aeval T) (ks.map (fun k => 1 - (X : ℤ[X]) ^ k))).prod =
        Polynomial.aeval T (C (r : ℤ)) := sub_eq_zero.mp haeval
    rw [List.map_map] at h1
    have hmap : (Polynomial.aeval T ∘ fun k => (1 - (X : ℤ[X]) ^ k)) =
        fun k => (1 : Module.End ℤ (J F r a)) - T ^ k := by
      funext k
      simp
    rw [hmap] at h1
    rw [h1]
    ext x
    simp
  have hfactor_surj : ∀ k ∈ ks, Function.Surjective ((1 : Module.End ℤ (J F r a)) - T ^ k) := by
    intro k hk
    obtain ⟨hk1, hkr⟩ := hks_mem k hk
    have hcop : Nat.Coprime k r :=
      ((hr.out.coprime_iff_not_dvd).mpr fun hd =>
        absurd (Nat.le_of_dvd (by omega) hd) (by omega)).symm
    have hζk : IsPrimitiveRoot (ζ ^ k) r := hζ.pow_of_coprime k hcop
    have hlam := lam_surjective_algClosed (a := a) hζk
    intro y
    obtain ⟨q, hq⟩ := hlam y
    refine ⟨q, ?_⟩
    rw [LinearMap.sub_apply, one_apply_eq_self, hT_pow k q, ← J.lam_apply]
    exact hq
  have hprod_surj : ∀ (l : List ℕ),
      (∀ k ∈ l, Function.Surjective ((1 : Module.End ℤ (J F r a)) - T ^ k)) →
      Function.Surjective (l.map (fun k => (1 : Module.End ℤ (J F r a)) - T ^ k)).prod := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact fun y => ⟨y, rfl⟩
    | cons k t iht =>
      simp only [List.map_cons, List.prod_cons]
      have hk := hl k (List.mem_cons_self ..)
      have ht := iht fun j hj => hl j (List.mem_cons_of_mem k hj)
      exact hk.comp ht
  intro D
  obtain ⟨Q, hQ⟩ := hprod_surj ks hfactor_surj D
  refine ⟨Q, ?_⟩
  rw [← hQ, hprod_end]
  simp

end GeomDivisibleProof

/-! ## 5. Unconditional descent kernel and closed skeleton targets `G03w`, `G13w` -/

/-- **Unconditional exactness of the `(1 - ζ)`-descent sequence over any characteristic-0 field.**
For any field `K` of characteristic `0`, any odd prime `r`, any smooth parameter `A : K`, and any
primitive `r`-th root of unity `ζ ∈ K`, every class `D ∈ J(K, r, A)` with `J.descent D = 0` lies
in the image of `J.lam ζ hζ` (`1 - ζ`). -/
theorem descent_injective {K : Type} [Field K] [CharZero K] {r : ℕ}
    [Fact r.Prime] [Fact (Odd r)] {A : K} [IsSmooth K r A]
    {ζ : K} (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1)
    (D : J K r A) (hD : J.descent D = 0) :
    ∃ D₁ : J K r A, D = J.lam ζ hζ D₁ :=
  descent_injective_of_geomDivisible geomDivisible_charZero hζ hζ1 D hD

section ClosedBridgeTargets

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

set_option linter.unusedVariables false in
/-- **G03w (proved unconditionally).** Matches the binders and conclusion of
`G03w_descent_injective_J` in the bridge specification word for word. -/
theorem G03w_descent_injective_J_proved (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (ζ : Kg r)
    (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1) [IsSmooth (Kg r) r (A : Kg r)]
    (D : J (Kg r) r (A : Kg r)) (hD : J.descent D = 0) : ∃ D₁, D = J.lam ζ hζ D₁ :=
  G03w_descent_injective_J_of_geomDivisible h7 A hA0 ζ hζ hζ1 geomDivisible_charZero D hD

set_option linter.unusedVariables false in
/-- **G13w (proved unconditionally).** Matches the binders and conclusion of
`G13w_descent_injective_J_local` in the bridge specification word for word. -/
theorem G13w_descent_injective_J_local_proved (h7 : 7 ≤ r) (A : ℤ)
    (hA : legendreSym r A = -1) [IsSmooth (Kl r) r (A : Kl r)]
    (ζ : Kl r) (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1)
    (D : J (Kl r) r (A : Kl r)) (hD : J.descent D = 0) : ∃ D₁, D = J.lam ζ hζ D₁ :=
  G13w_descent_injective_J_local_of_geomDivisible h7 A hA geomDivisible_charZero ζ hζ hζ1 D hD

end ClosedBridgeTargets

end GenFermat.Bridge
