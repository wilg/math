/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeModules
public import GenFermat.FiveFiveBridgeDescent
public import GenFermat.OddHyperellipticNorm
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Tactic

/-!
# `G03w` and `G13w` reduced to geometric `r`-divisibility of `J`

Skeleton targets: `G03w_descent_injective_J` and `G13w_descent_injective_J_local` in the bridge
specification.

Complete proofs; no case of `GenFermat.Conjecture` follows by itself.
-/

@[expose] public section

open Polynomial GenFermat.OddHyperelliptic
open scoped nonZeroDivisors Pointwise

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GenFermat.Bridge

/-- **Geometric `r`-divisibility of `J` (`r • J(K̄) = J(K̄)`).** Over an algebraic closure of `K`,
every class in the group `J` of `y ^ 2 = x ^ r + A` is `r` times a class. -/
def GeomDivisible (K : Type) [Field K] (r : ℕ) [Fact (Odd r)] (A : K) : Prop :=
  ∀ D : J (AlgebraicClosure K) r (algebraMap K (AlgebraicClosure K) A),
    ∃ Q, D = r • Q

/-! ## 1. Weighted degree and leading coefficient at `∞` on `CoordRingY` -/

section WeightInf

variable {K : Type} [Field K] {r : ℕ} [hodd : Fact (Odd r)] {A : K}

private noncomputable def basisY (K : Type) [Field K] (r : ℕ) [Fact (Odd r)] (A : K) :
    Module.Basis (Fin r) K[X] (CoordRingY K r A) :=
  let hm : (polyY K r A).Monic := polyY_monic (Fact.out : Odd r).pos.ne'
  have hdim : (AdjoinRoot.powerBasis' hm).dim = r :=
    (AdjoinRoot.powerBasis'_dim hm).trans natDegree_polyY
  (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hdim)

private theorem basisY_apply (j : Fin r) :
    basisY K r A j = AdjoinRoot.root (polyY K r A) ^ (j : ℕ) := by
  simp [basisY, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]

private noncomputable def coordY (z : CoordRingY K r A) (j : Fin r) : K[X] :=
  (basisY K r A).repr z j

private theorem coordY_eq_zero_iff {z : CoordRingY K r A} :
    (∀ j : Fin r, coordY z j = 0) ↔ z = 0 := by
  constructor
  · intro h
    apply (basisY K r A).repr.injective
    refine Finsupp.ext fun j => ?_
    simpa [coordY] using h j
  · rintro rfl j
    simp [coordY]

private def HasWeightBoundY (z : CoordRingY K r A) (w : ℤ) : Prop :=
  ∀ j : Fin r, WeightBound r (coordY z j) (w - 2 * (j : ℕ))

private def TopTermY (z : CoordRingY K r A) (W : ℕ) (c : K) : Prop :=
  c ≠ 0 ∧ ∃ (j₀ : Fin r) (N : ℕ), r * N + 2 * (j₀ : ℕ) = W ∧
    HasWeightBoundY z (W : ℤ) ∧
    (coordY z j₀).coeff N = c ∧
    ∀ j : Fin r, j ≠ j₀ → WeightBound r (coordY z j) ((W : ℤ) - 2 * (j : ℕ) - 1)

private theorem exists_topTermY {z : CoordRingY K r A} (hz : z ≠ 0) :
    ∃ (W : ℕ) (c : K), TopTermY z W c := by
  classical
  obtain ⟨j_ex, hj_ex⟩ : ∃ j : Fin r, coordY z j ≠ 0 := by
    by_contra hall
    exact hz (coordY_eq_zero_iff.mp fun j => not_not.mp fun hj => hall ⟨j, hj⟩)
  let s : Finset (Fin r) := Finset.univ.filter (fun j => coordY z j ≠ 0)
  have hs : s.Nonempty := ⟨j_ex, by simpa [s] using hj_ex⟩
  let v : Fin r → ℕ := fun j => r * (coordY z j).natDegree + 2 * (j : ℕ)
  obtain ⟨j₀, hj₀s, hmax⟩ := s.exists_max_image v hs
  have hpj₀ : coordY z j₀ ≠ 0 := by simpa [s] using hj₀s
  refine ⟨v j₀, (coordY z j₀).leadingCoeff, leadingCoeff_ne_zero.mpr hpj₀,
    j₀, (coordY z j₀).natDegree, rfl, ?_, rfl, ?_⟩
  · intro j
    by_cases hj : coordY z j = 0
    · rw [hj]; exact WeightBound_zero _
    · apply WeightBound_of_natDegree
      have h1 : v j ≤ v j₀ := hmax j (by simpa [s] using hj)
      have : ((r * (coordY z j).natDegree + 2 * (j : ℕ) : ℕ) : ℤ) ≤ v j₀ := by exact_mod_cast h1
      push_cast at this ⊢
      linarith
  · intro j hjj₀
    by_cases hj : coordY z j = 0
    · rw [hj]; exact WeightBound_zero _
    · apply WeightBound_of_natDegree
      have h1 : v j ≤ v j₀ := hmax j (by simpa [s] using hj)
      have h2 : v j ≠ v j₀ := fun h =>
        hjj₀ (Fin.ext (weight_inj hodd.out j.isLt j₀.isLt h))
      have h3 : v j < v j₀ := lt_of_le_of_ne h1 h2
      have : ((r * (coordY z j).natDegree + 2 * (j : ℕ) : ℕ) : ℤ) < v j₀ := by exact_mod_cast h3
      push_cast at this ⊢
      linarith

private theorem TopTermY.ne_zero {z : CoordRingY K r A} {W : ℕ} {c : K}
    (h : TopTermY z W c) : z ≠ 0 := by
  obtain ⟨hc, j₀, N, _, _, hcoeff, _⟩ := h
  rintro rfl
  simp [coordY] at hcoeff
  exact hc hcoeff.symm

private theorem TopTermY.unique {z : CoordRingY K r A} {W₁ W₂ : ℕ} {c₁ c₂ : K}
    (h₁ : TopTermY z W₁ c₁) (h₂ : TopTermY z W₂ c₂) : W₁ = W₂ ∧ c₁ = c₂ := by
  obtain ⟨hc₁, j₁, N₁, hW₁, hb₁, hcf₁, _⟩ := h₁
  obtain ⟨hc₂, j₂, N₂, hW₂, hb₂, hcf₂, _⟩ := h₂
  have hle₁ : W₁ ≤ W₂ := by
    have := hb₂ j₁ N₁ (hcf₁ ▸ hc₁)
    have hW₁z : (r : ℤ) * N₁ + 2 * (j₁ : ℕ) = W₁ := by exact_mod_cast hW₁
    omega
  have hle₂ : W₂ ≤ W₁ := by
    have := hb₁ j₂ N₂ (hcf₂ ▸ hc₂)
    have hW₂z : (r : ℤ) * N₂ + 2 * (j₂ : ℕ) = W₂ := by exact_mod_cast hW₂
    omega
  have hWeq : W₁ = W₂ := le_antisymm hle₁ hle₂
  subst hWeq
  have hj : j₁ = j₂ := Fin.ext (weight_inj hodd.out j₁.isLt j₂.isLt (hW₁.trans hW₂.symm))
  subst hj
  have hrpos : 0 < r := hodd.out.pos
  have hN : N₁ = N₂ := by
    have : r * N₁ = r * N₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hrpos this
  subst hN
  exact ⟨rfl, hcf₁.symm.trans hcf₂⟩

private theorem coordY_mul (z₁ z₂ : CoordRingY K r A) (i : Fin r) :
    coordY (z₁ * z₂) i = ∑ k : Fin r,
      (if k ≤ i then (1 : K[X]) else (X ^ 2 - C A)) * coordY z₁ (i - k) * coordY z₂ k := by
  classical
  obtain ⟨n, hn_eq⟩ : ∃ n, r = n + 1 := ⟨r - 1, (Nat.sub_add_cancel hodd.out.pos).symm⟩
  subst hn_eq
  have hg : AdjoinRoot.root (polyY K (n + 1) A) ^ (n + 1) =
      algebraMap K[X] (CoordRingY K (n + 1) A) (X ^ 2 - C A) := by
    rw [rootY_pow]; rfl
  have hmat := fun i k => leftMulMatrix_pow_basis (basisY K (n + 1) A)
    (AdjoinRoot.root (polyY K (n + 1) A)) (fun j => basisY_apply j) (X ^ 2 - C A) hg z₁ i k
  have hmul : (basisY K (n + 1) A).repr (z₁ * z₂) i =
      ∑ k : Fin (n + 1), Algebra.leftMulMatrix (basisY K (n + 1) A) z₁ i k *
        (basisY K (n + 1) A).repr z₂ k := by
    have := Algebra.leftMulMatrix_mulVec_repr (basisY K (n + 1) A) z₁ z₂
    have hi := congrFun this i
    simpa [Matrix.mulVec, dotProduct] using hi.symm
  rw [coordY, hmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hmat i k]
  rfl

private theorem TopTermY.mul {z₁ z₂ : CoordRingY K r A} {W₁ W₂ : ℕ} {c₁ c₂ : K}
    (h₁ : TopTermY z₁ W₁ c₁) (h₂ : TopTermY z₂ W₂ c₂) :
    TopTermY (z₁ * z₂) (W₁ + W₂) (c₁ * c₂) := by
  classical
  have hrpos : 0 < r := hodd.out.pos
  obtain ⟨n, hn_eq⟩ : ∃ n, r = n + 1 := ⟨r - 1, (Nat.sub_add_cancel hrpos).symm⟩
  subst hn_eq
  obtain ⟨hc₁, j₁, N₁, hW₁, hb₁, hcf₁, hb₁'⟩ := h₁
  obtain ⟨hc₂, j₂, N₂, hW₂, hb₂, hcf₂, hb₂'⟩ := h₂
  have ha : WeightBound (n + 1) (X ^ 2 - C A : K[X]) (((n + 1 : ℕ) : ℤ) * 2) :=
    WeightBound_of_natDegree (by rw [natDegree_X_pow_sub_C]; norm_num)
  have ha2 : (X ^ 2 - C A : K[X]).coeff 2 = 1 := by
    rw [coeff_sub, coeff_X_pow_self, coeff_C]; simp
  let F : Fin (n + 1) → Fin (n + 1) → K[X] := fun i k =>
    (if k ≤ i then (1 : K[X]) else (X ^ 2 - C A)) * coordY z₁ (i - k)
  have hF : ∀ i k : Fin (n + 1),
      WeightBound (n + 1) (F i k) ((W₁ : ℤ) + 2 * (k : ℕ) - 2 * (i : ℕ)) := by
    intro i k
    dsimp only [F]
    by_cases hki : k ≤ i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hki), one_mul]
      have h := hb₁ (i - k)
      rw [Fin.sub_val_of_le hki] at h
      refine h.mono (le_of_eq ?_)
      have : k.val ≤ i.val := hki
      rw [Nat.cast_sub this]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hki)]
      have hlt : i < k := lt_of_not_ge hki
      have h := ha.mul (hb₁ (i - k))
      rw [Fin.coe_sub_iff_lt.mpr hlt] at h
      refine h.mono (le_of_eq ?_)
      have : i.val < k.val := hlt
      rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hF' : ∀ i k : Fin (n + 1), i - k ≠ j₁ →
      WeightBound (n + 1) (F i k) ((W₁ : ℤ) + 2 * (k : ℕ) - 2 * (i : ℕ) - 1) := by
    intro i k hik
    dsimp only [F]
    by_cases hki : k ≤ i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hki), one_mul]
      have h := hb₁' (i - k) hik
      rw [Fin.sub_val_of_le hki] at h
      refine h.mono (le_of_eq ?_)
      have : k.val ≤ i.val := hki
      rw [Nat.cast_sub this]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hki)]
      have hlt : i < k := lt_of_not_ge hki
      have h := ha.mul (hb₁' (i - k) hik)
      rw [Fin.coe_sub_iff_lt.mpr hlt] at h
      refine h.mono (le_of_eq ?_)
      have : i.val < k.val := hlt
      rw [Nat.cast_sub (by omega)]; push_cast; ring
  let j₀ : Fin (n + 1) := j₁ + j₂
  let N₀ : ℕ := if j₁.val + j₂.val < n + 1 then N₁ + N₂ else N₁ + N₂ + 2
  have hW₀ : (n + 1) * N₀ + 2 * j₀.val = W₁ + W₂ := by
    have hv := Fin.val_add j₁ j₂
    by_cases hlt : j₁.val + j₂.val < n + 1
    · have hj₀_val : j₀.val = j₁.val + j₂.val := by rw [hv, Nat.mod_eq_of_lt hlt]
      have hN₀_eq : N₀ = N₁ + N₂ := ite_eq_left_iff.mpr fun h => absurd hlt h
      rw [hN₀_eq, hj₀_val]
      linear_combination hW₁ + hW₂
    · have hj₀_val : j₀.val + (n + 1) = j₁.val + j₂.val := by
        rw [hv, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hN₀_eq : N₀ = N₁ + N₂ + 2 := ite_eq_right_iff.mpr fun h => absurd h hlt
      calc (n + 1) * N₀ + 2 * j₀.val
          = (n + 1) * N₁ + (n + 1) * N₂ + 2 * (j₀.val + (n + 1)) := by rw [hN₀_eq]; ring
        _ = W₁ + W₂ := by rw [hj₀_val]; linear_combination hW₁ + hW₂
  refine ⟨mul_ne_zero hc₁ hc₂, j₀, N₀, hW₀, ?_, ?_, ?_⟩
  · intro i
    rw [coordY_mul]
    refine WeightBound_sum Finset.univ _ fun k _ => ?_
    refine ((hF i k).mul (hb₂ k)).mono (le_of_eq ?_)
    push_cast; ring
  · rw [coordY_mul, finsetSum_coeff, Finset.sum_eq_single j₂]
    · have hik : j₀ - j₂ = j₁ := add_sub_cancel_right j₁ j₂
      have hv := Fin.val_add j₁ j₂
      have hW₂_eq : (W₂ : ℤ) - 2 * (j₂ : ℕ) = ((n + 1 : ℕ) : ℤ) * N₂ := by
        have : (((n + 1) * N₂ + 2 * j₂.val : ℕ) : ℤ) = W₂ := by exact_mod_cast hW₂
        push_cast at this ⊢; linarith
      have hb₂_j₂ : WeightBound (n + 1) (coordY z₂ j₂) (((n + 1 : ℕ) : ℤ) * N₂) := by
        have := hb₂ j₂; rwa [hW₂_eq] at this
      have hW₁_eq : (W₁ : ℤ) - 2 * (j₁ : ℕ) = ((n + 1 : ℕ) : ℤ) * N₁ := by
        have : (((n + 1) * N₁ + 2 * j₁.val : ℕ) : ℤ) = W₁ := by exact_mod_cast hW₁
        push_cast at this ⊢; linarith
      have hb₁_j₁ : WeightBound (n + 1) (coordY z₁ j₁) (((n + 1 : ℕ) : ℤ) * N₁) := by
        have := hb₁ j₁; rwa [hW₁_eq] at this
      by_cases hlt : j₁.val + j₂.val < n + 1
      · have hj₀_val : j₀.val = j₁.val + j₂.val := by rw [hv, Nat.mod_eq_of_lt hlt]
        have hj₂_le : j₂ ≤ j₀ := by rw [Fin.le_iff_val_le_val, hj₀_val]; omega
        have hN₀_eq : N₀ = N₁ + N₂ := ite_eq_left_iff.mpr fun h => absurd hlt h
        rw [hN₀_eq, ite_eq_left_of_eq_true _ _ (eq_true hj₂_le), one_mul, hik,
          coeff_mul_top (Nat.succ_pos n) hb₁_j₁ hb₂_j₂, hcf₁, hcf₂]
      · have hj₀_val : j₀.val = j₁.val + j₂.val - (n + 1) := by
          rw [hv, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hj₂_nle : ¬ j₂ ≤ j₀ := by rw [Fin.le_iff_val_le_val, hj₀_val]; omega
        have hN₀_eq : N₀ = (2 + N₁) + N₂ := by
          have : N₀ = N₁ + N₂ + 2 := ite_eq_right_iff.mpr fun h => absurd h hlt
          omega
        have hprod_bound : WeightBound (n + 1) ((X ^ 2 - C A) * coordY z₁ j₁)
            (((n + 1 : ℕ) : ℤ) * (2 + N₁ : ℕ)) := by
          refine (ha.mul hb₁_j₁).mono (le_of_eq ?_)
          push_cast; ring
        rw [hN₀_eq, ite_eq_right_of_eq_false _ _ (eq_false hj₂_nle), hik,
          coeff_mul_top (Nat.succ_pos n) hprod_bound hb₂_j₂,
          coeff_mul_top (Nat.succ_pos n) ha hb₁_j₁, ha2, one_mul, hcf₁, hcf₂]
    · intro k _ hk
      refine coeff_eq_zero_of_WeightBound ((hF j₀ k).mul (hb₂' k hk)) ?_
      have : (((n + 1) * N₀ + 2 * j₀.val : ℕ) : ℤ) = W₁ + W₂ := by exact_mod_cast hW₀
      push_cast at this ⊢; linarith
    · simp
  · intro i hi
    rw [coordY_mul]
    refine WeightBound_sum Finset.univ _ fun k _ => ?_
    by_cases hk : k = j₂
    · rw [hk]
      have hik : i - j₂ ≠ j₁ := fun h => hi (show i = j₁ + j₂ by rw [← h]; abel)
      refine ((hF' i j₂ hik).mul (hb₂ j₂)).mono (le_of_eq ?_)
      push_cast; ring
    · refine ((hF i k).mul (hb₂' k hk)).mono (le_of_eq ?_)
      push_cast; ring

open Classical in
private noncomputable def weightY (z : CoordRingY K r A) : ℕ :=
  if hz : z = 0 then 0 else (exists_topTermY hz).choose

open Classical in
private noncomputable def lcInf (z : CoordRingY K r A) : K :=
  if hz : z = 0 then 0 else (exists_topTermY hz).choose_spec.choose

private theorem topTermY_self {z : CoordRingY K r A} (hz : z ≠ 0) :
    TopTermY z (weightY z) (lcInf z) := by
  classical
  unfold weightY lcInf
  rw [dite_eq_right_of_eq_false (eq_false hz), dite_eq_right_of_eq_false (eq_false hz)]
  exact (exists_topTermY hz).choose_spec.choose_spec

private theorem lcInf_eq_zero_iff {z : CoordRingY K r A} : lcInf z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    exact (topTermY_self hz).1 h
  · rintro rfl
    simp [lcInf]

private theorem lcInf_ne_zero {z : CoordRingY K r A} (hz : z ≠ 0) : lcInf z ≠ 0 :=
  lcInf_eq_zero_iff.not.mpr hz

private theorem weightY_eq_of_topTermY {z : CoordRingY K r A} {W : ℕ} {c : K}
    (h : TopTermY z W c) : weightY z = W :=
  ((topTermY_self h.ne_zero).unique h).1

private theorem lcInf_eq_of_topTermY {z : CoordRingY K r A} {W : ℕ} {c : K}
    (h : TopTermY z W c) : lcInf z = c :=
  ((topTermY_self h.ne_zero).unique h).2

private theorem weightY_mul {z₁ z₂ : CoordRingY K r A} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    weightY (z₁ * z₂) = weightY z₁ + weightY z₂ :=
  weightY_eq_of_topTermY ((topTermY_self hz₁).mul (topTermY_self hz₂))

private theorem lcInf_mul (z₁ z₂ : CoordRingY K r A) :
    lcInf (z₁ * z₂) = lcInf z₁ * lcInf z₂ := by
  by_cases hz₁ : z₁ = 0
  · subst hz₁; simp [lcInf]
  by_cases hz₂ : z₂ = 0
  · subst hz₂; simp [lcInf]
  exact lcInf_eq_of_topTermY ((topTermY_self hz₁).mul (topTermY_self hz₂))

private theorem coordY_of_poly (q : K[X]) (j : Fin r) :
    coordY (AdjoinRoot.of (polyY K r A) q) j = if (j : ℕ) = 0 then q else 0 := by
  have hpos : 0 < r := hodd.out.pos
  let z0 : Fin r := ⟨0, hpos⟩
  have hbasis0 : AdjoinRoot.of (polyY K r A) q = q • basisY K r A z0 := by
    rw [basisY_apply, pow_zero, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]
  rw [coordY, hbasis0, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_apply]
  by_cases hj : (j : ℕ) = 0
  · have hjeq : z0 = j := Fin.ext hj.symm
    simp [hj, hjeq]
  · have hjne : z0 ≠ j := fun h => hj (congrArg Fin.val h).symm
    simp [hj, hjne]

private theorem topTermY_of_poly {q : K[X]} (hq : q ≠ 0) :
    TopTermY (AdjoinRoot.of (polyY K r A) q) (r * q.natDegree) q.leadingCoeff := by
  have hpos : 0 < r := hodd.out.pos
  let z0 : Fin r := ⟨0, hpos⟩
  refine ⟨leadingCoeff_ne_zero.mpr hq, z0, q.natDegree, by simp [z0], ?_, ?_, ?_⟩
  · intro j
    rw [coordY_of_poly]
    split_ifs with hj
    · rw [hj]; simp only [CharP.cast_eq_zero, mul_zero, sub_zero]
      exact WeightBound_of_natDegree (by push_cast; rfl)
    · exact WeightBound_zero _
  · rw [coordY_of_poly, ite_eq_left_of_eq_true _ _ (eq_true (rfl : (z0 : ℕ) = 0))]
    rfl
  · intro j hj
    have hjval : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    rw [coordY_of_poly, ite_eq_right_of_eq_false _ _ (eq_false hjval)]
    exact WeightBound_zero _

private theorem weightY_of_poly {q : K[X]} (hq : q ≠ 0) :
    weightY (AdjoinRoot.of (polyY K r A) q) = r * q.natDegree :=
  weightY_eq_of_topTermY (topTermY_of_poly hq)

private theorem lcInf_of_poly (q : K[X]) :
    lcInf (AdjoinRoot.of (polyY K r A) q) = q.leadingCoeff := by
  by_cases hq : q = 0
  · subst hq; simp [lcInf]
  · exact lcInf_eq_of_topTermY (topTermY_of_poly hq)

private theorem lcInf_algebraMap_K (c : K) :
    lcInf (algebraMap K (CoordRingY K r A) c) = c := by
  have heq : algebraMap K (CoordRingY K r A) c = AdjoinRoot.of (polyY K r A) (C c) := by
    simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]
  rw [heq, lcInf_of_poly, leadingCoeff_C]

private theorem eq_algebraMap_lcInf_of_weightY_eq_zero {z : CoordRingY K r A}
    (hw : weightY z = 0) : z = algebraMap K (CoordRingY K r A) (lcInf z) := by
  by_cases hz : z = 0
  · subst hz; simp [lcInf]
  obtain ⟨hc, j₀, N, hW, hb, hcf, hb'⟩ := topTermY_self hz
  rw [hw] at hW hb hb'
  have hrpos : 0 < r := hodd.out.pos
  have hj₀0 : (j₀ : ℕ) = 0 := by omega
  have hN0 : N = 0 := by
    have : r * N = 0 := by omega
    exact (Nat.mul_eq_zero.mp this).resolve_left hrpos.ne'
  subst hN0
  have heq_coord : ∀ j : Fin r,
      coordY z j = coordY (AdjoinRoot.of (polyY K r A) (C (lcInf z))) j := by
    intro j
    rw [coordY_of_poly]
    by_cases hj : (j : ℕ) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
      have hjeq : j = j₀ := Fin.ext (hj.trans hj₀0.symm)
      subst hjeq
      ext m
      by_cases hm0 : m = 0
      · subst hm0; rw [hcf, coeff_C_zero]
      · rw [coeff_C_of_ne_zero hm0]
        refine coeff_eq_zero_of_WeightBound (hb j) ?_
        rw [hj]; simp only [CharP.cast_eq_zero, mul_zero, sub_zero]
        have : 0 < m := Nat.pos_of_ne_zero hm0
        exact_mod_cast Nat.mul_pos hrpos this
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
      have hjne : j ≠ j₀ := fun h => hj (congrArg Fin.val h ▸ hj₀0)
      ext m
      rw [coeff_zero]
      refine coeff_eq_zero_of_WeightBound (hb' j hjne) ?_
      have : (0 : ℤ) ≤ (r : ℤ) * m := by positivity
      have : (0 : ℤ) ≤ (j : ℕ) := by positivity
      push_cast at *; linarith
  have hz_eq : z = AdjoinRoot.of (polyY K r A) (C (lcInf z)) := by
    apply (basisY K r A).repr.injective
    refine Finsupp.ext fun j => ?_
    exact heq_coord j
  conv_lhs => rw [hz_eq]
  simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq]

/-- **Every unit of `CoordRingY K r A` lies in `Kˣ`**, equal to `algebraMap K _ (lcInf z)`. -/
private theorem eq_algebraMap_lcInf_of_isUnit {z : CoordRingY K r A} (hu : IsUnit z) :
    z = algebraMap K (CoordRingY K r A) (lcInf z) := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : (1 : CoordRingY K r A) = AdjoinRoot.of (polyY K r A) 1 := (map_one _).symm
  have hw1 : weightY (1 : CoordRingY K r A) = 0 := by
    rw [h1, weightY_of_poly one_ne_zero, natDegree_one, mul_zero]
  have hmul := weightY_mul u.ne_zero u⁻¹.ne_zero
  rw [Units.mul_inv, hw1] at hmul
  exact eq_algebraMap_lcInf_of_weightY_eq_zero (Nat.eq_zero_of_add_eq_zero_right hmul.symm)

private theorem coordY_smul_scaleGrp (g : ScaleGrp K r) (z : CoordRingY K r A) (j : Fin r) :
    coordY (g • z) j = C (g.val ^ (j : ℕ)) * coordY z j := by
  have heq : g • z = ∑ k : Fin r, (C (g.val ^ (k : ℕ)) * coordY z k) • basisY K r A k := by
    conv_lhs => rw [← (basisY K r A).sum_repr z]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm, basisY_apply, scale_smul_def, map_pow, scaleYHom_root, mul_pow,
      ← map_pow, ← C_pow]
    simp only [coordY, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul]
    ring
  rw [coordY, heq, Module.Basis.repr_sum_self]

private theorem topTermY_smul_scaleGrp (g : ScaleGrp K r) {z : CoordRingY K r A} {W : ℕ} {c : K}
    (h : TopTermY z W c) :
    TopTermY (g • z) W ((g.val ^ ((r + 1) / 2)) ^ W * c) := by
  obtain ⟨hc, j₀, N, hW, hb, hcf, hb'⟩ := h
  have hg0 : g.val ≠ 0 := ne_zero_of_pow_eq_one (rou_pow g)
  have hpow_eq : (g.val ^ ((r + 1) / 2)) ^ W = g.val ^ (j₀ : ℕ) := by
    obtain ⟨k, hk⟩ := hodd.out
    have hhalf : (r + 1) / 2 = k + 1 := by omega
    have hexp : ((r + 1) / 2) * W = r * ((k + 1) * N + j₀.val) + j₀.val := by
      rw [← hW, hhalf]
      nlinarith
    rw [← pow_mul, hexp, pow_add, pow_mul, rou_pow g, one_pow, one_mul]
  rw [hpow_eq]
  refine ⟨mul_ne_zero (pow_ne_zero _ hg0) hc, j₀, N, hW, ?_, ?_, ?_⟩
  · intro j n hn
    rw [coordY_smul_scaleGrp, coeff_C_mul] at hn
    exact hb j n (right_ne_zero_of_mul hn)
  · rw [coordY_smul_scaleGrp, coeff_C_mul, hcf]
  · intro j hj n hn
    rw [coordY_smul_scaleGrp, coeff_C_mul] at hn
    exact hb' j hj n (right_ne_zero_of_mul hn)

private theorem weightY_smul_scaleGrp (g : ScaleGrp K r) (z : CoordRingY K r A) :
    weightY (g • z) = weightY z := by
  by_cases hz : z = 0
  · subst hz; simp
  · exact weightY_eq_of_topTermY (topTermY_smul_scaleGrp g (topTermY_self hz))

private theorem lcInf_smul_scaleGrp (g : ScaleGrp K r) (z : CoordRingY K r A) :
    lcInf (g • z) = (g.val ^ ((r + 1) / 2)) ^ weightY z * lcInf z := by
  by_cases hz : z = 0
  · subst hz; simp [lcInf]
  · exact lcInf_eq_of_topTermY (topTermY_smul_scaleGrp g (topTermY_self hz))

private theorem coordY_map {K' : Type} [Field K'] (f : K →+* K') (z : CoordRingY K r A)
    (j : Fin r) :
    coordY (CoordRingY.map f z) j = (coordY z j).map f := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hm : (polyY K r A).Monic := polyY_monic (Fact.out : Odd r).pos.ne'
  have hm' : (polyY K' r (f A)).Monic := polyY_monic (Fact.out : Odd r).pos.ne'
  change (AdjoinRoot.powerBasis' hm').basis.repr (CoordRingY.map f (AdjoinRoot.mk _ p)) _ =
    ((AdjoinRoot.powerBasis' hm).basis.repr (AdjoinRoot.mk _ p) _).map f
  rw [repr_powerBasis', repr_powerBasis']
  exact repr_map f p (j : ℕ)

private theorem topTermY_map {K' : Type} [Field K'] (f : K →+* K')
    {z : CoordRingY K r A} {W : ℕ} {c : K} (h : TopTermY z W c) :
    TopTermY (CoordRingY.map f z) W (f c) := by
  obtain ⟨hc, j₀, N, hW, hb, hcf, hb'⟩ := h
  refine ⟨(map_ne_zero f).mpr hc, j₀, N, hW, ?_, ?_, ?_⟩
  · intro j n hn
    rw [coordY_map, coeff_map] at hn
    exact hb j n ((map_ne_zero f).mp hn)
  · rw [coordY_map, coeff_map, hcf]
  · intro j hj n hn
    rw [coordY_map, coeff_map] at hn
    exact hb' j hj n ((map_ne_zero f).mp hn)

private theorem weightY_map {K' : Type} [Field K'] (f : K →+* K') (z : CoordRingY K r A) :
    weightY (CoordRingY.map f z) = weightY z := by
  by_cases hz : z = 0
  · subst hz; rw [map_zero]; simp [weightY]
  · exact weightY_eq_of_topTermY (topTermY_map f (topTermY_self hz))

private theorem lcInf_map {K' : Type} [Field K'] (f : K →+* K') (z : CoordRingY K r A) :
    lcInf (CoordRingY.map f z) = f (lcInf z) := by
  by_cases hz : z = 0
  · subst hz; simp [lcInf]
  · exact lcInf_eq_of_topTermY (topTermY_map f (topTermY_self hz))

private theorem weightY_finset_prod {ι : Type*} (s : Finset ι) (f : ι → CoordRingY K r A)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    weightY (∏ i ∈ s, f i) = ∑ i ∈ s, weightY (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : CoordRingY K r A) = AdjoinRoot.of (polyY K r A) 1 := (map_one _).symm
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [h1, weightY_of_poly one_ne_zero, natDegree_one, mul_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hprod : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [weightY_mul hfa hprod, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem lcInf_finset_prod {ι : Type*} (s : Finset ι) (f : ι → CoordRingY K r A) :
    lcInf (∏ i ∈ s, f i) = ∏ i ∈ s, lcInf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : CoordRingY K r A) = AdjoinRoot.of (polyY K r A) 1 := (map_one _).symm
    simp only [Finset.prod_empty]
    rw [h1, lcInf_of_poly, leadingCoeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, lcInf_mul, ih]

private theorem card_scaleGrp_prime [hr : Fact r.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ r) :
    Fintype.card (ScaleGrp K r) = r ∧
      Function.Bijective (fun i : Fin r => ScaleGrp.mk hζ.toRootsOfUnity ^ (i : ℕ)) := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  let g₀ : ScaleGrp K r := ScaleGrp.mk hζ.toRootsOfUnity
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

private theorem isIntegralClosure_coordRingY' [IsSmooth K r A] :
    letI : Algebra (FractionRing K[X]) (FractionRing (CoordRingY K r A)) :=
      FractionRing.liftAlgebra K[X] (FractionRing (CoordRingY K r A))
    IsIntegralClosure (CoordRingY K r A) K[X] (FractionRing (CoordRingY K r A)) := by
  letI : Algebra (FractionRing K[X]) (FractionRing (CoordRingY K r A)) :=
    FractionRing.liftAlgebra K[X] (FractionRing (CoordRingY K r A))
  refine ⟨IsFractionRing.injective (CoordRingY K r A) (FractionRing (CoordRingY K r A)),
    fun {x} => ⟨fun hx => IsIntegrallyClosed.isIntegral_iff.mp hx.tower_top, fun ⟨y, hy⟩ => ?_⟩⟩
  rw [← hy]
  exact (Algebra.IsIntegral.isIntegral (R := K[X]) y).map
    (IsScalarTower.toAlgHom K[X] (CoordRingY K r A) (FractionRing (CoordRingY K r A)))

attribute [local instance] FractionRing.liftAlgebra in
/-- In `CoordRingY K r A`, the product of `ScaleGrp`-translates of `z` equals `norm K[X] z`. -/
private theorem prod_smul_eq_of_norm [hr : Fact r.Prime] [IsSmooth K r A] {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) (z : CoordRingY K r A) :
    ∏ g : ScaleGrp K r, g • z = AdjoinRoot.of (polyY K r A) (Algebra.norm K[X] z) := by
  classical
  have : IsGaloisGroup (ScaleGrp K r) K[X] (CoordRingY K r A) := isGaloisGroup_scale (A := A) hζ
  let : MulSemiringAction (ScaleGrp K r) (FractionRing (CoordRingY K r A)) :=
    IsFractionRing.mulSemiringAction (ScaleGrp K r) (CoordRingY K r A)
      (FractionRing (CoordRingY K r A))
  have : IsGalois (FractionRing K[X]) (FractionRing (CoordRingY K r A)) :=
    IsGaloisGroup.isGalois (ScaleGrp K r) (FractionRing K[X]) (FractionRing (CoordRingY K r A))
  have : FiniteDimensional (FractionRing K[X]) (FractionRing (CoordRingY K r A)) :=
    IsGaloisGroup.finiteDimensional (ScaleGrp K r) (FractionRing K[X])
      (FractionRing (CoordRingY K r A))
  have hsmul_alg : ∀ (g : ScaleGrp K r) (s : CoordRingY K r A),
      g • algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) s =
        algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) (g • s) := by
    intro g s; simp [← algebraMap.coe_smul']
  let toGal : ScaleGrp K r →*
      (FractionRing (CoordRingY K r A) ≃ₐ[FractionRing K[X]] FractionRing (CoordRingY K r A)) :=
    MulSemiringAction.toAlgAut (ScaleGrp K r) (FractionRing K[X]) (FractionRing (CoordRingY K r A))
  have htoGal_inj : Function.Injective toGal := by
    intro g₁ g₂ h
    apply eq_of_smul_eq_smul (α := CoordRingY K r A)
    intro s
    apply IsFractionRing.injective (CoordRingY K r A) (FractionRing (CoordRingY K r A))
    rw [← hsmul_alg, ← hsmul_alg]
    exact congrArg (fun σ => σ (algebraMap (CoordRingY K r A) _ s)) h
  have hcardG : Fintype.card (ScaleGrp K r) = r := (card_scaleGrp_prime hζ).1
  have hfinrank : Module.finrank (FractionRing K[X]) (FractionRing (CoordRingY K r A)) = r := by
    rw [← IsGaloisGroup.card_eq_finrank (ScaleGrp K r) (FractionRing K[X])
      (FractionRing (CoordRingY K r A)), Nat.card_eq_fintype_card, hcardG]
  have hcardGal : Fintype.card
      (FractionRing (CoordRingY K r A) ≃ₐ[FractionRing K[X]] FractionRing (CoordRingY K r A)) = r := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfinrank]
  have htoGal_bij : Function.Bijective toGal :=
    (Fintype.bijective_iff_injective_and_card toGal).mpr ⟨htoGal_inj, hcardG.trans hcardGal.symm⟩
  have : IsIntegralClosure (CoordRingY K r A) K[X] (FractionRing (CoordRingY K r A)) :=
    isIntegralClosure_coordRingY'
  have : IsLocalization (Algebra.algebraMapSubmonoid (CoordRingY K r A) K[X]⁰)
      (FractionRing (CoordRingY K r A)) :=
    IsIntegralClosure.isLocalization K[X] (FractionRing K[X])
      (FractionRing (CoordRingY K r A)) (CoordRingY K r A)
  apply IsFractionRing.injective (CoordRingY K r A) (FractionRing (CoordRingY K r A))
  rw [map_prod, ← AdjoinRoot.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K[X] (CoordRingY K r A) (FractionRing (CoordRingY K r A)),
    IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) (FractionRing (CoordRingY K r A)),
    ← Algebra.norm_localization (Rₘ := FractionRing K[X])
      (Sₘ := FractionRing (CoordRingY K r A)) K[X] K[X]⁰ z,
    Algebra.norm_eq_prod_automorphisms]
  exact Fintype.prod_bijective toGal htoGal_bij _ _ fun g => (hsmul_alg g z).symm

private theorem norm_coordRingY_ne_zero' {z : CoordRingY K r A} (hz : z ≠ 0) :
    Algebra.norm K[X] z ≠ 0 := by
  have hz' : (swap (K := K) (ℓ := r) (A := A)).symm z ≠ 0 :=
    fun h => hz ((swap (K := K) (ℓ := r) (A := A)).symm.injective (h.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ := leadingCoeff_normY_eq_pow r A (swap.symm z) hz'
  have hc' : (Algebra.norm K[X] z).leadingCoeff = (c : K) ^ r := by simpa [normY] using hc
  exact leadingCoeff_ne_zero.mp (hc' ▸ pow_ne_zero r c.ne_zero)

private theorem natDegree_norm_eq_weightY [hr : Fact r.Prime] [IsSmooth K r A] {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) {z : CoordRingY K r A} (hz : z ≠ 0) :
    (Algebra.norm K[X] z).natDegree = weightY z := by
  have hprod := congrArg weightY (prod_smul_eq_of_norm hζ z)
  have hgs : ∀ g ∈ (Finset.univ : Finset (ScaleGrp K r)), g • z ≠ 0 := by
    intro g _ h0
    exact hz (by simpa using congrArg (fun x => g⁻¹ • x) h0)
  rw [weightY_finset_prod Finset.univ _ hgs,
    Finset.sum_congr rfl fun g _ => weightY_smul_scaleGrp g z,
    Finset.sum_const, Finset.card_univ, (card_scaleGrp_prime hζ).1, smul_eq_mul,
    weightY_of_poly (norm_coordRingY_ne_zero' hz)] at hprod
  exact Nat.eq_of_mul_eq_mul_left hr.out.pos hprod.symm

private theorem leadingCoeff_norm_eq_lcInf_pow [hr : Fact r.Prime] [IsSmooth K r A] {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) (z : CoordRingY K r A) :
    (Algebra.norm K[X] z).leadingCoeff = lcInf z ^ r := by
  have hprod := congrArg lcInf (prod_smul_eq_of_norm hζ z)
  rw [lcInf_finset_prod, lcInf_of_poly] at hprod
  rw [← hprod]
  simp_rw [lcInf_smul_scaleGrp]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, (card_scaleGrp_prime hζ).1]
  suffices h1 : ∏ x : ScaleGrp K r, (x.val ^ ((r + 1) / 2)) ^ weightY z = 1 by
    rw [h1, one_mul]
  obtain ⟨_, hbij⟩ := card_scaleGrp_prime hζ
  rw [← Fintype.prod_bijective _ hbij _ _ fun _ => rfl]
  let g₀ : ScaleGrp K r := ScaleGrp.mk hζ.toRootsOfUnity
  have hval_pow : ∀ k : ℕ, (g₀ ^ k).val = ζ ^ k := by
    have hg₀ : g₀.val = ζ := hζ.val_toRootsOfUnity_coe
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ScaleGrp.val_mul, ih, hg₀, pow_succ]
  have hterm : ∀ i : Fin r,
      ((g₀ ^ (i : ℕ)).val ^ ((r + 1) / 2)) ^ weightY z =
        (ζ ^ (((r + 1) / 2) * weightY z)) ^ (i : ℕ) := by
    intro i
    rw [hval_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    exact congrArg (ζ ^ ·) (by ring)
  rw [Finset.prod_congr rfl fun i _ => hterm i]
  rw [Fin.prod_univ_eq_prod_range (fun k => (ζ ^ (((r + 1) / 2) * weightY z)) ^ k) r,
    Finset.prod_pow_eq_pow_sum]
  obtain ⟨k, hk⟩ := hodd.out
  have hsum : ∑ i ∈ Finset.range r, i = r * k := by
    have h2 := Finset.sum_range_id_mul_two r
    have hsub : r - 1 = 2 * k := by omega
    rw [hsub] at h2
    nlinarith
  rw [hsum, ← pow_mul, show ((r + 1) / 2) * weightY z * (r * k) =
    r * (((r + 1) / 2) * weightY z * k) by ring, pow_mul, hζ.pow_eq_one, one_pow]

end WeightInf

/-! ## 2. Evaluation and order of vanishing at `(0, b)` in the split case `A = b ^ 2` -/

section EvalPlus

variable {K : Type} [Field K] {r : ℕ} [hr : Fact r.Prime] [hodd : Fact (Odd r)]

/-- Evaluation at `Y = b` on `DescentAlg K (b ^ 2)`. -/
private noncomputable def evalAlgPlus (b : K) : DescentAlg K (b ^ 2) →+* K :=
  AdjoinRoot.lift (RingHom.id K) b (by simp [sq])

private theorem evalAlgPlus_toL (b : K) (q : K[X]) :
    evalAlgPlus b (toL K (b ^ 2) q) = q.eval b := by
  rw [evalAlgPlus, toL, AdjoinRoot.lift_mk, eval₂_id]

/-- Evaluation at `(x, y) = (0, b)` on `CoordRingY K r (b ^ 2)`. -/
private noncomputable def evPlus (b : K) : CoordRingY K r (b ^ 2) →+* K :=
  (evalAlgPlus b).comp modXY

private theorem evPlus_mk (b : K) (P : K[X][X]) :
    evPlus b (AdjoinRoot.mk (polyY K r (b ^ 2)) P) = (P.coeff 0).eval b := by
  rw [evPlus, RingHom.comp_apply, modXY_mk, evalAlgPlus_toL]

private theorem evPlus_of (b : K) (q : K[X]) :
    evPlus b (AdjoinRoot.of (polyY K r (b ^ 2)) q) = q.eval b := by
  rw [← AdjoinRoot.mk_C, evPlus_mk, coeff_C_zero]

private theorem evPlus_root (b : K) :
    evPlus b (AdjoinRoot.root (polyY K r (b ^ 2))) = 0 := by
  rw [← AdjoinRoot.mk_X, evPlus_mk, coeff_X_zero, eval_zero]

private theorem evPlus_smul_scaleGrp (b : K) (g : ScaleGrp K r) (z : CoordRingY K r (b ^ 2)) :
    evPlus b (g • z) = evPlus b z := by
  have heq : (evPlus (r := r) b).comp (scaleYHom g.val (rou_pow g)).toRingHom = evPlus b := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun q => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaleYHom_of]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaleYHom_root,
        map_mul, evPlus_root, mul_zero]
  exact congrArg (fun φ : CoordRingY K r (b ^ 2) →+* K => φ z) heq

/-- `(norm K[X] z)(b) = (evPlus b z) ^ r`. -/
private theorem eval_norm_eq_evPlus_pow (b : K) (z : CoordRingY K r (b ^ 2)) :
    (Algebra.norm K[X] z).eval b = evPlus b z ^ r := by
  have h := congrArg (evalAlgPlus b) (toL_norm z)
  rwa [evalAlgPlus_toL, map_pow] at h

/-- Multiplicity of `Y - b` in `Algebra.norm K[X] z`. -/
private noncomputable def ordPlus (b : K) (z : CoordRingY K r (b ^ 2)) : ℕ :=
  rootMultiplicity b (Algebra.norm K[X] z)

private theorem norm_root_coordRingY (A : K) :
    Algebra.norm K[X] (AdjoinRoot.root (polyY K r A)) = X ^ 2 - C A := by
  have h := norm_of_sub_root (K := K) (ℓ := r) (A := A) 0
  rw [map_zero, zero_sub, zero_pow hodd.out.pos.ne', zero_sub] at h
  have hneg : Algebra.norm K[X] (-AdjoinRoot.root (polyY K r A)) =
      -Algebra.norm K[X] (AdjoinRoot.root (polyY K r A)) := by
    have h1 : (-AdjoinRoot.root (polyY K r A)) =
        algebraMap K[X] _ (-1) * AdjoinRoot.root (polyY K r A) := by simp
    rw [h1, map_mul, Algebra.norm_algebraMap, finrank_coordRingY hodd.out.pos.ne',
      hodd.out.neg_one_pow, neg_one_mul]
  rw [hneg, neg_inj] at h
  exact h

/-- Factoring out the `x₀`-power at `(0, b)`: `(Y + b) ^ (ordPlus b z) * z = x₀ ^ (ordPlus b z) * z'`
with `evPlus b z' ≠ 0`. -/
private theorem exists_mul_pow_eq_root_pow_mul [hsm : IsSmooth K r (b ^ 2)] :
    ∀ (n : ℕ) {z : CoordRingY K r (b ^ 2)}, z ≠ 0 → ordPlus b z = n →
      ∃ z' : CoordRingY K r (b ^ 2), evPlus b z' ≠ 0 ∧
        AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) ^ n * z =
          AdjoinRoot.root (polyY K r (b ^ 2)) ^ n * z' := by
  have h2 : (2 : K) ≠ 0 := hsm.two_ne_zero
  have hb0 : b ≠ 0 := fun h => hsm.const_ne_zero (by rw [h, zero_pow (by norm_num)])
  have h2b : b + b ≠ 0 := by
    have : b + b = 2 * b := (two_mul b).symm
    rw [this]; exact mul_ne_zero h2 hb0
  have hXp_ne : (X + C b : K[X]) ≠ 0 := X_add_C_ne_zero b
  have hXm_ne : (X - C b : K[X]) ≠ 0 := X_sub_C_ne_zero b
  have hXp_eval : (X + C b : K[X]).eval b ≠ 0 := by simp [h2b]
  have hrm_Xp : rootMultiplicity b (X + C b : K[X]) = 0 :=
    rootMultiplicity_eq_zero hXp_eval
  have hrm_Xm : rootMultiplicity b (X - C b : K[X]) = 1 := by
    classical
    rw [rootMultiplicity_X_sub_C]
    simp
  intro n
  induction n with
  | zero =>
    intro z hz hord
    refine ⟨z, ?_, by simp⟩
    intro hev0
    have heval0 : (Algebra.norm K[X] z).eval b = 0 := by
      rw [eval_norm_eq_evPlus_pow, hev0, zero_pow hr.out.ne_zero]
    have hpos : 0 < rootMultiplicity b (Algebra.norm K[X] z) :=
      (rootMultiplicity_pos (norm_coordRingY_ne_zero' hz)).mpr heval0
    rw [ordPlus] at hord
    omega
  | succ n ih =>
    intro z hz hord
    have hev0 : evPlus b z = 0 := by
      by_contra hne
      have heval_ne : (Algebra.norm K[X] z).eval b ≠ 0 := by
        rw [eval_norm_eq_evPlus_pow]; exact pow_ne_zero r hne
      have h0 := rootMultiplicity_eq_zero heval_ne
      rw [ordPlus, h0] at hord
      exact Nat.noConfusion hord
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
    have hP0_eval : (P.coeff 0).eval b = 0 := by rwa [← evPlus_mk (r := r)]
    obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr hP0_eval
    let P₁ : K[X][X] := P.divX
    have hP_decomp : P = X * P₁ + C (P.coeff 0) := (X_mul_divX_add P).symm
    let x₀ : CoordRingY K r (b ^ 2) := AdjoinRoot.root (polyY K r (b ^ 2))
    let z₁ : CoordRingY K r (b ^ 2) := AdjoinRoot.mk (polyY K r (b ^ 2)) P₁
    let w : CoordRingY K r (b ^ 2) :=
      AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) * z₁ +
        x₀ ^ (r - 1) * AdjoinRoot.of (polyY K r (b ^ 2)) q₀
    have hstep : AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) *
        AdjoinRoot.mk (polyY K r (b ^ 2)) P = x₀ * w := by
      have hmkP : AdjoinRoot.mk (polyY K r (b ^ 2)) P =
          x₀ * z₁ + AdjoinRoot.of (polyY K r (b ^ 2)) ((X - C b) * q₀) := by
        conv_lhs => rw [hP_decomp]
        rw [RingHom.map_add, RingHom.map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, hq₀]
      rw [hmkP, mul_add]
      have hxb : AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) *
          AdjoinRoot.of (polyY K r (b ^ 2)) ((X - C b) * q₀) =
          x₀ * (x₀ ^ (r - 1) * AdjoinRoot.of (polyY K r (b ^ 2)) q₀) := by
        rw [← RingHom.map_mul]
        have hpoly : (X + C b) * ((X - C b) * q₀) = (X ^ 2 - C (b ^ 2)) * q₀ := by
          rw [C_pow]; ring
        rw [hpoly, RingHom.map_mul, ← rootY_pow (K := K) (ℓ := r) (A := b ^ 2)]
        have hr1 : x₀ ^ r = x₀ * x₀ ^ (r - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hr.out.pos]
        rw [hr1]
        ring
      dsimp only [w]
      linear_combination hxb
    have hXp_of_ne : AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) ≠ 0 := by
      intro h0
      have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos
        (polyY_monic (K := K) (A := b ^ 2) hr.out.ne_zero) (by
          rw [degree_eq_natDegree (polyY_monic hr.out.ne_zero).ne_zero, natDegree_polyY]
          exact_mod_cast hr.out.pos)
      exact hXp_ne (hinj (h0.trans (map_zero _).symm))
    have hw_ne : w ≠ 0 := right_ne_zero_of_mul (hstep ▸ mul_ne_zero hXp_of_ne hz)
    have hnorm_step := congrArg (Algebra.norm K[X]) hstep
    rw [map_mul, map_mul, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      finrank_coordRingY hr.out.ne_zero, norm_root_coordRingY] at hnorm_step
    have hfac : (X ^ 2 - C (b ^ 2) : K[X]) = (X - C b) * (X + C b) := by
      rw [C_pow]; ring
    rw [hfac] at hnorm_step
    have hrm_eq := congrArg (rootMultiplicity b) hnorm_step
    have hrm_Xpr : rootMultiplicity b ((X + C b : K[X]) ^ r) = 0 :=
      rootMultiplicity_eq_zero (by simp [pow_ne_zero r h2b])
    have hnz_lhs : (X + C b) ^ r * Algebra.norm K[X] (AdjoinRoot.mk (polyY K r (b ^ 2)) P) ≠ 0 :=
      mul_ne_zero (pow_ne_zero r hXp_ne) (norm_coordRingY_ne_zero' hz)
    have hnz_rhs : (X - C b) * (X + C b) * Algebra.norm K[X] w ≠ 0 :=
      hnorm_step ▸ hnz_lhs
    rw [rootMultiplicity_mul hnz_lhs, hrm_Xpr, zero_add,
      rootMultiplicity_mul hnz_rhs, rootMultiplicity_mul (mul_ne_zero hXm_ne hXp_ne),
      hrm_Xm, hrm_Xp, add_zero] at hrm_eq
    have hord_w : ordPlus b w = n := by
      unfold ordPlus at hord ⊢
      omega
    obtain ⟨z', hz'0, hz'_eq⟩ := ih hw_ne hord_w
    refine ⟨z', hz'0, ?_⟩
    calc AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) ^ (n + 1) *
          AdjoinRoot.mk (polyY K r (b ^ 2)) P
        = AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) ^ n *
            (AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) *
              AdjoinRoot.mk (polyY K r (b ^ 2)) P) := by rw [pow_succ']; ring
      _ = AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) ^ n * (x₀ * w) := by rw [hstep]
      _ = x₀ * (AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b) ^ n * w) := by ring
      _ = x₀ * (x₀ ^ n * z') := by rw [hz'_eq]
      _ = x₀ ^ (n + 1) * z' := by ring

end EvalPlus

/-! ## 3. `(1 - ζ)`-torsion in the split case `A = b ^ 2` (H3(a), Schaefer Prop. 3.2) -/

section SplitTorsion

variable {K : Type} [Field K] {r : ℕ} [hr : Fact r.Prime] [hodd : Fact (Odd r)]

private noncomputable def Qplus (b : K) : Ideal (CoordRingY K r (b ^ 2)) :=
  (pointIdeal (ℓ := r) (A := b ^ 2) 0 b).map swap

private noncomputable def Qminus (b : K) : Ideal (CoordRingY K r (b ^ 2)) :=
  (pointIdeal (ℓ := r) (A := b ^ 2) 0 (-b)).map swap

private theorem Qplus_eq_span (b : K) :
    Qplus (r := r) b =
      Ideal.span {AdjoinRoot.root (polyY K r (b ^ 2)),
        AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} := by
  unfold Qplus
  rw [map_swap_pointIdeal, C_0, map_zero, sub_zero]

private theorem Qminus_eq_span (b : K) :
    Qminus (r := r) b =
      Ideal.span {AdjoinRoot.root (polyY K r (b ^ 2)),
        AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b)} := by
  have heq : (X - C (-b) : K[X]) = X + C b := by rw [C_neg, sub_neg_eq_add]
  unfold Qminus
  rw [map_swap_pointIdeal, C_0, map_zero, sub_zero, heq]

private theorem Qplus_ne_bot (b : K) : Qplus (r := r) b ≠ ⊥ :=
  (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr (pointIdeal_ne_bot 0 b)

private theorem Qminus_ne_bot (b : K) : Qminus (r := r) b ≠ ⊥ :=
  (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr (pointIdeal_ne_bot 0 (-b))

private theorem Qplus_mul_Qminus (b : K) [hsm : IsSmooth K r (b ^ 2)] :
    Qplus (r := r) b * Qminus b = Ideal.span {AdjoinRoot.root (polyY K r (b ^ 2))} := by
  set x₀ : CoordRingY K r (b ^ 2) := AdjoinRoot.root (polyY K r (b ^ 2))
  set ym : CoordRingY K r (b ^ 2) := AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)
  set yp : CoordRingY K r (b ^ 2) := AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b)
  rw [Qplus_eq_span, Qminus_eq_span]
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro u hu v hv
    rw [Ideal.mem_span_pair] at hu hv
    obtain ⟨a₁, b₁, rfl⟩ := hu
    obtain ⟨a₂, b₂, rfl⟩ := hv
    have hy : ym * yp = x₀ * x₀ ^ (r - 1) := by
      dsimp only [ym, yp, x₀]
      rw [← RingHom.map_mul, show (X - C b) * (X + C b : K[X]) = X ^ 2 - C (b ^ 2) by
        rw [C_pow]; ring, ← rootY_pow (K := K) (ℓ := r) (A := b ^ 2),
        ← pow_succ', Nat.sub_add_cancel hr.out.pos]
    rw [Ideal.mem_span_singleton]
    refine ⟨a₁ * a₂ * x₀ + a₁ * b₂ * yp + b₁ * a₂ * ym + b₁ * b₂ * x₀ ^ (r - 1), ?_⟩
    linear_combination b₁ * b₂ * hy
  · rw [Ideal.span_singleton_le_iff_mem]
    have h2 : (2 : K) ≠ 0 := hsm.two_ne_zero
    have hb0 : b ≠ 0 := fun h => hsm.const_ne_zero (by rw [h, zero_pow (by norm_num)])
    have h2b : (2 : K) * b ≠ 0 := mul_ne_zero h2 hb0
    have hx_yp : x₀ * yp ∈ Ideal.span {x₀, ym} * Ideal.span {x₀, yp} :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have hx_ym : x₀ * ym ∈ Ideal.span {x₀, ym} * Ideal.span {x₀, yp} := by
      rw [mul_comm x₀ ym]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        (Ideal.subset_span (Set.mem_insert _ _))
    have hdiff : yp - ym = algebraMap K (CoordRingY K r (b ^ 2)) (2 * b) := by
      dsimp only [yp, ym]
      rw [← RingHom.map_sub, show (X + C b) - (X - C b : K[X]) = C (2 * b) by
        rw [C_mul, map_ofNat]; ring, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
        Polynomial.algebraMap_eq]
    have hx_eq : x₀ = algebraMap K (CoordRingY K r (b ^ 2)) (2 * b)⁻¹ *
        (x₀ * yp - x₀ * ym) := by
      rw [← mul_sub, hdiff, mul_comm x₀, ← mul_assoc, ← RingHom.map_mul,
        inv_mul_cancel₀ h2b, map_one, one_mul]
    rw [hx_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hx_yp hx_ym)

private theorem Qplus_pow_le_span (b : K) :
    ∀ k : ℕ, Qplus (r := r) b ^ k ≤
      Ideal.span {AdjoinRoot.root (polyY K r (b ^ 2)) ^ k} ⊔
        Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} := by
  set x₀ : CoordRingY K r (b ^ 2) := AdjoinRoot.root (polyY K r (b ^ 2))
  set ym : CoordRingY K r (b ^ 2) := AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)
  intro k
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.span_singleton_one]
    exact le_sup_left
  | succ k ih =>
    rw [pow_succ _ k]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.mul_le]
    intro u hu v hv
    rw [Qplus_eq_span, Ideal.mem_span_pair] at hv
    obtain ⟨c₁, d₁, rfl⟩ := hv
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨s₁, rfl⟩ := Ideal.mem_span_singleton.mp hu₁
    obtain ⟨s₂, rfl⟩ := Ideal.mem_span_singleton.mp hu₂
    refine Submodule.mem_sup.mpr ⟨x₀ ^ (k + 1) * (s₁ * c₁),
      Ideal.mem_span_singleton.mpr ⟨s₁ * c₁, rfl⟩,
      ym * (s₁ * d₁ * x₀ ^ k + s₂ * (c₁ * x₀ + d₁ * ym)),
      Ideal.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
    ring

private theorem Qminus_pow_le_span (b : K) :
    ∀ k : ℕ, Qminus (r := r) b ^ k ≤
      Ideal.span {AdjoinRoot.root (polyY K r (b ^ 2)) ^ k} ⊔
        Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b)} := by
  set x₀ : CoordRingY K r (b ^ 2) := AdjoinRoot.root (polyY K r (b ^ 2))
  set yp : CoordRingY K r (b ^ 2) := AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b)
  intro k
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.span_singleton_one]
    exact le_sup_left
  | succ k ih =>
    rw [pow_succ _ k]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.mul_le]
    intro u hu v hv
    rw [Qminus_eq_span, Ideal.mem_span_pair] at hv
    obtain ⟨c₁, d₁, rfl⟩ := hv
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨s₁, rfl⟩ := Ideal.mem_span_singleton.mp hu₁
    obtain ⟨s₂, rfl⟩ := Ideal.mem_span_singleton.mp hu₂
    refine Submodule.mem_sup.mpr ⟨x₀ ^ (k + 1) * (s₁ * c₁),
      Ideal.mem_span_singleton.mpr ⟨s₁ * c₁, rfl⟩,
      yp * (s₁ * d₁ * x₀ ^ k + s₂ * (c₁ * x₀ + d₁ * yp)),
      Ideal.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
    ring

private theorem Qplus_pow_r (b : K) [IsSmooth K r (b ^ 2)] :
    Qplus (r := r) b ^ r = Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} := by
  have hle_plus : Qplus (r := r) b ^ r ≤
      Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} := by
    refine (Qplus_pow_le_span b r).trans (sup_le ?_ le_rfl)
    rw [Ideal.span_singleton_le_iff_mem, rootY_pow,
      show (X ^ 2 - C (b ^ 2) : K[X]) = (X - C b) * (X + C b) by rw [C_pow]; ring,
      RingHom.map_mul]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  have hle_minus : Qminus (r := r) b ^ r ≤
      Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b)} := by
    refine (Qminus_pow_le_span b r).trans (sup_le ?_ le_rfl)
    rw [Ideal.span_singleton_le_iff_mem, rootY_pow,
      show (X ^ 2 - C (b ^ 2) : K[X]) = (X + C b) * (X - C b) by rw [C_pow]; ring,
      RingHom.map_mul]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  have hprod : Qplus (r := r) b ^ r * Qminus b ^ r =
      Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} *
        Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b)} := by
    rw [← mul_pow, Qplus_mul_Qminus, Ideal.span_singleton_pow, rootY_pow,
      Ideal.span_singleton_mul_span_singleton, ← RingHom.map_mul]
    congr 2; congr 1
    rw [C_pow]; ring
  have hQm_ne : Qminus (r := r) b ^ r ≠ ⊥ := pow_ne_zero r (Qminus_ne_bot b)
  have hmul_eq : Qplus (r := r) b ^ r * Qminus b ^ r =
      Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} * Qminus b ^ r := by
    apply le_antisymm
    · exact Ideal.mul_mono_left hle_plus
    · calc Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} * Qminus b ^ r
          ≤ Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} *
              Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b)} :=
            Ideal.mul_mono_right hle_minus
        _ = Qplus (r := r) b ^ r * Qminus b ^ r := hprod.symm
  exact mul_right_cancel₀ hQm_ne hmul_eq

private theorem Qminus_pow_r (b : K) [IsSmooth K r (b ^ 2)] :
    Qminus (r := r) b ^ r = Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b)} := by
  have hprod : Qplus (r := r) b ^ r * Qminus b ^ r =
      Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} *
        Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X + C b)} := by
    rw [← mul_pow, Qplus_mul_Qminus, Ideal.span_singleton_pow, rootY_pow,
      Ideal.span_singleton_mul_span_singleton, ← RingHom.map_mul]
    congr 2; congr 1
    rw [C_pow]; ring
  rw [Qplus_pow_r] at hprod
  have hQp_ne : Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} ≠ ⊥ := by
    rw [ ← Qplus_pow_r ]
    exact pow_ne_zero r (Qplus_ne_bot b)
  exact mul_left_cancel₀ hQp_ne hprod

private theorem smul_Qplus (b : K) (g : ScaleGrp K r) :
    g • Qplus (r := r) b = Qplus b := by
  have hg0 : g.val ≠ 0 := ne_zero_of_pow_eq_one (rou_pow g)
  have hu : IsUnit (AdjoinRoot.of (polyY K r (b ^ 2)) (C g.val)) :=
    (isUnit_C.mpr (IsUnit.mk0 g.val hg0)).map _
  rw [Qplus_eq_span, Ideal.pointwise_smul_def, Ideal.map_span]
  have hset : (MulSemiringAction.toRingHom (ScaleGrp K r) (CoordRingY K r (b ^ 2)) g) ''
      {AdjoinRoot.root (polyY K r (b ^ 2)), AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} =
      {AdjoinRoot.of (polyY K r (b ^ 2)) (C g.val) * AdjoinRoot.root (polyY K r (b ^ 2)),
        AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} := by
    rw [Set.image_pair]
    congr 1
    · exact scale_smul_root g
    · exact congrArg (fun x : CoordRingY K r (b ^ 2) => ({x} : Set (CoordRingY K r (b ^ 2))))
        (scaleYHom_of (A := b ^ 2) g.val (rou_pow g) (X - C b))
  rw [hset, span_pair_unit_mul hu]

private theorem relNorm_Qplus (b : K) [hsm : IsSmooth K r (b ^ 2)] :
    Ideal.relNorm K[X] (Qplus (r := r) b) = Ideal.span {X - C b} := by
  have hb0 : b ≠ 0 := fun h => hsm.const_ne_zero (by rw [h, zero_pow (by norm_num)])
  have hcurve : b ^ 2 = (0 : K) ^ r + b ^ 2 := by rw [zero_pow hr.out.ne_zero, zero_add]
  exact normIdealY_pointIdeal (ℓ := r) (A := b ^ 2) 0 b hcurve hb0

private theorem smul_ideal_eq_map_scaleEquivY' {A : K} (g : ScaleGrp K r)
    (I : Ideal (CoordRingY K r A)) :
    g • I = I.map (scaleEquivY g.val (rou_pow g)) := by
  have heq : ∀ z : CoordRingY K r A, scaleEquivY g.val (rou_pow g) z = g • z := by
    intro z
    obtain ⟨v, rfl⟩ := (swap (K := K) (ℓ := r) (A := A)).surjective z
    rw [scaleEquivY_swap, scale_smul_def]
    exact congrArg (fun φ : CoordRing K r A →+* CoordRingY K r A => φ v)
      (swap_comp_scaleHom (K := K) (ℓ := r) (A := A) g.val (rou_pow g))
  have hsurj : Function.Surjective
      (MulSemiringAction.toRingHom (ScaleGrp K r) (CoordRingY K r A) g) :=
    fun x => ⟨g⁻¹ • x, smul_inv_smul g x⟩
  rw [Ideal.pointwise_smul_def]
  ext w
  rw [Ideal.mem_map_iff_of_surjective _ hsurj,
    Ideal.mem_map_iff_of_surjective _ (scaleEquivY g.val (rou_pow g)).surjective]
  exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h ▸ heq z⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h ▸ (heq z).symm⟩⟩

private theorem relNorm_smul_scaleGrp' {A : K} [IsSmooth K r A] (g : ScaleGrp K r)
    (I : Ideal (CoordRingY K r A)) :
    Ideal.relNorm K[X] (g • I) = Ideal.relNorm K[X] I := by
  rw [smul_ideal_eq_map_scaleEquivY', Ideal.relNorm_map_algEquiv]

private theorem exists_norm_eq_of_span_mul_smul_eq' {A : K} [IsSmooth K r A] (g : ScaleGrp K r)
    {I : Ideal (CoordRingY K r A)} (hI : I ≠ ⊥) {a d : CoordRingY K r A} (ha : a ≠ 0) (hd : d ≠ 0)
    (hab : Ideal.span {a} * (g • I) = Ideal.span {d} * I) :
    ∃ d' : CoordRingY K r A, d' ≠ 0 ∧
      Ideal.span {a} * (g • I) = Ideal.span {d'} * I ∧
      Algebra.norm K[X] a = Algebra.norm K[X] d' := by
  have hrel := congrArg (Ideal.relNorm K[X]) hab
  rw [map_mul, map_mul, Ideal.relNorm_singleton, Ideal.relNorm_singleton,
    relNorm_smul_scaleGrp'] at hrel
  obtain ⟨x₀, hx₀I, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hNne : Ideal.relNorm K[X] I ≠ ⊥ := by
    intro hbot
    have hmem : Algebra.norm K[X] x₀ ∈ Ideal.relNorm K[X] I := Ideal.norm_mem_relNorm K[X] I hx₀I
    rw [hbot, Ideal.mem_bot] at hmem
    exact norm_coordRingY_ne_zero' hx₀0 hmem
  set gI : K[X] := Submodule.IsPrincipal.generator (Ideal.relNorm K[X] I)
  have hgI_span : Ideal.span {gI} = Ideal.relNorm K[X] I := Ideal.span_singleton_generator _
  have hgI0 : gI ≠ 0 := fun h => hNne (by rw [← hgI_span, h, Ideal.span_singleton_eq_bot])
  rw [← hgI_span, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_span_singleton] at hrel
  have hassoc : Associated (Algebra.norm K[X] a) (Algebra.norm K[X] d) := by
    obtain ⟨u_d, hu_d⟩ := hrel
    rw [Algebra.intNorm_eq_norm] at hu_d
    exact ⟨u_d, mul_right_cancel₀ hgI0 (by linear_combination hu_d)⟩
  obtain ⟨u_pol, hu_pol⟩ := hassoc.symm
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := Polynomial.isUnit_iff.mp u_pol.isUnit
  lift c₀ to Kˣ using hc₀
  have hnorm_eq : Algebra.norm K[X] a = C (c₀ : K) * Algebra.norm K[X] d := by
    rw [← hu_pol, ← hc₀_eq, mul_comm]
  have ha' : (swap (K := K) (ℓ := r) (A := A)).symm a ≠ 0 :=
    fun h => ha ((swap (K := K) (ℓ := r) (A := A)).symm.injective (h.trans (map_zero _).symm))
  have hd' : (swap (K := K) (ℓ := r) (A := A)).symm d ≠ 0 :=
    fun h => hd ((swap (K := K) (ℓ := r) (A := A)).symm.injective (h.trans (map_zero _).symm))
  obtain ⟨u₁, hu₁⟩ := leadingCoeff_normY_eq_pow r A (swap.symm a) ha'
  obtain ⟨u₂, hu₂⟩ := leadingCoeff_normY_eq_pow r A (swap.symm d) hd'
  have hu₁' : (Algebra.norm K[X] a).leadingCoeff = (u₁ : K) ^ r := by simpa [normY] using hu₁
  have hu₂' : (Algebra.norm K[X] d).leadingCoeff = (u₂ : K) ^ r := by simpa [normY] using hu₂
  have hlc := congrArg Polynomial.leadingCoeff hnorm_eq
  rw [leadingCoeff_mul, leadingCoeff_C, hu₁', hu₂'] at hlc
  set u : Kˣ := u₁ * u₂⁻¹
  have hur : (u : K) ^ r = (c₀ : K) := by
    simp only [u, Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow, hlc]
    exact mul_inv_cancel_right₀ (pow_ne_zero r u₂.ne_zero) _
  set d' : CoordRingY K r A := algebraMap K (CoordRingY K r A) (u : K) * d
  have huS : IsUnit (algebraMap K (CoordRingY K r A) (u : K)) := u.isUnit.map _
  have hd'0 : d' ≠ 0 := mul_ne_zero huS.ne_zero hd
  have hspan : Ideal.span {d'} = Ideal.span {d} := by
    rw [Ideal.span_singleton_eq_span_singleton]
    refine ⟨huS.unit⁻¹, ?_⟩
    calc d' * ↑huS.unit⁻¹
        = d * (algebraMap K (CoordRingY K r A) (u : K) * ↑huS.unit⁻¹) := by
            simp only [d']; ring
      _ = d := by rw [IsUnit.mul_val_inv, mul_one]
  refine ⟨d', hd'0, by rwa [hspan], ?_⟩
  have halg : algebraMap K (CoordRingY K r A) (u : K) =
      algebraMap K[X] (CoordRingY K r A) (C (u : K)) :=
    IsScalarTower.algebraMap_apply K K[X] (CoordRingY K r A) (u : K)
  rw [show d' = algebraMap K[X] (CoordRingY K r A) (C (u : K)) * d by rw [← halg],
    map_mul, Algebra.norm_algebraMap, finrank_coordRingY hr.out.ne_zero, ← C_pow, hur, hnorm_eq]

private theorem mem_zpowers_scaleGrp' {g₀ : ScaleGrp K r} (hg₀ : IsPrimitiveRoot g₀.val r)
    (g : ScaleGrp K r) : g ∈ Subgroup.zpowers g₀ := by
  obtain ⟨i, -, hi⟩ := hg₀.eq_pow_of_pow_eq_one (rou_pow g)
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(i : ℤ), ?_⟩
  rw [zpow_natCast]
  apply ScaleGrp.ext
  have hval_pow : ∀ k : ℕ, (g₀ ^ k).val = g₀.val ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ScaleGrp.val_mul, ih, pow_succ]
  rw [hval_pow, hi]

attribute [local instance] FractionRing.liftAlgebra in
private theorem exists_mul_smul_eq_of_norm_eq' {A : K} [IsSmooth K r A] {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) {g₀ : ScaleGrp K r} (hg₀ : IsPrimitiveRoot g₀.val r)
    {a b' : CoordRingY K r A} (ha : a ≠ 0) (hb' : b' ≠ 0)
    (hnorm : Algebra.norm K[X] a = Algebra.norm K[X] b') :
    ∃ z : CoordRingY K r A, z ≠ 0 ∧ b' * (g₀ • z) = a * z := by
  classical
  have : IsGaloisGroup (ScaleGrp K r) K[X] (CoordRingY K r A) := isGaloisGroup_scale (A := A) hζ
  let : MulSemiringAction (ScaleGrp K r) (FractionRing (CoordRingY K r A)) :=
    IsFractionRing.mulSemiringAction (ScaleGrp K r) (CoordRingY K r A)
      (FractionRing (CoordRingY K r A))
  have : IsGalois (FractionRing K[X]) (FractionRing (CoordRingY K r A)) :=
    IsGaloisGroup.isGalois (ScaleGrp K r) (FractionRing K[X]) (FractionRing (CoordRingY K r A))
  have : FiniteDimensional (FractionRing K[X]) (FractionRing (CoordRingY K r A)) :=
    IsGaloisGroup.finiteDimensional (ScaleGrp K r) (FractionRing K[X])
      (FractionRing (CoordRingY K r A))
  have hsmul_alg : ∀ (g : ScaleGrp K r) (s : CoordRingY K r A),
      g • algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) s =
        algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) (g • s) := by
    intro g s; simp [← algebraMap.coe_smul']
  let toGal : ScaleGrp K r →*
      (FractionRing (CoordRingY K r A) ≃ₐ[FractionRing K[X]] FractionRing (CoordRingY K r A)) :=
    MulSemiringAction.toAlgAut (ScaleGrp K r) (FractionRing K[X]) (FractionRing (CoordRingY K r A))
  have htoGal_inj : Function.Injective toGal := by
    intro g₁ g₂ h
    apply eq_of_smul_eq_smul (α := CoordRingY K r A)
    intro s
    apply IsFractionRing.injective (CoordRingY K r A) (FractionRing (CoordRingY K r A))
    rw [← hsmul_alg, ← hsmul_alg]
    exact congrArg (fun σ => σ (algebraMap (CoordRingY K r A) _ s)) h
  have hcardG : Fintype.card (ScaleGrp K r) = r := (card_scaleGrp_prime hζ).1
  have hfinrank : Module.finrank (FractionRing K[X]) (FractionRing (CoordRingY K r A)) = r := by
    rw [← IsGaloisGroup.card_eq_finrank (ScaleGrp K r) (FractionRing K[X])
      (FractionRing (CoordRingY K r A)), Nat.card_eq_fintype_card, hcardG]
  have hcardGal : Fintype.card
      (FractionRing (CoordRingY K r A) ≃ₐ[FractionRing K[X]] FractionRing (CoordRingY K r A)) = r := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfinrank]
  have htoGal_bij : Function.Bijective toGal :=
    (Fintype.bijective_iff_injective_and_card toGal).mpr ⟨htoGal_inj, hcardG.trans hcardGal.symm⟩
  let σ₀ := toGal g₀
  have hgenGal : ∀ σ, σ ∈ Subgroup.zpowers σ₀ := by
    intro σ
    obtain ⟨g, rfl⟩ := htoGal_bij.2 σ
    obtain ⟨k, rfl⟩ := mem_zpowers_scaleGrp' hg₀ g
    exact ⟨k, (map_zpow toGal g₀ k).symm⟩
  have : IsCyclic
      (FractionRing (CoordRingY K r A) ≃ₐ[FractionRing K[X]] FractionRing (CoordRingY K r A)) :=
    ⟨σ₀, hgenGal⟩
  have haL : algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) a ≠ 0 :=
    fun h => ha (IsFractionRing.injective (CoordRingY K r A) _
      (h.trans (map_zero (algebraMap (CoordRingY K r A) _)).symm))
  have : IsIntegralClosure (CoordRingY K r A) K[X] (FractionRing (CoordRingY K r A)) :=
    isIntegralClosure_coordRingY'
  have : IsLocalization (Algebra.algebraMapSubmonoid (CoordRingY K r A) K[X]⁰)
      (FractionRing (CoordRingY K r A)) :=
    IsIntegralClosure.isLocalization K[X] (FractionRing K[X])
      (FractionRing (CoordRingY K r A)) (CoordRingY K r A)
  have hnorm_b_div_a : Algebra.norm (FractionRing K[X])
      (algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) b' /
        algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) a) = 1 := by
    have hmul : Algebra.norm (FractionRing K[X])
          (algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) b' /
            algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) a) *
        Algebra.norm (FractionRing K[X])
          (algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) a) =
        Algebra.norm (FractionRing K[X])
          (algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) b') := by
      rw [← map_mul, div_mul_cancel₀ _ haL]
    rw [Algebra.norm_localization (Rₘ := FractionRing K[X])
          (Sₘ := FractionRing (CoordRingY K r A)) K[X] K[X]⁰ a,
        Algebra.norm_localization (Rₘ := FractionRing K[X])
          (Sₘ := FractionRing (CoordRingY K r A)) K[X] K[X]⁰ b', hnorm] at hmul
    have hnb0 : algebraMap K[X] (FractionRing K[X]) (Algebra.norm K[X] b') ≠ 0 :=
      fun h0 => norm_coordRingY_ne_zero' hb'
        (IsFractionRing.injective K[X] (FractionRing K[X])
          (h0.trans (map_zero (algebraMap K[X] (FractionRing K[X]))).symm))
    exact mul_right_cancel₀ hnb0 (hmul.trans (one_mul _).symm)
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hgenGal hnorm_b_div_a
  obtain ⟨⟨z, d⟩, hzd⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid (CoordRingY K r A) K[X]⁰)
    (y : FractionRing (CoordRingY K r A))
  obtain ⟨t, ht, htd⟩ := d.prop
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hzd
    have hdL0 : algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) d.val ≠ 0 := by
      rw [← htd, ← IsScalarTower.algebraMap_apply K[X] (CoordRingY K r A)
        (FractionRing (CoordRingY K r A))]
      intro h0
      have htF0 : algebraMap K[X] (FractionRing K[X]) t = 0 :=
        (FaithfulSMul.algebraMap_injective (FractionRing K[X]) (FractionRing (CoordRingY K r A)))
          (by rwa [← IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) _, map_zero])
      exact nonZeroDivisors.ne_zero ht
        (IsFractionRing.injective K[X] (FractionRing K[X]) (htF0.trans (map_zero _).symm))
    exact y.ne_zero ((mul_eq_zero.mp hzd).resolve_right hdL0)
  have htz : (y : FractionRing (CoordRingY K r A)) *
      algebraMap K[X] (FractionRing (CoordRingY K r A)) t =
      algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) z := by
    rwa [IsScalarTower.algebraMap_apply K[X] (CoordRingY K r A)
      (FractionRing (CoordRingY K r A)), htd]
  have hσt : σ₀ (algebraMap K[X] (FractionRing (CoordRingY K r A)) t) =
      algebraMap K[X] (FractionRing (CoordRingY K r A)) t := by
    rw [IsScalarTower.algebraMap_apply K[X] (FractionRing K[X])
      (FractionRing (CoordRingY K r A))]
    exact σ₀.commutes (algebraMap K[X] (FractionRing K[X]) t)
  have hσz : σ₀ (y : FractionRing (CoordRingY K r A)) *
      algebraMap K[X] (FractionRing (CoordRingY K r A)) t =
      algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) (g₀ • z) := by
    calc σ₀ (y : FractionRing (CoordRingY K r A)) *
          algebraMap K[X] (FractionRing (CoordRingY K r A)) t
        = σ₀ ((y : FractionRing (CoordRingY K r A)) *
            algebraMap K[X] (FractionRing (CoordRingY K r A)) t) := by rw [map_mul, hσt]
      _ = σ₀ (algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) z) := by rw [htz]
      _ = algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) (g₀ • z) :=
          hsmul_alg g₀ z
  have hσy0 : σ₀ (y : FractionRing (CoordRingY K r A)) ≠ 0 :=
    (map_ne_zero_iff σ₀ σ₀.injective).mpr y.ne_zero
  have hcross : (y : FractionRing (CoordRingY K r A)) *
      algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) a =
      algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) b' *
        σ₀ (y : FractionRing (CoordRingY K r A)) := by
    rwa [div_eq_div_iff hσy0 haL] at hy
  have hcross' : algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) (b' * (g₀ • z)) =
      algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) (a * z) := by
    rw [map_mul, map_mul, ← htz, ← hσz]
    linear_combination algebraMap K[X] (FractionRing (CoordRingY K r A)) t * hcross.symm
  exact ⟨z, hz0, IsFractionRing.injective (CoordRingY K r A) _ hcross'⟩

attribute [local instance] FractionRing.liftAlgebra in
private theorem ramificationIdx_eq_one_of_not_dvd' {A : K} [hsm : IsSmooth K r A] {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) {π : K[X]} (hndvd : ¬ π ∣ (X ^ 2 - C A : K[X]))
    (Q : Ideal (CoordRingY K r A)) [Q.IsPrime] [Q.LiesOver (Ideal.span {π})] :
    Q.ramificationIdx K[X] = 1 := by
  classical
  have : IsGaloisGroup (ScaleGrp K r) K[X] (CoordRingY K r A) := isGaloisGroup_scale (A := A) hζ
  let : MulSemiringAction (ScaleGrp K r) (FractionRing (CoordRingY K r A)) :=
    IsFractionRing.mulSemiringAction (ScaleGrp K r) (CoordRingY K r A)
      (FractionRing (CoordRingY K r A))
  have : IsGalois (FractionRing K[X]) (FractionRing (CoordRingY K r A)) :=
    IsGaloisGroup.isGalois (ScaleGrp K r) (FractionRing K[X]) (FractionRing (CoordRingY K r A))
  have : IsIntegralClosure (CoordRingY K r A) K[X] (FractionRing (CoordRingY K r A)) :=
    isIntegralClosure_coordRingY'
  have : IsLocalization (Algebra.algebraMapSubmonoid (CoordRingY K r A) K[X]⁰)
      (FractionRing (CoordRingY K r A)) :=
    IsIntegralClosure.isLocalization K[X] (FractionRing K[X])
      (FractionRing (CoordRingY K r A)) (CoordRingY K r A)
  set x₀ : CoordRingY K r A := AdjoinRoot.root (polyY K r A)
  have hx₀_pow : x₀ ^ r = algebraMap K[X] (CoordRingY K r A) (X ^ 2 - C A) := by
    rw [AdjoinRoot.algebraMap_eq]; exact rootY_pow
  have hx₀_gen : Algebra.adjoin (FractionRing K[X])
      {algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) x₀} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hmemS : ∀ s : CoordRingY K r A,
        algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) s ∈
          Algebra.adjoin (FractionRing K[X])
            {algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) x₀} := by
      intro s
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective s
      induction P using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | monomial n b =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
          map_mul, map_pow, ← AdjoinRoot.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K[X] (CoordRingY K r A)
            (FractionRing (CoordRingY K r A)),
          IsScalarTower.algebraMap_apply K[X] (FractionRing K[X])
            (FractionRing (CoordRingY K r A))]
        exact mul_mem (Subalgebra.algebraMap_mem _ _)
          (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) n)
    obtain ⟨⟨u, d⟩, hud⟩ := IsLocalization.surj
      (Algebra.algebraMapSubmonoid (CoordRingY K r A) K[X]⁰) w
    obtain ⟨t, ht, htd⟩ := d.prop
    have htF0 : algebraMap K[X] (FractionRing K[X]) t ≠ 0 :=
      fun h0 => nonZeroDivisors.ne_zero ht
        (IsFractionRing.injective K[X] (FractionRing K[X]) (h0.trans (map_zero _).symm))
    have hwt : w * algebraMap (FractionRing K[X]) (FractionRing (CoordRingY K r A))
        (algebraMap K[X] (FractionRing K[X]) t) =
        algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) u := by
      rwa [← IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) _,
        IsScalarTower.algebraMap_apply K[X] (CoordRingY K r A) _, htd]
    have hw_eq : w = (algebraMap K[X] (FractionRing K[X]) t)⁻¹ •
        algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) u := by
      rw [Algebra.smul_def, map_inv₀, ← hwt, mul_comm w, ← mul_assoc,
        inv_mul_cancel₀ (by
          intro h0
          exact htF0 ((FaithfulSMul.algebraMap_injective (FractionRing K[X])
            (FractionRing (CoordRingY K r A))) (h0.trans (map_zero _).symm))),
        one_mul]
    rw [hw_eq]
    exact Subalgebra.smul_mem _ (hmemS u) _
  have hdiff : (r : CoordRingY K r A) * algebraMap K[X] (CoordRingY K r A) (X ^ 2 - C A) ∈
      differentIdeal K[X] (CoordRingY K r A) :=
    TauCeti.natCast_mul_mem_differentIdeal_of_pow_eq
      (K := FractionRing K[X]) (L := FractionRing (CoordRingY K r A)) hx₀_gen hx₀_pow
  have hunram : Algebra.IsUnramifiedAt K[X] Q := by
    by_contra hram
    have hmemQ : (r : CoordRingY K r A) * algebraMap K[X] (CoordRingY K r A) (X ^ 2 - C A) ∈ Q :=
      Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hram) hdiff
    have hr_unit : IsUnit (r : CoordRingY K r A) := by
      have hrK : IsUnit (r : K) := IsUnit.mk0 (r : K) hsm.natCast_ne_zero
      simpa using hrK.map (algebraMap K (CoordRingY K r A))
    have hfQ : algebraMap K[X] (CoordRingY K r A) (X ^ 2 - C A) ∈ Q :=
      (Q.unit_mul_mem_iff_mem hr_unit).mp hmemQ
    have hfB : (X ^ 2 - C A : K[X]) ∈ Q.under K[X] := hfQ
    rw [← Ideal.over_def Q (Ideal.span {π}), Ideal.mem_span_singleton] at hfB
    exact hndvd hfB
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

private theorem le_span_of_pow_le_span_pow' {A : K} [IsSmooth K r A] {M : Ideal (CoordRingY K r A)}
    {c : CoordRingY K r A} (hc : c ≠ 0) (hle : M ^ r ≤ Ideal.span {c ^ r}) :
    M ≤ Ideal.span {c} := by
  intro m hm
  have hmr : m ^ r ∈ Ideal.span {c ^ r} := hle (Ideal.pow_mem_pow hm r)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hmr
  have hcL : algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) c ≠ 0 :=
    fun h => hc (IsFractionRing.injective (CoordRingY K r A) _
      (h.trans (map_zero (algebraMap (CoordRingY K r A) _)).symm))
  have hcrL : algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) c ^ r ≠ 0 :=
    pow_ne_zero r hcL
  have hpow : (algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) m /
      algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) c) ^ r =
      algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) s := by
    rw [div_pow, ← map_pow, hs, map_mul, map_pow, mul_div_cancel_left₀ _ hcrL]
  have hint : IsIntegral (CoordRingY K r A)
      (algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) m /
        algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) c) := by
    refine ⟨X ^ r - C s, monic_X_pow_sub_C s hr.out.ne_zero, ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hpow, sub_self]
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hmc : algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) (c * t) =
      algebraMap (CoordRingY K r A) (FractionRing (CoordRingY K r A)) m := by
    rw [map_mul, ht, mul_div_cancel₀ _ hcL]
  exact Ideal.mem_span_singleton.mpr
    ⟨t, (IsFractionRing.injective (CoordRingY K r A) _ hmc).symm⟩

private theorem pow_dvd_of_pow_eq_span_of_not_dvd' {A : K} [IsSmooth K r A] {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) {M : Ideal (CoordRingY K r A)} {q π : K[X]}
    (hπ : Irreducible π) (hπq : π ∣ q) (hndvd : ¬ π ∣ (X ^ 2 - C A : K[X]))
    (hMr : M ^ r = Ideal.span {algebraMap K[X] (CoordRingY K r A) q}) :
    π ^ r ∣ q := by
  classical
  by_contra hnr
  have hex : ∃ n : ℕ, ¬ π ^ (n + 1) ∣ q := ⟨r - 1, by rwa [Nat.sub_add_cancel hr.out.pos]⟩
  set k : ℕ := Nat.find hex with hk_def
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hspec := Nat.find_spec hex
    rw [← hk_def, hk_eq, zero_add, pow_one] at hspec
    exact hspec hπq
  have hk_lt : k < r := by
    have hle : k ≤ r - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hr.out.pos])
    have := hr.out.two_le
    omega
  have hk_dvd : π ^ k ∣ q := by
    have hmin := Nat.find_min hex (Nat.sub_lt (by omega : 0 < k) zero_lt_one)
    rw [Nat.sub_add_cancel hk_pos] at hmin
    exact not_not.mp hmin
  obtain ⟨q₀, hq₀⟩ := hk_dvd
  have hndvd_q₀ : ¬ π ∣ q₀ := by
    rintro ⟨q', rfl⟩
    exact (hk_def ▸ Nat.find_spec hex) ⟨q', by rw [hq₀, pow_succ, mul_assoc]⟩
  let P : Ideal K[X] := Ideal.span {π}
  have hPmax : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  have hinjBS : Function.Injective (algebraMap K[X] (CoordRingY K r A)) :=
    AdjoinRoot.algebraMap_eq (polyY K r A) ▸
      AdjoinRoot.of.injective_of_monic_of_degree_pos (polyY_monic hr.out.ne_zero) (by
        rw [degree_eq_natDegree (polyY_monic hr.out.ne_zero).ne_zero, natDegree_polyY]
        exact_mod_cast hr.out.pos)
  have hcomap_bot : Ideal.comap (algebraMap K[X] (CoordRingY K r A)) ⊥ ≤ P := by
    rw [Ideal.comap_bot_of_injective _ hinjBS]; exact bot_le
  obtain ⟨Q, hQmax, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hcomap_bot
  have hQprime : Q.IsPrime := hQmax.isPrime
  have : Q.LiesOver P := ⟨hQP.symm⟩
  change Ideal.comap (algebraMap K[X] (CoordRingY K r A)) Q = P at hQP
  have hQ0 : Q ≠ ⊥ := by
    intro hbot
    have hπP : π ∈ P := Ideal.subset_span (Set.mem_singleton π)
    rw [← hQP, hbot, Ideal.comap_bot_of_injective _ hinjBS, Ideal.mem_bot] at hπP
    exact hπ.ne_zero hπP
  have hMQ : M ≤ Q := by
    intro m hm
    apply hQprime.mem_of_pow_mem r
    have hmr : m ^ r ∈ Ideal.span {algebraMap K[X] (CoordRingY K r A) q} :=
      hMr ▸ Ideal.pow_mem_pow hm r
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hmr
    rw [hs]
    obtain ⟨c, rfl⟩ := hπq
    rw [map_mul, mul_assoc]
    apply Ideal.mul_mem_right
    have hπP : π ∈ Ideal.comap (algebraMap K[X] (CoordRingY K r A)) Q := by
      rw [hQP]; exact Ideal.subset_span (Set.mem_singleton π)
    exact hπP
  have hMr_Qr : M ^ r ≤ Q ^ r :=
    Ideal.le_of_dvd (pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr hMQ) r)
  have hqQr : algebraMap K[X] (CoordRingY K r A) q ∈ Q ^ r :=
    hMr_Qr (by rw [hMr]; exact Ideal.subset_span (Set.mem_singleton _))
  have hq₀Q : algebraMap K[X] (CoordRingY K r A) q₀ ∉ Q := by
    intro hmem
    have hmemP : q₀ ∈ P := by rw [← hQP]; exact hmem
    exact hndvd_q₀ (Ideal.mem_span_singleton.mp hmemP)
  have hsup_q₀ : Q ⊔ Ideal.span {algebraMap K[X] (CoordRingY K r A) q₀} = ⊤ := by
    by_contra hne
    have heq := hQmax.eq_of_le hne le_sup_left
    exact hq₀Q ((le_sup_right.trans heq.symm.le) (Ideal.subset_span (Set.mem_singleton _)))
  have hsup_Qr : Q ^ r ⊔ Ideal.span {algebraMap K[X] (CoordRingY K r A) q₀} = ⊤ := by
    rw [sup_comm] at hsup_q₀ ⊢
    exact Ideal.sup_pow_eq_top hsup_q₀
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsup_Qr.symm ▸ Submodule.mem_top :
    (1 : CoordRingY K r A) ∈ Q ^ r ⊔ Ideal.span {algebraMap K[X] (CoordRingY K r A) q₀})
  obtain ⟨v', rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hπk_Qr : (P.map (algebraMap K[X] (CoordRingY K r A))) ^ k ≤ Q ^ r := by
    have hspan_map : P.map (algebraMap K[X] (CoordRingY K r A)) =
        Ideal.span {algebraMap K[X] (CoordRingY K r A) π} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hspan_map, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    have hprod_Qr : (algebraMap K[X] (CoordRingY K r A) π) ^ k *
        algebraMap K[X] (CoordRingY K r A) q₀ ∈ Q ^ r := by
      rwa [hq₀, map_mul, map_pow] at hqQr
    have heq : (algebraMap K[X] (CoordRingY K r A) π) ^ k =
        (algebraMap K[X] (CoordRingY K r A) π) ^ k * u +
          v' * ((algebraMap K[X] (CoordRingY K r A) π) ^ k *
            algebraMap K[X] (CoordRingY K r A) q₀) := by
      calc (algebraMap K[X] (CoordRingY K r A) π) ^ k
          = (algebraMap K[X] (CoordRingY K r A) π) ^ k *
              (u + algebraMap K[X] (CoordRingY K r A) q₀ * v') := by rw [huv, mul_one]
        _ = _ := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ hprod_Qr)
  have hmap_Q2 : P.map (algebraMap K[X] (CoordRingY K r A)) ≤ Q ^ 2 := by
    by_contra hnQ2
    have hmap_Q : P.map (algebraMap K[X] (CoordRingY K r A)) ≤ Q := by
      rw [Ideal.map_le_iff_le_comap]; exact hQP.symm.le
    obtain ⟨J_id, hJ_id⟩ := Ideal.dvd_iff_le.mpr hmap_Q
    have hnJQ : ¬ (J_id ≤ Q) := fun hJQ => hnQ2 (by rw [hJ_id, sq]; exact Ideal.mul_mono_right hJQ)
    have hsupJ : Q ⊔ J_id = ⊤ := by
      by_contra hne
      exact hnJQ (le_sup_right.trans (hQmax.eq_of_le hne le_sup_left).symm.le)
    have hsupJ_pow : Q ^ r ⊔ J_id ^ k = ⊤ := by
      have h1 : Q ⊔ J_id ^ k = ⊤ := Ideal.sup_pow_eq_top hsupJ
      rw [sup_comm] at h1
      have h2 : J_id ^ k ⊔ Q ^ r = ⊤ := Ideal.sup_pow_eq_top h1
      rwa [sup_comm] at h2
    obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := Submodule.mem_sup.mp (hsupJ_pow.symm ▸ Submodule.mem_top :
      (1 : CoordRingY K r A) ∈ Q ^ r ⊔ J_id ^ k)
    have hQk_Qr : Q ^ k ≤ Q ^ r := by
      intro x hx
      have hxv₁ : x * v₁ ∈ Q ^ r :=
        hπk_Qr (by rw [hJ_id, mul_pow]; exact Ideal.mul_mem_mul hx hv₁)
      have hx_eq : x = x * u₁ + x * v₁ := by rw [← mul_add, huv₁, mul_one]
      rw [hx_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu₁) hxv₁
    have hQk_succ : Q ^ k ≤ Q ^ (k + 1) := hQk_Qr.trans (Ideal.pow_le_pow_right hk_lt)
    obtain ⟨I_rem, hI_rem⟩ := Ideal.dvd_iff_le.mpr hQk_succ
    have hQk0 : Q ^ k ≠ ⊥ := pow_ne_zero k hQ0
    have hone_eq : (1 : Ideal (CoordRingY K r A)) = Q * I_rem := by
      apply mul_left_cancel₀ hQk0
      rw [mul_one, ← mul_assoc, ← pow_succ, ← hI_rem]
    exact hQmax.ne_top (top_unique (by rw [← Ideal.one_eq_top, hone_eq]; exact Ideal.mul_le_left))
  have hram1 : Q.ramificationIdx K[X] = 1 := ramificationIdx_eq_one_of_not_dvd' hζ hndvd Q
  have hpS0 : P.map (algebraMap K[X] (CoordRingY K r A)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.span_singleton_eq_bot.not.mpr
      (fun h => hπ.ne_zero (hinjBS (h.trans (map_zero _).symm)))
  have hPirr := (Ideal.prime_of_isPrime hQ0 hQprime).irreducible
  have hdvd2 : Q ^ 2 ∣ P.map (algebraMap K[X] (CoordRingY K r A)) := Ideal.dvd_iff_le.mpr hmap_Q2
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero 2 hQ0) hpS0,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hPirr,
      normalize_eq, Multiset.nsmul_singleton, ← Multiset.le_count_iff_replicate_le,
      ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P Q hpS0] at hdvd2
  omega

/-- In the split case `A = b ^ 2`, if `M ^ r = Ideal.span {algebraMap K[X] S q}` (`q ≠ 0`), then
`M` is equivalent in the class group to a power of `Qplus b`. -/
private theorem exists_pow_Qplus_of_pow_eq_span_algebraMap {b : K} [IsSmooth K r (b ^ 2)]
    {ζ : K} (hζ : IsPrimitiveRoot ζ r) :
    ∀ (n : ℕ) {q : K[X]}, q.natDegree = n → q ≠ 0 →
      ∀ {M : Ideal (CoordRingY K r (b ^ 2))}, M ≠ ⊥ →
        M ^ r = Ideal.span {algebraMap K[X] (CoordRingY K r (b ^ 2)) q} →
        ∃ (m : ℕ) (a d : CoordRingY K r (b ^ 2)), a ≠ 0 ∧ d ≠ 0 ∧
          Ideal.span {d} * M = Qplus (r := r) b ^ m * Ideal.span {a} := by
  have hinjBS : Function.Injective (algebraMap K[X] (CoordRingY K r (b ^ 2))) :=
    AdjoinRoot.algebraMap_eq (polyY K r (b ^ 2)) ▸
      AdjoinRoot.of.injective_of_monic_of_degree_pos (polyY_monic hr.out.ne_zero) (by
        rw [degree_eq_natDegree (polyY_monic hr.out.ne_zero).ne_zero, natDegree_polyY]
        exact_mod_cast hr.out.pos)
  set x₀ : CoordRingY K r (b ^ 2) := AdjoinRoot.root (polyY K r (b ^ 2))
  have hx₀0 : x₀ ≠ 0 := rootY_ne_zero
  have hym0 : AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b) ≠ 0 :=
    fun h => X_sub_C_ne_zero b (hinjBS (h.trans (map_zero _).symm))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hdeg hq0 M hM0 hMr
    by_cases hunit : IsUnit q
    · have huS : IsUnit (algebraMap K[X] (CoordRingY K r (b ^ 2)) q) := hunit.map _
      have hMtop : M ^ r = ⊤ := by rw [hMr, Ideal.span_singleton_eq_top]; exact huS
      have hMeq : M = ⊤ := by rw [eq_top_iff, ← hMtop]; exact Ideal.pow_le_self hr.out.ne_zero
      refine ⟨0, 1, 1, one_ne_zero, one_ne_zero, ?_⟩
      simp [hMeq]
    · obtain ⟨π, hπ, hπq⟩ := WfDvdMonoid.exists_irreducible_factor hunit hq0
      by_cases hdvd : π ∣ (X ^ 2 - C (b ^ 2) : K[X])
      · have hfac : (X ^ 2 - C (b ^ 2) : K[X]) = (X - C b) * (X + C b) := by rw [C_pow]; ring
        rw [hfac] at hdvd
        rcases hπ.prime.dvd_or_dvd hdvd with hdvd_m | hdvd_p
        · -- `π ∣ X - C b`
          have hirr_m : Irreducible (X - C b : K[X]) := irreducible_X_sub_C b
          obtain ⟨u, hu_eq⟩ := hdvd_m
          have hu_unit : IsUnit u := (hirr_m.isUnit_or_isUnit hu_eq).resolve_left hπ.not_isUnit
          have hXm_dvd_π : (X - C b : K[X]) ∣ π := ⟨((hu_unit.unit⁻¹ : K[X]ˣ) : K[X]), by
            rw [hu_eq, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
          obtain ⟨q₁, hq₁⟩ := hXm_dvd_π.trans hπq
          have hq₁0 : q₁ ≠ 0 := right_ne_zero_of_mul (hq₁ ▸ hq0)
          have hdeg_lt : q₁.natDegree < n := by
            rw [← hdeg, hq₁, natDegree_mul (X_sub_C_ne_zero b) hq₁0, natDegree_X_sub_C]
            omega
          have hprod_r : (M * Qminus b) ^ r =
              Ideal.span {x₀ ^ r} *
                Ideal.span {algebraMap K[X] (CoordRingY K r (b ^ 2)) q₁} := by
            rw [mul_pow, hMr, Qminus_pow_r, hq₁, Ideal.span_singleton_mul_span_singleton,
              Ideal.span_singleton_mul_span_singleton, rootY_pow,
              ← AdjoinRoot.algebraMap_eq (polyY K r (b ^ 2)),
              ← RingHom.map_mul, ← RingHom.map_mul]
            congr 2; congr 1
            rw [C_pow]; ring
          have hle_x₀ : M * Qminus b ≤ Ideal.span {x₀} :=
            le_span_of_pow_le_span_pow' hx₀0 (by rw [hprod_r]; exact Ideal.mul_le_left)
          obtain ⟨M₁, hM₁⟩ := Ideal.dvd_iff_le.mpr hle_x₀
          have hMQm0 : M * Qminus b ≠ ⊥ := mul_ne_zero hM0 (Qminus_ne_bot b)
          have hM₁0 : M₁ ≠ ⊥ := right_ne_zero_of_mul (hM₁ ▸ hMQm0)
          have hM_eq : M = Qplus b * M₁ := by
            apply mul_right_cancel₀ (Qminus_ne_bot b)
            calc M * Qminus b
                = Ideal.span {x₀} * M₁ := hM₁
              _ = Qplus b * Qminus b * M₁ := by rw [Qplus_mul_Qminus]
              _ = Qplus b * M₁ * Qminus b := by ac_rfl
          have hx₀r_span0 : Ideal.span {x₀ ^ r} ≠ ⊥ :=
            Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero r hx₀0)
          have hM₁r : M₁ ^ r = Ideal.span {algebraMap K[X] (CoordRingY K r (b ^ 2)) q₁} := by
            apply mul_left_cancel₀ hx₀r_span0
            rw [← Ideal.span_singleton_pow, ← mul_pow, ← hM₁, hprod_r, Ideal.span_singleton_pow]
          obtain ⟨m₁, a₁, d₁, ha₁0, hd₁0, ih_eq⟩ := ih q₁.natDegree hdeg_lt rfl hq₁0 hM₁0 hM₁r
          refine ⟨m₁ + 1, a₁, d₁, ha₁0, hd₁0, ?_⟩
          calc Ideal.span {d₁} * M
              = Qplus b * (Ideal.span {d₁} * M₁) := by rw [hM_eq]; ac_rfl
            _ = Qplus b * (Qplus b ^ m₁ * Ideal.span {a₁}) := by rw [ih_eq]
            _ = Qplus b ^ (m₁ + 1) * Ideal.span {a₁} := by rw [pow_succ' _ m₁, mul_assoc]
        · -- `π ∣ X + C b`
          have hirr_p : Irreducible (X + C b : K[X]) := by
            rw [show (X + C b : K[X]) = X - C (-b) by rw [C_neg, sub_neg_eq_add]]
            exact irreducible_X_sub_C (-b)
          obtain ⟨u, hu_eq⟩ := hdvd_p
          have hu_unit : IsUnit u := (hirr_p.isUnit_or_isUnit hu_eq).resolve_left hπ.not_isUnit
          have hXp_dvd_π : (X + C b : K[X]) ∣ π := ⟨((hu_unit.unit⁻¹ : K[X]ˣ) : K[X]), by
            rw [hu_eq, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
          obtain ⟨q₁, hq₁⟩ := hXp_dvd_π.trans hπq
          have hq₁0 : q₁ ≠ 0 := right_ne_zero_of_mul (hq₁ ▸ hq0)
          have hdeg_lt : q₁.natDegree < n := by
            rw [← hdeg, hq₁, natDegree_mul (X_add_C_ne_zero b) hq₁0, natDegree_X_add_C]
            omega
          have hprod_r : (M * Qplus b) ^ r =
              Ideal.span {x₀ ^ r} *
                Ideal.span {algebraMap K[X] (CoordRingY K r (b ^ 2)) q₁} := by
            rw [mul_pow, hMr, Qplus_pow_r, hq₁, Ideal.span_singleton_mul_span_singleton,
              Ideal.span_singleton_mul_span_singleton, rootY_pow,
              ← AdjoinRoot.algebraMap_eq (polyY K r (b ^ 2)),
              ← RingHom.map_mul, ← RingHom.map_mul]
            congr 2; congr 1
            rw [C_pow]; ring
          have hle_x₀ : M * Qplus b ≤ Ideal.span {x₀} :=
            le_span_of_pow_le_span_pow' hx₀0 (by rw [hprod_r]; exact Ideal.mul_le_left)
          obtain ⟨M₁, hM₁⟩ := Ideal.dvd_iff_le.mpr hle_x₀
          have hMQp0 : M * Qplus b ≠ ⊥ := mul_ne_zero hM0 (Qplus_ne_bot b)
          have hM₁0 : M₁ ≠ ⊥ := right_ne_zero_of_mul (hM₁ ▸ hMQp0)
          have hM_eq : M = Qminus b * M₁ := by
            apply mul_right_cancel₀ (Qplus_ne_bot b)
            calc M * Qplus b
                = Ideal.span {x₀} * M₁ := hM₁
              _ = Qplus b * Qminus b * M₁ := by rw [Qplus_mul_Qminus]
              _ = Qminus b * M₁ * Qplus b := by ac_rfl
          have hx₀r_span0 : Ideal.span {x₀ ^ r} ≠ ⊥ :=
            Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero r hx₀0)
          have hM₁r : M₁ ^ r = Ideal.span {algebraMap K[X] (CoordRingY K r (b ^ 2)) q₁} := by
            apply mul_left_cancel₀ hx₀r_span0
            rw [← Ideal.span_singleton_pow, ← mul_pow, ← hM₁, hprod_r, Ideal.span_singleton_pow]
          obtain ⟨m₁, a₁, d₁, ha₁0, hd₁0, ih_eq⟩ := ih q₁.natDegree hdeg_lt rfl hq₁0 hM₁0 hM₁r
          have hr_split : Qplus (r := r) b ^ r = Qplus b ^ (r - 1) * Qplus b := by
            rw [← pow_succ (Qplus (r := r) b) (r - 1), Nat.sub_add_cancel hr.out.pos]
          have hQm_rel : Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} * Qminus b =
              Qplus b ^ (r - 1) * Ideal.span {x₀} := by
            rw [← Qplus_pow_r, hr_split, mul_assoc, Qplus_mul_Qminus]
          refine ⟨m₁ + (r - 1), a₁ * x₀,
            d₁ * AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b),
            mul_ne_zero ha₁0 hx₀0, mul_ne_zero hd₁0 hym0, ?_⟩
          calc Ideal.span {d₁ * AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} * M
              = (Ideal.span {AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)} * Qminus b) *
                  (Ideal.span {d₁} * M₁) := by
                rw [hM_eq, ← Ideal.span_singleton_mul_span_singleton]
                simp only [mul_assoc, mul_comm, mul_left_comm]
            _ = Qplus b ^ (r - 1) * Ideal.span {x₀} * (Qplus b ^ m₁ * Ideal.span {a₁}) := by
                rw [hQm_rel, ih_eq]
            _ = Qplus b ^ (m₁ + (r - 1)) * Ideal.span {a₁ * x₀} := by
                rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]; ac_rfl
      · -- `¬ π ∣ X ^ 2 - C (b ^ 2)`
        have hπr_dvd : π ^ r ∣ q := pow_dvd_of_pow_eq_span_of_not_dvd' hζ hπ hπq hdvd hMr
        obtain ⟨q₁, hq₁⟩ := hπr_dvd
        have hq₁0 : q₁ ≠ 0 := right_ne_zero_of_mul (hq₁ ▸ hq0)
        have hdeg_lt : q₁.natDegree < n := by
          rw [← hdeg, hq₁, natDegree_mul (pow_ne_zero r hπ.ne_zero) hq₁0, natDegree_pow]
          have := hπ.natDegree_pos
          have := hr.out.pos
          nlinarith
        set c : CoordRingY K r (b ^ 2) := algebraMap K[X] (CoordRingY K r (b ^ 2)) π
        have hc0 : c ≠ 0 := fun h => hπ.ne_zero (hinjBS (h.trans (map_zero _).symm))
        have hspan_eq : Ideal.span {algebraMap K[X] (CoordRingY K r (b ^ 2)) q} =
            Ideal.span {c ^ r} * Ideal.span {algebraMap K[X] (CoordRingY K r (b ^ 2)) q₁} := by
          rw [hq₁, map_mul, map_pow, Ideal.span_singleton_mul_span_singleton]
        have hM_le : M ≤ Ideal.span {c} :=
          le_span_of_pow_le_span_pow' hc0 (by rw [hMr, hspan_eq]; exact Ideal.mul_le_left)
        obtain ⟨M₁, hM₁⟩ := Ideal.dvd_iff_le.mpr hM_le
        have hM₁0 : M₁ ≠ ⊥ := right_ne_zero_of_mul (hM₁ ▸ hM0)
        have hcr_span0 : Ideal.span {c ^ r} ≠ ⊥ :=
          Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero r hc0)
        have hM₁r : M₁ ^ r = Ideal.span {algebraMap K[X] (CoordRingY K r (b ^ 2)) q₁} := by
          apply mul_left_cancel₀ hcr_span0
          rw [← Ideal.span_singleton_pow, ← mul_pow, ← hM₁, hMr, hspan_eq, Ideal.span_singleton_pow]
        obtain ⟨m₁, a₁, d₁, ha₁0, hd₁0, ih_eq⟩ := ih q₁.natDegree hdeg_lt rfl hq₁0 hM₁0 hM₁r
        refine ⟨m₁, a₁ * c, d₁, mul_ne_zero ha₁0 hc0, hd₁0, ?_⟩
        calc Ideal.span {d₁} * M
            = Ideal.span {c} * (Ideal.span {d₁} * M₁) := by rw [hM₁]; ac_rfl
          _ = Ideal.span {c} * (Qplus b ^ m₁ * Ideal.span {a₁}) := by rw [ih_eq]
          _ = Qplus b ^ m₁ * Ideal.span {a₁ * c} := by
              rw [← Ideal.span_singleton_mul_span_singleton]; ac_rfl

/-- Any non-zero ideal `I` of `CoordRingY K r (b ^ 2)` whose class is fixed by `ScaleGrp` is
equivalent in the class group to `Qplus b ^ k` for some `k < r`. -/
private theorem exists_fin_pow_Qplus_of_lam_eq_zero {b : K} [IsSmooth K r (b ^ 2)]
    {ζ : K} (hζ : IsPrimitiveRoot ζ r) {g₀ : ScaleGrp K r} (hg₀ : IsPrimitiveRoot g₀.val r)
    {I : Ideal (CoordRingY K r (b ^ 2))} (hI0 : I ≠ ⊥)
    (hclass : ClassGroup.mk0 ⟨g₀ • I, mem_nonZeroDivisors_iff_ne_zero.mpr <| by
        rw [smul_ideal_eq_map_scaleEquivY']
        exact (Ideal.map_eq_bot_iff_of_injective
          (scaleEquivY g₀.val (rou_pow g₀)).injective).not.mpr hI0⟩ =
      ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩) :
    ∃ (k : Fin r) (a d : CoordRingY K r (b ^ 2)), a ≠ 0 ∧ d ≠ 0 ∧
      Ideal.span {d} * I = Qplus (r := r) b ^ (k : ℕ) * Ideal.span {a} := by
  obtain ⟨a₀, b₀, ha₀0, hb₀0, hab₀⟩ := ClassGroup.mk0_eq_mk0_iff.mp hclass
  simp only at hab₀
  obtain ⟨b', hb'0, hab', hnorm_eq⟩ := exists_norm_eq_of_span_mul_smul_eq' g₀ hI0 ha₀0 hb₀0 hab₀
  obtain ⟨z, hz0, hz_eq⟩ := exists_mul_smul_eq_of_norm_eq' hζ hg₀ ha₀0 hb'0 hnorm_eq
  let M : Ideal (CoordRingY K r (b ^ 2)) := Ideal.span {z} * I
  have hz_span0 : Ideal.span {z} ≠ (⊥ : Ideal (CoordRingY K r (b ^ 2))) :=
    Ideal.span_singleton_eq_bot.not.mpr hz0
  have hM0 : M ≠ ⊥ := mul_ne_zero hz_span0 hI0
  have hg₀_span : g₀ • Ideal.span ({z} : Set (CoordRingY K r (b ^ 2))) = Ideal.span {g₀ • z} := by
    rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
    rfl
  have hg₀M_mul : g₀ • M = Ideal.span {g₀ • z} * (g₀ • I) := by
    rw [smul_ideal_eq_map_scaleEquivY' g₀ M, Ideal.map_mul, ← smul_ideal_eq_map_scaleEquivY',
      ← smul_ideal_eq_map_scaleEquivY', hg₀_span]
  have hb'_span0 : Ideal.span {b'} ≠ (⊥ : Ideal (CoordRingY K r (b ^ 2))) :=
    Ideal.span_singleton_eq_bot.not.mpr hb'0
  have hg₀M : g₀ • M = M := by
    apply mul_left_cancel₀ hb'_span0
    calc Ideal.span {b'} * (g₀ • M)
        = (Ideal.span {b'} * Ideal.span {g₀ • z}) * (g₀ • I) := by rw [hg₀M_mul, mul_assoc]
      _ = Ideal.span {b' * (g₀ • z)} * (g₀ • I) := by rw [Ideal.span_singleton_mul_span_singleton]
      _ = Ideal.span {a₀ * z} * (g₀ • I) := by rw [hz_eq]
      _ = Ideal.span {z} * (Ideal.span {a₀} * (g₀ • I)) := by
          rw [← Ideal.span_singleton_mul_span_singleton,
            mul_comm (Ideal.span {a₀}) (Ideal.span {z}), mul_assoc]
      _ = Ideal.span {z} * (Ideal.span {b'} * I) := by rw [hab']
      _ = Ideal.span {b'} * M := by rw [← mul_assoc, mul_comm (Ideal.span {z}), mul_assoc]
  have hinv : ∀ g : ScaleGrp K r, g • M = M := by
    intro g
    obtain ⟨n, rfl⟩ := mem_zpowers_scaleGrp' hg₀ g
    have hzpow : ∀ m : ℤ, (g₀ ^ m) • M = M := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih => rw [add_comm, zpow_add, zpow_one, mul_smul, ih, hg₀M]
      | pred k ih =>
        have hg₀inv : g₀⁻¹ • M = M := by conv_lhs => rw [← hg₀M, inv_smul_smul]
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, mul_smul, ih, hg₀inv]
    exact hzpow n
  have := isGaloisGroup_scale (A := b ^ 2) hζ
  have hprod : ∏ g : ScaleGrp K r, g • M = M ^ r := by
    rw [Finset.prod_congr rfl fun g _ => hinv g, Finset.prod_const, Finset.card_univ,
      (card_scaleGrp_prime hζ).1]
  have hrel := Ideal.prod_smul_eq_map_relNorm K[X] (ScaleGrp K r) M
  rw [hprod] at hrel
  obtain ⟨m₀, hm₀M, hm₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
  have hNne : Ideal.relNorm K[X] M ≠ ⊥ := by
    intro hbot
    have hmem : Algebra.norm K[X] m₀ ∈ Ideal.relNorm K[X] M := Ideal.norm_mem_relNorm K[X] M hm₀M
    rw [hbot, Ideal.mem_bot] at hmem
    exact norm_coordRingY_ne_zero' hm₀0 hmem
  set q : K[X] := Submodule.IsPrincipal.generator (Ideal.relNorm K[X] M)
  have hq_span : Ideal.span {q} = Ideal.relNorm K[X] M := Ideal.span_singleton_generator _
  have hq0 : q ≠ 0 := fun h => hNne (by rw [← hq_span, h, Ideal.span_singleton_eq_bot])
  rw [← hq_span, Ideal.map_span, Set.image_singleton] at hrel
  obtain ⟨m, a₁, d₁, ha₁0, hd₁0, hm_eq⟩ :=
    exists_pow_Qplus_of_pow_eq_span_algebraMap hζ q.natDegree rfl hq0 hM0 hrel
  let ym : CoordRingY K r (b ^ 2) := AdjoinRoot.of (polyY K r (b ^ 2)) (X - C b)
  have hym0 : ym ≠ 0 := by
    intro h0
    have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos
      (polyY_monic (K := K) (A := b ^ 2) hr.out.ne_zero) (by
        rw [degree_eq_natDegree (polyY_monic hr.out.ne_zero).ne_zero, natDegree_polyY]
        exact_mod_cast hr.out.pos)
    exact X_sub_C_ne_zero b (hinj (h0.trans (map_zero _).symm))
  have hm_mod : Qplus (r := r) b ^ m =
      Qplus b ^ (m % r) * Ideal.span {ym ^ (m / r)} := by
    conv_lhs => rw [← Nat.div_add_mod m r, pow_add, pow_mul, Qplus_pow_r,
      Ideal.span_singleton_pow]
    exact mul_comm _ _
  refine ⟨⟨m % r, Nat.mod_lt m hr.out.pos⟩, ym ^ (m / r) * a₁, d₁ * z,
    mul_ne_zero (pow_ne_zero _ hym0) ha₁0, mul_ne_zero hd₁0 hz0, ?_⟩
  calc Ideal.span {d₁ * z} * I
      = Ideal.span {d₁} * M := by
          dsimp only [M]; rw [← Ideal.span_singleton_mul_span_singleton, mul_assoc]
    _ = Qplus b ^ m * Ideal.span {a₁} := hm_eq
    _ = Qplus b ^ (m % r) * Ideal.span {ym ^ (m / r) * a₁} := by
          rw [hm_mod, ← Ideal.span_singleton_mul_span_singleton, mul_assoc]

end SplitTorsion

/-! ## 4. Galois descent and Kummer cocycle vanishing in the split case `A = b ^ 2` -/

section SplitDescent

variable {F : Type} [Field F] {r : ℕ} [hr : Fact r.Prime] [hodd : Fact (Odd r)]

/-- Base-change homomorphism `CoordRingY F r (b ^ 2) →+* CoordRingY E r ((algebraMap F E b) ^ 2)`. -/
private noncomputable def baseHomY {E : Type} [Field E] [Algebra F E] (b : F) :
    CoordRingY F r (b ^ 2) →+* CoordRingY E r ((algebraMap F E b) ^ 2) :=
  AdjoinRoot.map (mapRingHom (algebraMap F E)) (polyY F r (b ^ 2))
    (polyY E r ((algebraMap F E b) ^ 2)) (by
      simp only [polyY, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
        coe_mapRingHom, RingHom.map_pow]
      exact dvd_refl _)

/-- Galois action on `CoordRingY E r ((algebraMap F E b) ^ 2)` induced by `σ ∈ Gal(E/F)`. -/
private noncomputable def galHomY {E : Type} [Field E] [Algebra F E] (b : F) (σ : E ≃ₐ[F] E) :
    CoordRingY E r ((algebraMap F E b) ^ 2) →+* CoordRingY E r ((algebraMap F E b) ^ 2) :=
  AdjoinRoot.map (mapRingHom (σ : E →+* E)) (polyY E r ((algebraMap F E b) ^ 2))
    (polyY E r ((algebraMap F E b) ^ 2)) (by
      simp only [polyY, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, coe_mapRingHom,
        RingHom.map_pow]
      have hcomm : (σ : E →+* E) (algebraMap F E b) = algebraMap F E b := σ.commutes b
      rw [hcomm])

private theorem galHomY_of {E : Type} [Field E] [Algebra F E] (b : F) (σ : E ≃ₐ[F] E)
    (q : E[X]) :
    galHomY (r := r) b σ (AdjoinRoot.of _ q) = AdjoinRoot.of _ (q.map (σ : E →+* E)) := by
  simp [galHomY, AdjoinRoot.map_of]

private theorem galHomY_root {E : Type} [Field E] [Algebra F E] (b : F) (σ : E ≃ₐ[F] E) :
    galHomY (r := r) b σ (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  simp [galHomY]

private theorem baseHomY_of {E : Type} [Field E] [Algebra F E] (b : F) (q : F[X]) :
    baseHomY (r := r) (E := E) b (AdjoinRoot.of _ q) =
      AdjoinRoot.of _ (q.map (algebraMap F E)) := by
  simp [baseHomY, AdjoinRoot.map_of]

private theorem baseHomY_root {E : Type} [Field E] [Algebra F E] (b : F) :
    baseHomY (r := r) (E := E) b (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  simp [baseHomY]

private theorem galHomY_one {E : Type} [Field E] [Algebra F E] (b : F) :
    galHomY (r := r) b (1 : E ≃ₐ[F] E) = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
  · simp [galHomY_of]
  · simp [galHomY_of]
  · simp [galHomY_root]

private theorem galHomY_mul {E : Type} [Field E] [Algebra F E] (b : F)
    (σ τ : E ≃ₐ[F] E) :
    (galHomY (r := r) b σ).comp (galHomY b τ) = galHomY b (σ * τ) := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
  · simp [galHomY_of, AlgEquiv.mul_apply]
  · simp [galHomY_of]
  · simp [galHomY_root]

private noncomputable def galEquivY {E : Type} [Field E] [Algebra F E] (b : F) (σ : E ≃ₐ[F] E) :
    CoordRingY E r ((algebraMap F E b) ^ 2) ≃+* CoordRingY E r ((algebraMap F E b) ^ 2) :=
  RingEquiv.ofRingHom (galHomY b σ) (galHomY b σ⁻¹)
    (by rw [galHomY_mul, mul_inv_cancel, galHomY_one])
    (by rw [galHomY_mul, inv_mul_cancel, galHomY_one])

private theorem galHomY_comp_baseHomY {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) :
    (galHomY (r := r) b σ).comp (baseHomY b) = baseHomY b := by
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
  · simp only [RingHom.comp_apply, baseHomY_of, galHomY_of, Polynomial.map_C]
    have hcomm : (σ : E →+* E) (algebraMap F E c) = algebraMap F E c := σ.commutes c
    rw [hcomm]
  · simp [baseHomY_of, galHomY_of]
  · simp [baseHomY_root, galHomY_root]

private theorem galHomY_baseHomY {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) (z : CoordRingY F r (b ^ 2)) :
    galHomY (r := r) b σ (baseHomY b z) = baseHomY b z :=
  congrArg (fun φ : CoordRingY F r (b ^ 2) →+* _ => φ z) (galHomY_comp_baseHomY b σ)

private theorem coordY_galHomY {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) (z : CoordRingY E r ((algebraMap F E b) ^ 2)) (j : Fin r) :
    coordY (galHomY b σ z) j = (coordY z j).map (σ : E →+* E) := by
  have heq : galHomY (r := r) b σ z =
      ∑ k : Fin r, ((coordY z k).map (σ : E →+* E)) • basisY E r ((algebraMap F E b) ^ 2) k := by
    conv_lhs => rw [← (basisY E r ((algebraMap F E b) ^ 2)).sum_repr z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, RingHom.map_mul, galHomY_of,
      basisY_apply, RingHom.map_pow, galHomY_root, ← basisY_apply,
      Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    rfl
  rw [coordY, heq, Module.Basis.repr_sum_self]

private theorem coordY_baseHomY {E : Type} [Field E] [Algebra F E] (b : F)
    (z : CoordRingY F r (b ^ 2)) (j : Fin r) :
    coordY (baseHomY (E := E) b z) j = (coordY z j).map (algebraMap F E) := by
  have heq : baseHomY (r := r) (E := E) b z =
      ∑ k : Fin r, ((coordY z k).map (algebraMap F E)) •
        basisY E r ((algebraMap F E b) ^ 2) k := by
    conv_lhs => rw [← (basisY F r (b ^ 2)).sum_repr z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, RingHom.map_mul, baseHomY_of,
      basisY_apply, RingHom.map_pow, baseHomY_root, ← basisY_apply,
      Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    rfl
  rw [coordY, heq, Module.Basis.repr_sum_self]

private theorem baseHomY_injective {E : Type} [Field E] [Algebra F E] (b : F) :
    Function.Injective (baseHomY (r := r) (E := E) b) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => coordY_eq_zero_iff.mp fun j => ?_
  have hj := congrArg (fun w => coordY w j) hz
  rw [coordY_baseHomY, show coordY (0 : CoordRingY E r ((algebraMap F E b) ^ 2)) j = 0 by
    simp [coordY]] at hj
  exact (Polynomial.map_eq_zero_iff (algebraMap F E).injective).mp hj

private theorem topTermY_galHomY {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) {z : CoordRingY E r ((algebraMap F E b) ^ 2)} {W : ℕ} {c : E}
    (h : TopTermY z W c) :
    TopTermY (galHomY b σ z) W (σ c) := by
  obtain ⟨hc, j₀, N, hW, hb, hcf, hb'⟩ := h
  refine ⟨(map_ne_zero (σ : E →+* E)).mpr hc, j₀, N, hW, ?_, ?_, ?_⟩
  · intro j n hn
    rw [coordY_galHomY, coeff_map] at hn
    exact hb j n ((map_ne_zero (σ : E →+* E)).mp hn)
  · rw [coordY_galHomY, coeff_map, hcf]; rfl
  · intro j hj n hn
    rw [coordY_galHomY, coeff_map] at hn
    exact hb' j hj n ((map_ne_zero (σ : E →+* E)).mp hn)

private theorem weightY_galHomY {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) (z : CoordRingY E r ((algebraMap F E b) ^ 2)) :
    weightY (galHomY b σ z) = weightY z := by
  by_cases hz : z = 0
  · subst hz; rw [map_zero]
  · exact weightY_eq_of_topTermY (topTermY_galHomY b σ (topTermY_self hz))

private theorem lcInf_galHomY {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) (z : CoordRingY E r ((algebraMap F E b) ^ 2)) :
    lcInf (galHomY b σ z) = σ (lcInf z) := by
  by_cases hz : z = 0
  · subst hz; simp [lcInf]
  · exact lcInf_eq_of_topTermY (topTermY_galHomY b σ (topTermY_self hz))

private theorem evPlus_galHomY {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) (z : CoordRingY E r ((algebraMap F E b) ^ 2)) :
    evPlus (algebraMap F E b) (galHomY b σ z) = σ (evPlus (algebraMap F E b) z) := by
  have heq : (evPlus (r := r) (algebraMap F E b)).comp (galHomY b σ) =
      (σ : E →+* E).comp (evPlus (algebraMap F E b)) := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
    · simp [galHomY_of, evPlus_of]
    · simp only [RingHom.comp_apply, galHomY_of, Polynomial.map_X, evPlus_of, eval_X]
      exact (σ.commutes b).symm
    · simp [galHomY_root, evPlus_root]
  exact congrArg (fun φ : CoordRingY E r ((algebraMap F E b) ^ 2) →+* E => φ z) heq

private theorem galHomY_smul_of_fixed {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) (g : ScaleGrp E r) (hg : σ g.val = g.val)
    (z : CoordRingY E r ((algebraMap F E b) ^ 2)) :
    galHomY b σ (g • z) = g • galHomY b σ z := by
  have heq : (galHomY (r := r) b σ).comp (scaleYHom g.val (rou_pow g)).toRingHom =
      (scaleYHom g.val (rou_pow g)).toRingHom.comp (galHomY b σ) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun q => ?_) ?_
    · simp [scaleYHom_of, galHomY_of]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        scaleYHom_root, RingHom.map_mul, galHomY_of, Polynomial.map_C, galHomY_root, hg]
  exact congrArg (fun φ : CoordRingY E r ((algebraMap F E b) ^ 2) →+* _ => φ z) heq

private theorem map_galHomY_smul_of_fixed {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) (g : ScaleGrp E r) (hg : σ g.val = g.val)
    (M : Ideal (CoordRingY E r ((algebraMap F E b) ^ 2))) :
    (g • M).map (galHomY b σ) = g • (M.map (galHomY b σ)) := by
  rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun z => galHomY_smul_of_fixed b σ g hg z

private theorem norm_galHomY {E : Type} [Field E] [Algebra F E] {b : F}
    [IsSmooth E r ((algebraMap F E b) ^ 2)] {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    (σ : E ≃ₐ[F] E) (z : CoordRingY E r ((algebraMap F E b) ^ 2)) :
    Algebra.norm E[X] (galHomY b σ z) = (Algebra.norm E[X] z).map (σ : E →+* E) := by
  have hζE : IsPrimitiveRoot (algebraMap F E ζ) r := hζ.map_of_injective (algebraMap F E).injective
  have hg_fixed : ∀ g : ScaleGrp E r, σ g.val = g.val := by
    obtain ⟨_, hbij⟩ := card_scaleGrp_prime hζE
    intro g
    obtain ⟨i, rfl⟩ := hbij.2 g
    let g₀ : ScaleGrp E r := ScaleGrp.mk hζE.toRootsOfUnity
    have hg₀ : g₀.val = algebraMap F E ζ := hζE.val_toRootsOfUnity_coe
    have hval_pow : ∀ k : ℕ, (g₀ ^ k).val = (algebraMap F E ζ) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ScaleGrp.val_mul, ih, hg₀, pow_succ]
    rw [hval_pow, map_pow, σ.commutes]
  have hinjBS : Function.Injective (AdjoinRoot.of (polyY E r ((algebraMap F E b) ^ 2))) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos (polyY_monic hr.out.ne_zero) (by
      rw [degree_eq_natDegree (polyY_monic hr.out.ne_zero).ne_zero, natDegree_polyY]
      exact_mod_cast hr.out.pos)
  apply hinjBS
  rw [← prod_smul_eq_of_norm hζE, ← galHomY_of, ← prod_smul_eq_of_norm hζE, map_prod]
  exact Finset.prod_congr rfl fun g _ => (galHomY_smul_of_fixed b σ g (hg_fixed g) z).symm

private theorem rootMultiplicity_map_algEquiv {E : Type} [Field E] [Algebra F E] (b : F)
    (σ : E ≃ₐ[F] E) (p : E[X]) :
    rootMultiplicity (algebraMap F E b) (p.map (σ : E →+* E)) =
      rootMultiplicity (algebraMap F E b) p := by
  have hlin : ∀ k : ℕ, ((X - C (algebraMap F E b) : E[X]) ^ k).map (σ : E →+* E) =
      (X - C (algebraMap F E b)) ^ k := by
    intro k
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
    have hcomm : (σ : E →+* E) (algebraMap F E b) = algebraMap F E b := σ.commutes b
    rw [hcomm]
  have hdvd_iff : ∀ k : ℕ, (X - C (algebraMap F E b)) ^ k ∣ p.map (σ : E →+* E) ↔
      (X - C (algebraMap F E b)) ^ k ∣ p := by
    intro k
    constructor
    · rintro ⟨q, hq⟩
      have hmap := congrArg (Polynomial.map (σ.symm : E →+* E)) hq
      have hcomp : (p.map (σ : E →+* E)).map (σ.symm : E →+* E) = p := by
        rw [Polynomial.map_map]
        have hid : (σ.symm : E →+* E).comp (σ : E →+* E) = RingHom.id E :=
          RingHom.ext fun x => σ.symm_apply_apply x
        rw [hid, Polynomial.map_id]
      have hlin' : ((X - C (algebraMap F E b) : E[X]) ^ k).map (σ.symm : E →+* E) =
          (X - C (algebraMap F E b)) ^ k := by
        rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
        have hcomm : (σ.symm : E →+* E) (algebraMap F E b) = algebraMap F E b := σ.symm.commutes b
        rw [hcomm]
      rw [hcomp, Polynomial.map_mul, hlin'] at hmap
      exact ⟨_, hmap⟩
    · rintro ⟨q, rfl⟩
      rw [Polynomial.map_mul, hlin]
      exact dvd_mul_right _ _
  by_cases hp : p = 0
  · subst hp; simp
  have hp_map : p.map (σ : E →+* E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (σ : E →+* E).injective).mpr hp
  apply le_antisymm
  · rw [le_rootMultiplicity_iff hp, ← hdvd_iff]
    exact pow_rootMultiplicity_dvd _ _
  · rw [le_rootMultiplicity_iff hp_map, hdvd_iff]
    exact pow_rootMultiplicity_dvd _ _

private theorem ordPlus_galHomY {E : Type} [Field E] [Algebra F E] {b : F}
    [IsSmooth E r ((algebraMap F E b) ^ 2)] {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    (σ : E ≃ₐ[F] E) (z : CoordRingY E r ((algebraMap F E b) ^ 2)) :
    ordPlus (algebraMap F E b) (galHomY b σ z) = ordPlus (algebraMap F E b) z := by
  rw [ordPlus, ordPlus, norm_galHomY hζ, rootMultiplicity_map_algEquiv]

private theorem map_galHomY_Qplus {E : Type} [Field E] [Algebra F E] (b : F) (σ : E ≃ₐ[F] E) :
    (Qplus (r := r) (algebraMap F E b)).map (galHomY b σ) = Qplus (algebraMap F E b) := by
  rw [Qplus_eq_span, Ideal.map_span, Set.image_pair, galHomY_root, galHomY_of,
    Polynomial.map_sub, map_X, map_C]
  have hcomm : (σ : E →+* E) (algebraMap F E b) = algebraMap F E b := σ.commutes b
  rw [hcomm]

private theorem relNorm_map_galHomY {E : Type} [Field E] [Algebra F E] {b : F}
    [IsSmooth E r ((algebraMap F E b) ^ 2)] {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    (σ : E ≃ₐ[F] E) {M : Ideal (CoordRingY E r ((algebraMap F E b) ^ 2))} (hM0 : M ≠ ⊥) :
    Ideal.relNorm E[X] (M.map (galHomY b σ)) =
      (Ideal.relNorm E[X] M).map (mapRingHom (σ : E →+* E)) := by
  -- Use inverse class representative `M''` so `M * M'' = span {h}`:
  let M0 : (Ideal (CoordRingY E r ((algebraMap F E b) ^ 2)))⁰ :=
    ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr hM0⟩
  obtain ⟨M'', hcl⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 M0)⁻¹
  have h1 : ClassGroup.mk0 (M0 * M'') = 1 := by rw [map_mul, hcl, mul_inv_cancel]
  obtain ⟨⟨h, hh⟩⟩ := (ClassGroup.mk0_eq_one_iff (M0 * M'').property).mp h1
  rw [Ideal.submodule_span_eq] at hh
  change M * M''.val = Ideal.span {h} at hh
  have hM''0 : M''.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp M''.property
  have hle : ∀ N : Ideal (CoordRingY E r ((algebraMap F E b) ^ 2)),
      (Ideal.relNorm E[X] N).map (mapRingHom (σ : E →+* E)) ≤
        Ideal.relNorm E[X] (N.map (galHomY b σ)) := by
    intro N
    rw [Ideal.relNorm_apply, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [Algebra.intNorm_eq_norm, coe_mapRingHom, ← norm_galHomY hζ]
    exact Ideal.norm_mem_relNorm E[X] _ (Ideal.mem_map_of_mem _ hz)
  have hN''0 : Ideal.relNorm E[X] (M''.val.map (galHomY b σ)) ≠ ⊥ :=
    Ideal.relNorm_eq_bot_iff.not.mpr
      ((Ideal.map_eq_bot_iff_of_injective (galEquivY b σ).injective).not.mpr hM''0)
  have hprod : Ideal.relNorm E[X] (M.map (galHomY b σ)) *
        Ideal.relNorm E[X] (M''.val.map (galHomY b σ)) =
      (Ideal.relNorm E[X] M).map (mapRingHom (σ : E →+* E)) *
        (Ideal.relNorm E[X] M''.val).map (mapRingHom (σ : E →+* E)) := by
    rw [← map_mul, ← Ideal.map_mul, ← Ideal.map_mul, ← map_mul, hh,
      Ideal.map_span, Set.image_singleton, Ideal.relNorm_singleton, Ideal.relNorm_singleton,
      Ideal.map_span, Set.image_singleton, Algebra.intNorm_eq_norm, norm_galHomY hζ,
      coe_mapRingHom]
  have h2 : (Ideal.relNorm E[X] M).map (mapRingHom (σ : E →+* E)) *
        Ideal.relNorm E[X] (M''.val.map (galHomY b σ)) =
      Ideal.relNorm E[X] (M.map (galHomY b σ)) *
        Ideal.relNorm E[X] (M''.val.map (galHomY b σ)) :=
    le_antisymm (Ideal.mul_mono_left (hle M)) (hprod ▸ Ideal.mul_mono_right (hle M''.val))
  exact (mul_right_cancel₀ hN''0 h2).symm

/-- Fixed elements of `CoordRingY E r (bE ^ 2)` under `Gal(E/F)` come from `CoordRingY F r (b ^ 2)`. -/
private theorem mem_range_baseHomY_of_fixed {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {b : F}
    {z : CoordRingY E r ((algebraMap F E b) ^ 2)}
    (hfix : ∀ σ : E ≃ₐ[F] E, galHomY b σ z = z) :
    ∃ z₀ : CoordRingY F r (b ^ 2), baseHomY b z₀ = z := by
  have hcoeff : ∀ (j : Fin r) (m : ℕ), ∃ a : F, algebraMap F E a = (coordY z j).coeff m := by
    intro j m
    refine (IsGalois.mem_range_algebraMap_iff_fixed (F := F) _).mpr fun σ => ?_
    have hσ := congrArg (fun w => (coordY w j).coeff m) (hfix σ)
    rwa [coordY_galHomY, coeff_map] at hσ
  have hpoly : ∀ j : Fin r, ∃ q₀ : F[X], q₀.map (algebraMap F E) = coordY z j := by
    intro j
    choose a ha using hcoeff j
    refine ⟨∑ m ∈ (coordY z j).support, monomial m (a m), ?_⟩
    ext m
    rw [coeff_map, finsetSum_coeff]
    by_cases hm : m ∈ (coordY z j).support
    · rw [Finset.sum_eq_single m (fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi))
        (fun h => absurd hm h), coeff_monomial_same, ha m]
    · rw [Finset.sum_eq_zero fun i hi => coeff_monomial_of_ne _
        (ne_of_mem_of_not_mem hi hm).symm, map_zero, notMem_support_iff.mp hm]
  choose q₀ hq₀ using hpoly
  refine ⟨∑ j : Fin r, q₀ j • basisY F r (b ^ 2) j, ?_⟩
  apply (basisY E r ((algebraMap F E b) ^ 2)).repr.injective
  refine Finsupp.ext fun j => ?_
  change coordY (baseHomY b _) j = coordY z j
  rw [coordY_baseHomY, show coordY (∑ k : Fin r, q₀ k • basisY F r (b ^ 2) k) j = q₀ j by
    rw [coordY, Module.Basis.repr_sum_self], hq₀ j]

/-- **Artin's Galois descent for ideals of `CoordRingY E r (bE ^ 2)`.** Any ideal invariant under
`Gal(E/F)` is extended from `CoordRingY F r (b ^ 2)`. -/
private theorem ideal_eq_map_comap_of_gal_inv {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {b : F}
    {M : Ideal (CoordRingY E r ((algebraMap F E b) ^ 2))}
    (hinv : ∀ σ : E ≃ₐ[F] E, M.map (galHomY b σ) = M) :
    (M.comap (baseHomY b)).map (baseHomY b) = M := by
  classical
  apply le_antisymm Ideal.map_comap_le
  -- Every element of `CoordRingY E r (bE ^ 2)` is an `E`-linear combination of `baseHomY` images:
  let d := Module.finrank F E
  let bFE : Module.Basis (Fin d) F E := Module.finBasis F E
  have hspan_all : ∀ z : CoordRingY E r ((algebraMap F E b) ^ 2),
      ∃ (c : Fin d → E) (v : Fin d → CoordRingY F r (b ^ 2)),
        z = ∑ i : Fin d, algebraMap E _ (c i) * baseHomY b (v i) := by
    -- Suffices to express `AdjoinRoot.of _ (monomial m e) * x₀ ^ j`:
    have hex_poly : ∀ q : E[X], ∃ p : Fin d → F[X],
        q = ∑ i : Fin d, C (bFE i) * (p i).map (algebraMap F E) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        obtain ⟨p₁, rfl⟩ := ih₁
        obtain ⟨p₂, rfl⟩ := ih₂
        refine ⟨fun i => p₁ i + p₂ i, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.map_add, mul_add]
      | monomial m e =>
        refine ⟨fun i => monomial m (bFE.repr e i), ?_⟩
        conv_lhs => rw [← bFE.sum_repr e]
        rw [← C_mul_X_pow_eq_monomial, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul, Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial]
        change C ((algebraMap F E) ((bFE.repr e) i)) * C (bFE i) * X ^ m = _
        ring
    intro z
    have hcoords : ∀ j : Fin r, ∃ p : Fin d → F[X],
        coordY z j = ∑ i : Fin d, C (bFE i) * (p i).map (algebraMap F E) :=
      fun j => hex_poly (coordY z j)
    choose p hp using hcoords
    refine ⟨fun i => bFE i, fun i => ∑ j : Fin r, p j i • basisY F r (b ^ 2) j, ?_⟩
    conv_lhs => rw [← (basisY E r ((algebraMap F E b) ^ 2)).sum_repr z]
    trans ∑ j : Fin r, ∑ i : Fin d,
      algebraMap E _ (bFE i) *
        (AdjoinRoot.of _ ((p j i).map (algebraMap F E)) * basisY E r ((algebraMap F E b) ^ 2) j)
    · refine Finset.sum_congr rfl fun j _ => ?_
      change coordY z j • basisY E r ((algebraMap F E b) ^ 2) j = _
      rw [hp j, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RingHom.map_mul, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
        Polynomial.algebraMap_eq, mul_assoc]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, RingHom.map_mul, baseHomY_of,
        basisY_apply, basisY_apply, RingHom.map_pow, baseHomY_root]
  -- Strong induction on the support size `s.card`:
  have key : ∀ (n : ℕ) (s : Finset (Fin d)) (c : Fin d → E)
      (v : Fin d → CoordRingY F r (b ^ 2)), s.card = n →
      ∑ i ∈ s, algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2)) (c i) * baseHomY b (v i) ∈ M →
      ∑ i ∈ s, algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2)) (c i) * baseHomY b (v i) ∈
        (M.comap (baseHomY b)).map (baseHomY b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s c v hcard hmem
      rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · simp
      by_cases hci₀ : c i₀ = 0
      · have herase_eq :
            ∑ i ∈ s, algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2)) (c i) * baseHomY b (v i) =
            ∑ i ∈ s.erase i₀,
              algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2)) (c i) * baseHomY b (v i) := by
          rw [← Finset.add_sum_erase _ _ hi₀, hci₀, map_zero, zero_mul, zero_add]
        rw [herase_eq] at hmem ⊢
        exact ih (s.erase i₀).card (hcard ▸ Finset.card_erase_lt_of_mem hi₀) (s.erase i₀) c v rfl hmem
      · set z : CoordRingY E r ((algebraMap F E b) ^ 2) :=
          ∑ i ∈ s, algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2)) (c i) * baseHomY b (v i)
        set z' := algebraMap E _ (c i₀)⁻¹ * z
        have hz'M : z' ∈ M := Ideal.mul_mem_left _ _ hmem
        have hz'_eq : z' = baseHomY b (v i₀) +
            ∑ i ∈ s.erase i₀, algebraMap E _ ((c i₀)⁻¹ * c i) * baseHomY b (v i) := by
          dsimp only [z', z]
          rw [← Finset.add_sum_erase _ _ hi₀, mul_add, ← mul_assoc, ← RingHom.map_mul,
            inv_mul_cancel₀ hci₀, map_one, one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← RingHom.map_mul]
        have hz_recover : z = algebraMap E _ (c i₀) * z' := by
          dsimp only [z']
          rw [← mul_assoc, ← RingHom.map_mul, mul_inv_cancel₀ hci₀, map_one, one_mul]
        by_cases hall_fix : ∀ i ∈ s.erase i₀, ∀ σ : E ≃ₐ[F] E,
            σ ((c i₀)⁻¹ * c i) = (c i₀)⁻¹ * c i
        · have hex_F : ∀ i : Fin d, ∃ a : F,
              i ∈ s.erase i₀ → algebraMap F E a = (c i₀)⁻¹ * c i := by
            intro i
            by_cases hi : i ∈ s.erase i₀
            · obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) _).mpr
                (hall_fix i hi)
              exact ⟨a, fun _ => ha⟩
            · exact ⟨0, fun h => absurd h hi⟩
          choose a ha using hex_F
          let w₀ : CoordRingY F r (b ^ 2) :=
            v i₀ + ∑ i ∈ s.erase i₀, algebraMap F _ (a i) * v i
          have hw₀_eq : baseHomY b w₀ = z' := by
            dsimp only [w₀]
            rw [RingHom.map_add, map_sum, hz'_eq]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [RingHom.map_mul]
            congr 1
            have halg : baseHomY (r := r) (E := E) b (algebraMap F _ (a i)) =
                algebraMap E _ (algebraMap F E (a i)) := by
              simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq, baseHomY_of]
            rw [halg, ha i hi]
          have hw₀_mem : w₀ ∈ M.comap (baseHomY b) := by
            rw [Ideal.mem_comap, hw₀_eq]; exact hz'M
          rw [hz_recover, ← hw₀_eq]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hw₀_mem)
        · obtain ⟨i₁, hi₁, σ, hσ_ne⟩ : ∃ i₁ ∈ s.erase i₀, ∃ σ : E ≃ₐ[F] E,
              σ ((c i₀)⁻¹ * c i₁) ≠ (c i₀)⁻¹ * c i₁ := by
            by_contra h
            exact hall_fix fun i hi σ => not_not.mp fun hne => h ⟨i, hi, σ, hne⟩
          have hσz'_M : galHomY b σ z' ∈ M := by
            rw [← hinv σ]; exact Ideal.mem_map_of_mem _ hz'M
          have hdiff_M : z' - galHomY b σ z' ∈ M := Ideal.sub_mem _ hz'M hσz'_M
          have halg_gal : ∀ x : E, galHomY (r := r) b σ (algebraMap E _ x) =
              algebraMap E _ (σ x) := by
            intro x
            simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq, galHomY_of]
          have hdiff_eq : z' - galHomY b σ z' =
              ∑ i ∈ s.erase i₀,
                algebraMap E _ ((c i₀)⁻¹ * c i - σ ((c i₀)⁻¹ * c i)) * baseHomY b (v i) := by
            rw [hz'_eq, RingHom.map_add, galHomY_baseHomY, map_sum]
            have hsum_gal : ∑ i ∈ s.erase i₀,
                galHomY b σ (algebraMap E _ ((c i₀)⁻¹ * c i) * baseHomY b (v i)) =
                ∑ i ∈ s.erase i₀,
                  algebraMap E _ (σ ((c i₀)⁻¹ * c i)) * baseHomY b (v i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [RingHom.map_mul, halg_gal, galHomY_baseHomY]
            rw [hsum_gal, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← sub_mul, RingHom.map_sub]
          have hdiff_sub : z' - galHomY b σ z' ∈ (M.comap (baseHomY b)).map (baseHomY b) := by
            rw [hdiff_eq] at hdiff_M ⊢
            exact ih (s.erase i₀).card (hcard ▸ Finset.card_erase_lt_of_mem hi₀)
              (s.erase i₀) _ v rfl hdiff_M
          set d₁ : E := (c i₀)⁻¹ * c i₁ - σ ((c i₀)⁻¹ * c i₁)
          have hd₁0 : d₁ ≠ 0 := sub_ne_zero.mpr hσ_ne.symm
          set μ : E := (c i₀)⁻¹ * c i₁ * d₁⁻¹
          have hi₁_s : i₁ ∈ s := Finset.mem_of_mem_erase hi₁
          have hi₀_ne_i₁ : i₀ ≠ i₁ := (Finset.ne_of_mem_erase hi₁).symm
          let c_new : Fin d → E := fun i =>
            if i = i₀ then 1 else (c i₀)⁻¹ * c i - μ * ((c i₀)⁻¹ * c i - σ ((c i₀)⁻¹ * c i))
          have hrem_eq : z' - algebraMap E _ μ * (z' - galHomY b σ z') =
              ∑ i ∈ s.erase i₁, algebraMap E _ (c_new i) * baseHomY b (v i) := by
            have hz'_full : z' = ∑ i ∈ s,
                algebraMap E _ (if i = i₀ then 1 else (c i₀)⁻¹ * c i) * baseHomY b (v i) := by
              rw [← Finset.add_sum_erase _ _ hi₀, ite_eq_left_of_eq_true _ _ (eq_true rfl),
                map_one, one_mul, hz'_eq]
              congr 1
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hi))]
            have hdiff_full : z' - galHomY b σ z' = ∑ i ∈ s,
                algebraMap E _ (if i = i₀ then 0 else (c i₀)⁻¹ * c i - σ ((c i₀)⁻¹ * c i)) *
                  baseHomY b (v i) := by
              rw [← Finset.add_sum_erase _ _ hi₀, ite_eq_left_of_eq_true _ _ (eq_true rfl),
                map_zero, zero_mul, zero_add, hdiff_eq]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hi))]
            rw [hdiff_full]
            conv_lhs =>
              enter [1]
              rw [hz'_full]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hi₁_s]
            have hzero_i₁ :
                algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2))
                    (if i₁ = i₀ then 1 else (c i₀)⁻¹ * c i₁) *
                  baseHomY b (v i₁) -
                algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2)) μ *
                  (algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2))
                    (if i₁ = i₀ then 0 else (c i₀)⁻¹ * c i₁ - σ ((c i₀)⁻¹ * c i₁)) *
                      baseHomY b (v i₁)) = 0 := by
              rw [ite_eq_right_of_eq_false _ _ (eq_false hi₀_ne_i₁.symm),
                ite_eq_right_of_eq_false _ _ (eq_false hi₀_ne_i₁.symm),
                ← mul_assoc, ← RingHom.map_mul]
              have hμd : μ * ((c i₀)⁻¹ * c i₁ - σ ((c i₀)⁻¹ * c i₁)) = (c i₀)⁻¹ * c i₁ :=
                inv_mul_cancel_right₀ hd₁0 ((c i₀)⁻¹ * c i₁)
              rw [hμd, sub_self]
            rw [hzero_i₁, zero_add]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [c_new]
            by_cases hi : i = i₀
            · subst hi; simp
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hi),
                ite_eq_right_of_eq_false _ _ (eq_false hi),
                ite_eq_right_of_eq_false _ _ (eq_false hi),
                ← mul_assoc, ← RingHom.map_mul, ← sub_mul, RingHom.map_sub]
          have hrem_M : z' - algebraMap E _ μ * (z' - galHomY b σ z') ∈ M :=
            Ideal.sub_mem _ hz'M (Ideal.mul_mem_left _ _ hdiff_M)
          have hrem_sub : z' - algebraMap E _ μ * (z' - galHomY b σ z') ∈
              (M.comap (baseHomY b)).map (baseHomY b) := by
            rw [hrem_eq] at hrem_M ⊢
            exact ih (s.erase i₁).card (hcard ▸ Finset.card_erase_lt_of_mem hi₁_s)
              (s.erase i₁) c_new v rfl hrem_M
          have hz'_sub : z' ∈ (M.comap (baseHomY b)).map (baseHomY b) := by
            have heq : z' = (z' - algebraMap E _ μ * (z' - galHomY b σ z')) +
                algebraMap E _ μ * (z' - galHomY b σ z') := (sub_add_cancel _ _).symm
            rw [heq]
            exact Ideal.add_mem _ hrem_sub (Ideal.mul_mem_left _ _ hdiff_sub)
          rw [hz_recover]
          exact Ideal.mul_mem_left _ _ hz'_sub
  intro z hz
  obtain ⟨c, v, rfl⟩ := hspan_all z
  exact key Finset.univ.card Finset.univ c v rfl hz

/-- **Noether's Hilbert 90 on `CoordRingY E r (bE ^ 2)` over `Gal(E/F)`.** For any 1-cocycle
`f : Gal(E/F) → (FractionRing (CoordRingY E r (bE ^ 2)))ˣ` satisfying
`f (σ * τ) = σ(f τ) * f σ`, there exists `z₂ ∈ CoordRingY E r (bE ^ 2) \ {0}` and a
`Gal(E/F)`-invariant `W₀ ≠ 0` such that `δ = z₂ / W₀` satisfies `δ / σ(δ) = f σ` for all `σ`. -/
private theorem exists_gal_coboundary_coordRingY {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (b : F)
    (f : (E ≃ₐ[F] E) → (FractionRing (CoordRingY E r ((algebraMap F E b) ^ 2)))ˣ)
    (hf : ∀ σ τ : E ≃ₐ[F] E, f (σ * τ) =
      Units.map (IsFractionRing.ringEquivOfRingEquiv (galEquivY (r := r) b σ)).toRingHom.toMonoidHom
        (f τ) * f σ) :
    ∃ z₂ : CoordRingY E r ((algebraMap F E b) ^ 2), z₂ ≠ 0 ∧
      ∀ σ : E ≃ₐ[F] E,
        algebraMap _ (FractionRing (CoordRingY E r ((algebraMap F E b) ^ 2))) z₂ =
          (f σ : FractionRing _) *
            algebraMap _ (FractionRing _) (galHomY b σ z₂) := by
  classical
  let S := CoordRingY E r ((algebraMap F E b) ^ 2)
  let L := FractionRing S
  let ψ : (E ≃ₐ[F] E) → (L ≃+* L) := fun σ =>
    IsFractionRing.ringEquivOfRingEquiv (galEquivY (r := r) b σ)
  have hψ_alg : ∀ (σ : E ≃ₐ[F] E) (s : S),
      ψ σ (algebraMap S L s) = algebraMap S L (galHomY b σ s) :=
    fun σ s => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ s
  have hψ_mul : ∀ (σ τ : E ≃ₐ[F] E) (x : L), ψ (σ * τ) x = ψ σ (ψ τ x) := by
    intro σ τ x
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    have hmul : ∀ z : S, galHomY b σ (galHomY b τ z) = galHomY b (σ * τ) z :=
      fun z => congrArg (fun φ : S →+* S => φ z) (galHomY_mul b σ τ)
    rw [map_div₀, map_div₀, map_div₀, hψ_alg, hψ_alg, hψ_alg, hψ_alg, hψ_alg, hψ_alg,
      hmul, hmul]
  have hψ_inj : Function.Injective (fun σ : E ≃ₐ[F] E => (ψ σ : L →* L)) := by
    intro σ₁ σ₂ h
    ext e
    have he := congrArg (fun φ : L →* L => φ (algebraMap S L (algebraMap E S e))) h
    dsimp only at he
    rw [MonoidHom.coe_ofClass, MonoidHom.coe_ofClass, hψ_alg, hψ_alg] at he
    have he' := IsFractionRing.injective S L he
    have halg : ∀ τ : E ≃ₐ[F] E, galHomY (r := r) b τ (algebraMap E S e) = algebraMap E S (τ e) := by
      intro τ; dsimp only [S]; simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq, galHomY_of]
    rw [halg, halg] at he'
    have hinjES : Function.Injective (algebraMap E S) := by
      intro x y hxy
      have := congrArg lcInf hxy
      rwa [lcInf_algebraMap_K, lcInf_algebraMap_K] at this
    exact hinjES he'
  -- Dedekind's linear independence of automorphisms on `L`:
  have hlin : LinearIndependent L (fun σ : E ≃ₐ[F] E => (ψ σ : L → L)) :=
    LinearIndependent.comp (linearIndependent_monoidHom L L)
      (fun σ : E ≃ₐ[F] E => (ψ σ : L →* L)) hψ_inj
  let aux : L → L := Finsupp.linearCombination L (fun σ : E ≃ₐ[F] E => (ψ σ : L → L))
    (Finsupp.equivFunOnFinite.symm (fun σ => (f σ : L)))
  have haux_ne : aux ≠ 0 := by
    intro H
    have h0 := linearIndependent_iff.mp hlin
      (Finsupp.equivFunOnFinite.symm (fun σ => (f σ : L))) H
    exact (f 1).ne_zero (DFunLike.ext_iff.mp h0 1)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : L, aux x₀ ≠ 0 :=
    not_forall.mp fun H => haux_ne (funext H)
  have haux_eq : ∀ x : L, aux x = ∑ τ : E ≃ₐ[F] E, (f τ : L) * ψ τ x := by
    intro x
    simp [aux, Finsupp.linearCombination, Finsupp.sum_fintype]
  set S_sum : L := aux x₀
  have hS_ne : S_sum ≠ 0 := hx₀
  have hS_cocycle : ∀ σ : E ≃ₐ[F] E, (f σ : L) * ψ σ S_sum = S_sum := by
    intro σ
    dsimp only [S_sum]
    rw [haux_eq, map_sum, Finset.mul_sum]
    have hterm : ∀ τ : E ≃ₐ[F] E,
        (f σ : L) * ψ σ ((f τ : L) * ψ τ x₀) = (f (σ * τ) : L) * ψ (σ * τ) x₀ := by
      intro τ
      have hfστ := congrArg Units.val (hf σ τ)
      simp only [Units.val_mul, Units.coe_map] at hfστ
      change (f (σ * τ) : L) = ψ σ (f τ : L) * (f σ : L) at hfστ
      rw [map_mul, ← hψ_mul]
      linear_combination (ψ (σ * τ) x₀) * hfστ.symm
    rw [Finset.sum_congr rfl fun τ _ => hterm τ]
    exact Fintype.sum_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ) _ _ fun _ => rfl
  -- Clear denominators of `S_sum` using a `Gal(E/F)`-invariant product of denominators:
  obtain ⟨z₀, w₀, hw₀, hzw₀⟩ := IsFractionRing.div_surjective (A := S) S_sum
  have hw₀0 : w₀ ≠ 0 := nonZeroDivisors.ne_zero hw₀
  have hz₀0 : z₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hzw₀
    exact hS_ne hzw₀.symm
  let W₀ : S := ∏ τ : E ≃ₐ[F] E, galHomY b τ w₀
  have hW₀0 : W₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ =>
    (map_ne_zero_iff (galEquivY b τ) (galEquivY b τ).injective).mpr hw₀0
  have hW₀_inv : ∀ σ : E ≃ₐ[F] E, galHomY b σ W₀ = W₀ := by
    intro σ
    dsimp only [W₀]
    rw [map_prod]
    have hstep : ∀ τ : E ≃ₐ[F] E, galHomY b σ (galHomY b τ w₀) = galHomY b (σ * τ) w₀ :=
      fun τ => congrArg (fun φ : S →+* S => φ w₀) (galHomY_mul b σ τ)
    rw [Finset.prod_congr rfl fun τ _ => hstep τ]
    exact Fintype.prod_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ) _ _ fun _ => rfl
  let rest : S := ∏ τ ∈ (Finset.univ : Finset (E ≃ₐ[F] E)).erase 1, galHomY b τ w₀
  have hrest0 : rest ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ =>
    (map_ne_zero_iff (galEquivY b τ) (galEquivY b τ).injective).mpr hw₀0
  have hW₀_fac : w₀ * rest = W₀ := by
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset (E ≃ₐ[F] E))
      (fun τ => galHomY b τ w₀) (Finset.mem_univ (1 : E ≃ₐ[F] E))
    rwa [galHomY_one, RingHom.id_apply] at h1
  let z₂ : S := z₀ * rest
  have hz₂0 : z₂ ≠ 0 := mul_ne_zero hz₀0 hrest0
  have hw₀L0 : algebraMap S L w₀ ≠ 0 :=
    fun h => hw₀0 (IsFractionRing.injective S L (h.trans (map_zero _).symm))
  have hW₀L0 : algebraMap S L W₀ ≠ 0 :=
    fun h => hW₀0 (IsFractionRing.injective S L (h.trans (map_zero _).symm))
  have hS_eq : S_sum = algebraMap S L z₂ / algebraMap S L W₀ := by
    rw [← hzw₀, ← hW₀_fac]
    dsimp only [z₂]
    rw [map_mul, map_mul]
    have hrestL0 : algebraMap S L rest ≠ 0 :=
      fun h => hrest0 (IsFractionRing.injective S L (h.trans (map_zero _).symm))
    exact (mul_div_mul_right _ _ hrestL0).symm
  refine ⟨z₂, hz₂0, fun σ => ?_⟩
  have hcoc := hS_cocycle σ
  rw [hS_eq, map_div₀, hψ_alg, hψ_alg, hW₀_inv] at hcoc
  have hmul : ((f σ : L) * (algebraMap S L (galHomY b σ z₂) / algebraMap S L W₀)) *
      algebraMap S L W₀ = (algebraMap S L z₂ / algebraMap S L W₀) * algebraMap S L W₀ :=
    congrArg (· * algebraMap S L W₀) hcoc
  rw [mul_assoc, div_mul_cancel₀ _ hW₀L0, div_mul_cancel₀ _ hW₀L0] at hmul
  exact hmul.symm

private theorem isSmooth_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') {A : K}
    [h : IsSmooth K r A] : IsSmooth K' r (f A) := by
  refine ⟨fun h0 => h.ne_zero (f.injective ?_)⟩
  rw [map_mul, map_mul, map_ofNat, map_natCast, h0, map_zero]

private theorem exists_eq_lam_nsmul {K : Type} [Field K] {A : K} [IsSmooth K r A]
    {ζ : K} (hζ : IsPrimitiveRoot ζ r) (y : J K r A) :
    ∃ q : J K r A, r • y = J.lam ζ hζ.pow_eq_one q := by
  let f : J K r A →+ J K r A := (J.zeta (A := A) ζ hζ.pow_eq_one).toAddMonoidHom
  have hgeom : ∀ k : ℕ,
      J.lam ζ hζ.pow_eq_one (∑ j ∈ Finset.range k, (f^[j]) y) = y - (f^[k]) y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, map_add, ih, J.lam_apply, Function.iterate_succ_apply']
      change (y - (f^[k]) y) + ((f^[k]) y - f ((f^[k]) y)) = y - f ((f^[k]) y)
      abel
  refine ⟨∑ k ∈ Finset.range r, ∑ j ∈ Finset.range k, (f^[j]) y, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun k _ => hgeom k, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range]
  have hsum0 : ∑ k ∈ Finset.range r, (f^[k]) y = 0 := J.sum_zeta_iterate hζ y
  rw [hsum0, sub_zero]

/-- Retraction of extended ideals along `baseHomY b`. -/
private theorem comap_map_baseHomY {E : Type} [Field E] [Algebra F E] (b : F)
    (N : Ideal (CoordRingY F r (b ^ 2))) :
    (N.map (baseHomY (E := E) b)).comap (baseHomY b) = N := by
  classical
  apply le_antisymm _ Ideal.le_comap_map
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have hπ_alg : ∀ a : F, π (algebraMap F E a) = a := fun a => DFunLike.congr_fun hπ a
  let πP : E[X] → F[X] := fun q => ∑ m ∈ q.support, monomial m (π (q.coeff m))
  have hπP_coeff : ∀ (q : E[X]) (m : ℕ), (πP q).coeff m = π (q.coeff m) := by
    intro q m
    dsimp only [πP]
    rw [finsetSum_coeff]
    by_cases hm : m ∈ q.support
    · rw [Finset.sum_eq_single m (fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi))
        (fun h => absurd hm h), coeff_monomial_same]
    · rw [Finset.sum_eq_zero fun i hi => coeff_monomial_of_ne _
        (ne_of_mem_of_not_mem hi hm).symm, notMem_support_iff.mp hm, map_zero]
  have hπP_zero : πP 0 = 0 := by
    ext m; rw [hπP_coeff, coeff_zero, map_zero, coeff_zero]
  have hπP_add : ∀ q₁ q₂ : E[X], πP (q₁ + q₂) = πP q₁ + πP q₂ := fun q₁ q₂ => by
    ext m; rw [hπP_coeff, coeff_add, map_add, coeff_add, hπP_coeff, hπP_coeff]
  have hπP_map : ∀ p : F[X], πP (p.map (algebraMap F E)) = p := fun p => by
    ext m; rw [hπP_coeff, coeff_map, hπ_alg]
  have hπP_mul_map : ∀ (q : E[X]) (p : F[X]),
      πP (q * p.map (algebraMap F E)) = πP q * p := fun q p => by
    ext m
    rw [hπP_coeff, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_map, mul_comm (q.coeff x.1), ← Algebra.smul_def, π.map_smul, smul_eq_mul,
      mul_comm, hπP_coeff]
  let πY : CoordRingY E r ((algebraMap F E b) ^ 2) →+ CoordRingY F r (b ^ 2) :=
    { toFun := fun z => ∑ j : Fin r, πP (coordY z j) • basisY F r (b ^ 2) j
      map_zero' := by
        have h0 : ∀ j : Fin r, coordY (0 : CoordRingY E r ((algebraMap F E b) ^ 2)) j = 0 :=
          fun j => by simp [coordY]
        simp [h0, hπP_zero]
      map_add' := fun z₁ z₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : coordY (z₁ + z₂) j = coordY z₁ j + coordY z₂ j := by simp [coordY]
        rw [hadd, hπP_add, add_smul] }
  have hcoord_πY : ∀ (z : CoordRingY E r ((algebraMap F E b) ^ 2)) (j : Fin r),
      coordY (πY z) j = πP (coordY z j) := fun z j => by
    change coordY (∑ k : Fin r, πP (coordY z k) • basisY F r (b ^ 2) k) j = _
    rw [coordY, Module.Basis.repr_sum_self]
  have hπY_base : ∀ w : CoordRingY F r (b ^ 2), πY (baseHomY b w) = w := fun w => by
    apply (basisY F r (b ^ 2)).repr.injective
    refine Finsupp.ext fun j => ?_
    change coordY (πY (baseHomY b w)) j = coordY w j
    rw [hcoord_πY, coordY_baseHomY, hπP_map]
  have hπY_smul_base : ∀ (q : E[X]) (w' : CoordRingY F r (b ^ 2)),
      πY (q • baseHomY b w') = πP q • w' := fun q w' => by
    apply (basisY F r (b ^ 2)).repr.injective
    refine Finsupp.ext fun k => ?_
    change coordY (πY (q • baseHomY b w')) k = coordY (πP q • w') k
    have hsmulE : coordY (q • baseHomY (E := E) b w') k =
        q * (coordY w' k).map (algebraMap F E) := by
      rw [coordY, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← coordY, coordY_baseHomY]
    have hsmulF : coordY (πP q • w') k = πP q * coordY w' k := by
      rw [coordY, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← coordY]
    rw [hcoord_πY, hsmulE, hπP_mul_map, hsmulF]
  have hπY_mul_base : ∀ (u : CoordRingY E r ((algebraMap F E b) ^ 2))
      (w : CoordRingY F r (b ^ 2)), πY (u * baseHomY b w) = πY u * w := fun u w => by
    have hu : u * baseHomY b w =
        ∑ j : Fin r, coordY u j • baseHomY b (basisY F r (b ^ 2) j * w) := by
      conv_lhs => rw [← (basisY E r ((algebraMap F E b) ^ 2)).sum_repr u]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (coordY u j • basisY E r ((algebraMap F E b) ^ 2) j) * baseHomY b w = _
      have hb_eq : basisY E r ((algebraMap F E b) ^ 2) j = baseHomY b (basisY F r (b ^ 2) j) := by
        rw [basisY_apply, basisY_apply, RingHom.map_pow, baseHomY_root]
      rw [hb_eq, smul_mul_assoc, ← RingHom.map_mul]
    rw [hu, map_sum]
    conv_rhs => rw [show πY u = ∑ j : Fin r, πP (coordY u j) • basisY F r (b ^ 2) j from rfl,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hπY_smul_base, smul_mul_assoc]
  intro x hx
  rw [Ideal.mem_comap, Ideal.map] at hx
  obtain ⟨t, ht, c, hc⟩ :=
    (Submodule.mem_span_image_iff_exists_fun (CoordRingY E r ((algebraMap F E b) ^ 2))).mp hx
  have hsum := congrArg πY hc
  rw [hπY_base, map_sum] at hsum
  rw [← hsum]
  refine N.sum_mem fun i _ => ?_
  change πY (c i * baseHomY b (i : CoordRingY F r (b ^ 2))) ∈ N
  rw [hπY_mul_base]
  exact N.mul_mem_left _ (ht i.prop)

/-- Injectivity of `ClassGroup.map` along `baseHomY b` under `Gal(E/F)`: an ideal of
`CoordRingY F r (b ^ 2)` that becomes principal over `E` is already principal over `F`. -/
private theorem principal_of_map_baseHomY_principal {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {b : F}
    {N : Ideal (CoordRingY F r (b ^ 2))} (hN0 : N ≠ ⊥)
    (hprin : (N.map (baseHomY (E := E) b)).IsPrincipal) : N.IsPrincipal := by
  obtain ⟨h, hh⟩ := hprin
  rw [Ideal.submodule_span_eq] at hh
  have hNE0 : N.map (baseHomY (E := E) b) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (baseHomY_injective b)).not.mpr hN0
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hNE0 (by rw [hh, Ideal.span_singleton_eq_bot])
  have hlc0 : lcInf h ≠ 0 := lcInf_ne_zero hh0
  let uE : (CoordRingY E r ((algebraMap F E b) ^ 2))ˣ :=
    Units.map (algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2))).toMonoidHom
      (Units.mk0 (lcInf h)⁻¹ (inv_ne_zero hlc0))
  let h₁ : CoordRingY E r ((algebraMap F E b) ^ 2) := (uE : _) * h
  have hh₁_span : Ideal.span {h₁} = N.map (baseHomY (E := E) b) := by
    rw [hh, Ideal.span_singleton_eq_span_singleton]
    refine ⟨uE⁻¹, ?_⟩
    calc (uE : _) * h * ↑uE⁻¹ = h * ((uE : _) * ↑uE⁻¹) := by ring
      _ = h := by simp
  have hlc₁ : lcInf h₁ = 1 := by
    change lcInf (algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2)) (lcInf h)⁻¹ * h) = 1
    rw [lcInf_mul, lcInf_algebraMap_K, inv_mul_cancel₀ hlc0]
  have hh₁_fix : ∀ σ : E ≃ₐ[F] E, galHomY b σ h₁ = h₁ := by
    intro σ
    have hmap := congrArg (Ideal.map (galHomY b σ)) hh₁_span
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_map, galHomY_comp_baseHomY,
      ← hh₁_span] at hmap
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hmap.symm
    have hu_eq := eq_algebraMap_lcInf_of_isUnit u.isUnit
    have hu' : h₁ * algebraMap E _ (lcInf (u : CoordRingY E r ((algebraMap F E b) ^ 2))) =
        galHomY b σ h₁ := by
      rw [← hu_eq]; exact hu
    have hlc_eq := congrArg lcInf hu'
    rw [lcInf_mul, hlc₁, one_mul, lcInf_algebraMap_K, lcInf_galHomY, hlc₁, map_one] at hlc_eq
    rw [← hu', hlc_eq, map_one, mul_one]
  obtain ⟨h₀, hh₀⟩ := mem_range_baseHomY_of_fixed hh₁_fix
  refine ⟨⟨h₀, ?_⟩⟩
  rw [Ideal.submodule_span_eq]
  have hmap_eq : (Ideal.span {h₀}).map (baseHomY (E := E) b) = N.map (baseHomY b) := by
    rw [Ideal.map_span, Set.image_singleton, hh₀, hh₁_span]
  have hcomap := congrArg (Ideal.comap (baseHomY (E := E) b)) hmap_eq
  rw [comap_map_baseHomY, comap_map_baseHomY] at hcomap
  exact hcomap.symm

private theorem classGroup_baseHomY_injective {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {b : F} [IsSmooth F r (b ^ 2)]
    [IsSmooth E r ((algebraMap F E b) ^ 2)]
    (N₁ N₂ : (Ideal (CoordRingY F r (b ^ 2)))⁰)
    (heq : ClassGroup.mk0 ⟨N₁.val.map (baseHomY (E := E) b),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective (baseHomY_injective b)).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp N₁.property)⟩ =
      ClassGroup.mk0 ⟨N₂.val.map (baseHomY (E := E) b),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective (baseHomY_injective b)).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp N₂.property)⟩) :
    ClassGroup.mk0 N₁ = ClassGroup.mk0 N₂ := by
  obtain ⟨N₂', hN₂'⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 N₂)⁻¹
  have h1F : ClassGroup.mk0 (N₂ * N₂') = 1 := by rw [map_mul, hN₂', mul_inv_cancel]
  obtain ⟨⟨w₂, hw₂⟩⟩ := (ClassGroup.mk0_eq_one_iff (N₂ * N₂').property).mp h1F
  rw [Ideal.submodule_span_eq] at hw₂
  change N₂.val * N₂'.val = Ideal.span {w₂} at hw₂
  let mE : (Ideal (CoordRingY F r (b ^ 2)))⁰ →
      (Ideal (CoordRingY E r ((algebraMap F E b) ^ 2)))⁰ := fun N =>
    ⟨N.val.map (baseHomY (E := E) b), mem_nonZeroDivisors_iff_ne_zero.mpr <|
      (Ideal.map_eq_bot_iff_of_injective (baseHomY_injective b)).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp N.property)⟩
  have hmE_mul : ∀ P Q : (Ideal (CoordRingY F r (b ^ 2)))⁰, mE (P * Q) = mE P * mE Q := by
    intro P Q; apply Subtype.ext; exact Ideal.map_mul _ _ _
  have h1E_N₂ : ClassGroup.mk0 (mE (N₂ * N₂')) = 1 := by
    refine (ClassGroup.mk0_eq_one_iff (mE (N₂ * N₂')).property).mpr ?_
    change ((N₂.val * N₂'.val).map (baseHomY (E := E) b)).IsPrincipal
    rw [hw₂, Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have h1E_N₁ : ClassGroup.mk0 (mE (N₁ * N₂')) = 1 := by
    rw [hmE_mul, map_mul, heq, ← map_mul, ← hmE_mul, h1E_N₂]
  have hprinE : ((N₁ * N₂').val.map (baseHomY (E := E) b)).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (mE (N₁ * N₂')).property).mp h1E_N₁
  have hprinF : (N₁ * N₂').val.IsPrincipal :=
    principal_of_map_baseHomY_principal
      (mem_nonZeroDivisors_iff_ne_zero.mp (N₁ * N₂').property) hprinE
  have h1F_N₁ : ClassGroup.mk0 (N₁ * N₂') = 1 :=
    (ClassGroup.mk0_eq_one_iff (N₁ * N₂').property).mpr hprinF
  rw [map_mul, hN₂'] at h1F_N₁
  exact mul_inv_eq_one.mp h1F_N₁

private theorem relNorm_map_homY {E : Type} [Field E] (f : F →+* E) {A : F} [IsSmooth F r A]
    {B : E} [IsSmooth E r B] (hB : f A = B) (φY : CoordRingY F r A →+* CoordRingY E r B)
    (hφ_of : ∀ q : F[X], φY (AdjoinRoot.of _ q) = AdjoinRoot.of _ (q.map f))
    (hφ_root : φY (AdjoinRoot.root _) = AdjoinRoot.root _)
    {N : Ideal (CoordRingY F r A)} (hN0 : N ≠ ⊥) :
    Ideal.relNorm E[X] (N.map φY) = (Ideal.relNorm F[X] N).map (mapRingHom f) := by
  subst hB
  have hφ_eq : φY = CoordRingY.map f := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun q => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, hφ_of]; simp [CoordRingY.map, AdjoinRoot.map_of]
    · rw [hφ_root]; simp [CoordRingY.map]
  rw [hφ_eq]
  let I : Ideal (CoordRing F r A) := N.map (swap (K := F) (ℓ := r) (A := A)).symm.toRingHom
  have hI0 : I ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (swap (K := F) (ℓ := r) (A := A)).symm.injective).not.mpr hN0
  have hI_swap : I.map (swap : CoordRing F r A ≃+* CoordRingY F r A) = N := by
    change (N.map (swap (K := F) (ℓ := r) (A := A)).symm.toRingHom).map
      (swap (K := F) (ℓ := r) (A := A)).toRingHom = N
    rw [Ideal.map_map]
    have hid : (swap (K := F) (ℓ := r) (A := A)).toRingHom.comp
        (swap (K := F) (ℓ := r) (A := A)).symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun z => swap.apply_symm_apply z
    rw [hid, Ideal.map_id]
  have hIE_swap : (I.map (CoordRing.map f)).map
      (swap : CoordRing E r (f A) ≃+* CoordRingY E r (f A)) = N.map (CoordRingY.map f) := by
    have hN_eq : N = I.map (swap (K := F) (ℓ := r) (A := A)).toRingHom := hI_swap.symm
    rw [hN_eq]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_comap, swap_map]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_comap]
      change CoordRingY.map f (swap x) ∈ _
      rw [← swap_map]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
  have hnorm := normIdealY_map f hI0
  unfold normIdealY at hnorm
  rwa [hIE_swap, hI_swap] at hnorm

private theorem classGroup_swap_jmapEq {E : Type} [Field E] (f : F →+* E) {A : F}
    [IsSmooth F r A] {B : E} [IsSmooth E r B] (hB : f A = B)
    (φY : CoordRingY F r A →+* CoordRingY E r B)
    (hφ_of : ∀ q : F[X], φY (AdjoinRoot.of _ q) = AdjoinRoot.of _ (q.map f))
    (hφ_root : φY (AdjoinRoot.root _) = AdjoinRoot.root _)
    (hφ_inj : Function.Injective φY)
    (I : (Ideal (CoordRing F r A))⁰) :
    ClassGroup.mulEquiv (swap (K := E) (ℓ := r) (A := B))
      (Additive.toMul (JmapEq (ℓ := r) f A B hB (Additive.ofMul (ClassGroup.mk0 I)))) =
    ClassGroup.mk0 ⟨(I.val.map (swap (K := F) (ℓ := r) (A := A)).toRingHom).map φY,
      mem_nonZeroDivisors_iff_ne_zero.mpr <|
        (Ideal.map_eq_bot_iff_of_injective hφ_inj).not.mpr <|
          (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.property)⟩ := by
  subst hB
  have hφ_eq : φY = CoordRingY.map f := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun q => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, hφ_of]; simp [CoordRingY.map, AdjoinRoot.map_of]
    · rw [hφ_root]; simp [CoordRingY.map]
  change ClassGroup.mulEquiv (swap (K := E) (ℓ := r) (A := f A))
    (ClassGroup.map (CoordRing.map f) (CoordRing.map_injective f) (ClassGroup.mk0 I)) = _
  rw [ClassGroup.map_mk0, ClassGroup.mulEquiv_mk0]
  congr 1
  apply Subtype.ext
  change (I.val.map (CoordRing.map f)).map (swap : CoordRing E r (f A) ≃+* _) =
    (I.val.map swap.toRingHom).map φY
  rw [hφ_eq, ← Ideal.map_coe, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun z => swap_map f z

private theorem classGroup_swap_lam {K : Type} [Field K] {A : K} [IsSmooth K r A]
    {ζ : K} (hζ : ζ ^ r = 1) {g₀ : ScaleGrp K r} (hg₀ : g₀.val = ζ⁻¹)
    (M_X : (Ideal (CoordRing K r A))⁰) :
    ClassGroup.mulEquiv (swap (K := K) (ℓ := r) (A := A))
      (Additive.toMul (J.lam ζ hζ (Additive.ofMul (ClassGroup.mk0 M_X)))) =
    ClassGroup.mk0 ⟨M_X.val.map (swap (K := K) (ℓ := r) (A := A)).toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp M_X.property)⟩ *
      (ClassGroup.mk0 ⟨g₀ • (M_X.val.map (swap (K := K) (ℓ := r) (A := A)).toRingHom),
        mem_nonZeroDivisors_iff_ne_zero.mpr <| by
          rw [smul_ideal_eq_map_scaleEquivY']
          exact (Ideal.map_eq_bot_iff_of_injective
            (scaleEquivY g₀.val (rou_pow g₀)).injective).not.mpr <|
              (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr
                (mem_nonZeroDivisors_iff_ne_zero.mp M_X.property)⟩)⁻¹ := by
  rw [J.lam_apply, toMul_sub, div_eq_mul_inv, map_mul, map_inv, toMul_ofMul,
    ClassGroup.mulEquiv_mk0, J.zeta_ofMul, toMul_ofMul, ClassGroup.mulEquiv_mk0,
    ClassGroup.mulEquiv_mk0]
  congr 2
  refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
  dsimp only
  rw [smul_ideal_eq_map_scaleEquivY']
  have hcongr : ∀ x : CoordRing K r A,
      swap (scaleEquiv ζ⁻¹ (by rw [inv_pow, hζ, inv_one]) x) =
        scaleEquivY g₀.val (rou_pow g₀) (swap x) := by
    intro x
    rw [← scaleEquivY_swap]
    exact (fun (c₁ c₂ : K) (hc₁ : c₁ ^ r = 1) (hc₂ : c₂ ^ r = 1) (h : c₁ = c₂) =>
      (by subst h; rfl : scaleEquivY c₁ hc₁ (swap x) = scaleEquivY c₂ hc₂ (swap x))) _ _ _ _
      hg₀.symm
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap, hcongr]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap]
    change scaleEquivY g₀.val (rou_pow g₀) (swap x) ∈ _
    rw [← hcongr]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)

/-- Key Kummer cocycle vanishing step in the split case `A = b ^ 2`: comparing valuations at `∞`
(`lcInf`) and `(0, bE)` (`evPlus bE`) forces the `(1 - ζ)`-torsion exponent `k_σ ∈ Fin r` to be `0`,
producing normalized generators `lcInf u = lcInf v` for `[M.map (galHomY b σ)] = [M]`. -/
private theorem exists_gal_witness_split {b : F} {ζ : F} (hζ_prim : IsPrimitiveRoot ζ r)
    {E : Type} [Field E] [Algebra F E]
    [IsSmooth E r ((algebraMap F E b) ^ 2)]
    (hζE_prim : IsPrimitiveRoot (algebraMap F E ζ) r)
    {g₀ : ScaleGrp E r} (hg₀_prim : IsPrimitiveRoot g₀.val r)
    (hg₀_fix : ∀ σ : E ≃ₐ[F] E, σ g₀.val = g₀.val)
    {I_E M : Ideal (CoordRingY E r ((algebraMap F E b) ^ 2))}
    (hI_E0 : I_E ≠ ⊥) (hM0 : M ≠ ⊥) (hg₀M0 : g₀ • M ≠ ⊥)
    (hNM0 : Ideal.relNorm E[X] M ≠ ⊥)
    (hIE_inv : ∀ σ : E ≃ₐ[F] E, I_E.map (galHomY b σ) = I_E)
    {q_g p_g : CoordRingY E r ((algebraMap F E b) ^ 2)}
    (hq_g0 : q_g ≠ 0) (hp_g0 : p_g ≠ 0) (hlc_q0 : lcInf q_g ≠ 0)
    (hlc_pq : lcInf p_g = lcInf q_g)
    (hstar1 : Ideal.span {q_g} * (I_E * (g₀ • M)) = Ideal.span {p_g} * M)
    (m_pq : ℕ) {p'_g q'_g : CoordRingY E r ((algebraMap F E b) ^ 2)}
    (hp'_ev : evPlus (algebraMap F E b) p'_g ≠ 0)
    (hq'_ev : evPlus (algebraMap F E b) q'_g ≠ 0)
    (hp'_fac : AdjoinRoot.of _ (X + C (algebraMap F E b)) ^ m_pq * p_g =
      AdjoinRoot.root _ ^ m_pq * p'_g)
    (hq'_fac : AdjoinRoot.of _ (X + C (algebraMap F E b)) ^ m_pq * q_g =
      AdjoinRoot.root _ ^ m_pq * q'_g)
    (hX2_ne : (X ^ 2 - C ((algebraMap F E b) ^ 2) : E[X]) ≠ 0)
    {β : E} (hβ_eq : evPlus (algebraMap F E b) p'_g = β * evPlus (algebraMap F E b) q'_g)
    (hβ_fix : ∀ σ : E ≃ₐ[F] E, σ β = β)
    (σ : E ≃ₐ[F] E) :
    ∃ u v : CoordRingY E r ((algebraMap F E b) ^ 2),
      u ≠ 0 ∧ v ≠ 0 ∧ lcInf u = lcInf v ∧
      Ideal.span {v} * M.map (galHomY b σ) = Ideal.span {u} * M := by
  let M_sub : (Ideal (CoordRingY E r ((algebraMap F E b) ^ 2)))⁰ :=
    ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr hM0⟩
  obtain ⟨M_inv, hM_inv⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 M_sub)⁻¹
  have hM_inv_eq1 : ClassGroup.mk0 (M_sub * M_inv) = 1 := by
    rw [map_mul, hM_inv, mul_inv_cancel]
  obtain ⟨⟨h_M, hh_M⟩⟩ := (ClassGroup.mk0_eq_one_iff (M_sub * M_inv).property).mp hM_inv_eq1
  rw [Ideal.submodule_span_eq] at hh_M
  change M * M_inv.val = Ideal.span {h_M} at hh_M
  have hh_M0 : h_M ≠ 0 := by
    rintro rfl
    apply mem_nonZeroDivisors_iff_ne_zero.mp (M_sub * M_inv).property
    rw [Submonoid.coe_mul, hh_M, Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  have hM_inv0 : M_inv.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp M_inv.property
  have hg₀_ne0 : g₀.val ≠ 0 := hg₀_prim.ne_zero hr.out.ne_zero
  set M_σ : Ideal (CoordRingY E r ((algebraMap F E b) ^ 2)) := M.map (galHomY b σ)
  have hM_σ0 : M_σ ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (galEquivY b σ).injective).not.mpr hM0
  have hstar2 : Ideal.span {galHomY b σ q_g} * (I_E * (g₀ • M_σ)) =
      Ideal.span {galHomY b σ p_g} * M_σ := by
    have hm := congrArg (Ideal.map (galHomY b σ)) hstar1
    rwa [Ideal.map_mul, Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton, hIE_inv σ,
      map_galHomY_smul_of_fixed b σ g₀ (hg₀_fix σ)] at hm
  -- Apply `exists_fin_pow_Qplus_of_lam_eq_zero` to `N_σ := M_σ * M_inv.val`:
  let N_σ : Ideal (CoordRingY E r ((algebraMap F E b) ^ 2)) := M_σ * M_inv.val
  have hN_σ0 : N_σ ≠ ⊥ := mul_ne_zero hM_σ0 hM_inv0
  have hg₀N_σ_eq : g₀ • N_σ = (g₀ • M_σ) * (g₀ • M_inv.val) := by
    rw [smul_ideal_eq_map_scaleEquivY', Ideal.map_mul, ← smul_ideal_eq_map_scaleEquivY',
      ← smul_ideal_eq_map_scaleEquivY']
  have hcl_Nσ : ClassGroup.mk0 ⟨g₀ • N_σ, mem_nonZeroDivisors_iff_ne_zero.mpr <| by
        rw [smul_ideal_eq_map_scaleEquivY']
        exact (Ideal.map_eq_bot_iff_of_injective
          (scaleEquivY g₀.val (rou_pow g₀)).injective).not.mpr hN_σ0⟩ =
      ClassGroup.mk0 ⟨N_σ, mem_nonZeroDivisors_iff_ne_zero.mpr hN_σ0⟩ := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    have hg₀_hh : (g₀ • M) * (g₀ • M_inv.val) = Ideal.span {g₀ • h_M} := by
      rw [smul_ideal_eq_map_scaleEquivY', smul_ideal_eq_map_scaleEquivY', ← Ideal.map_mul, hh_M,
        Ideal.map_span, Set.image_singleton]
      congr 1; congr 1
      obtain ⟨v, rfl⟩ := (swap (K := E) (ℓ := r) (A := (algebraMap F E b) ^ 2)).surjective h_M
      rw [scaleEquivY_swap, scale_smul_def]
      exact congrArg (fun φ : CoordRing E r ((algebraMap F E b) ^ 2) →+* _ => φ v)
        (swap_comp_scaleHom (K := E) (ℓ := r) (A := (algebraMap F E b) ^ 2) g₀.val (rou_pow g₀))
    have hg₀hM0 : g₀ • h_M ≠ 0 := by
      intro h0
      have := congrArg (g₀⁻¹ • ·) h0
      rw [inv_smul_smul, smul_zero] at this
      exact hh_M0 this
    refine ⟨galHomY b σ q_g * p_g * h_M, q_g * galHomY b σ p_g * (g₀ • h_M),
      mul_ne_zero (mul_ne_zero ((map_ne_zero_iff (galEquivY b σ) (galEquivY b σ).injective).mpr
        hq_g0) hp_g0) hh_M0,
      mul_ne_zero (mul_ne_zero hq_g0 ((map_ne_zero_iff (galEquivY b σ)
        (galEquivY b σ).injective).mpr hp_g0)) hg₀hM0, ?_⟩
    simp only
    apply mul_right_cancel₀ (mul_ne_zero hI_E0 (mul_ne_zero hM0 hg₀M0))
    calc Ideal.span {galHomY b σ q_g * p_g * h_M} * (g₀ • N_σ) * (I_E * (M * (g₀ • M)))
        = (Ideal.span {galHomY b σ q_g} * (I_E * (g₀ • M_σ))) *
            (Ideal.span {p_g} * M) * ((g₀ • M_inv.val) * (g₀ • M)) * Ideal.span {h_M} := by
          rw [hg₀N_σ_eq, ← Ideal.span_singleton_mul_span_singleton,
            ← Ideal.span_singleton_mul_span_singleton]; ac_rfl
      _ = (Ideal.span {galHomY b σ p_g} * M_σ) *
            (Ideal.span {q_g} * (I_E * (g₀ • M))) *
            Ideal.span {g₀ • h_M} * Ideal.span {h_M} := by
          rw [hstar2, ← hstar1, mul_comm (g₀ • M_inv.val) (g₀ • M), hg₀_hh]
      _ = (Ideal.span {q_g * galHomY b σ p_g * (g₀ • h_M)} *
            (M_σ * M_inv.val)) * (I_E * (M * (g₀ • M))) := by
          rw [← Ideal.span_singleton_mul_span_singleton,
            ← Ideal.span_singleton_mul_span_singleton]
          calc (Ideal.span {galHomY b σ p_g} * M_σ) *
                (Ideal.span {q_g} * (I_E * (g₀ • M))) *
                Ideal.span {g₀ • h_M} * Ideal.span {h_M}
              = (Ideal.span {q_g} * Ideal.span {galHomY b σ p_g} * Ideal.span {g₀ • h_M}) *
                  M_σ * I_E * (g₀ • M) * (M * M_inv.val) := by rw [← hh_M]; ac_rfl
            _ = _ := by ac_rfl
      _ = Ideal.span {q_g * galHomY b σ p_g * (g₀ • h_M)} * N_σ * (I_E * (M * (g₀ • M))) := by
          dsimp only [N_σ]
  obtain ⟨k, a₁, d₁, ha₁0, hd₁0, hk_eq⟩ :=
    exists_fin_pow_Qplus_of_lam_eq_zero hζE_prim hg₀_prim hN_σ0 hcl_Nσ
  set d_σ : CoordRingY E r ((algebraMap F E b) ^ 2) := d₁ * h_M
  set a_σ : CoordRingY E r ((algebraMap F E b) ^ 2) := a₁
  have hd_σ0 : d_σ ≠ 0 := mul_ne_zero hd₁0 hh_M0
  have ha_σ0 : a_σ ≠ 0 := ha₁0
  have hstar3 : Ideal.span {d_σ} * M_σ = Qplus (algebraMap F E b) ^ (k : ℕ) * Ideal.span {a_σ} * M := by
    calc Ideal.span {d_σ} * M_σ
        = Ideal.span {d₁} * (M_σ * (M * M_inv.val)) := by
          dsimp only [d_σ]
          rw [← Ideal.span_singleton_mul_span_singleton, hh_M]; ac_rfl
      _ = Ideal.span {d₁} * N_σ * M := by dsimp only [N_σ]; ac_rfl
      _ = Qplus (algebraMap F E b) ^ (k : ℕ) * Ideal.span {a_σ} * M := by rw [hk_eq]
  -- Compare `weightY` and `ordPlus` of `d_σ` and `a_σ` via `Ideal.relNorm E[X]`:
  set g_M : E[X] := Submodule.IsPrincipal.generator (Ideal.relNorm E[X] M)
  have hg_M_span : Ideal.span {g_M} = Ideal.relNorm E[X] M := Ideal.span_singleton_generator _
  have hg_M0 : g_M ≠ 0 := fun h => hNM0 (by rw [← hg_M_span, h, Ideal.span_singleton_eq_bot])
  have hg_Mσ0 : g_M.map (σ : E →+* E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (σ : E →+* E).injective).mpr hg_M0
  have hrel3 := congrArg (Ideal.relNorm E[X]) hstar3
  rw [map_mul, map_mul, map_mul, map_pow, Ideal.relNorm_singleton, Ideal.relNorm_singleton,
    Algebra.intNorm_eq_norm, relNorm_Qplus,
    relNorm_map_galHomY hζ_prim σ hM0, ← hg_M_span, Ideal.map_span, Set.image_singleton,
    coe_mapRingHom, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_span_singleton] at hrel3
  obtain ⟨u₃, hu₃⟩ := hrel3
  obtain ⟨c₃, hc₃, hc₃_eq⟩ := Polynomial.isUnit_iff.mp u₃.isUnit
  have hpol3 : Algebra.norm E[X] d_σ * g_M.map (σ : E →+* E) * C c₃ =
      (X - C (algebraMap F E b)) ^ (k : ℕ) * Algebra.norm E[X] a_σ * g_M := by
    rw [← hu₃, ← hc₃_eq]
  have hw_da : weightY d_σ = (k : ℕ) + weightY a_σ := by
    have hdeg := congrArg Polynomial.natDegree hpol3
    have hXm_pow0 : ((X - C (algebraMap F E b) : E[X]) ^ (k : ℕ)) ≠ 0 :=
      pow_ne_zero _ (X_sub_C_ne_zero _)
    rw [natDegree_mul (mul_ne_zero (norm_coordRingY_ne_zero' hd_σ0) hg_Mσ0)
          (C_ne_zero.mpr hc₃.ne_zero),
        natDegree_C, add_zero,
        natDegree_mul (norm_coordRingY_ne_zero' hd_σ0) hg_Mσ0,
        natDegree_map_eq_of_injective (σ : E →+* E).injective,
        natDegree_mul (mul_ne_zero hXm_pow0 (norm_coordRingY_ne_zero' ha_σ0)) hg_M0,
        natDegree_mul hXm_pow0 (norm_coordRingY_ne_zero' ha_σ0),
        natDegree_pow, natDegree_X_sub_C, mul_one,
        natDegree_norm_eq_weightY hζE_prim hd_σ0,
        natDegree_norm_eq_weightY hζE_prim ha_σ0] at hdeg
    omega
  have hord_da : ordPlus (algebraMap F E b) d_σ = (k : ℕ) + ordPlus (algebraMap F E b) a_σ := by
    have hrm := congrArg (rootMultiplicity (algebraMap F E b)) hpol3
    have hXm_pow0 : ((X - C (algebraMap F E b) : E[X]) ^ (k : ℕ)) ≠ 0 :=
      pow_ne_zero _ (X_sub_C_ne_zero _)
    have hrm_C : rootMultiplicity (algebraMap F E b) (C c₃ : E[X]) = 0 :=
      rootMultiplicity_eq_zero (by simp [hc₃.ne_zero])
    have hrm_Xpow : ∀ n : ℕ, rootMultiplicity (algebraMap F E b)
        ((X - C (algebraMap F E b) : E[X]) ^ n) = n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        classical
        rw [pow_succ, rootMultiplicity_mul (mul_ne_zero
          (pow_ne_zero n (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)), ih, rootMultiplicity_X_sub_C]
        simp
    rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (norm_coordRingY_ne_zero' hd_σ0) hg_Mσ0)
          (C_ne_zero.mpr hc₃.ne_zero)),
        hrm_C, add_zero,
        rootMultiplicity_mul (mul_ne_zero (norm_coordRingY_ne_zero' hd_σ0) hg_Mσ0),
        rootMultiplicity_map_algEquiv b σ g_M,
        rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hXm_pow0
          (norm_coordRingY_ne_zero' ha_σ0)) hg_M0),
        rootMultiplicity_mul (mul_ne_zero hXm_pow0 (norm_coordRingY_ne_zero' ha_σ0)),
        hrm_Xpow (k : ℕ)] at hrm
    unfold ordPlus
    omega
  -- Eliminate `I_E` and `M_σ` between `hstar1`, `hstar2`, and `hstar3`:
  have hg₀_Qpow : g₀ • (Qplus (r := r) (algebraMap F E b) ^ (k : ℕ)) =
      Qplus (algebraMap F E b) ^ (k : ℕ) := by
    have hpow_smul : ∀ n : ℕ, g₀ • (Qplus (r := r) (algebraMap F E b) ^ n) =
        Qplus (algebraMap F E b) ^ n := by
      intro n; induction n with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top, smul_ideal_eq_map_scaleEquivY', Ideal.map_top]
      | succ n ih =>
        rw [pow_succ (Qplus (r := r) (algebraMap F E b)) n, smul_ideal_eq_map_scaleEquivY',
          Ideal.map_mul, ← smul_ideal_eq_map_scaleEquivY', ← smul_ideal_eq_map_scaleEquivY',
          ih, smul_Qplus]
    exact hpow_smul (k : ℕ)
  have hstar3_g : Ideal.span {g₀ • d_σ} * (g₀ • M_σ) =
      Qplus (algebraMap F E b) ^ (k : ℕ) * Ideal.span {g₀ • a_σ} * (g₀ • M) := by
    have hsm := congrArg (g₀ • ·) hstar3
    have hsp : ∀ x : CoordRingY E r ((algebraMap F E b) ^ 2),
        g₀ • Ideal.span {x} = Ideal.span {g₀ • x} := by
      intro x; rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]; rfl
    rw [smul_ideal_eq_map_scaleEquivY', Ideal.map_mul, ← smul_ideal_eq_map_scaleEquivY',
      ← smul_ideal_eq_map_scaleEquivY', hsp] at hsm
    rw [smul_ideal_eq_map_scaleEquivY' g₀
      (Qplus (algebraMap F E b) ^ (k : ℕ) * Ideal.span {a_σ} * M),
      Ideal.map_mul, Ideal.map_mul, ← smul_ideal_eq_map_scaleEquivY',
      ← smul_ideal_eq_map_scaleEquivY', ← smul_ideal_eq_map_scaleEquivY', hg₀_Qpow, hsp] at hsm
    exact hsm
  have hQM_ne : Qplus (r := r) (algebraMap F E b) ^ (k : ℕ) * M ≠ ⊥ :=
    mul_ne_zero (pow_ne_zero _ (Qplus_ne_bot (algebraMap F E b))) hM0
  have hspan4 : Ideal.span {galHomY b σ q_g * p_g * d_σ * (g₀ • a_σ)} =
      Ideal.span {q_g * galHomY b σ p_g * (g₀ • d_σ) * a_σ} := by
    apply mul_right_cancel₀ hQM_ne
    calc Ideal.span {galHomY b σ q_g * p_g * d_σ * (g₀ • a_σ)} *
          (Qplus (algebraMap F E b) ^ (k : ℕ) * M)
        = Ideal.span {galHomY b σ q_g} * Ideal.span {d_σ} * Qplus (algebraMap F E b) ^ (k : ℕ) *
            Ideal.span {g₀ • a_σ} * (Ideal.span {q_g} * (I_E * (g₀ • M))) := by
          rw [hstar1, ← Ideal.span_singleton_mul_span_singleton,
            ← Ideal.span_singleton_mul_span_singleton,
            ← Ideal.span_singleton_mul_span_singleton]; ac_rfl
      _ = Ideal.span {q_g} * Ideal.span {d_σ} * (Ideal.span {galHomY b σ q_g} *
            (I_E * (g₀ • M_σ))) * Ideal.span {g₀ • d_σ} := by
          have h1 : Qplus (algebraMap F E b) ^ (k : ℕ) * Ideal.span {g₀ • a_σ} * (g₀ • M) =
              Ideal.span {g₀ • d_σ} * (g₀ • M_σ) := hstar3_g.symm
          calc Ideal.span {galHomY b σ q_g} * Ideal.span {d_σ} *
                Qplus (algebraMap F E b) ^ (k : ℕ) *
                Ideal.span {g₀ • a_σ} * (Ideal.span {q_g} * (I_E * (g₀ • M)))
              = Ideal.span {q_g} * Ideal.span {galHomY b σ q_g} * Ideal.span {d_σ} * I_E *
                  (Qplus (algebraMap F E b) ^ (k : ℕ) * Ideal.span {g₀ • a_σ} * (g₀ • M)) := by ac_rfl
            _ = Ideal.span {q_g} * Ideal.span {galHomY b σ q_g} * Ideal.span {d_σ} * I_E *
                  (Ideal.span {g₀ • d_σ} * (g₀ • M_σ)) := by rw [h1]
            _ = _ := by ac_rfl
      _ = Ideal.span {q_g} * Ideal.span {galHomY b σ p_g} * Ideal.span {g₀ • d_σ} *
            (Ideal.span {d_σ} * M_σ) := by
          rw [hstar2]; ac_rfl
      _ = Ideal.span {q_g * galHomY b σ p_g * (g₀ • d_σ) * a_σ} *
            (Qplus (algebraMap F E b) ^ (k : ℕ) * M) := by
          rw [hstar3, ← Ideal.span_singleton_mul_span_singleton,
            ← Ideal.span_singleton_mul_span_singleton,
            ← Ideal.span_singleton_mul_span_singleton]; ac_rfl
  obtain ⟨u₄, hu₄⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan4.symm
  set ε : E := lcInf (u₄ : CoordRingY E r ((algebraMap F E b) ^ 2))
  have hε_ne : ε ≠ 0 := lcInf_ne_zero u₄.ne_zero
  have hu₄_eq : (u₄ : CoordRingY E r ((algebraMap F E b) ^ 2)) = algebraMap E _ ε :=
    eq_algebraMap_lcInf_of_isUnit u₄.isUnit
  have hstar4 : galHomY b σ q_g * p_g * d_σ * (g₀ • a_σ) =
      algebraMap E _ ε * (q_g * galHomY b σ p_g * (g₀ • d_σ) * a_σ) := by
    rw [← hu₄, hu₄_eq]; ring
  -- Valuation 1: `lcInf` at `∞` gives `ε * (g₀.val ^ ((r + 1) / 2)) ^ k = 1`:
  let h_half : ℕ := (r + 1) / 2
  have hε_inf : ε * (g₀.val ^ h_half) ^ (k : ℕ) = 1 := by
    have hlc4 := congrArg lcInf hstar4
    rw [lcInf_mul _ (g₀ • a_σ), lcInf_mul _ d_σ, lcInf_mul (galHomY b σ q_g) p_g,
      lcInf_mul (algebraMap E _ ε) _, lcInf_mul _ a_σ, lcInf_mul _ (g₀ • d_σ),
      lcInf_mul q_g (galHomY b σ p_g),
      lcInf_algebraMap_K, lcInf_galHomY, lcInf_galHomY, hlc_pq,
      lcInf_smul_scaleGrp, lcInf_smul_scaleGrp, hw_da, pow_add] at hlc4
    have hcommon : σ (lcInf q_g) * lcInf q_g * lcInf d_σ * lcInf a_σ *
        (g₀.val ^ h_half) ^ weightY a_σ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        ((map_ne_zero (σ : E →+* E)).mpr hlc_q0) hlc_q0)
        (lcInf_ne_zero hd_σ0)) (lcInf_ne_zero ha_σ0))
        (pow_ne_zero _ (pow_ne_zero _ hg₀_ne0))
    apply mul_right_cancel₀ hcommon
    linear_combination -hlc4
  -- Valuation 2: `evPlus` at `(0, bE)` gives `ε * g₀.val ^ k = 1`:
  set n_d : ℕ := ordPlus (algebraMap F E b) d_σ
  set n_a : ℕ := ordPlus (algebraMap F E b) a_σ
  obtain ⟨d'_σ, hd'_ev, hd'_fac⟩ := exists_mul_pow_eq_root_pow_mul n_d hd_σ0 rfl
  obtain ⟨a'_σ, ha'_ev, ha'_fac⟩ := exists_mul_pow_eq_root_pow_mul n_a ha_σ0 rfl
  let Yp : CoordRingY E r ((algebraMap F E b) ^ 2) :=
    AdjoinRoot.of (polyY E r ((algebraMap F E b) ^ 2)) (X + C (algebraMap F E b))
  let x₀E : CoordRingY E r ((algebraMap F E b) ^ 2) :=
    AdjoinRoot.root (polyY E r ((algebraMap F E b) ^ 2))
  change Yp ^ m_pq * p_g = x₀E ^ m_pq * p'_g at hp'_fac
  change Yp ^ m_pq * q_g = x₀E ^ m_pq * q'_g at hq'_fac
  change Yp ^ n_d * d_σ = x₀E ^ n_d * d'_σ at hd'_fac
  change Yp ^ n_a * a_σ = x₀E ^ n_a * a'_σ at ha'_fac
  have hx₀E_ne : x₀E ≠ 0 := by
    intro h0
    have h1 := congrArg (Algebra.norm E[X]) h0
    rw [norm_root_coordRingY, Algebra.norm_zero] at h1
    exact hX2_ne h1
  have hgal_Yp : galHomY b σ Yp = Yp := by
    dsimp only [Yp]
    rw [galHomY_of, Polynomial.map_add, map_X, map_C]
    have hc : (σ : E →+* E) (algebraMap F E b) = algebraMap F E b := σ.commutes b
    rw [hc]
  have hσq_fac : Yp ^ m_pq * galHomY b σ q_g = x₀E ^ m_pq * galHomY b σ q'_g := by
    have hm := congrArg (galHomY b σ) hq'_fac
    rwa [RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, RingHom.map_pow,
      hgal_Yp, galHomY_root] at hm
  have hσp_fac : Yp ^ m_pq * galHomY b σ p_g = x₀E ^ m_pq * galHomY b σ p'_g := by
    have hm := congrArg (galHomY b σ) hp'_fac
    rwa [RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, RingHom.map_pow,
      hgal_Yp, galHomY_root] at hm
  have hsmul_fac : ∀ (n : ℕ) (z z' : CoordRingY E r ((algebraMap F E b) ^ 2)),
      Yp ^ n * z = x₀E ^ n * z' →
      Yp ^ n * (g₀ • z) = x₀E ^ n * (algebraMap E _ (g₀.val ^ n) * (g₀ • z')) := by
    intro n z z' hfac
    have hsm := congrArg (scaleYHom g₀.val (rou_pow g₀)) hfac
    have hYp_sm : scaleYHom g₀.val (rou_pow g₀) Yp = Yp := scaleYHom_of _ _ _
    have hx₀_sm : scaleYHom g₀.val (rou_pow g₀) x₀E = algebraMap E _ g₀.val * x₀E := by
      dsimp only [x₀E]
      rw [scaleYHom_root, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
        Polynomial.algebraMap_eq]
    simp only [map_mul, map_pow, hYp_sm, hx₀_sm, mul_pow] at hsm
    rw [← map_pow (algebraMap E _) g₀.val n] at hsm
    change Yp ^ n * (g₀ • z) = (algebraMap E _ (g₀.val ^ n) * x₀E ^ n) * (g₀ • z') at hsm
    rw [hsm]; ring
  have hga_fac := hsmul_fac n_a a_σ a'_σ ha'_fac
  have hgd_fac := hsmul_fac n_d d_σ d'_σ hd'_fac
  have hcleared : galHomY b σ q'_g * p'_g * d'_σ * (algebraMap E _ (g₀.val ^ n_a) * (g₀ • a'_σ)) =
      algebraMap E _ ε *
        (q'_g * galHomY b σ p'_g * (algebraMap E _ (g₀.val ^ n_d) * (g₀ • d'_σ)) * a'_σ) := by
    apply mul_left_cancel₀ (pow_ne_zero (m_pq + m_pq + n_d + n_a) hx₀E_ne)
    have hmul := congrArg (Yp ^ (m_pq + m_pq + n_d + n_a) * ·) hstar4
    have hlhs : Yp ^ (m_pq + m_pq + n_d + n_a) *
          (galHomY b σ q_g * p_g * d_σ * (g₀ • a_σ)) =
        x₀E ^ (m_pq + m_pq + n_d + n_a) *
          (galHomY b σ q'_g * p'_g * d'_σ * (algebraMap E _ (g₀.val ^ n_a) * (g₀ • a'_σ))) := by
      calc Yp ^ (m_pq + m_pq + n_d + n_a) * (galHomY b σ q_g * p_g * d_σ * (g₀ • a_σ))
          = (Yp ^ m_pq * galHomY b σ q_g) * (Yp ^ m_pq * p_g) *
              (Yp ^ n_d * d_σ) * (Yp ^ n_a * (g₀ • a_σ)) := by
            rw [pow_add, pow_add, pow_add]; ring
        _ = (x₀E ^ m_pq * galHomY b σ q'_g) * (x₀E ^ m_pq * p'_g) *
              (x₀E ^ n_d * d'_σ) * (x₀E ^ n_a * (algebraMap E _ (g₀.val ^ n_a) * (g₀ • a'_σ))) := by
            rw [hσq_fac, hp'_fac, hd'_fac, hga_fac]
        _ = _ := by rw [pow_add, pow_add, pow_add]; ring
    have hrhs : Yp ^ (m_pq + m_pq + n_d + n_a) *
          (algebraMap E _ ε * (q_g * galHomY b σ p_g * (g₀ • d_σ) * a_σ)) =
        x₀E ^ (m_pq + m_pq + n_d + n_a) *
          (algebraMap E _ ε *
            (q'_g * galHomY b σ p'_g * (algebraMap E _ (g₀.val ^ n_d) * (g₀ • d'_σ)) * a'_σ)) := by
      calc Yp ^ (m_pq + m_pq + n_d + n_a) *
            (algebraMap E _ ε * (q_g * galHomY b σ p_g * (g₀ • d_σ) * a_σ))
          = algebraMap E _ ε * ((Yp ^ m_pq * q_g) * (Yp ^ m_pq * galHomY b σ p_g) *
              (Yp ^ n_d * (g₀ • d_σ)) * (Yp ^ n_a * a_σ)) := by
            rw [pow_add, pow_add, pow_add]; ring
        _ = algebraMap E _ ε * ((x₀E ^ m_pq * q'_g) * (x₀E ^ m_pq * galHomY b σ p'_g) *
              (x₀E ^ n_d * (algebraMap E _ (g₀.val ^ n_d) * (g₀ • d'_σ))) * (x₀E ^ n_a * a'_σ)) := by
            rw [hq'_fac, hσp_fac, hgd_fac, ha'_fac]
        _ = _ := by rw [pow_add, pow_add, pow_add]; ring
    rwa [hlhs, hrhs] at hmul
  have hev_alg : ∀ x : E,
      evPlus (algebraMap F E b) (algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2)) x) = x := by
    intro x
    simp [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq, evPlus_of]
  have hε_plus : ε * g₀.val ^ (k : ℕ) = 1 := by
    have hev4 := congrArg (evPlus (algebraMap F E b)) hcleared
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul,
      RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul,
      hev_alg, hev_alg, hev_alg, evPlus_galHomY, evPlus_galHomY,
      evPlus_smul_scaleGrp, evPlus_smul_scaleGrp, hβ_eq, map_mul, hβ_fix σ,
      show n_d = (k : ℕ) + n_a from hord_da, pow_add] at hev4
    have hcommon2 : σ (evPlus (algebraMap F E b) q'_g) * evPlus (algebraMap F E b) q'_g * β *
        evPlus (algebraMap F E b) d'_σ * evPlus (algebraMap F E b) a'_σ *
        g₀.val ^ n_a ≠ 0 := by
      have hβ_ne : β ≠ 0 := fun h0 => hp'_ev (by rw [hβ_eq, h0, zero_mul])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        ((map_ne_zero (σ : E →+* E)).mpr hq'_ev) hq'_ev) hβ_ne) hd'_ev) ha'_ev)
        (pow_ne_zero _ hg₀_ne0)
    apply mul_right_cancel₀ hcommon2
    linear_combination -hev4
  -- Deduce `k = 0`:
  have hr3 : 3 ≤ r := by
    obtain ⟨m, hm⟩ := hodd.out
    have := hr.out.two_le
    omega
  have hh_eq : h_half = (r - 1) / 2 + 1 := by
    dsimp only [h_half]
    obtain ⟨m, hm⟩ := hodd.out
    omega
  have hpow_eq1 : (g₀.val ^ ((r - 1) / 2)) ^ (k : ℕ) = 1 := by
    have hcmp : ε * (g₀.val ^ h_half) ^ (k : ℕ) = ε * g₀.val ^ (k : ℕ) :=
      hε_inf.trans hε_plus.symm
    have hcmp' := mul_left_cancel₀ hε_ne hcmp
    rw [hh_eq, pow_add, pow_one, mul_pow] at hcmp'
    exact mul_right_cancel₀ (pow_ne_zero _ hg₀_ne0) (hcmp'.trans (one_mul _).symm)
  have hcop_half : ((r - 1) / 2).Coprime r := by
    refine Nat.Coprime.symm (hr.out.coprime_iff_not_dvd.mpr fun hdvd => ?_)
    have hpos : 0 < (r - 1) / 2 := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hk_dvd : r ∣ (k : ℕ) :=
    ((hg₀_prim.pow_of_coprime _ hcop_half).pow_eq_one_iff_dvd (k : ℕ)).mp hpow_eq1
  have hk0 : (k : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hk_dvd k.isLt
  rw [hk0, pow_zero, one_mul] at hstar3
  -- Normalize `a_σ` so `lcInf u = lcInf d_σ`:
  let u_norm : (CoordRingY E r ((algebraMap F E b) ^ 2))ˣ :=
    Units.map (algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2))).toMonoidHom
      (Units.mk0 (lcInf d_σ * (lcInf a_σ)⁻¹)
        (mul_ne_zero (lcInf_ne_zero hd_σ0) (inv_ne_zero (lcInf_ne_zero ha_σ0))))
  refine ⟨(u_norm : _) * a_σ, d_σ, mul_ne_zero u_norm.ne_zero ha_σ0, hd_σ0, ?_, ?_⟩
  · change lcInf (algebraMap E (CoordRingY E r ((algebraMap F E b) ^ 2))
        (lcInf d_σ * (lcInf a_σ)⁻¹) * a_σ) = lcInf d_σ
    rw [lcInf_mul, lcInf_algebraMap_K, mul_assoc, inv_mul_cancel₀ (lcInf_ne_zero ha_σ0), mul_one]
  · rw [hstar3]
    congr 1
    rw [Ideal.span_singleton_eq_span_singleton]
    exact ⟨u_norm, mul_comm a_σ (u_norm : _)⟩

/-- **Descent kernel over a field `F` in the split case `A = b ^ 2`.** If `D ∈ J(F, r, b ^ 2)` has
`J.descent D = 0` and becomes `r`-divisible over some finite Galois extension `E / F`, then
`D ∈ J.lam ζ hζ (J(F, r, b ^ 2))`. -/
private theorem descent_injective_split_of_divisible {b : F} [hsmF : IsSmooth F r (b ^ 2)]
    {ζ : F} (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1)
    {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (D : J F r (b ^ 2)) (hD : J.descent D = 0)
    (hdivE : ∃ Q₀ : J E r ((algebraMap F E b) ^ 2),
      JmapEq (algebraMap F E) (b ^ 2) ((algebraMap F E b) ^ 2) (map_pow _ b 2) D = r • Q₀) :
    ∃ D₁ : J F r (b ^ 2), D = J.lam ζ hζ D₁ := by
  classical
  let bE : E := algebraMap F E b
  have hbE_pow : algebraMap F E (b ^ 2) = bE ^ 2 := map_pow (algebraMap F E) b 2
  haveI hsmE : IsSmooth E r (bE ^ 2) := hbE_pow ▸ isSmooth_map (r := r) (algebraMap F E) (A := b ^ 2)
  have hζ_prim : IsPrimitiveRoot ζ r :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζ hζ1)
  let ζE : E := algebraMap F E ζ
  have hζE_prim : IsPrimitiveRoot ζE r := hζ_prim.map_of_injective (algebraMap F E).injective
  have hζE : ζE ^ r = 1 := hζE_prim.pow_eq_one
  -- 1. Unpack `D = [I₀]` prime to `(x)` and evaluate `J.descent D = 0` at `(0, b)`:
  obtain ⟨I₀, hI₀_cop, rfl⟩ := exists_mk0_eq_and_primeToX D
  have hI₀_ne : (I₀ : Ideal (CoordRing F r (b ^ 2))) ≠ ⊥ :=
    mem_nonZeroDivisors_iff_ne_zero.mp I₀.property
  rw [J.descent_mk0 I₀ hI₀_cop] at hD
  unfold deltaClass at hD
  obtain ⟨v_desc, hv_desc⟩ := (unitClass_eq_zero_iff r (isUnit_delta hI₀_cop).unit).mp hD
  have hv_val : (v_desc : DescentAlg F (b ^ 2)) ^ r = delta (I₀ : Ideal (CoordRing F r (b ^ 2))) :=
    congrArg Units.val hv_desc
  set c₀ : F := evalAlgPlus b (v_desc : DescentAlg F (b ^ 2))
  have hc₀_ne : c₀ ≠ 0 := (v_desc.isUnit.map (evalAlgPlus b)).ne_zero
  have hdesc_eval : (descentPoly (I₀ : Ideal (CoordRing F r (b ^ 2)))).eval b = c₀ ^ r := by
    have hev := congrArg (evalAlgPlus b) hv_val
    unfold delta at hev
    rw [map_pow, evalAlgPlus_toL] at hev
    exact hev.symm
  -- 2. Pass to `I_Y` in `CoordRingY F r (b ^ 2)` and `I_E` in `CoordRingY E r (bE ^ 2)`:
  let I_Y : Ideal (CoordRingY F r (b ^ 2)) :=
    I₀.val.map (swap (K := F) (ℓ := r) (A := b ^ 2)).toRingHom
  have hI_Y0 : I_Y ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr hI₀_ne
  have hgen_ne : Submodule.IsPrincipal.generator (normIdealY I₀.val) ≠ 0 := by
    intro h0
    have hbot : normIdealY I₀.val = ⊥ := by
      rw [← Ideal.span_singleton_generator (normIdealY I₀.val), h0, Ideal.span_singleton_eq_bot]
    exact normIdealY_ne_bot hI₀_ne hbot
  have hdesc_monic : (descentPoly I₀.val).Monic := monicPart_monic hgen_ne
  have hrel_IY : Ideal.relNorm F[X] I_Y = Ideal.span {descentPoly I₀.val} := by
    have h1 : normIdealY I₀.val = Ideal.relNorm F[X] I_Y := rfl
    rw [← h1]
    conv_lhs => rw [← Ideal.span_singleton_generator (normIdealY I₀.val)]
    rw [Ideal.span_singleton_eq_span_singleton]
    have hlc_ne : (Submodule.IsPrincipal.generator (normIdealY I₀.val)).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr hgen_ne
    refine ⟨(Units.map C.toMonoidHom (Units.mk0 _ hlc_ne))⁻¹, ?_⟩
    change Submodule.IsPrincipal.generator (normIdealY I₀.val) *
        C (Submodule.IsPrincipal.generator (normIdealY I₀.val)).leadingCoeff⁻¹ =
      C (Submodule.IsPrincipal.generator (normIdealY I₀.val)).leadingCoeff⁻¹ *
        Submodule.IsPrincipal.generator (normIdealY I₀.val)
    exact mul_comm _ _
  let I_E : Ideal (CoordRingY E r (bE ^ 2)) := I_Y.map (baseHomY b)
  have hI_E0 : I_E ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (baseHomY_injective b)).not.mpr hI_Y0
  let q_desc : E[X] := (descentPoly I₀.val).map (algebraMap F E)
  have hq_desc_monic : q_desc.Monic := hdesc_monic.map (algebraMap F E)
  have hq_desc_ne : q_desc ≠ 0 := hq_desc_monic.ne_zero
  have hrel_IE : Ideal.relNorm E[X] I_E = Ideal.span {q_desc} := by
    rw [relNorm_map_homY (algebraMap F E) hbE_pow (baseHomY b) (baseHomY_of b) (baseHomY_root b)
      hI_Y0, hrel_IY, Ideal.map_span, Set.image_singleton, coe_mapRingHom]
  have hq_desc_eval : q_desc.eval bE = (algebraMap F E c₀) ^ r := by
    dsimp only [q_desc, bE]
    rw [eval_map, eval₂_hom, hdesc_eval, map_pow]
  have hq_desc_eval_ne : q_desc.eval bE ≠ 0 := by
    rw [hq_desc_eval]
    exact pow_ne_zero r ((map_ne_zero (algebraMap F E)).mpr hc₀_ne)
  -- 3. Convert `r • Q₀` into `J.lam ζE hζE Q` over `E` and unpack `[I_E] = [M] * [g₀ • M]⁻¹`:
  obtain ⟨Q₀, hDQ₀⟩ := hdivE
  obtain ⟨Q, hQ_lam⟩ := exists_eq_lam_nsmul hζE_prim Q₀
  rw [hQ_lam] at hDQ₀
  obtain ⟨M_X, hM_X⟩ := ClassGroup.mk0_surjective (Additive.toMul Q)
  have hQ_eq : Q = Additive.ofMul (ClassGroup.mk0 M_X) := by rw [hM_X]; rfl
  rw [hQ_eq] at hDQ₀
  let g₀ : ScaleGrp E r := ScaleGrp.mk hζE_prim.inv.toRootsOfUnity
  have hg₀_val : g₀.val = ζE⁻¹ := hζE_prim.inv.val_toRootsOfUnity_coe
  have hg₀_prim : IsPrimitiveRoot g₀.val r := hg₀_val ▸ hζE_prim.inv
  have hg₀_fix : ∀ σ : E ≃ₐ[F] E, σ g₀.val = g₀.val := by
    intro σ
    rw [hg₀_val, map_inv₀]
    exact congrArg Inv.inv (σ.commutes ζ)
  let M : Ideal (CoordRingY E r (bE ^ 2)) :=
    M_X.val.map (swap (K := E) (ℓ := r) (A := bE ^ 2)).toRingHom
  have hM0 : M ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp M_X.property)
  have hg₀M0 : g₀ • M ≠ ⊥ := by
    rw [smul_ideal_eq_map_scaleEquivY']
    exact (Ideal.map_eq_bot_iff_of_injective (scaleEquivY g₀.val (rou_pow g₀)).injective).not.mpr hM0
  have hcl_E : ClassGroup.mk0 ⟨I_E * (g₀ • M),
        mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hI_E0 hg₀M0)⟩ =
      ClassGroup.mk0 ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr hM0⟩ := by
    have hsw : ClassGroup.mulEquiv (swap (K := E) (ℓ := r) (A := bE ^ 2))
        (Additive.toMul (JmapEq (algebraMap F E) (b ^ 2) (bE ^ 2) hbE_pow
          (Additive.ofMul (ClassGroup.mk0 I₀)))) =
      ClassGroup.mulEquiv (swap (K := E) (ℓ := r) (A := bE ^ 2))
        (Additive.toMul (J.lam ζE hζE (Additive.ofMul (ClassGroup.mk0 M_X)))) :=
      congrArg (fun x => ClassGroup.mulEquiv (swap (K := E) (ℓ := r) (A := bE ^ 2))
        (Additive.toMul x)) hDQ₀
    rw [classGroup_swap_jmapEq (algebraMap F E) hbE_pow (baseHomY b) (baseHomY_of b)
      (baseHomY_root b) (baseHomY_injective b) I₀,
      classGroup_swap_lam hζE hg₀_val M_X] at hsw
    have hmul := congrArg (· * ClassGroup.mk0 ⟨g₀ • M, mem_nonZeroDivisors_iff_ne_zero.mpr hg₀M0⟩) hsw
    rw [inv_mul_cancel_right] at hmul
    rw [← hmul, ← map_mul]
    rfl
  obtain ⟨q_g, p_raw, hq_g0, hp_raw0, hstar1_raw⟩ := ClassGroup.mk0_eq_mk0_iff.mp hcl_E
  simp only at hstar1_raw
  -- Rescale `p_raw` to `p_g` with `lcInf p_g = lcInf q_g`:
  have hlc_q0 : lcInf q_g ≠ 0 := lcInf_ne_zero hq_g0
  have hlc_pr0 : lcInf p_raw ≠ 0 := lcInf_ne_zero hp_raw0
  let u_pq : (CoordRingY E r (bE ^ 2))ˣ :=
    Units.map (algebraMap E (CoordRingY E r (bE ^ 2))).toMonoidHom
      (Units.mk0 (lcInf q_g * (lcInf p_raw)⁻¹) (mul_ne_zero hlc_q0 (inv_ne_zero hlc_pr0)))
  let p_g : CoordRingY E r (bE ^ 2) := (u_pq : _) * p_raw
  have hp_g0 : p_g ≠ 0 := mul_ne_zero u_pq.ne_zero hp_raw0
  have hp_span : Ideal.span {p_g} = Ideal.span {p_raw} := by
    rw [Ideal.span_singleton_eq_span_singleton]
    refine ⟨u_pq⁻¹, ?_⟩
    calc (u_pq : _) * p_raw * ↑u_pq⁻¹ = p_raw * ((u_pq : _) * ↑u_pq⁻¹) := by ring
      _ = p_raw := by simp
  have hstar1 : Ideal.span {q_g} * (I_E * (g₀ • M)) = Ideal.span {p_g} * M := by
    rwa [hp_span]
  have hlc_pq : lcInf p_g = lcInf q_g := by
    change lcInf (algebraMap E (CoordRingY E r (bE ^ 2)) (lcInf q_g * (lcInf p_raw)⁻¹) * p_raw) =
      lcInf q_g
    rw [lcInf_mul, lcInf_algebraMap_K, mul_assoc, inv_mul_cancel₀ hlc_pr0, mul_one]
  -- 4. Compare norms to `E[X]` and deduce `Algebra.norm E[X] p_g = Algebra.norm E[X] q_g * q_desc`:
  have hNM0 : Ideal.relNorm E[X] M ≠ ⊥ := Ideal.relNorm_eq_bot_iff.not.mpr hM0
  have hrel1 : Ideal.relNorm E[X] (Ideal.span {q_g}) * Ideal.relNorm E[X] I_E =
      Ideal.relNorm E[X] (Ideal.span {p_g}) := by
    apply mul_right_cancel₀ hNM0
    have hr1 := congrArg (Ideal.relNorm E[X]) hstar1
    rwa [map_mul, map_mul, map_mul, relNorm_smul_scaleGrp', ← mul_assoc] at hr1
  rw [Ideal.relNorm_singleton, Ideal.relNorm_singleton, hrel_IE,
    Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_span_singleton] at hrel1
  obtain ⟨u_pol, hu_pol⟩ := hrel1
  rw [Algebra.intNorm_eq_norm] at hu_pol
  obtain ⟨c_pol, hc_pol, hc_pol_eq⟩ := Polynomial.isUnit_iff.mp u_pol.isUnit
  have hnorm_pq_c : Algebra.norm E[X] p_g = Algebra.norm E[X] q_g * q_desc * C c_pol := by
    rw [← hu_pol, ← hc_pol_eq]
  have hlc_norm := congrArg Polynomial.leadingCoeff hnorm_pq_c
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hq_desc_monic.leadingCoeff, mul_one,
    leadingCoeff_norm_eq_lcInf_pow hζE_prim p_g,
    leadingCoeff_norm_eq_lcInf_pow hζE_prim q_g, hlc_pq] at hlc_norm
  have hc_pol1 : c_pol = 1 :=
    mul_left_cancel₀ (pow_ne_zero r hlc_q0) (hlc_norm.symm.trans (mul_one _).symm)
  have hnorm_pq : Algebra.norm E[X] p_g = Algebra.norm E[X] q_g * q_desc := by
    rw [hnorm_pq_c, hc_pol1, C_1, mul_one]
  -- 5. Evaluate at `(0, bE)` after factoring out `ordPlus bE`:
  have hord_pq : ordPlus bE p_g = ordPlus bE q_g := by
    rw [ordPlus, ordPlus, hnorm_pq,
      rootMultiplicity_mul (mul_ne_zero (norm_coordRingY_ne_zero' hq_g0) hq_desc_ne),
      rootMultiplicity_eq_zero hq_desc_eval_ne, add_zero]
  set m_pq : ℕ := ordPlus bE q_g
  obtain ⟨p'_g, hp'_ev, hp'_fac⟩ := exists_mul_pow_eq_root_pow_mul m_pq hp_g0 hord_pq
  obtain ⟨q'_g, hq'_ev, hq'_fac⟩ := exists_mul_pow_eq_root_pow_mul m_pq hq_g0 rfl
  have hX2_ne : (X ^ 2 - C (bE ^ 2) : E[X]) ≠ 0 := by
    have : (X ^ 2 - C (bE ^ 2) : E[X]) = (X - C bE) * (X + C bE) := by rw [C_pow]; ring
    rw [this]
    exact mul_ne_zero (X_sub_C_ne_zero bE) (X_add_C_ne_zero bE)
  have hnorm_p'q' : Algebra.norm E[X] p'_g = Algebra.norm E[X] q'_g * q_desc := by
    apply mul_left_cancel₀ (pow_ne_zero m_pq hX2_ne)
    have hnp := congrArg (Algebra.norm E[X]) hp'_fac
    have hnq := congrArg (Algebra.norm E[X]) hq'_fac
    have hroot_n : Algebra.norm E[X] (AdjoinRoot.root (polyY E r (bE ^ 2))) =
        X ^ 2 - C (bE ^ 2) := norm_root_coordRingY (r := r) (bE ^ 2)
    have hof_n : Algebra.norm E[X] (AdjoinRoot.of (polyY E r (bE ^ 2)) (X + C bE)) =
        (X + C bE) ^ r := by
      rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap, finrank_coordRingY hr.out.ne_zero]
    simp only [map_mul, map_pow] at hnp hnq
    rw [hroot_n, hof_n] at hnp hnq
    calc (X ^ 2 - C (bE ^ 2)) ^ m_pq * Algebra.norm E[X] p'_g
        = ((X + C bE) ^ r) ^ m_pq * Algebra.norm E[X] p_g := hnp.symm
      _ = (((X + C bE) ^ r) ^ m_pq * Algebra.norm E[X] q_g) * q_desc := by
          rw [hnorm_pq, mul_assoc]
      _ = (X ^ 2 - C (bE ^ 2)) ^ m_pq * (Algebra.norm E[X] q'_g * q_desc) := by
          rw [hnq, mul_assoc]
  set β : E := evPlus bE p'_g / evPlus bE q'_g
  have hβ_eq : evPlus bE p'_g = β * evPlus bE q'_g := (div_mul_cancel₀ _ hq'_ev).symm
  have hβ_pow : β ^ r = (algebraMap F E c₀) ^ r := by
    have hev := congrArg (Polynomial.eval bE) hnorm_p'q'
    rw [eval_mul, eval_norm_eq_evPlus_pow, eval_norm_eq_evPlus_pow, hq_desc_eval, hβ_eq,
      mul_pow, mul_comm (evPlus bE q'_g ^ r)] at hev
    exact mul_right_cancel₀ (pow_ne_zero r hq'_ev) hev
  have hβ_fix : ∀ σ : E ≃ₐ[F] E, σ β = β := by
    have hc₀E_ne : algebraMap F E c₀ ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hc₀_ne
    set μ : E := β / algebraMap F E c₀
    have hμ_pow : μ ^ r = 1 := by
      rw [div_pow, hβ_pow, div_self (pow_ne_zero r hc₀E_ne)]
    have hμ_ne : μ ≠ 0 := fun h0 => by
      rw [h0, zero_pow hr.out.ne_zero] at hμ_pow; exact zero_ne_one hμ_pow
    let u_μ : Eˣ := Units.mk0 μ hμ_ne
    have hu_μ : u_μ ∈ rootsOfUnity r E :=
      (mem_rootsOfUnity r u_μ).mpr (Units.ext (by simp [u_μ, hμ_pow]))
    obtain ⟨_, hbij⟩ := card_scaleGrp_prime hζE_prim
    obtain ⟨i, hi_eq⟩ := hbij.2 (ScaleGrp.mk ⟨u_μ, hu_μ⟩)
    have hval_pow : ∀ n : ℕ, (ScaleGrp.mk hζE_prim.toRootsOfUnity ^ n).val = ζE ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ScaleGrp.val_mul, ih, ScaleGrp.val_mk,
          hζE_prim.val_toRootsOfUnity_coe, pow_succ]
    have hμ_ζ : μ = ζE ^ (i : ℕ) := by
      have hv := congrArg ScaleGrp.val hi_eq.symm
      simpa [u_μ, hval_pow] using hv
    have hβ_F : β = algebraMap F E (ζ ^ (i : ℕ) * c₀) := by
      calc β = μ * algebraMap F E c₀ := (div_mul_cancel₀ _ hc₀E_ne).symm
        _ = ζE ^ (i : ℕ) * algebraMap F E c₀ := by rw [hμ_ζ]
        _ = algebraMap F E (ζ ^ (i : ℕ) * c₀) := by rw [map_mul, map_pow]
    intro σ
    rw [hβ_F]
    exact σ.commutes _
  -- 6. Show `[M.map (galHomY b σ)] = [M]` for every `σ ∈ Gal(E/F)` (`k_σ = 0`):
  have hIE_inv : ∀ σ : E ≃ₐ[F] E, I_E.map (galHomY b σ) = I_E := by
    intro σ
    dsimp only [I_E]
    rw [Ideal.map_map, galHomY_comp_baseHomY]
  have hclass_gal_eq : ∀ σ : E ≃ₐ[F] E, ∃ u v : CoordRingY E r (bE ^ 2),
      u ≠ 0 ∧ v ≠ 0 ∧ lcInf u = lcInf v ∧
      Ideal.span {v} * M.map (galHomY b σ) = Ideal.span {u} * M :=
    fun σ => exists_gal_witness_split hζ_prim hζE_prim hg₀_prim hg₀_fix hI_E0 hM0 hg₀M0 hNM0
      hIE_inv hq_g0 hp_g0 hlc_q0 hlc_pq hstar1 m_pq hp'_ev hq'_ev hp'_fac hq'_fac hX2_ne hβ_eq
      hβ_fix σ
  -- 7. Apply Noether's Hilbert 90 (`exists_gal_coboundary_coordRingY`) and Artin's ideal descent:
  choose u_σ v_σ hu_σ0 hv_σ0 hlc_uv huv_eq using hclass_gal_eq
  let S := CoordRingY E r (bE ^ 2)
  let L := FractionRing S
  have hinjSL : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  let unitSL : ∀ {x : S}, x ≠ 0 → Lˣ := fun {x} hx =>
    Units.mk0 (algebraMap S L x) (fun h => hx (hinjSL (h.trans (map_zero _).symm)))
  let f_coc : (E ≃ₐ[F] E) → Lˣ := fun σ => unitSL (hu_σ0 σ) * (unitSL (hv_σ0 σ))⁻¹
  have hf_coc : ∀ σ τ : E ≃ₐ[F] E, f_coc (σ * τ) =
      Units.map (IsFractionRing.ringEquivOfRingEquiv (galEquivY (r := r) b σ)).toRingHom.toMonoidHom
        (f_coc τ) * f_coc σ := by
    intro σ τ
    have hτ_map := congrArg (Ideal.map (galHomY b σ)) (huv_eq τ)
    rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, Ideal.map_map, galHomY_mul] at hτ_map
    have hcomb : Ideal.span {v_σ (σ * τ) * (galHomY b σ (u_σ τ) * u_σ σ)} =
        Ideal.span {(v_σ σ * galHomY b σ (v_σ τ)) * u_σ (σ * τ)} := by
      apply mul_right_cancel₀ hM0
      calc Ideal.span {v_σ (σ * τ) * (galHomY b σ (u_σ τ) * u_σ σ)} * M
          = Ideal.span {v_σ (σ * τ)} * Ideal.span {galHomY b σ (u_σ τ)} *
              (Ideal.span {u_σ σ} * M) := by
            rw [← Ideal.span_singleton_mul_span_singleton,
              ← Ideal.span_singleton_mul_span_singleton]; ac_rfl
        _ = Ideal.span {v_σ (σ * τ)} * Ideal.span {v_σ σ} *
              (Ideal.span {galHomY b σ (u_σ τ)} * M.map (galHomY b σ)) := by
            rw [← huv_eq σ]; ac_rfl
        _ = Ideal.span {v_σ σ} * Ideal.span {galHomY b σ (v_σ τ)} *
              (Ideal.span {v_σ (σ * τ)} * M.map (galHomY b (σ * τ))) := by
            rw [← hτ_map]; ac_rfl
        _ = Ideal.span {(v_σ σ * galHomY b σ (v_σ τ)) * u_σ (σ * τ)} * M := by
            rw [huv_eq (σ * τ), ← Ideal.span_singleton_mul_span_singleton,
              ← Ideal.span_singleton_mul_span_singleton]; ac_rfl
    obtain ⟨w_u, hw_u⟩ := Ideal.span_singleton_eq_span_singleton.mp hcomb.symm
    have hw_eq := eq_algebraMap_lcInf_of_isUnit w_u.isUnit
    have hprod_c : (v_σ σ * galHomY b σ (v_σ τ)) * u_σ (σ * τ) *
        algebraMap E _ (lcInf (w_u : S)) =
        v_σ (σ * τ) * (galHomY b σ (u_σ τ) * u_σ σ) := by
      rw [← hw_eq]; exact hw_u
    have hlc_c := congrArg lcInf hprod_c
    rw [lcInf_mul, lcInf_mul, lcInf_mul, lcInf_mul, lcInf_mul, lcInf_algebraMap_K,
      lcInf_galHomY, lcInf_galHomY, hlc_uv σ, hlc_uv τ, hlc_uv (σ * τ)] at hlc_c
    have hprod_lc0 : lcInf (v_σ σ) * σ (lcInf (v_σ τ)) * lcInf (v_σ (σ * τ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (lcInf_ne_zero (hv_σ0 σ))
        ((map_ne_zero (σ : E →+* E)).mpr (lcInf_ne_zero (hv_σ0 τ))))
        (lcInf_ne_zero (hv_σ0 (σ * τ)))
    have hc1 : lcInf (w_u : S) = 1 := by
      apply mul_left_cancel₀ hprod_lc0
      linear_combination hlc_c
    rw [hc1, map_one, mul_one] at hprod_c
    apply Units.ext
    have hφ_alg : ∀ x : S,
        ((IsFractionRing.ringEquivOfRingEquiv (galEquivY (r := r) b σ)).toRingHom.toMonoidHom :
          L →* L) (algebraMap S L x) = algebraMap S L (galHomY b σ x) :=
      fun x => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ x
    simp only [f_coc, unitSL, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.coe_map, Units.val_mk0, hφ_alg]
    have hv_ne1 : algebraMap S L (v_σ (σ * τ)) ≠ 0 :=
      fun h => hv_σ0 (σ * τ) (hinjSL (h.trans (map_zero _).symm))
    have hv_ne2 : algebraMap S L (v_σ σ) ≠ 0 :=
      fun h => hv_σ0 σ (hinjSL (h.trans (map_zero _).symm))
    have hv_ne3 : algebraMap S L (galHomY b σ (v_σ τ)) ≠ 0 :=
      fun h => ((map_ne_zero_iff (galEquivY b σ) (galEquivY b σ).injective).mpr (hv_σ0 τ))
        (hinjSL (h.trans (map_zero _).symm))
    have hmapL := congrArg (algebraMap S L) hprod_c
    simp only [map_mul] at hmapL
    rw [mul_inv_eq_iff_eq_mul₀ hv_ne1]
    apply mul_right_cancel₀ (mul_ne_zero hv_ne2 hv_ne3)
    exact (calc (algebraMap S L (galHomY b σ (u_σ τ)) * (algebraMap S L (galHomY b σ (v_σ τ)))⁻¹ *
            (algebraMap S L (u_σ σ) * (algebraMap S L (v_σ σ))⁻¹) *
            algebraMap S L (v_σ (σ * τ))) *
          (algebraMap S L (v_σ σ) * algebraMap S L (galHomY b σ (v_σ τ)))
        = (algebraMap S L (galHomY b σ (u_σ τ)) *
            ((algebraMap S L (galHomY b σ (v_σ τ)))⁻¹ * algebraMap S L (galHomY b σ (v_σ τ)))) *
          (algebraMap S L (u_σ σ) * ((algebraMap S L (v_σ σ))⁻¹ * algebraMap S L (v_σ σ))) *
          algebraMap S L (v_σ (σ * τ)) := by ring
      _ = algebraMap S L (v_σ (σ * τ)) *
          (algebraMap S L (galHomY b σ (u_σ τ)) * algebraMap S L (u_σ σ)) := by
          rw [inv_mul_cancel₀ hv_ne3, inv_mul_cancel₀ hv_ne2]; ring
      _ = algebraMap S L (u_σ (σ * τ)) *
          (algebraMap S L (v_σ σ) * algebraMap S L (galHomY b σ (v_σ τ))) := by
          rw [← hmapL]; ring).symm
  obtain ⟨z₂, hz₂0, hz₂_coc⟩ := exists_gal_coboundary_coordRingY b f_coc hf_coc
  have hz₂_rel : ∀ σ : E ≃ₐ[F] E, v_σ σ * z₂ = u_σ σ * galHomY b σ z₂ := by
    intro σ
    have hc := hz₂_coc σ
    simp only [f_coc, unitSL, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0] at hc
    have hv_ne : algebraMap S L (v_σ σ) ≠ 0 :=
      fun h => hv_σ0 σ (hinjSL (h.trans (map_zero _).symm))
    have hm := congrArg (algebraMap S L (v_σ σ) * ·) hc
    have hrw : algebraMap S L (v_σ σ) *
        (algebraMap S L (u_σ σ) * (algebraMap S L (v_σ σ))⁻¹ * algebraMap S L (galHomY b σ z₂)) =
        algebraMap S L (u_σ σ) * algebraMap S L (galHomY b σ z₂) := by
      calc algebraMap S L (v_σ σ) *
            (algebraMap S L (u_σ σ) * (algebraMap S L (v_σ σ))⁻¹ * algebraMap S L (galHomY b σ z₂))
          = algebraMap S L (u_σ σ) * (algebraMap S L (v_σ σ) * (algebraMap S L (v_σ σ))⁻¹) *
              algebraMap S L (galHomY b σ z₂) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hv_ne, mul_one]
    rw [hrw, ← map_mul, ← map_mul] at hm
    exact hinjSL hm
  let M' : Ideal (CoordRingY E r (bE ^ 2)) := Ideal.span {z₂} * M
  have hM'0 : M' ≠ ⊥ := mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hz₂0) hM0
  have hM'_inv : ∀ σ : E ≃ₐ[F] E, M'.map (galHomY b σ) = M' := by
    intro σ
    apply mul_left_cancel₀ (Ideal.span_singleton_eq_bot.not.mpr (hv_σ0 σ))
    calc Ideal.span {v_σ σ} * M'.map (galHomY b σ)
        = Ideal.span {galHomY b σ z₂} * (Ideal.span {v_σ σ} * M.map (galHomY b σ)) := by
          dsimp only [M']
          rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, mul_left_comm]
      _ = Ideal.span {u_σ σ * galHomY b σ z₂} * M := by
          rw [huv_eq σ, ← mul_assoc, Ideal.span_singleton_mul_span_singleton,
            mul_comm (galHomY b σ z₂)]
      _ = Ideal.span {v_σ σ} * M' := by
          rw [← hz₂_rel σ, ← Ideal.span_singleton_mul_span_singleton]
          dsimp only [M']
          rw [mul_assoc]
  let M₀ : Ideal (CoordRingY F r (b ^ 2)) := M'.comap (baseHomY b)
  have hM₀_map : M₀.map (baseHomY b) = M' := ideal_eq_map_comap_of_gal_inv hM'_inv
  have hM₀0 : M₀ ≠ ⊥ := fun h => hM'0 (by rw [← hM₀_map, h, Ideal.map_bot])
  let g₀F : ScaleGrp F r := ScaleGrp.mk hζ_prim.inv.toRootsOfUnity
  have hg₀F_val : g₀F.val = ζ⁻¹ := hζ_prim.inv.val_toRootsOfUnity_coe
  have hbase_smul : (g₀F • M₀).map (baseHomY b) = g₀ • M' := by
    rw [← hM₀_map, Ideal.pointwise_smul_def, Ideal.pointwise_smul_def, Ideal.map_map, Ideal.map_map]
    congr 1
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun q => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply]
      change baseHomY b (scaleYHom g₀F.val (rou_pow g₀F) (AdjoinRoot.of _ q)) =
        scaleYHom g₀.val (rou_pow g₀) (baseHomY b (AdjoinRoot.of _ q))
      rw [scaleYHom_of, baseHomY_of, scaleYHom_of]
    · change baseHomY b (scaleYHom g₀F.val (rou_pow g₀F) (AdjoinRoot.root _)) =
        scaleYHom g₀.val (rou_pow g₀) (baseHomY b (AdjoinRoot.root _))
      rw [scaleYHom_root, RingHom.map_mul, baseHomY_of, Polynomial.map_C, baseHomY_root,
        scaleYHom_root, hg₀F_val, hg₀_val, map_inv₀]
  have hg₀FM₀0 : g₀F • M₀ ≠ ⊥ := by
    rw [smul_ideal_eq_map_scaleEquivY']
    exact (Ideal.map_eq_bot_iff_of_injective
      (scaleEquivY g₀F.val (rou_pow g₀F)).injective).not.mpr hM₀0
  have hg₀M'0 : g₀ • M' ≠ ⊥ := by
    rw [smul_ideal_eq_map_scaleEquivY']
    exact (Ideal.map_eq_bot_iff_of_injective (scaleEquivY g₀.val (rou_pow g₀)).injective).not.mpr hM'0
  have hcl_E' : ClassGroup.mk0 ⟨I_E * (g₀ • M'),
        mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hI_E0 hg₀M'0)⟩ =
      ClassGroup.mk0 ⟨M', mem_nonZeroDivisors_iff_ne_zero.mpr hM'0⟩ := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    have hg₀z₂0 : g₀ • z₂ ≠ 0 := by
      intro h0
      have := congrArg (g₀⁻¹ • ·) h0
      rw [inv_smul_smul, smul_zero] at this
      exact hz₂0 this
    refine ⟨q_g * z₂, p_g * (g₀ • z₂), mul_ne_zero hq_g0 hz₂0, mul_ne_zero hp_g0 hg₀z₂0, ?_⟩
    simp only
    have hg₀M'_eq : g₀ • M' = Ideal.span {g₀ • z₂} * (g₀ • M) := by
      dsimp only [M']
      rw [smul_ideal_eq_map_scaleEquivY', Ideal.map_mul, ← smul_ideal_eq_map_scaleEquivY',
        ← smul_ideal_eq_map_scaleEquivY', Ideal.pointwise_smul_def, Ideal.map_span,
        Set.image_singleton]
      rfl
    calc Ideal.span {q_g * z₂} * (I_E * (g₀ • M'))
        = Ideal.span {g₀ • z₂} * Ideal.span {z₂} * (Ideal.span {q_g} * (I_E * (g₀ • M))) := by
          rw [hg₀M'_eq, ← Ideal.span_singleton_mul_span_singleton q_g z₂]; ac_rfl
      _ = Ideal.span {p_g * (g₀ • z₂)} * M' := by
          rw [hstar1, ← Ideal.span_singleton_mul_span_singleton p_g (g₀ • z₂)]
          dsimp only [M']
          rw [mul_assoc, mul_left_comm (Ideal.span {z₂}), ← mul_assoc,
            mul_comm (Ideal.span {g₀ • z₂}) (Ideal.span {p_g})]
  have hcl_F : ClassGroup.mk0 ⟨I_Y * (g₀F • M₀),
        mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hI_Y0 hg₀FM₀0)⟩ =
      ClassGroup.mk0 ⟨M₀, mem_nonZeroDivisors_iff_ne_zero.mpr hM₀0⟩ := by
    apply classGroup_baseHomY_injective (E := E)
    have hmap_prod : ((I_Y * (g₀F • M₀)).map (baseHomY b)) = I_E * (g₀ • M') := by
      rw [Ideal.map_mul, hbase_smul]
    have hlhs_cl : ClassGroup.mk0 ⟨(I_Y * (g₀F • M₀)).map (baseHomY b),
          mem_nonZeroDivisors_iff_ne_zero.mpr <|
            (Ideal.map_eq_bot_iff_of_injective (baseHomY_injective b)).not.mpr
              (mul_ne_zero hI_Y0 hg₀FM₀0)⟩ =
        ClassGroup.mk0 ⟨I_E * (g₀ • M'),
          mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hI_E0 hg₀M'0)⟩ :=
      congrArg ClassGroup.mk0 (Subtype.ext hmap_prod)
    have hrhs_cl : ClassGroup.mk0 ⟨M₀.map (baseHomY b),
          mem_nonZeroDivisors_iff_ne_zero.mpr <|
            (Ideal.map_eq_bot_iff_of_injective (baseHomY_injective b)).not.mpr hM₀0⟩ =
        ClassGroup.mk0 ⟨M', mem_nonZeroDivisors_iff_ne_zero.mpr hM'0⟩ :=
      congrArg ClassGroup.mk0 (Subtype.ext hM₀_map)
    rw [hlhs_cl, hrhs_cl, hcl_E']
  -- 8. Transfer `M₀` back to `J F r (b ^ 2)` via `swap.symm`:
  let M₀_X : (Ideal (CoordRing F r (b ^ 2)))⁰ :=
    ⟨M₀.map (swap (K := F) (ℓ := r) (A := b ^ 2)).symm.toRingHom,
      mem_nonZeroDivisors_iff_ne_zero.mpr <|
        (Ideal.map_eq_bot_iff_of_injective swap.symm.injective).not.mpr hM₀0⟩
  refine ⟨Additive.ofMul (ClassGroup.mk0 M₀_X), ?_⟩
  apply Additive.toMul.injective
  apply (ClassGroup.mulEquiv (swap (K := F) (ℓ := r) (A := b ^ 2))).injective
  have hM₀_swap : M₀_X.val.map (swap (K := F) (ℓ := r) (A := b ^ 2)).toRingHom = M₀ := by
    dsimp only [M₀_X]
    rw [Ideal.map_map]
    have hid : (swap (K := F) (ℓ := r) (A := b ^ 2)).toRingHom.comp
        (swap (K := F) (ℓ := r) (A := b ^ 2)).symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun z => swap.apply_symm_apply z
    rw [hid, Ideal.map_id]
  have hlhs_fin : ClassGroup.mulEquiv (swap (K := F) (ℓ := r) (A := b ^ 2))
        (Additive.toMul (Additive.ofMul (ClassGroup.mk0 I₀) : J F r (b ^ 2))) =
      ClassGroup.mk0 ⟨I_Y, mem_nonZeroDivisors_iff_ne_zero.mpr hI_Y0⟩ := by
    rw [toMul_ofMul, ClassGroup.mulEquiv_mk0]
    refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
    dsimp only [I_Y]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx; exact Ideal.mem_map_of_mem _ hx
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx; exact Ideal.mem_map_of_mem _ hx
  have hrhs_fin : ClassGroup.mulEquiv (swap (K := F) (ℓ := r) (A := b ^ 2))
        (Additive.toMul (J.lam ζ hζ (Additive.ofMul (ClassGroup.mk0 M₀_X)))) =
      ClassGroup.mk0 ⟨M₀, mem_nonZeroDivisors_iff_ne_zero.mpr hM₀0⟩ *
        (ClassGroup.mk0 ⟨g₀F • M₀, mem_nonZeroDivisors_iff_ne_zero.mpr hg₀FM₀0⟩)⁻¹ := by
    rw [classGroup_swap_lam hζ hg₀F_val M₀_X]
    congr 1
    · exact congrArg ClassGroup.mk0 (Subtype.ext hM₀_swap)
    · congr 1
      exact congrArg ClassGroup.mk0 (Subtype.ext (congrArg (g₀F • ·) hM₀_swap))
  rw [hlhs_fin, hrhs_fin]
  apply mul_right_cancel (b := ClassGroup.mk0 ⟨g₀F • M₀, mem_nonZeroDivisors_iff_ne_zero.mpr hg₀FM₀0⟩)
  rw [inv_mul_cancel_right, ← map_mul]
  exact hcl_F

end SplitDescent

/-! ## 5. Quadratic conjugation trace and descent from `AlgebraicClosure K` -/

section QuadNorm

variable {r : ℕ} [hr : Fact r.Prime] [hodd : Fact (Odd r)]

private theorem coordY_map_hom {F E : Type} [Field F] [Field E] (f : F →+* E) {A : F}
    (z : CoordRingY F r A) (j : Fin r) :
    coordY (CoordRingY.map f z) j = (coordY z j).map f := by
  have heq : CoordRingY.map (ℓ := r) (A := A) f z =
      ∑ k : Fin r, ((coordY z k).map f) • basisY E r (f A) k := by
    conv_lhs => rw [← (basisY F r A).sum_repr z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hof : ∀ q : F[X], CoordRingY.map (ℓ := r) (A := A) f (AdjoinRoot.of _ q) =
        AdjoinRoot.of _ (q.map f) := fun q => by simp [CoordRingY.map, AdjoinRoot.map_of]
    have hrt : CoordRingY.map (ℓ := r) (A := A) f (AdjoinRoot.root _) = AdjoinRoot.root _ := by
      simp [CoordRingY.map]
    rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, RingHom.map_mul, hof,
      basisY_apply, RingHom.map_pow, hrt, ← basisY_apply,
      Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    rfl
  rw [coordY, heq, Module.Basis.repr_sum_self]

private theorem coordRingY_map_injective {F E : Type} [Field F] [Field E] (f : F →+* E) {A : F} :
    Function.Injective (CoordRingY.map (ℓ := r) (A := A) f) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => coordY_eq_zero_iff.mp fun j => ?_
  have hj := congrArg (fun w => coordY w j) hz
  rw [coordY_map_hom, show coordY (0 : CoordRingY E r (f A)) j = 0 by simp [coordY]] at hj
  exact (Polynomial.map_eq_zero_iff f.injective).mp hj

/-- Retraction of extended ideals along `CoordRingY.map f` for any field homomorphism `f : F →+* E`. -/
private theorem comap_map_coordRingY {F E : Type} [Field F] [Field E] (f : F →+* E) {A : F}
    (N : Ideal (CoordRingY F r A)) :
    (N.map (CoordRingY.map f)).comap (CoordRingY.map f) = N := by
  classical
  letI : Algebra F E := f.toAlgebra
  have hf_alg : (algebraMap F E : F →+* E) = f := rfl
  apply le_antisymm _ Ideal.le_comap_map
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.mpr f.injective)
  have hπ_alg : ∀ a : F, π (f a) = a := fun a => DFunLike.congr_fun hπ a
  let πP : E[X] → F[X] := fun q => ∑ m ∈ q.support, monomial m (π (q.coeff m))
  have hπP_coeff : ∀ (q : E[X]) (m : ℕ), (πP q).coeff m = π (q.coeff m) := by
    intro q m
    dsimp only [πP]
    rw [finsetSum_coeff]
    by_cases hm : m ∈ q.support
    · rw [Finset.sum_eq_single m (fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi))
        (fun h => absurd hm h), coeff_monomial_same]
    · rw [Finset.sum_eq_zero fun i hi => coeff_monomial_of_ne _
        (ne_of_mem_of_not_mem hi hm).symm, notMem_support_iff.mp hm, map_zero]
  have hπP_zero : πP 0 = 0 := by
    ext m; rw [hπP_coeff, coeff_zero, map_zero, coeff_zero]
  have hπP_add : ∀ q₁ q₂ : E[X], πP (q₁ + q₂) = πP q₁ + πP q₂ := fun q₁ q₂ => by
    ext m; rw [hπP_coeff, coeff_add, map_add, coeff_add, hπP_coeff, hπP_coeff]
  have hπP_map : ∀ p : F[X], πP (p.map f) = p := fun p => by
    ext m; rw [hπP_coeff, coeff_map, hπ_alg]
  have hπP_mul_map : ∀ (q : E[X]) (p : F[X]), πP (q * p.map f) = πP q * p := fun q p => by
    ext m
    rw [hπP_coeff, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_map, mul_comm (q.coeff x.1), ← hf_alg, ← Algebra.smul_def, π.map_smul, smul_eq_mul,
      mul_comm, hπP_coeff]
  let πY : CoordRingY E r (f A) →+ CoordRingY F r A :=
    { toFun := fun z => ∑ j : Fin r, πP (coordY z j) • basisY F r A j
      map_zero' := by
        have h0 : ∀ j : Fin r, coordY (0 : CoordRingY E r (f A)) j = 0 := fun j => by simp [coordY]
        simp [h0, hπP_zero]
      map_add' := fun z₁ z₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : coordY (z₁ + z₂) j = coordY z₁ j + coordY z₂ j := by simp [coordY]
        rw [hadd, hπP_add, add_smul] }
  have hcoord_πY : ∀ (z : CoordRingY E r (f A)) (j : Fin r),
      coordY (πY z) j = πP (coordY z j) := fun z j => by
    change coordY (∑ k : Fin r, πP (coordY z k) • basisY F r A k) j = _
    rw [coordY, Module.Basis.repr_sum_self]
  have hπY_base : ∀ w : CoordRingY F r A, πY (CoordRingY.map f w) = w := fun w => by
    apply (basisY F r A).repr.injective
    refine Finsupp.ext fun j => ?_
    change coordY (πY (CoordRingY.map f w)) j = coordY w j
    rw [hcoord_πY, coordY_map_hom, hπP_map]
  have hπY_smul_base : ∀ (q : E[X]) (w' : CoordRingY F r A),
      πY (q • CoordRingY.map f w') = πP q • w' := fun q w' => by
    apply (basisY F r A).repr.injective
    refine Finsupp.ext fun k => ?_
    change coordY (πY (q • CoordRingY.map f w')) k = coordY (πP q • w') k
    have hsmulE : coordY (q • CoordRingY.map f w') k = q * (coordY w' k).map f := by
      rw [coordY, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← coordY, coordY_map_hom]
    have hsmulF : coordY (πP q • w') k = πP q * coordY w' k := by
      rw [coordY, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← coordY]
    rw [hcoord_πY, hsmulE, hπP_mul_map, hsmulF]
  have hπY_mul_base : ∀ (u : CoordRingY E r (f A)) (w : CoordRingY F r A),
      πY (u * CoordRingY.map f w) = πY u * w := fun u w => by
    have hu : u * CoordRingY.map f w =
        ∑ j : Fin r, coordY u j • CoordRingY.map f (basisY F r A j * w) := by
      conv_lhs => rw [← (basisY E r (f A)).sum_repr u]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (coordY u j • basisY E r (f A) j) * CoordRingY.map f w = _
      have hb_eq : basisY E r (f A) j = CoordRingY.map f (basisY F r A j) := by
        rw [basisY_apply, basisY_apply, RingHom.map_pow]
        simp [CoordRingY.map]
      rw [hb_eq, smul_mul_assoc, ← RingHom.map_mul]
    rw [hu, map_sum]
    conv_rhs => rw [show πY u = ∑ j : Fin r, πP (coordY u j) • basisY F r A j from rfl,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hπY_smul_base, smul_mul_assoc]
  intro x hx
  rw [Ideal.mem_comap, Ideal.map] at hx
  obtain ⟨t, ht, c, hc⟩ :=
    (Submodule.mem_span_image_iff_exists_fun (CoordRingY E r (f A))).mp hx
  have hsum := congrArg πY hc
  rw [hπY_base, map_sum] at hsum
  rw [← hsum]
  refine N.sum_mem fun i _ => ?_
  change πY (c i * CoordRingY.map f (i : CoordRingY F r A)) ∈ N
  rw [hπY_mul_base]
  exact N.mul_mem_left _ (ht i.prop)

/-- Retraction of extended ideals along `CoordRing.map f` for any field homomorphism `f : F →+* E`. -/
private theorem comap_map_coordRing {F E : Type} [Field F] [Field E] (f : F →+* E) {A : F}
    (N : Ideal (CoordRing F r A)) :
    (N.map (CoordRing.map f)).comap (CoordRing.map f) = N := by
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  rw [Ideal.mem_comap] at hx
  let N_Y : Ideal (CoordRingY F r A) := N.map (swap (K := F) (ℓ := r) (A := A)).toRingHom
  have hmap_le : (N.map (CoordRing.map f)).map (swap (K := E) (ℓ := r) (A := f A)).toRingHom ≤
      N_Y.map (CoordRingY.map f) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro w hw
    rw [Ideal.mem_comap, Ideal.mem_comap]
    change swap (CoordRing.map f w) ∈ _
    rw [swap_map]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hw)
  have hsw_mem : CoordRingY.map f (swap x) ∈ N_Y.map (CoordRingY.map f) := by
    rw [← swap_map]
    exact hmap_le (Ideal.mem_map_of_mem _ hx)
  have hsw_N : swap x ∈ N_Y := by
    rw [← comap_map_coordRingY f N_Y]
    exact hsw_mem
  have hpull : N_Y.map (swap (K := F) (ℓ := r) (A := A)).symm.toRingHom = N := by
    dsimp only [N_Y]
    rw [Ideal.map_map]
    have hid : (swap (K := F) (ℓ := r) (A := A)).symm.toRingHom.comp
        (swap (K := F) (ℓ := r) (A := A)).toRingHom = RingHom.id _ :=
      RingHom.ext fun z => swap.symm_apply_apply z
    rw [hid, Ideal.map_id]
  rw [← hpull, ← swap.symm_apply_apply x]
  exact Ideal.mem_map_of_mem _ hsw_N

/-- If `X ^ 2 - C A` is reducible over a field `K`, then `A` is a square in `K`. -/
private theorem exists_sq_eq_of_not_irreducible {K : Type} [Field K] {A : K}
    (hnirr : ¬ Irreducible (X ^ 2 - C A : K[X])) : ∃ b : K, b ^ 2 = A := by
  have hp_monic : (X ^ 2 - C A : K[X]).Monic := monic_X_pow_sub_C A two_ne_zero
  have hp0 : (X ^ 2 - C A : K[X]) ≠ 0 := hp_monic.ne_zero
  have hp_deg : (X ^ 2 - C A : K[X]).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := A)
  have hp_nu : ¬ IsUnit (X ^ 2 - C A : K[X]) := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff, not_and_or] at hnirr
  rcases hnirr with hnu | hfac
  · exact absurd (not_not.mp hnu) hp_nu
  · obtain ⟨f, hf⟩ := not_forall.mp hfac
    obtain ⟨g, hfg⟩ := not_forall.mp hf
    rw [not_imp, not_or] at hfg
    obtain ⟨hp_fg, hfu, hgu⟩ := hfg
    have hf0 : f ≠ 0 := fun h => hp0 (by rw [hp_fg, h, zero_mul])
    have hg0 : g ≠ 0 := fun h => hp0 (by rw [hp_fg, h, mul_zero])
    have hfd0 : f.natDegree ≠ 0 := fun hd => by
      have hfC := eq_C_of_natDegree_eq_zero hd
      have hc0 : f.coeff 0 ≠ 0 := fun h0 => hf0 (by rw [hfC, h0, map_zero])
      exact hfu (hfC ▸ isUnit_C.mpr hc0.isUnit)
    have hgd0 : g.natDegree ≠ 0 := fun hd => by
      have hgC := eq_C_of_natDegree_eq_zero hd
      have hc0 : g.coeff 0 ≠ 0 := fun h0 => hg0 (by rw [hgC, h0, map_zero])
      exact hgu (hgC ▸ isUnit_C.mpr hc0.isUnit)
    have hsum_deg : f.natDegree + g.natDegree = 2 := by
      rw [← natDegree_mul hf0 hg0, ← hp_fg, hp_deg]
    have hfd1 : f.natDegree = 1 := by omega
    have hf_lin : f = C (f.coeff 1) * X + C (f.coeff 0) :=
      eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le (le_of_eq hfd1))
    have hc1 : f.coeff 1 ≠ 0 := by
      have hlc : f.leadingCoeff = f.coeff 1 := by rw [leadingCoeff, hfd1]
      rw [← hlc]
      exact leadingCoeff_ne_zero.mpr hf0
    let b : K := -f.coeff 0 / f.coeff 1
    have hfev : f.eval b = 0 := by
      conv_lhs => rw [hf_lin]
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      dsimp only [b]
      rw [mul_div_cancel₀ _ hc1, neg_add_cancel]
    have hpev : (X ^ 2 - C A : K[X]).eval b = 0 := by
      rw [hp_fg, eval_mul, hfev, zero_mul]
    rw [eval_sub, eval_pow, eval_X, eval_C] at hpev
    exact ⟨b, sub_eq_zero.mp hpev⟩

/-- Basis decomposition `c = c₀ + c₁ * √A` in `DescentAlg K A = K[X] / (X ^ 2 - C A)`. -/
private theorem exists_rep_descentAlg {K : Type} [Field K] (A : K) (c : DescentAlg K A) :
    ∃ c₀ c₁ : K,
      c = algebraMap K (DescentAlg K A) c₀ + algebraMap K (DescentAlg K A) c₁ * sqrtA K A := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective c
  have hmon : (X ^ 2 - C A : K[X]).Monic := monic_X_pow_sub_C A two_ne_zero
  have hlt : (f %ₘ (X ^ 2 - C A)).natDegree < 2 := by
    have h1 : (X ^ 2 - C A : K[X]) ≠ 1 := fun h => by
      have hd : (X ^ 2 - C A : K[X]).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := A)
      rw [h, natDegree_one] at hd; omega
    simpa [natDegree_X_pow_sub_C] using natDegree_modByMonic_lt f hmon h1
  have hr := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le (Nat.lt_succ_iff.mp hlt))
  refine ⟨(f %ₘ (X ^ 2 - C A)).coeff 0, (f %ₘ (X ^ 2 - C A)).coeff 1, ?_⟩
  have hmk : AdjoinRoot.mk (X ^ 2 - C A) f = AdjoinRoot.mk (X ^ 2 - C A) (f %ₘ (X ^ 2 - C A)) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨f /ₘ (X ^ 2 - C A), by
      have := modByMonic_add_div f (X ^ 2 - C A)
      linear_combination -this⟩
  rw [hmk]
  conv_lhs => rw [hr]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  ring

private theorem rep_descentAlg_eq_zero {K : Type} [Field K] {A : K} {c₀ c₁ : K}
    (h : algebraMap K (DescentAlg K A) c₀ +
      algebraMap K (DescentAlg K A) c₁ * sqrtA K A = 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  have hmon : (X ^ 2 - C A : K[X]).Monic := monic_X_pow_sub_C A two_ne_zero
  have h' : AdjoinRoot.mk (X ^ 2 - C A) (C c₁ * X + C c₀) = 0 := by
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rw [AdjoinRoot.algebraMap_eq] at h
    linear_combination h
  by_contra hne
  have hne0 : (C c₁ * X + C c₀ : K[X]) ≠ 0 := by
    intro h0
    apply hne
    have h1 := congrArg (fun q => q.coeff 0) h0
    have h2 := congrArg (fun q => q.coeff 1) h0
    simp at h1 h2
    exact ⟨h1, h2⟩
  refine AdjoinRoot.mk_ne_zero_of_natDegree_lt hmon hne0 ?_ h'
  rw [natDegree_X_pow_sub_C]
  exact lt_of_le_of_lt natDegree_linear_le (by norm_num)

/-- Quadratic conjugation `√A ↦ -√A` on `DescentAlg K A`. -/
private noncomputable def conjL {K : Type} [Field K] (A : K) :
    DescentAlg K A →+* DescentAlg K A :=
  AdjoinRoot.lift (AdjoinRoot.of (X ^ 2 - C A)) (-sqrtA K A) (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq, sqrtA_sq, sub_self])

private theorem conjL_algebraMap {K : Type} [Field K] (A : K) (c : K) :
    conjL A (algebraMap K (DescentAlg K A) c) = algebraMap K (DescentAlg K A) c := by
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.lift_of _

private theorem conjL_sqrtA {K : Type} [Field K] (A : K) :
    conjL A (sqrtA K A) = -sqrtA K A :=
  AdjoinRoot.lift_root _

private theorem conjL_comp_conjL {K : Type} [Field K] (A : K) :
    (conjL A).comp (conjL A) = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun c => ?_) ?_
  · simp [conjL, AdjoinRoot.lift_of]
  · simp [conjL_sqrtA]

/-- When `Irreducible (X ^ 2 - C A)` in characteristic 0, quadratic conjugation trace and
injectivity of `J.map` produce `2 • D ∈ im(J.lam)` from `J.map fKL D ∈ im(J.lam)`. -/
private theorem two_nsmul_mem_lam_of_quad_baseChange {K : Type} [Field K] [CharZero K]
    {A : K} [hsm : IsSmooth K r A]
    (hirr : Irreducible (X ^ 2 - C A : K[X]))
    {ζ : K} (hζ : ζ ^ r = 1) (D : J K r A)
    (hDL : letI : Fact (Irreducible (X ^ 2 - C A : K[X])) := ⟨hirr⟩
      ∃ E₁ : J (DescentAlg K A) r (algebraMap K (DescentAlg K A) A),
        J.map (algebraMap K (DescentAlg K A)) D =
          J.lam (algebraMap K (DescentAlg K A) ζ)
            (by rw [← map_pow, hζ, map_one]) E₁) :
    ∃ E₀ : J K r A, 2 • D = J.lam ζ hζ E₀ := by
  letI : Fact (Irreducible (X ^ 2 - C A : K[X])) := ⟨hirr⟩
  let L := DescentAlg K A
  let fKL : K →+* L := algebraMap K L
  haveI hsmL : IsSmooth L r (fKL A) := isSmooth_map fKL
  have hA0 : A ≠ 0 := fun h0 => hsm.ne_zero (by rw [h0, mul_zero])
  have htwoK : (2 : K) ≠ 0 := two_ne_zero
  have htwoL : (2 : L) ≠ 0 := (map_ne_zero fKL).mpr htwoK
  obtain ⟨E₁, hDE₁⟩ := hDL
  let τ : L →+* L := conjL A
  have hτ_fKL : τ.comp fKL = fKL := RingHom.ext (conjL_algebraMap A)
  have hτ_A : τ (fKL A) = fKL A := conjL_algebraMap A A
  have hτ_ζ : τ (fKL ζ) = fKL ζ := conjL_algebraMap A ζ
  have hτ_inv : τ.comp τ = RingHom.id L := conjL_comp_conjL A
  let τEquiv : L ≃+* L := RingEquiv.ofRingHom τ τ hτ_inv hτ_inv
  let τY : CoordRingY L r (fKL A) →+* CoordRingY L r (fKL A) :=
    AdjoinRoot.map (mapRingHom τ) (polyY L r (fKL A)) (polyY L r (fKL A)) (by
      simp only [polyY, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, coe_mapRingHom,
        hτ_A]
      exact dvd_refl _)
  have hτY_of : ∀ q : L[X], τY (AdjoinRoot.of _ q) = AdjoinRoot.of _ (q.map τ) := fun q => by
    simp [τY, AdjoinRoot.map_of]
  have hτY_root : τY (AdjoinRoot.root _) = AdjoinRoot.root _ := by simp [τY]
  have hτY_inv : τY.comp τY = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
    · simp only [RingHom.comp_apply, hτY_of, Polynomial.map_C]
      have hc : τ (τ c) = c := congrArg (fun φ : L →+* L => φ c) hτ_inv
      rw [hc]; rfl
    · simp [hτY_of]
    · simp [hτY_root]
  let τYEquiv : CoordRingY L r (fKL A) ≃+* CoordRingY L r (fKL A) :=
    RingEquiv.ofRingHom τY τY hτY_inv hτY_inv
  have hτY_map : τY.comp (CoordRingY.map fKL) = CoordRingY.map fKL := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
    · simp only [RingHom.comp_apply, CoordRingY.map, AdjoinRoot.map_of, coe_mapRingHom,
        Polynomial.map_C, hτY_of]
      rw [conjL_algebraMap]
    · simp [CoordRingY.map, AdjoinRoot.map_of, hτY_of]
    · simp [CoordRingY.map, hτY_root]
  have hcoord_τY : ∀ (z : CoordRingY L r (fKL A)) (j : Fin r),
      coordY (τY z) j = (coordY z j).map τ := fun z j => by
    have heq : τY z = ∑ k : Fin r, ((coordY z k).map τ) • basisY L r (fKL A) k := by
      conv_lhs => rw [← (basisY L r (fKL A)).sum_repr z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, RingHom.map_mul, hτY_of,
        basisY_apply, RingHom.map_pow, hτY_root, ← basisY_apply,
        Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      rfl
    rw [coordY, heq, Module.Basis.repr_sum_self]
  have hlc_τY : ∀ z : CoordRingY L r (fKL A), lcInf (τY z) = τ (lcInf z) := fun z => by
    by_cases hz : z = 0
    · subst hz; simp [lcInf]
    · obtain ⟨hc, j₀, N, hW, hb, hcf, hb'⟩ := topTermY_self hz
      refine lcInf_eq_of_topTermY ⟨(map_ne_zero τ).mpr hc, j₀, N, hW, ?_, ?_, ?_⟩
      · intro j n hn
        rw [hcoord_τY, coeff_map] at hn
        exact hb j n ((map_ne_zero τ).mp hn)
      · rw [hcoord_τY, coeff_map, hcf]
      · intro j hj n hn
        rw [hcoord_τY, coeff_map] at hn
        exact hb' j hj n ((map_ne_zero τ).mp hn)
  -- Element decomposition `z = map u + sY * map v` in `CoordRingY L r (fKL A)`:
  let sY : CoordRingY L r (fKL A) := algebraMap L (CoordRingY L r (fKL A)) (sqrtA K A)
  have hsY_sq : sY ^ 2 = CoordRingY.map fKL (algebraMap K (CoordRingY K r A) A) := by
    dsimp only [sY]
    rw [← map_pow, sqrtA_sq, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
      Polynomial.algebraMap_eq, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
      Polynomial.algebraMap_eq]
    simp only [CoordRingY.map, AdjoinRoot.map_of, coe_mapRingHom, Polynomial.map_C]
    rfl
  have hτY_sY : τY sY = -sY := by
    dsimp only [sY]
    rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq, hτY_of,
      Polynomial.map_C, conjL_sqrtA, map_neg, map_neg]
  have hdecompY : ∀ z : CoordRingY L r (fKL A), ∃ u v : CoordRingY K r A,
      z = CoordRingY.map fKL u + sY * CoordRingY.map fKL v := by
    intro z
    have hpoly : ∀ j : Fin r, ∃ p₀ p₁ : K[X],
        coordY z j = p₀.map fKL + C (sqrtA K A) * p₁.map fKL := by
      intro j
      have hc : ∀ m : ℕ, ∃ c₀ c₁ : K,
          (coordY z j).coeff m = fKL c₀ + fKL c₁ * sqrtA K A :=
        fun m => exists_rep_descentAlg A ((coordY z j).coeff m)
      choose c₀ c₁ hc_eq using hc
      refine ⟨∑ m ∈ (coordY z j).support, monomial m (c₀ m),
        ∑ m ∈ (coordY z j).support, monomial m (c₁ m), ?_⟩
      ext m
      rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, finsetSum_coeff, finsetSum_coeff]
      by_cases hm : m ∈ (coordY z j).support
      · rw [Finset.sum_eq_single m (fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi))
            (fun h => absurd hm h),
          Finset.sum_eq_single m (fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi))
            (fun h => absurd hm h),
          coeff_monomial_same, coeff_monomial_same, hc_eq m, mul_comm (sqrtA K A)]
      · rw [Finset.sum_eq_zero fun i hi => coeff_monomial_of_ne _ (ne_of_mem_of_not_mem hi hm).symm,
          Finset.sum_eq_zero fun i hi => coeff_monomial_of_ne _ (ne_of_mem_of_not_mem hi hm).symm,
          notMem_support_iff.mp hm, map_zero, mul_zero, add_zero]
    choose p₀ p₁ hp_eq using hpoly
    refine ⟨∑ j : Fin r, p₀ j • basisY K r A j, ∑ j : Fin r, p₁ j • basisY K r A j, ?_⟩
    conv_lhs => rw [← (basisY L r (fKL A)).sum_repr z]
    rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change coordY z j • basisY L r (fKL A) j = _
    have hmap_smul : ∀ p : K[X],
        CoordRingY.map fKL (p • basisY K r A j) = (p.map fKL) • basisY L r (fKL A) j := by
      intro p
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, RingHom.map_mul, basisY_apply,
        RingHom.map_pow, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      simp [CoordRingY.map, AdjoinRoot.map_of, basisY_apply]
    rw [hp_eq j, add_smul, hmap_smul, hmap_smul]
    congr 1
    dsimp only [sY]
    rw [Algebra.smul_def, Algebra.smul_def, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.algebraMap_eq' (S := L) (f := polyY L r (fKL A)), RingHom.comp_apply,
      Polynomial.algebraMap_eq, RingHom.map_mul, mul_assoc]
  -- Fixed elements under `τ` in `L` and `τY` in `CoordRingY L r (fKL A)`:
  have htwo_alg : algebraMap L (CoordRingY L r (fKL A)) 2 = 1 + 1 := by
    rw [show (2 : L) = 1 + 1 by norm_num, map_add, map_one]
  have hfixY : ∀ z : CoordRingY L r (fKL A), τY z = z →
      ∃ z₀ : CoordRingY K r A, CoordRingY.map fKL z₀ = z := by
    intro z hz
    obtain ⟨u, v, rfl⟩ := hdecompY z
    have hmap_fix : ∀ w : CoordRingY K r A, τY (CoordRingY.map fKL w) = CoordRingY.map fKL w :=
      fun w => congrArg (fun φ : CoordRingY K r A →+* _ => φ w) hτY_map
    rw [map_add, map_mul, hmap_fix, hmap_fix, hτY_sY] at hz
    have h2sv : algebraMap L (CoordRingY L r (fKL A)) 2 * (sY * CoordRingY.map fKL v) = 0 := by
      rw [htwo_alg]; linear_combination -hz
    have hsY_ne : sY ≠ 0 := by
      intro h0
      have hsq := hsY_sq
      rw [h0, zero_pow two_ne_zero] at hsq
      have hA_c0 : algebraMap K (CoordRingY K r A) A = 0 :=
        (map_eq_zero_iff (CoordRingY.map fKL) (coordRingY_map_injective fKL)).mp hsq.symm
      have hlcA := congrArg lcInf hA_c0
      rw [lcInf_algebraMap_K, show lcInf (0 : CoordRingY K r A) = 0 by simp [lcInf]] at hlcA
      exact hA0 hlcA
    have halg2_ne : algebraMap L (CoordRingY L r (fKL A)) 2 ≠ 0 := by
      intro h0
      have hlc2 := congrArg lcInf h0
      rw [lcInf_algebraMap_K, show lcInf (0 : CoordRingY L r (fKL A)) = 0 by simp [lcInf]] at hlc2
      exact htwoL hlc2
    have hv0 : CoordRingY.map fKL v = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h2sv).resolve_left halg2_ne)).resolve_left hsY_ne
    exact ⟨u, by rw [hv0, mul_zero, add_zero]⟩
  -- 1. Injectivity of `J.map fKL`:
  have hjmap_inj : Function.Injective (J.map fKL : J K r A →+ J L r (fKL A)) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨I_X, hIX_eq⟩ := ClassGroup.mk0_surjective (Additive.toMul x)
    have hx_eq : x = Additive.ofMul (ClassGroup.mk0 I_X) := by rw [hIX_eq]; rfl
    have hIX_ne : I_X.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I_X.property
    rw [hx_eq] at hx
    have hmk1 : ClassGroup.mk0 ⟨I_X.val.map (CoordRing.map fKL),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective (CoordRing.map_injective fKL)).not.mpr hIX_ne⟩ = 1 := by
      have hm := congrArg Additive.toMul hx
      rwa [J.map_apply', toMul_ofMul, toMul_ofMul, ClassGroup.map_mk0, toMul_zero] at hm
    obtain ⟨⟨g_X, hg_X⟩⟩ := (ClassGroup.mk0_eq_one_iff _).mp hmk1
    rw [Ideal.submodule_span_eq] at hg_X
    change I_X.val.map (CoordRing.map fKL) = Ideal.span {g_X} at hg_X
    let I_Y : Ideal (CoordRingY K r A) := I_X.val.map (swap (K := K) (ℓ := r) (A := A)).toRingHom
    have hIY_ne : I_Y ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr hIX_ne
    have hIY_map_span : I_Y.map (CoordRingY.map fKL) = Ideal.span {swap g_X} := by
      have h1 : (I_X.val.map (CoordRing.map fKL)).map
          (swap (K := L) (ℓ := r) (A := fKL A)).toRingHom = I_Y.map (CoordRingY.map fKL) := by
        dsimp only [I_Y]
        apply le_antisymm
        · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
          intro w hw
          rw [Ideal.mem_comap, Ideal.mem_comap]
          change swap (CoordRing.map fKL w) ∈ _
          rw [swap_map]
          exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hw)
        · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
          intro w hw
          rw [Ideal.mem_comap, Ideal.mem_comap]
          change CoordRingY.map fKL (swap w) ∈ _
          rw [← swap_map]
          exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hw)
      rw [← h1, hg_X, Ideal.map_span, Set.image_singleton]
      rfl
    let h_raw : CoordRingY L r (fKL A) := swap g_X
    have hh_raw0 : h_raw ≠ 0 := by
      intro h0
      apply (Ideal.map_eq_bot_iff_of_injective (coordRingY_map_injective fKL)).not.mpr hIY_ne
      rw [hIY_map_span, show swap g_X = 0 from h0, Ideal.span_singleton_eq_bot]
    have hlc0 : lcInf h_raw ≠ 0 := lcInf_ne_zero hh_raw0
    let uL : (CoordRingY L r (fKL A))ˣ :=
      Units.map (algebraMap L (CoordRingY L r (fKL A))).toMonoidHom
        (Units.mk0 (lcInf h_raw)⁻¹ (inv_ne_zero hlc0))
    let h₁ : CoordRingY L r (fKL A) := (uL : _) * h_raw
    have hh₁_span : Ideal.span {h₁} = I_Y.map (CoordRingY.map fKL) := by
      rw [hIY_map_span, Ideal.span_singleton_eq_span_singleton]
      refine ⟨uL⁻¹, ?_⟩
      calc (uL : _) * swap g_X * ↑uL⁻¹ = swap g_X * ((uL : _) * ↑uL⁻¹) := by ring
        _ = swap g_X := by simp
    have hlc₁ : lcInf h₁ = 1 := by
      change lcInf (algebraMap L _ (lcInf h_raw)⁻¹ * h_raw) = 1
      rw [lcInf_mul, lcInf_algebraMap_K, inv_mul_cancel₀ hlc0]
    have hh₁_fix : τY h₁ = h₁ := by
      have hmap := congrArg (Ideal.map τY) hh₁_span
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_map, hτY_map, ← hh₁_span] at hmap
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hmap.symm
      have hu_eq := eq_algebraMap_lcInf_of_isUnit u.isUnit
      have hu' : h₁ * algebraMap L _ (lcInf (u : CoordRingY L r (fKL A))) = τY h₁ := by
        rw [← hu_eq]; exact hu
      have hlc_eq := congrArg lcInf hu'
      rw [lcInf_mul, hlc₁, one_mul, lcInf_algebraMap_K, hlc_τY, hlc₁, map_one] at hlc_eq
      rw [← hu', hlc_eq, map_one, mul_one]
    obtain ⟨h₀, hh₀⟩ := hfixY h₁ hh₁_fix
    have hIY_prin : I_Y = Ideal.span {h₀} := by
      have hm : (Ideal.span {h₀}).map (CoordRingY.map fKL) = I_Y.map (CoordRingY.map fKL) := by
        rw [Ideal.map_span, Set.image_singleton, hh₀, hh₁_span]
      have hc := congrArg (Ideal.comap (CoordRingY.map fKL)) hm
      rw [comap_map_coordRingY, comap_map_coordRingY] at hc
      exact hc.symm
    have hIX_prin : I_X.val.IsPrincipal := by
      refine ⟨⟨swap.symm h₀, ?_⟩⟩
      rw [Ideal.submodule_span_eq]
      have hp : I_Y.map (swap (K := K) (ℓ := r) (A := A)).symm.toRingHom = I_X.val := by
        dsimp only [I_Y]
        rw [Ideal.map_map]
        have hid : (swap (K := K) (ℓ := r) (A := A)).symm.toRingHom.comp
            (swap (K := K) (ℓ := r) (A := A)).toRingHom = RingHom.id _ :=
          RingHom.ext fun z => swap.symm_apply_apply z
        rw [hid, Ideal.map_id]
      rw [← hp, hIY_prin, Ideal.map_span, Set.image_singleton]
      rfl
    rw [hx_eq]
    exact congrArg Additive.ofMul ((ClassGroup.mk0_eq_one_iff I_X.property).mpr hIX_prin)
  -- 2. Construct `E₀ ∈ J K r A` whose base-change is `E₁ + JmapEq τ E₁` via polarization:
  obtain ⟨I₁, hI₁_eq⟩ := ClassGroup.mk0_surjective (Additive.toMul E₁)
  have hE₁_eq : E₁ = Additive.ofMul (ClassGroup.mk0 I₁) := by rw [hI₁_eq]; rfl
  have hI₁_ne : I₁.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I₁.property
  let I₁_Y : Ideal (CoordRingY L r (fKL A)) :=
    I₁.val.map (swap (K := L) (ℓ := r) (A := fKL A)).toRingHom
  have hI₁Y_ne : I₁_Y ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective swap.injective).not.mpr hI₁_ne
  have hτI₁Y_ne : I₁_Y.map τY ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective τYEquiv.injective).not.mpr hI₁Y_ne
  let N_L : Ideal (CoordRingY L r (fKL A)) := I₁_Y * I₁_Y.map τY
  have hNL_ne : N_L ≠ ⊥ := mul_ne_zero hI₁Y_ne hτI₁Y_ne
  have hNL_inv : N_L.map τY = N_L := by
    dsimp only [N_L]
    rw [Ideal.map_mul, Ideal.map_map (I := I₁_Y) τY τY, hτY_inv, Ideal.map_id, mul_comm]
  let N₀_Y : Ideal (CoordRingY K r A) := N_L.comap (CoordRingY.map fKL)
  have hN₀_map : N₀_Y.map (CoordRingY.map fKL) = N_L := by
    apply le_antisymm (Ideal.map_comap_le)
    intro z hz
    obtain ⟨u, v, rfl⟩ := hdecompY z
    have hmap_fix : ∀ w : CoordRingY K r A, τY (CoordRingY.map fKL w) = CoordRingY.map fKL w :=
      fun w => congrArg (fun φ : CoordRingY K r A →+* _ => φ w) hτY_map
    have hτz_mem : CoordRingY.map fKL u - sY * CoordRingY.map fKL v ∈ N_L := by
      have hm : τY (CoordRingY.map fKL u + sY * CoordRingY.map fKL v) ∈ N_L := by
        rw [← hNL_inv]; exact Ideal.mem_map_of_mem _ hz
      rwa [map_add, map_mul, hmap_fix, hmap_fix, hτY_sY, neg_mul, ← sub_eq_add_neg] at hm
    have hsum_mem : algebraMap L (CoordRingY L r (fKL A)) 2 * CoordRingY.map fKL u ∈ N_L := by
      have heq : algebraMap L (CoordRingY L r (fKL A)) 2 * CoordRingY.map fKL u =
          (CoordRingY.map fKL u + sY * CoordRingY.map fKL v) +
            (CoordRingY.map fKL u - sY * CoordRingY.map fKL v) := by
        rw [htwo_alg]; ring
      rw [heq]
      exact N_L.add_mem hz hτz_mem
    have hu_NL : CoordRingY.map fKL u ∈ N_L := by
      have heq : CoordRingY.map fKL u =
          algebraMap L (CoordRingY L r (fKL A)) 2⁻¹ *
            (algebraMap L (CoordRingY L r (fKL A)) 2 * CoordRingY.map fKL u) := by
        rw [← mul_assoc, ← RingHom.map_mul, inv_mul_cancel₀ htwoL, map_one, one_mul]
      rw [heq]
      exact N_L.mul_mem_left _ hsum_mem
    have hu_sub : CoordRingY.map fKL u ∈ N₀_Y.map (CoordRingY.map fKL) :=
      Ideal.mem_map_of_mem _ hu_NL
    have hdiff_mem : algebraMap L (CoordRingY L r (fKL A)) (2 * fKL A) *
        CoordRingY.map fKL v ∈ N_L := by
      have hs_diff : sY * ((CoordRingY.map fKL u + sY * CoordRingY.map fKL v) -
          (CoordRingY.map fKL u - sY * CoordRingY.map fKL v)) ∈ N_L :=
        N_L.mul_mem_left sY (N_L.sub_mem hz hτz_mem)
      have heq : sY * ((CoordRingY.map fKL u + sY * CoordRingY.map fKL v) -
          (CoordRingY.map fKL u - sY * CoordRingY.map fKL v)) =
          algebraMap L (CoordRingY L r (fKL A)) (2 * fKL A) * CoordRingY.map fKL v := by
        have hfA_eq : algebraMap L (CoordRingY L r (fKL A)) (fKL A) = sY ^ 2 := by
          rw [hsY_sq, AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq,
            AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]
          simp only [CoordRingY.map, AdjoinRoot.map_of, coe_mapRingHom, Polynomial.map_C]
        rw [RingHom.map_mul, htwo_alg, hfA_eq]; ring
      rwa [heq] at hs_diff
    have h2A_ne : (2 * fKL A : L) ≠ 0 := mul_ne_zero htwoL ((map_ne_zero fKL).mpr hA0)
    have hv_NL : CoordRingY.map fKL v ∈ N_L := by
      have heq : CoordRingY.map fKL v =
          algebraMap L (CoordRingY L r (fKL A)) (2 * fKL A)⁻¹ *
            (algebraMap L (CoordRingY L r (fKL A)) (2 * fKL A) * CoordRingY.map fKL v) := by
        rw [← mul_assoc, ← RingHom.map_mul, inv_mul_cancel₀ h2A_ne, map_one, one_mul]
      rw [heq]
      exact N_L.mul_mem_left _ hdiff_mem
    have hv_sub : CoordRingY.map fKL v ∈ N₀_Y.map (CoordRingY.map fKL) :=
      Ideal.mem_map_of_mem _ hv_NL
    exact (N₀_Y.map (CoordRingY.map fKL)).add_mem hu_sub
      ((N₀_Y.map (CoordRingY.map fKL)).mul_mem_left sY hv_sub)
  have hN₀_ne : N₀_Y ≠ ⊥ := fun h0 => hNL_ne (by rw [← hN₀_map, h0, Ideal.map_bot])
  let N₀_X : (Ideal (CoordRing K r A))⁰ :=
    ⟨N₀_Y.map (swap (K := K) (ℓ := r) (A := A)).symm.toRingHom,
      mem_nonZeroDivisors_iff_ne_zero.mpr <|
        (Ideal.map_eq_bot_iff_of_injective swap.symm.injective).not.mpr hN₀_ne⟩
  let E₀ : J K r A := Additive.ofMul (ClassGroup.mk0 N₀_X)
  have hE₀_map : J.map fKL E₀ = E₁ + JmapEq τ (fKL A) (fKL A) hτ_A E₁ := by
    apply Additive.toMul.injective
    apply (ClassGroup.mulEquiv (swap (K := L) (ℓ := r) (A := fKL A))).injective
    have hN₀X_swap : N₀_X.val.map (swap (K := K) (ℓ := r) (A := A)).toRingHom = N₀_Y := by
      dsimp only [N₀_X]
      rw [Ideal.map_map]
      have hid : (swap (K := K) (ℓ := r) (A := A)).toRingHom.comp
          (swap (K := K) (ℓ := r) (A := A)).symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun z => swap.apply_symm_apply z
      rw [hid, Ideal.map_id]
    have hlhs : ClassGroup.mulEquiv (swap (K := L) (ℓ := r) (A := fKL A))
          (Additive.toMul (J.map fKL E₀)) =
        ClassGroup.mk0 ⟨N_L, mem_nonZeroDivisors_iff_ne_zero.mpr hNL_ne⟩ := by
      have h1 := classGroup_swap_jmapEq (r := r) fKL (rfl : fKL A = fKL A) (CoordRingY.map fKL)
        (fun q => by simp [CoordRingY.map, AdjoinRoot.map_of])
        (by simp [CoordRingY.map]) (coordRingY_map_injective fKL) N₀_X
      change ClassGroup.mulEquiv (swap (K := L) (ℓ := r) (A := fKL A))
        (Additive.toMul (J.map fKL (Additive.ofMul (ClassGroup.mk0 N₀_X)))) = _ at h1
      rw [h1]
      refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
      dsimp only
      rw [hN₀X_swap, hN₀_map]
    rw [hlhs, hE₁_eq, toMul_add, map_mul, toMul_ofMul, ClassGroup.mulEquiv_mk0,
      classGroup_swap_jmapEq τ hτ_A τY hτY_of hτY_root τYEquiv.injective I₁, ← map_mul]
    refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
    dsimp only [N_L, I₁_Y]
    congr 1
  -- 3. Apply `J.lam` to `hE₀_map` and use `hjmap_inj`:
  refine ⟨E₀, hjmap_inj ?_⟩
  have hlam_fKL : ∀ x : J K r A,
      J.map fKL (J.lam ζ hζ x) =
        J.lam (fKL ζ) (by rw [← map_pow, hζ, map_one]) (J.map fKL x) := by
    intro x
    rw [J.lam_apply, map_sub, Jmap_zeta, J.lam_apply]
  have hlam_τ : ∀ y : J L r (fKL A),
      J.lam (fKL ζ) (by rw [← map_pow, hζ, map_one]) (JmapEq τ (fKL A) (fKL A) hτ_A y) =
        JmapEq τ (fKL A) (fKL A) hτ_A
          (J.lam (fKL ζ) (by rw [← map_pow, hζ, map_one]) y) := by
    intro y
    rw [J.lam_apply, J.lam_apply, map_sub, JmapEq_zeta]
    congr 2
    exact J.zeta_congr _ _ hτ_ζ.symm
  have hτ_D : JmapEq τ (fKL A) (fKL A) hτ_A (J.map fKL D) = J.map fKL D := by
    change JmapEq τ (fKL A) (fKL A) hτ_A (JmapEq fKL A (fKL A) rfl D) = JmapEq fKL A (fKL A) rfl D
    rw [JmapEq_comp]
    exact DFunLike.congr_fun (JmapEq_congr hτ_fKL A (fKL A) _ rfl) D
  rw [map_nsmul, two_nsmul, hlam_fKL, hE₀_map, map_add, ← hDE₁, hlam_τ, ← hDE₁, hτ_D]

/-- From `GeomDivisible K r A`, extract a finite Galois extension `E / K` containing a square root
`bE` of `A` over which `D` becomes `r`-divisible. -/
private theorem exists_galois_sqrt_and_div_of_geomDivisible {K : Type} [Field K] [CharZero K]
    {A : K} [IsSmooth K r A] (hdiv : GeomDivisible K r A) (D : J K r A) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E) (_ : IsGalois K E)
      (bE : E), bE ^ 2 = algebraMap K E A ∧
        ∃ Q_E : J E r (algebraMap K E A), J.map (algebraMap K E) D = r • Q_E := by
  classical
  let Ω := AlgebraicClosure K
  haveI hsmΩ : IsSmooth Ω r (algebraMap K Ω A) := isSmooth_map (algebraMap K Ω)
  obtain ⟨bΩ, hbΩ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω A) (by norm_num : 0 < 2)
  obtain ⟨I_K, hIK_eq⟩ := ClassGroup.mk0_surjective (Additive.toMul D)
  have hD_eq : D = Additive.ofMul (ClassGroup.mk0 I_K) := by rw [hIK_eq]; rfl
  have hIK_ne : I_K.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I_K.property
  obtain ⟨Q_Ω, hQ_Ω⟩ := hdiv (J.map (algebraMap K Ω) D)
  obtain ⟨M_Ω, hMΩ_eq⟩ := ClassGroup.mk0_surjective (Additive.toMul Q_Ω)
  have hQΩ_eq : Q_Ω = Additive.ofMul (ClassGroup.mk0 M_Ω) := by rw [hMΩ_eq]; rfl
  have hMΩ_ne : M_Ω.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp M_Ω.property
  have hcl_Ω : ClassGroup.mk0 ⟨I_K.val.map (CoordRing.map (algebraMap K Ω)),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective
            (CoordRing.map_injective (algebraMap K Ω))).not.mpr hIK_ne⟩ =
      ClassGroup.mk0 (M_Ω ^ r) := by
    have hm := congrArg Additive.toMul hQ_Ω
    rwa [hD_eq, hQΩ_eq, J.map_apply', toMul_ofMul, toMul_ofMul, ClassGroup.map_mk0, toMul_nsmul,
      toMul_ofMul, ← map_pow] at hm
  obtain ⟨d_Ω, a_Ω, hd_Ω0, ha_Ω0, hrel_Ω⟩ := ClassGroup.mk0_eq_mk0_iff.mp hcl_Ω
  simp only [SubmonoidClass.coe_pow] at hrel_Ω
  obtain ⟨s_M0, hs_M0⟩ := IsNoetherian.noetherian M_Ω.val
  rw [Ideal.submodule_span_eq] at hs_M0
  obtain ⟨m₀, hm₀_mem, _⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMΩ_ne
  let s_M : Finset (CoordRing Ω r (algebraMap K Ω A)) := insert m₀ s_M0
  have hs_M : Ideal.span (s_M : Set _) = M_Ω.val := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx0
      · exact hm₀_mem
      · rw [← hs_M0]; exact Ideal.subset_span hx0
    · rw [← hs_M0]
      exact Ideal.span_mono (Finset.subset_insert m₀ s_M0)
  let repP : CoordRing Ω r (algebraMap K Ω A) → Polynomial Ω :=
    fun z => Classical.choose (exists_rep z)
  let repQ : CoordRing Ω r (algebraMap K Ω A) → Polynomial Ω :=
    fun z => Classical.choose (Classical.choose_spec (exists_rep z))
  have hrep_spec : ∀ z : CoordRing Ω r (algebraMap K Ω A),
      z = AdjoinRoot.of _ (repP z) + AdjoinRoot.of _ (repQ z) * AdjoinRoot.root _ :=
    fun z => Classical.choose_spec (Classical.choose_spec (exists_rep z))
  let coeffsZ : CoordRing Ω r (algebraMap K Ω A) → Finset Ω :=
    fun z => (repP z).support.image (repP z).coeff ∪ (repQ z).support.image (repQ z).coeff
  let S₀ : Finset Ω := {bΩ} ∪ coeffsZ d_Ω ∪ coeffsZ a_Ω ∪ s_M.biUnion coeffsZ
  obtain ⟨E, hFinE, hGalE, hS₀_E⟩ : ∃ E : IntermediateField K Ω,
      FiniteDimensional K E ∧ IsGalois K E ∧ (S₀ : Set Ω) ⊆ (E : Set Ω) := by
    let F₀ : IntermediateField K Ω := IntermediateField.adjoin K (S₀ : Set Ω)
    haveI : FiniteDimensional K F₀ :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    exact ⟨IntermediateField.normalClosure K F₀ Ω,
      normalClosure.is_finiteDimensional K F₀ Ω,
      IsGalois.normalClosure K F₀ Ω,
      (IntermediateField.subset_adjoin K (S₀ : Set Ω)).trans
        (IntermediateField.le_normalClosure F₀)⟩
  have hbΩ_E : bΩ ∈ E := hS₀_E (by simp [S₀])
  have hdΩ_E : (coeffsZ d_Ω : Set Ω) ⊆ (E : Set Ω) := fun x hx => hS₀_E (by
    simp only [S₀, Finset.coe_union, Set.mem_union]; left; left; right; exact hx)
  have haΩ_E : (coeffsZ a_Ω : Set Ω) ⊆ (E : Set Ω) := fun x hx => hS₀_E (by
    simp only [S₀, Finset.coe_union, Set.mem_union]; left; right; exact hx)
  have hsM_E : ∀ x : s_M, (coeffsZ x.val : Set Ω) ⊆ (E : Set Ω) := fun x c hc => hS₀_E (by
    simp only [S₀, Finset.coe_union, Set.mem_union]
    right
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x.val, x.prop, hc⟩))
  let bE : E := ⟨bΩ, hbΩ_E⟩
  have hbE_sq : bE ^ 2 = algebraMap K E A := Subtype.ext hbΩ
  have hval_comp : (E.val : E →+* Ω).comp (algebraMap K E) = algebraMap K Ω := by ext; rfl
  have hlift_poly : ∀ p : Polynomial Ω, (∀ m ∈ p.support, p.coeff m ∈ E) →
      ∃ pE : Polynomial E, pE.map (E.val : E →+* Ω) = p := by
    intro p hp
    have hp_all : ∀ m : ℕ, p.coeff m ∈ E := fun m => by
      by_cases hm : m ∈ p.support
      · exact hp m hm
      · rw [notMem_support_iff.mp hm]; exact E.zero_mem
    refine ⟨∑ m ∈ p.support, monomial m ⟨p.coeff m, hp_all m⟩, ?_⟩
    ext m
    rw [coeff_map, finsetSum_coeff]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m (fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi))
        (fun h => absurd hm h), coeff_monomial_same]; rfl
    · rw [Finset.sum_eq_zero fun i hi => coeff_monomial_of_ne _
        (ne_of_mem_of_not_mem hi hm).symm, map_zero, notMem_support_iff.mp hm]
  let φE : CoordRing E r (algebraMap K E A) →+* CoordRing Ω r (algebraMap K Ω A) :=
    CoordRing.map (E.val : E →+* Ω)
  have hφE_of : ∀ p : Polynomial E,
      φE (AdjoinRoot.of _ p) = AdjoinRoot.of _ (p.map (E.val : E →+* Ω)) :=
    fun p => CoordRing.map_of (E.val : E →+* Ω) p
  have hφE_root : φE (AdjoinRoot.root _) = AdjoinRoot.root _ :=
    CoordRing.map_root (E.val : E →+* Ω)
  have hφE_comap : ∀ N : Ideal (CoordRing E r (algebraMap K E A)), (N.map φE).comap φE = N :=
    fun N => comap_map_coordRing (E.val : E →+* Ω) N
  have hlift_z : ∀ z : CoordRing Ω r (algebraMap K Ω A), (coeffsZ z : Set Ω) ⊆ (E : Set Ω) →
      ∃ zE : CoordRing E r (algebraMap K E A), φE zE = z := by
    intro z hz
    obtain ⟨pE, hpE⟩ := hlift_poly (repP z) fun m hm =>
      hz (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)))
    obtain ⟨qE, hqE⟩ := hlift_poly (repQ z) fun m hm =>
      hz (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)))
    refine ⟨AdjoinRoot.of _ pE + AdjoinRoot.of _ qE * AdjoinRoot.root _, ?_⟩
    rw [map_add, map_mul, hφE_of, hφE_of, hφE_root, hpE, hqE, ← hrep_spec z]
  obtain ⟨d_E, hd_E⟩ := hlift_z d_Ω hdΩ_E
  obtain ⟨a_E, ha_E⟩ := hlift_z a_Ω haΩ_E
  have hlift_s : ∀ x : s_M, ∃ xE : CoordRing E r (algebraMap K E A),
      φE xE = x.val := fun x => hlift_z x.val (hsM_E x)
  choose liftM hliftM using hlift_s
  let M_E : Ideal (CoordRing E r (algebraMap K E A)) := Ideal.span (Set.range liftM)
  have hME_map : M_E.map φE = M_Ω.val := by
    dsimp only [M_E]
    rw [Ideal.map_span, ← Set.range_comp]
    have hrange : Set.range (φE ∘ liftM) = (s_M : Set _) := by
      ext y
      simp only [Set.mem_range, Function.comp_apply, Subtype.exists, hliftM, Finset.mem_coe]
      exact ⟨fun ⟨a, ha, hya⟩ => hya ▸ ha, fun hy => ⟨y, hy, rfl⟩⟩
    rw [hrange, hs_M]
  have hME_ne : M_E ≠ ⊥ := fun h0 => hMΩ_ne (by rw [← hME_map, h0, Ideal.map_bot])
  have hpow_map : ∀ n : ℕ, (M_E ^ n).map φE = M_Ω.val ^ n := by
    intro n; induction n with
    | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
    | succ n ih => rw [pow_succ, pow_succ, Ideal.map_mul, ih, hME_map]
  have hIKE_map : (I_K.val.map (CoordRing.map (algebraMap K E))).map φE =
      I_K.val.map (CoordRing.map (algebraMap K Ω)) := by
    have hcomp_eq : φE.comp (CoordRing.map (algebraMap K E)) = CoordRing.map (algebraMap K Ω) := by
      refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
      · simp only [RingHom.comp_apply, CoordRing.map_of, Polynomial.map_C, hφE_of]
        rfl
      · simp [CoordRing.map_of, hφE_of]
      · simp [CoordRing.map_root, hφE_root]
    rw [Ideal.map_map, hcomp_eq]
  have hrel_map : (Ideal.span {d_E} * I_K.val.map (CoordRing.map (algebraMap K E))).map φE =
      (Ideal.span {a_E} * M_E ^ r).map φE := by
    rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Set.image_singleton, hd_E, hIKE_map,
      Ideal.map_span, Set.image_singleton, ha_E, hpow_map r, hrel_Ω]
  have hrel_E : Ideal.span {d_E} * I_K.val.map (CoordRing.map (algebraMap K E)) =
      Ideal.span {a_E} * M_E ^ r := by
    have hc := congrArg (Ideal.comap φE) hrel_map
    rwa [hφE_comap, hφE_comap] at hc
  have hd_E0 : d_E ≠ 0 := fun h0 => hd_Ω0 (by rw [← hd_E, h0, map_zero])
  have ha_E0 : a_E ≠ 0 := fun h0 => ha_Ω0 (by rw [← ha_E, h0, map_zero])
  haveI hsmE : IsSmooth E r (algebraMap K E A) := isSmooth_map (algebraMap K E)
  let M_E_sub : (Ideal (CoordRing E r (algebraMap K E A)))⁰ :=
    ⟨M_E, mem_nonZeroDivisors_iff_ne_zero.mpr hME_ne⟩
  have hcl_E : ClassGroup.mk0 ⟨I_K.val.map (CoordRing.map (algebraMap K E)),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective
            (CoordRing.map_injective (algebraMap K E))).not.mpr hIK_ne⟩ =
      ClassGroup.mk0 (M_E_sub ^ r) := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    exact ⟨d_E, a_E, hd_E0, ha_E0, by simpa only [SubmonoidClass.coe_pow] using hrel_E⟩
  refine ⟨E, inferInstance, inferInstance, hFinE, hGalE, bE, hbE_sq,
    Additive.ofMul (ClassGroup.mk0 M_E_sub), ?_⟩
  apply Additive.toMul.injective
  rw [hD_eq, J.map_apply', toMul_ofMul, toMul_ofMul, ClassGroup.map_mk0, toMul_nsmul, toMul_ofMul,
    ← map_pow, hcl_E]

end QuadNorm

/-! ## 6. Main descent-kernel theorem and proof-farm targets `G03w` and `G13w` -/

/-- **Algebraic exactness of the `(1 - ζ)`-descent sequence over any characteristic-0 field.**
Assuming geometric `r`-divisibility `GeomDivisible K r A` (`r • J(K̄) = J(K̄)`), any class
`D ∈ J(K, r, A)` with `J.descent D = 0` lies in the image of `J.lam ζ hζ` (`1 - ζ`). -/
theorem descent_injective_of_geomDivisible {K : Type} [Field K] [CharZero K] {r : ℕ}
    [hr : Fact r.Prime] [hodd : Fact (Odd r)] {A : K} [hsm : IsSmooth K r A]
    (hdiv : GeomDivisible K r A) {ζ : K} (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1)
    (D : J K r A) (hD : J.descent D = 0) :
    ∃ D₁ : J K r A, D = J.lam ζ hζ D₁ := by
  obtain ⟨E, hFieldE, hAlgE, hFinE, hGalE, bE, hbE_sq, Q_E, hQE⟩ :=
    exists_galois_sqrt_and_div_of_geomDivisible hdiv D
  letI : Field E := hFieldE
  letI : Algebra K E := hAlgE
  haveI : FiniteDimensional K E := hFinE
  haveI : IsGalois K E := hGalE
  by_cases hirr : Irreducible (X ^ 2 - C A : K[X])
  · -- Case 1: `X ^ 2 - C A` is irreducible over `K`; base-change to `L = DescentAlg K A`:
    letI : Fact (Irreducible (X ^ 2 - C A : K[X])) := ⟨hirr⟩
    let L := DescentAlg K A
    let fKL : K →+* L := algebraMap K L
    have hs_sq : fKL A = (sqrtA K A) ^ 2 := by
      rw [sqrtA_sq]
      rfl
    haveI hsmL : IsSmooth L r (fKL A) := isSmooth_map fKL
    haveI hsmL_sq : IsSmooth L r ((sqrtA K A) ^ 2) := hs_sq ▸ hsmL
    let liftLE : L →ₐ[K] E := AdjoinRoot.liftAlgHom (X ^ 2 - C A) (Algebra.ofId K E) bE (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      simp [hbE_sq])
    letI : Algebra L E := liftLE.toRingHom.toAlgebra
    have htower_eq : ∀ c : K, algebraMap L E (algebraMap K L c) = algebraMap K E c :=
      fun c => liftLE.commutes c
    haveI : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' (RingHom.ext htower_eq).symm
    haveI : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite K L E
    haveI : IsGalois L E := IsGalois.tower_top_of_isGalois K L E
    have hsqrt_bE : algebraMap L E (sqrtA K A) = bE :=
      AdjoinRoot.liftAlgHom_root (X ^ 2 - C A) (Algebra.ofId K E) bE _
    let D_sq : J L r ((sqrtA K A) ^ 2) := JmapEq fKL A ((sqrtA K A) ^ 2) hs_sq D
    have hD_sq_desc : J.descent D_sq = 0 := by
      have hd := descent_cast r fKL hs_sq D
      change J.descent D_sq = descentTargetMap r fKL hs_sq (J.descent D) at hd
      rw [hd, hD, map_zero]
    have hζL : (fKL ζ) ^ r = 1 := by rw [← map_pow, hζ, map_one]
    have hζL1 : fKL ζ ≠ 1 := fun h1 => hζ1 (fKL.injective (h1.trans (map_one fKL).symm))
    have hdiv_LE : ∃ Q₀ : J E r ((algebraMap L E (sqrtA K A)) ^ 2),
        JmapEq (algebraMap L E) ((sqrtA K A) ^ 2) ((algebraMap L E (sqrtA K A)) ^ 2)
          (map_pow _ _ 2) D_sq = r • Q₀ := by
      have heq_AE : algebraMap K E A = (algebraMap L E (sqrtA K A)) ^ 2 := by
        rw [hsqrt_bE, hbE_sq]
      refine ⟨JmapEq (RingHom.id E) (algebraMap K E A) ((algebraMap L E (sqrtA K A)) ^ 2)
        heq_AE Q_E, ?_⟩
      have hcomp : JmapEq (algebraMap L E) ((sqrtA K A) ^ 2) ((algebraMap L E (sqrtA K A)) ^ 2)
          (map_pow _ _ 2) D_sq =
          JmapEq (algebraMap K E) A ((algebraMap L E (sqrtA K A)) ^ 2) heq_AE D := by
        dsimp only [D_sq]
        rw [JmapEq_comp]
        exact DFunLike.congr_fun
          (JmapEq_congr (IsScalarTower.algebraMap_eq K L E).symm A _ _ heq_AE) D
      have hid_comp : JmapEq (RingHom.id E) (algebraMap K E A) ((algebraMap L E (sqrtA K A)) ^ 2)
          heq_AE (J.map (algebraMap K E) D) =
          JmapEq (algebraMap K E) A ((algebraMap L E (sqrtA K A)) ^ 2) heq_AE D := by
        change JmapEq (RingHom.id E) (algebraMap K E A) ((algebraMap L E (sqrtA K A)) ^ 2) heq_AE
          (JmapEq (algebraMap K E) A (algebraMap K E A) rfl D) = _
        rw [JmapEq_comp]
        exact DFunLike.congr_fun (JmapEq_congr (RingHom.id_comp _) A _ _ heq_AE) D
      rw [hcomp, ← hid_comp, hQE, map_nsmul]
    obtain ⟨E₁_sq, hE₁_sq⟩ :=
      descent_injective_split_of_divisible hζL hζL1 D_sq hD_sq_desc hdiv_LE
    have hDL_mem : ∃ E₁ : J L r (fKL A), J.map fKL D = J.lam (fKL ζ) hζL E₁ := by
      refine ⟨JmapEq (RingHom.id L) ((sqrtA K A) ^ 2) (fKL A) hs_sq.symm E₁_sq, ?_⟩
      have hback : JmapEq (RingHom.id L) ((sqrtA K A) ^ 2) (fKL A) hs_sq.symm D_sq =
          J.map fKL D := by
        dsimp only [D_sq]
        rw [JmapEq_comp]
        exact DFunLike.congr_fun (JmapEq_congr (RingHom.id_comp _) A (fKL A) _ rfl) D
      rw [← hback, hE₁_sq, J.lam_apply, map_sub, JmapEq_zeta, J.lam_apply]
      congr 2
    obtain ⟨E₀, h2D⟩ := two_nsmul_mem_lam_of_quad_baseChange hirr hζ D hDL_mem
    have hζ_prim : IsPrimitiveRoot ζ r :=
      IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζ hζ1)
    obtain ⟨Q_D, hrD⟩ := exists_eq_lam_nsmul hζ_prim D
    obtain ⟨m, hm⟩ := hodd.out
    refine ⟨(m + 1) • E₀ - Q_D, ?_⟩
    rw [map_sub, map_nsmul, ← h2D, ← hrD, ← mul_nsmul,
      show 2 * (m + 1) = r + 1 by omega, add_nsmul, one_nsmul, add_sub_cancel_left]
  · -- Case 2: `X ^ 2 - C A` is reducible over `K`; `A = b ^ 2` for some `b ∈ K`:
    obtain ⟨b, rfl⟩ := exists_sq_eq_of_not_irreducible hirr
    have hb_pow : algebraMap K E (b ^ 2) = (algebraMap K E b) ^ 2 := map_pow (algebraMap K E) b 2
    have hdiv_KE : ∃ Q₀ : J E r ((algebraMap K E b) ^ 2),
        JmapEq (algebraMap K E) (b ^ 2) ((algebraMap K E b) ^ 2) hb_pow D = r • Q₀ := by
      refine ⟨JmapEq (RingHom.id E) (algebraMap K E (b ^ 2)) ((algebraMap K E b) ^ 2)
        hb_pow Q_E, ?_⟩
      have hid_comp : JmapEq (RingHom.id E) (algebraMap K E (b ^ 2)) ((algebraMap K E b) ^ 2)
          hb_pow (J.map (algebraMap K E) D) =
          JmapEq (algebraMap K E) (b ^ 2) ((algebraMap K E b) ^ 2) hb_pow D := by
        change JmapEq (RingHom.id E) (algebraMap K E (b ^ 2)) ((algebraMap K E b) ^ 2) hb_pow
          (JmapEq (algebraMap K E) (b ^ 2) (algebraMap K E (b ^ 2)) rfl D) = _
        rw [JmapEq_comp]
        exact DFunLike.congr_fun (JmapEq_congr (RingHom.id_comp _) (b ^ 2) _ _ hb_pow) D
      rw [← hid_comp, hQE, map_nsmul]
    exact descent_injective_split_of_divisible hζ hζ1 D hD hdiv_KE

section BridgeTargets

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

set_option linter.unusedVariables false in
/-- **G03w reduced to geometric `r`-divisibility of `J` (`GeomDivisible`).** Matches the binders
and conclusion of `G03w_descent_injective_J` in the bridge specification word for word,
assuming `GeomDivisible (Kg r) r (A : Kg r)`. -/
theorem G03w_descent_injective_J_of_geomDivisible (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (ζ : Kg r)
    (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1) [IsSmooth (Kg r) r (A : Kg r)]
    (hdiv : GeomDivisible (Kg r) r (A : Kg r))
    (D : J (Kg r) r (A : Kg r)) (hD : J.descent D = 0) : ∃ D₁, D = J.lam ζ hζ D₁ :=
  descent_injective_of_geomDivisible hdiv hζ hζ1 D hD

set_option linter.unusedVariables false in
/-- **G13w reduced to geometric `r`-divisibility of `J` (`GeomDivisible`).** Matches the binders
and conclusion of `G13w_descent_injective_J_local` in the bridge specification word for word,
assuming `GeomDivisible (Kl r) r (A : Kl r)`. -/
theorem G13w_descent_injective_J_local_of_geomDivisible (h7 : 7 ≤ r) (A : ℤ)
    (hA : legendreSym r A = -1) [IsSmooth (Kl r) r (A : Kl r)]
    (hdiv : GeomDivisible (Kl r) r (A : Kl r))
    (ζ : Kl r) (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1)
    (D : J (Kl r) r (A : Kl r)) (hD : J.descent D = 0) : ∃ D₁, D = J.lam ζ hζ D₁ :=
  descent_injective_of_geomDivisible hdiv hζ hζ1 D hD

end BridgeTargets

end GenFermat.Bridge
