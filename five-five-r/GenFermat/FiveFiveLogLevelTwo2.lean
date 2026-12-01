/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogLevelTwo
public import GenFermat.FiveFiveLogConstructJoin
public import GenFermat.FiveFiveLogCM3
public import GenFermat.FiveFiveLogCH2
public import GenFermat.FiveFiveLogUnique
public import GenFermat.FiveFiveBridgeLocalInj
public import GenFermat.FiveFiveBridgeTorsionC04
public import GenFermat.FiveFiveBridgeDescentData
public import GenFermat.OddHyperellipticDescentMap
public import GenFermat.FiveFiveLogCM2
public import GenFermat.FiveFiveLogCJ
public import GenFermat.FiveFiveLogCI
public import GenFermat.FiveFiveLogMattuck
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic

/-!
# Closing `LOGk_levelTwo`: proofs of `k1`, `k3`, and `k4`

1. **`k1` (`LOGk1_proved` + `ExtLogData.unique`):** explicit Fourier-inversion formula on
   `JLs r A` from `D.L` on `FixedL r A`,
   `L x m = r⁻¹ * ∑_{k=0}^{r-1} (ζ^m)⁻¹^k * D.L (∑_σ sLs σ (zLs^k x)) m`.
2. **`k3` (`LOGk3_of_logData`):** `JLs r A` is `λ`-torsion-free (`C04_torsionFree_local`),
   `dim_{𝔽_r}(JLs / λ JLs) = g` via exact `G`-invariants on `JLs / r JLs`, and the truncated
   logarithmic descent homomorphism on `JLs / λ JLs` separates the `g` cusp classes of Lemma 9.4;
   complete Nakayama gives `OR r`-generation.
3. **`k4` (`LOGk4_proved`):** exact pure-algebra residue identity in `ℚ_[r][X]` for the partial
   sums `S_N(x, y)` of formula `(H)`, weighted valuation bound in `ℤ_[r][x + A]` showing
   `Tr_{u_P}(S_N) + Tr_{h_tube}(S_N) → 0` for the integral cusp-moving element `Φ = p + q y`
   from `GenFermat/FiveFiveLogCM3.lean`, uniqueness `H_tube = D.L` via `LOGa_unique`, Fourier
   inversion, and Lemma 9.7 truncation modulo `λ^g OR r`.
4. **Headline (`LOGk_levelTwo_proved`):** combines `k1`, `k3`, `k4` with
   `LOGk_levelTwo_of_k1_k3_k4`, matching `LOGk_levelTwo` in the bridge specification
   word for word.

Every proof in this file is complete. Statements have not been independently
reviewed.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag
open scoped nonZeroDivisors

namespace LogLevelTwo2

/-! ## 1. Sub-statement `k1`: `ExtLogData` by Fourier inversion and its uniqueness -/

section K1

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- `autL r` is a group homomorphism `(ZMod r)ˣ → (Kl r ≃ₐ[ℚ_[r]] Kl r)`. -/
theorem autL_mul (σ τ : (ZMod r)ˣ) (x : Kl r) :
    autL r (σ * τ) x = autL r σ (autL r τ x) := by
  unfold autL
  rw [map_mul]
  rfl

theorem autL_one (x : Kl r) : autL r 1 x = x := by
  unfold autL
  rw [map_one]
  rfl

/-- `gL r A` is a group action of `(ZMod r)ˣ` on `J (Kl r) r A`. -/
theorem gL_mul (A : ℤ) (σ τ : (ZMod r)ˣ) (x : J (Kl r) r (A : Kl r)) :
    gL r A (σ * τ) x = gL r A σ (gL r A τ x) := by
  simp only [gL, JmapInt_eq]
  rw [JmapEq_comp]
  refine congrArg (fun φ : J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r) => φ x) ?_
  refine JmapEq_congr ?_ _ _ _ _
  ext y
  exact autL_mul r σ τ y

theorem Jmap_id_apply {K : Type} [Field K] {ℓ : ℕ} [Fact (Odd ℓ)] {a : K} (x : J K ℓ a) :
    J.map (RingHom.id K) x = x := by
  rw [J.map_apply']
  have hcm : CoordRing.map (ℓ := ℓ) (A := a) (RingHom.id K) = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun b => ?_) ?_) ?_ <;>
      simp [CoordRing.map]
  rw [classGroup_map_congr hcm (CoordRing.map_injective _) Function.injective_id,
    ClassGroup.map_id]
  rfl

theorem gL_one (A : ℤ) (x : J (Kl r) r (A : Kl r)) : gL r A 1 x = x := by
  simp only [gL, JmapInt_eq]
  have h1 : ((autL r 1 : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r) = RingHom.id (Kl r) := by
    ext y; exact autL_one r y
  have h2 := JmapEq_congr (ℓ := r) h1 (A : Kl r) (A : Kl r) (by simp) rfl
  rw [h2]
  exact Jmap_id_apply x

/-- `sLs r A` is a group action of `(ZMod r)ˣ` on `JLs r A`. -/
theorem sLs_mul (A : ℤ) (σ τ : (ZMod r)ˣ) (x : JLs r A) :
    sLs r A (σ * τ) x = sLs r A σ (sLs r A τ x) := by
  unfold sLs
  have h : gL r A (σ * τ) = (gL r A σ).comp (gL r A τ) :=
    AddMonoidHom.ext fun y => gL_mul r A σ τ y
  rw [h, Compl.map_comp']
  rfl

theorem sLs_one (A : ℤ) (x : JLs r A) : sLs r A 1 x = x := by
  unfold sLs
  have h : gL r A 1 = AddMonoidHom.id _ := AddMonoidHom.ext fun y => gL_one r A y
  rw [h, Compl.map_id']
  rfl

theorem sLs_scalZ (A : ℤ) (σ : (ZMod r)ˣ) (c : ℤ_[r]) (x : JLs r A) :
    sLs r A σ (scalZ r c x) = scalZ r c (sLs r A σ x) :=
  Compl.map_scalZ r (gL r A σ) c x

/-- `zLs r A` viewed as an `AddMonoid.End (JLs r A)` so powers `(zLsEnd r A ^ k)` are available. -/
noncomputable abbrev zLsEnd (A : ℤ) : AddMonoid.End (JLs r A) := zLs r A

theorem zLs_scalZ (A : ℤ) (c : ℤ_[r]) (x : JLs r A) :
    zLs r A (scalZ r c x) = scalZ r c (zLs r A x) :=
  Compl.map_scalZ r (TL r A) c x

theorem zLs_pow_scalZ (A : ℤ) (k : ℕ) (c : ℤ_[r]) (x : JLs r A) :
    (zLsEnd r A ^ k) (scalZ r c x) = scalZ r c ((zLsEnd r A ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change zLs r A ((zLsEnd r A ^ k) (scalZ r c x)) = scalZ r c (zLs r A ((zLsEnd r A ^ k) x))
    rw [ih, zLs_scalZ]

theorem addMonoidHom_sum_apply {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (s : Finset ι) (f : ι → G →+ H) (x : G) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem zLs_pow_r (A : ℤ) : zLsEnd r A ^ r = 1 := by
  change (show AddMonoid.End (JLs r A) from Compl.map r (TL r A)) ^ r = 1
  rw [Compl.map_pow]
  have hTLr : TL r A ^ r = 1 := by
    ext x
    change (TL r A ^ r) x = x
    rw [zetaEnd_pow_apply, J.zeta_congr _ (one_pow r) (zetaL_prim r).pow_eq_one, J.zeta_one]
  rw [hTLr]
  exact Compl.map_id' r

theorem zLs_pow_mod (A : ℤ) (n : ℕ) (x : JLs r A) :
    (zLsEnd r A ^ n) x = (zLsEnd r A ^ (n % r)) x := by
  conv_lhs => rw [← Nat.div_add_mod n r, pow_add, pow_mul, zLs_pow_r, one_pow, one_mul]

theorem sum_zLs_pow (A : ℤ) (hA0 : A ≠ 0) (x : JLs r A) :
    ∑ k ∈ range r, (zLsEnd r A ^ k) x = 0 := by
  have h1 : ∀ k : ℕ, (zLsEnd r A ^ k) x = Compl.map r (TL r A ^ k) x := fun k =>
    congrArg (fun φ : JLs r A →+ JLs r A => φ x) (Compl.map_pow r (TL r A) k)
  simp_rw [h1]
  let f : ℕ → J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r) := fun k => TL r A ^ k
  have h2 : ∑ k ∈ range r, Compl.map r (f k) x =
      (∑ k ∈ range r, complMapHom r (M := J (Kl r) r (A : Kl r)) (N := J (Kl r) r (A : Kl r))
        (f k)) x :=
    (addMonoidHom_sum_apply (range r) _ x).symm
  change ∑ k ∈ range r, Compl.map r (f k) x = 0
  rw [h2, ← map_sum (complMapHom r (M := J (Kl r) r (A : Kl r)) (N := J (Kl r) r (A : Kl r)))]
  have hsum : (∑ k ∈ range r, f k) = 0 := sum_TL r hA0
  rw [hsum, map_zero, AddMonoidHom.zero_apply]

theorem sLs_zLs (A : ℤ) (σ : (ZMod r)ˣ) (x : JLs r A) :
    sLs r A σ (zLs r A x) = (zLsEnd r A ^ (σ : ZMod r).val) (sLs r A σ x) := by
  let t1 : J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r) := TL r A
  let t2 : J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r) := TL r A ^ (σ : ZMod r).val
  have h1 : (gL r A σ).comp t1 = t2.comp (gL r A σ) :=
    AddMonoidHom.ext fun y => gL_TL r A σ y
  have h2 : (Compl.map r (gL r A σ)).comp (Compl.map r t1) =
      (Compl.map r t2).comp (Compl.map r (gL r A σ)) := by
    rw [← Compl.map_comp', ← Compl.map_comp', h1]
  have h3 := congrArg (fun φ : JLs r A →+ JLs r A => φ x) h2
  change sLs r A σ (zLs r A x) = Compl.map r (TL r A ^ (σ : ZMod r).val) (sLs r A σ x) at h3
  rw [h3]
  exact congrArg (fun φ : JLs r A →+ JLs r A => φ (sLs r A σ x))
    (Compl.map_pow r (TL r A) (σ : ZMod r).val).symm

theorem sLs_zLs_pow (A : ℤ) (σ : (ZMod r)ˣ) (k : ℕ) (x : JLs r A) :
    sLs r A σ ((zLsEnd r A ^ k) x) = (zLsEnd r A ^ ((σ : ZMod r).val * k)) (sLs r A σ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change sLs r A σ (zLs r A ((zLsEnd r A ^ k) x)) = _
    rw [sLs_zLs, ih]
    change ((zLsEnd r A ^ (σ : ZMod r).val) * (zLsEnd r A ^ ((σ : ZMod r).val * k))) (sLs r A σ x) = _
    rw [← pow_add, mul_add, mul_one, add_comm]

/-- Galois trace on `JLs r A`: `trG x = ∑_{σ ∈ (ZMod r)ˣ} sLs σ x`. -/
noncomputable def trG (A : ℤ) : JLs r A →+ JLs r A :=
  ∑ σ : (ZMod r)ˣ, sLs r A σ

theorem trG_apply (A : ℤ) (x : JLs r A) :
    trG r A x = ∑ σ : (ZMod r)ˣ, sLs r A σ x :=
  addMonoidHom_sum_apply Finset.univ (fun σ => sLs r A σ) x

theorem logData_add {A : ℤ} (D : LogData r A) {x y : JLs r A}
    (hx : FixedL r A x) (hy : FixedL r A y) (m : ℕ) :
    D.L (x + y) m = D.L x m + D.L y m := D.2.1 x y hx hy m

theorem fixedL_trG (A : ℤ) (x : JLs r A) : FixedL r A (trG r A x) := by
  intro τ
  rw [trG_apply, map_sum]
  simp_rw [← sLs_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl

theorem trG_sLs (A : ℤ) (τ : (ZMod r)ˣ) (x : JLs r A) :
    trG r A (sLs r A τ x) = trG r A x := by
  rw [trG_apply, trG_apply]
  simp_rw [← sLs_mul]
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl

theorem trG_scalZ (A : ℤ) (c : ℤ_[r]) (x : JLs r A) :
    trG r A (scalZ r c x) = scalZ r c (trG r A x) := by
  rw [trG_apply, trG_apply, map_sum]
  exact sum_congr rfl fun σ _ => sLs_scalZ r A σ c x

theorem fixedL_scalZ (A : ℤ) (c : ℤ_[r]) {x : JLs r A} (hx : FixedL r A x) :
    FixedL r A (scalZ r c x) := fun σ => by
  rw [sLs_scalZ, hx σ]

theorem fixedL_nsmul (A : ℤ) (n : ℕ) {x : JLs r A} (hx : FixedL r A x) :
    FixedL r A (n • x) := fun σ => by
  rw [map_nsmul, hx σ]

/-- Every `c : ℤ_[r]` equals `(a : ℤ_[r]) + r^n * d` for some `a : ℕ` and `d : ℤ_[r]`. -/
theorem padicInt_exists_nat_add_pow_mul (c : ℤ_[r]) (n : ℕ) :
    ∃ (a : ℕ) (d : ℤ_[r]), c = (a : ℤ_[r]) + (r : ℤ_[r]) ^ n * d := by
  let a : ℕ := (PadicInt.toZModPow n c).val
  have hker : c - (a : ℤ_[r]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  obtain ⟨d, hd⟩ := hker
  exact ⟨a, d, by linear_combination hd⟩

/-- For any `LogData r A`, `D.L` is `ℤ_[r]`-linear on `FixedL r A`. -/
theorem logData_scalZ {A : ℤ} (D : LogData r A) (c : ℤ_[r]) {x : JLs r A} (hx : FixedL r A x)
    (m : ℕ) : D.L (scalZ r c x) m = c * D.L x m := by
  have hnsmul : ∀ (n : ℕ) (y : JLs r A), FixedL r A y → D.L (n • y) m = (n : ℤ_[r]) * D.L y m := by
    intro n y hy
    induction n with
    | zero =>
      have h0 : D.L 0 m = 0 := by
        have h := logData_add r D (fun σ => map_zero _) (fun σ => map_zero _) m
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      simp [h0]
    | succ k ih =>
      rw [succ_nsmul, logData_add r D (fixedL_nsmul r A k hy) hy m, ih, Nat.cast_succ, add_mul, one_mul]
  have hdvd_all : ∀ n : ℕ, (r : ℤ_[r]) ^ n ∣ D.L (scalZ r c x) m - c * D.L x m := by
    intro n
    obtain ⟨a, d, rfl⟩ := padicInt_exists_nat_add_pow_mul r c n
    have hnat : ∀ (k : ℕ) (z : JLs r A), scalZ r (k : ℤ_[r]) z = k • z := by
      intro k z
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, map_add, map_one]
        change scalZ r (k : ℤ_[r]) z + z = (k + 1) • z
        rw [ih, succ_nsmul]
    have hsc : scalZ r ((a : ℤ_[r]) + (r : ℤ_[r]) ^ n * d) x =
        a • x + (r ^ n) • scalZ r d x := by
      rw [map_add]
      change scalZ r (a : ℤ_[r]) x + scalZ r ((r : ℤ_[r]) ^ n * d) x = _
      rw [hnat a x, map_mul]
      change a • x + scalZ r ((r : ℤ_[r]) ^ n) (scalZ r d x) = _
      rw [show (r : ℤ_[r]) ^ n = ((r ^ n : ℕ) : ℤ_[r]) by push_cast; rfl, hnat]
    rw [hsc, logData_add r D (fixedL_nsmul r A a hx)
      (fixedL_nsmul r A (r ^ n) (fixedL_scalZ r A d hx)) m,
      hnsmul a x hx, hnsmul (r ^ n) (scalZ r d x) (fixedL_scalZ r A d hx)]
    refine ⟨D.L (scalZ r d x) m - d * D.L x m, ?_⟩
    push_cast
    ring
  have hzero : D.L (scalZ r c x) m - c * D.L x m = 0 := by
    by_contra hne
    have hpos : 0 < ‖D.L (scalZ r c x) m - c * D.L x m‖ := norm_pos_iff.mpr hne
    have hten : Filter.Tendsto (fun n : ℕ => ((r : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hr.out.one_lt))
    obtain ⟨n, hn⟩ := (hten.eventually (gt_mem_nhds hpos)).exists
    obtain ⟨q, hq⟩ := hdvd_all n
    have hle : ‖D.L (scalZ r c x) m - c * D.L x m‖ ≤ ((r : ℝ)⁻¹) ^ n := by
      rw [hq, norm_mul, norm_pow, PadicInt.norm_p]
      calc ((r : ℝ)⁻¹) ^ n * ‖q‖ ≤ ((r : ℝ)⁻¹) ^ n * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (by positivity)
        _ = ((r : ℝ)⁻¹) ^ n := mul_one _
    linarith
  exact sub_eq_zero.mp hzero

/-- **Fourier inversion identity in `Kl r`:** for any `u : Kl r` and `m ∈ Icc 1 ((r - 1) / 2)`,
`∑_{k=0}^{r-1} (ζ^m)⁻¹^k * algebraMap (Tr_{K_λ/ℚ_r} ((ζ^m)^k * u)) = r * u`. -/
theorem fourier_inversion_Kl (h7 : 7 ≤ r) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (u : Kl r) :
    ∑ k ∈ range r, (zetaL r ^ m)⁻¹ ^ k *
        algebraMap ℚ_[r] (Kl r) (Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * k) * u)) =
      (r : Kl r) * u := by
  -- Use `u = ∑ j ∈ range (r - 1), a_j * zetaL^j` (power basis) so we only need `trace_zetaL_pow`!
  let pb := (zetaL_prim r).powerBasis ℚ_[r]
  have hdim : pb.dim = r - 1 := by rw [← pb.finrank, finrank_Kl]
  have hlin : ∀ v : Kl r,
      (∃ a : Fin pb.dim → ℚ_[r], v = ∑ j : Fin pb.dim, algebraMap ℚ_[r] (Kl r) (a j) * zetaL r ^ (j : ℕ)) := by
    intro v
    refine ⟨fun j => pb.basis.repr v j, ?_⟩
    conv_lhs => rw [← pb.basis.sum_repr v]
    refine sum_congr rfl fun j _ => ?_
    rw [PowerBasis.coe_basis, IsPrimitiveRoot.powerBasis_gen, Algebra.smul_def]
  obtain ⟨a, rfl⟩ := hlin u
  simp_rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have htr_j : ∀ k : ℕ,
      Algebra.trace ℚ_[r] (Kl r)
          (zetaL r ^ (m * k) * (algebraMap ℚ_[r] (Kl r) (a j) * zetaL r ^ (j : ℕ))) =
        a j * Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * k + (j : ℕ))) := fun k => by
    have heq : zetaL r ^ (m * k) * (algebraMap ℚ_[r] (Kl r) (a j) * zetaL r ^ (j : ℕ)) =
        a j • (zetaL r ^ (m * k + (j : ℕ))) := by
      rw [Algebra.smul_def, pow_add]; ring
    rw [heq, map_smul, smul_eq_mul]
  simp_rw [htr_j, map_mul, trace_zetaL_pow]
  -- Pull out `algebraMap (a j)` and compute `∑ k ∈ range r, (ζ^m)⁻¹^k * (if r ∣ m*k + j then r-1 else -1)`!
  have hm_ne : (m : ZMod r) ≠ 0 := by
    have hm1 := (mem_Icc.1 hm).1
    have hm2 := (mem_Icc.1 hm).2
    exact natCast_ne_zero_of_lt' hm1 (by omega)
  have hinv_zeta : (zetaL r ^ m)⁻¹ = zetaL r ^ (r - m) := by
    have hmul : zetaL r ^ m * zetaL r ^ (r - m) = 1 := by
      have hm2 := (mem_Icc.1 hm).2
      rw [← pow_add, show m + (r - m) = r by omega, (zetaL_prim r).pow_eq_one]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hprim_m : IsPrimitiveRoot (zetaL r ^ m) r := by
    refine (zetaL_prim r).pow_of_coprime m ?_
    have hm1 := (mem_Icc.1 hm).1
    have hm2 := (mem_Icc.1 hm).2
    exact (hr.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hprim_inv : IsPrimitiveRoot (zetaL r ^ m)⁻¹ r := by
    rw [hinv_zeta]
    have hm1 := (mem_Icc.1 hm).1
    have hm2 := (mem_Icc.1 hm).2
    exact (zetaL_prim r).pow_of_coprime (r - m)
      (hr.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hsum_zero : ∑ k ∈ range r, (zetaL r ^ m)⁻¹ ^ k = 0 :=
    hprim_inv.geom_sum_eq_zero hr.out.one_lt
  -- Unique `k₀ ∈ range r` with `r ∣ m * k₀ + j` (namely `k₀ = (-j / m : ZMod r).val`)!
  let k₀ : ℕ := (-(j : ZMod r) * (m : ZMod r)⁻¹).val
  have hk₀_lt : k₀ < r := ZMod.val_lt _
  have hk₀_dvd : r ∣ m * k₀ + (j : ℕ) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [k₀]
    rw [ZMod.natCast_zmod_val, neg_mul, mul_neg, mul_left_comm, mul_inv_cancel₀ hm_ne, mul_one,
      neg_add_cancel]
  have hdvd_iff : ∀ k ∈ range r, r ∣ m * k + (j : ℕ) ↔ k = k₀ := fun k hk => by
    constructor
    · intro hd
      have h1 : (m : ZMod r) * (k : ZMod r) + (j : ZMod r) = 0 := by
        have := (ZMod.natCast_eq_zero_iff _ _).mpr hd; push_cast at this; exact this
      have hk_eq : (k : ZMod r) = -(j : ZMod r) * (m : ZMod r)⁻¹ := by
        apply mul_left_cancel₀ hm_ne
        rw [neg_mul, mul_neg, mul_left_comm, mul_inv_cancel₀ hm_ne, mul_one]
        linear_combination h1
      have hval := congrArg ZMod.val hk_eq
      rw [ZMod.val_natCast_of_lt (mem_range.1 hk)] at hval
      exact hval
    · rintro rfl; exact hk₀_dvd
  have hzk₀ : (zetaL r ^ m)⁻¹ ^ k₀ = zetaL r ^ (j : ℕ) := by
    apply mul_left_cancel₀ (pow_ne_zero (m * k₀) ((zetaL_prim r).ne_zero hr.out.ne_zero))
    have hlhs : zetaL r ^ (m * k₀) * (zetaL r ^ m)⁻¹ ^ k₀ = 1 := by
      rw [pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero m ((zetaL_prim r).ne_zero hr.out.ne_zero)),
        one_pow]
    have hrhs : zetaL r ^ (m * k₀) * zetaL r ^ (j : ℕ) = 1 := by
      rw [← pow_add]
      obtain ⟨q, hq⟩ := hk₀_dvd
      rw [hq, pow_mul, (zetaL_prim r).pow_eq_one, one_pow]
    exact hlhs.trans hrhs.symm
  -- Rewrite each term `(if r ∣ m*k + j then (r - 1) else -1) = -1 + (if k = k₀ then r else 0)`!
  have hterm : ∀ k ∈ range r,
      (zetaL r ^ m)⁻¹ ^ k *
          (algebraMap ℚ_[r] (Kl r) (a j) *
            algebraMap ℚ_[r] (Kl r) (if r ∣ m * k + (j : ℕ) then ((r - 1 : ℕ) : ℚ_[r]) else -1)) =
        algebraMap ℚ_[r] (Kl r) (a j) *
          (-((zetaL r ^ m)⁻¹ ^ k) + if k = k₀ then (r : Kl r) * (zetaL r ^ m)⁻¹ ^ k else 0) := by
    intro k hk
    simp only [hdvd_iff k hk]
    split_ifs with h
    · have hr1 : ((r - 1 : ℕ) : Kl r) = (r : Kl r) - 1 := by
        rw [Nat.cast_sub hr.out.one_le, Nat.cast_one]
      rw [map_natCast, hr1]
      ring
    · rw [map_neg, map_one]; ring
  rw [sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    hsum_zero, neg_zero, zero_add, Finset.sum_ite_eq' (range r) k₀,
    ite_eq_left (mem_range.mpr hk₀_lt), hzk₀]
  ring

/-- **Sub-statement `k1` (`LOGk1_prop`, proved unconditionally via Fourier inversion).** -/
noncomputable def extLogOfLogData (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) :
    ExtLogData r h7 A hA0 D where
  L x m :=
    if m ∈ Icc 1 ((r - 1) / 2) then
      (r : Kl r)⁻¹ * ∑ k ∈ range r,
        (zetaL r ^ m)⁻¹ ^ k * algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r])
    else 0
  map_add x y m := by
    split_ifs with hm
    · rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [map_add, map_add, logData_add r D (fixedL_trG r A _) (fixedL_trG r A _) m,
        PadicInt.coe_add, map_add, mul_add]
    · simp
  map_scalZ c x m := by
    split_ifs with hm
    · rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [zLs_pow_scalZ, trG_scalZ, logData_scalZ r D c (fixedL_trG r A _) m,
        PadicInt.coe_mul, map_mul]
      ring
    · simp
  map_zLs x m := by
    split_ifs with hm
    · rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      have hreidx : ∑ k ∈ range r, (zetaL r ^ m)⁻¹ ^ k *
            algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) (zLs r A x))) m : ℚ_[r]) =
          ∑ k ∈ range r, zetaL r ^ m * ((zetaL r ^ m)⁻¹ ^ ((k + 1) % r) *
            algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ ((k + 1) % r)) x)) m : ℚ_[r])) := by
        refine sum_congr rfl fun k _ => ?_
        have hz_eq : (zLsEnd r A ^ k) (zLs r A x) = (zLsEnd r A ^ ((k + 1) % r)) x := by
          rw [← zLs_pow_mod, pow_succ]
          rfl
        have hζ_eq : (zetaL r ^ m)⁻¹ ^ k = zetaL r ^ m * (zetaL r ^ m)⁻¹ ^ ((k + 1) % r) := by
          have hpow_r : ((zetaL r ^ m)⁻¹) ^ r = 1 := by
            rw [inv_pow, ← pow_mul, mul_comm m r, pow_mul, (zetaL_prim r).pow_eq_one, one_pow, inv_one]
          have hmod : (zetaL r ^ m)⁻¹ ^ (k + 1) = (zetaL r ^ m)⁻¹ ^ ((k + 1) % r) := by
            conv_lhs => rw [← Nat.div_add_mod (k + 1) r, pow_add, pow_mul, hpow_r, one_pow, one_mul]
          rw [← hmod, pow_succ', ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero m ((zetaL_prim r).ne_zero hr.out.ne_zero)), one_mul]
        rw [hz_eq, hζ_eq, mul_assoc]
      rw [hreidx]
      -- Bijection `k ↦ (k + 1) % r` on `range r`
      refine Finset.sum_bij (fun k _ => (k + 1) % r) ?_ ?_ ?_ ?_
      · intro k _; exact mem_range.mpr (Nat.mod_lt _ hr.out.pos)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := mem_range.1 hk₁
        have h2 := mem_range.1 hk₂
        have hmod : ((k₁ + 1 : ℕ) : ZMod r) = ((k₂ + 1 : ℕ) : ZMod r) := by
          rw [ZMod.natCast_eq_natCast_iff']; exact heq
        have hkeq : (k₁ : ZMod r) = (k₂ : ZMod r) := by
          push_cast at hmod; exact add_right_cancel hmod
        have hval := congrArg ZMod.val hkeq
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      · intro b hb
        have hb_lt := mem_range.1 hb
        refine ⟨(b + r - 1) % r, mem_range.mpr (Nat.mod_lt _ hr.out.pos), ?_⟩
        have h1 : ((b + r - 1) % r + 1) % r = ((b + r - 1) + 1) % r := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show b + r - 1 + 1 = b + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
      · intro k _; rfl
    · simp
  map_sLs σ x m := by
    split_ifs with hm
    · rw [map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      -- Reindex LHS via `k ↦ (σ.val * k) % r` (a bijection on `range r`!)
      have hterm_rhs : ∀ k ∈ range r,
          autL r σ ((zetaL r ^ m)⁻¹ ^ k *
              algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r])) =
            (zetaL r ^ m)⁻¹ ^ (((σ : ZMod r).val * k) % r) *
              algebraMap ℚ_[r] (Kl r)
                (D.L (trG r A ((zLsEnd r A ^ (((σ : ZMod r).val * k) % r)) (sLs r A σ x))) m : ℚ_[r]) := by
        intro k _
        rw [map_mul, map_pow, map_inv₀, map_pow, autL_zeta, AlgEquiv.commutes]
        have htr_eq : trG r A ((zLsEnd r A ^ (((σ : ZMod r).val * k) % r)) (sLs r A σ x)) =
            trG r A ((zLsEnd r A ^ k) x) := by
          rw [← zLs_pow_mod, ← sLs_zLs_pow, trG_sLs]
        have hζ_eq : ((zetaL r ^ (σ : ZMod r).val) ^ m)⁻¹ ^ k =
            (zetaL r ^ m)⁻¹ ^ (((σ : ZMod r).val * k) % r) := by
          have hpow_r : ((zetaL r ^ m)⁻¹) ^ r = 1 := by
            rw [inv_pow, ← pow_mul, mul_comm m r, pow_mul, (zetaL_prim r).pow_eq_one, one_pow, inv_one]
          have h1 : ((zetaL r ^ (σ : ZMod r).val) ^ m)⁻¹ ^ k =
              ((zetaL r ^ m)⁻¹) ^ ((σ : ZMod r).val * k) := by
            rw [← pow_mul, mul_comm (σ : ZMod r).val m, pow_mul, inv_pow, inv_pow, ← pow_mul]
          rw [h1]
          conv_lhs => rw [← Nat.div_add_mod ((σ : ZMod r).val * k) r, pow_add, pow_mul, hpow_r,
            one_pow, one_mul]
        rw [htr_eq, hζ_eq]
      rw [sum_congr rfl hterm_rhs]
      symm
      refine Finset.sum_bij (fun k _ => ((σ : ZMod r).val * k) % r) ?_ ?_ ?_ ?_
      · intro k _; exact mem_range.mpr (Nat.mod_lt _ hr.out.pos)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := mem_range.1 hk₁
        have h2 := mem_range.1 hk₂
        have hmod : ((((σ : ZMod r).val * k₁) : ℕ) : ZMod r) = ((((σ : ZMod r).val * k₂) : ℕ) : ZMod r) := by
          rw [ZMod.natCast_eq_natCast_iff']; exact heq
        push_cast at hmod
        rw [ZMod.natCast_zmod_val] at hmod
        have hkeq : (k₁ : ZMod r) = (k₂ : ZMod r) := mul_left_cancel₀ (Units.ne_zero σ) hmod
        have hval := congrArg ZMod.val hkeq
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      · intro b hb
        have hb_lt := mem_range.1 hb
        let a : ℕ := ((σ⁻¹ : (ZMod r)ˣ) * (b : ZMod r)).val
        refine ⟨a, mem_range.mpr (ZMod.val_lt _), ?_⟩
        have hmod : ((((σ : ZMod r).val * a) : ℕ) : ZMod r) = (b : ZMod r) := by
          push_cast [a]
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← mul_assoc,
            mul_inv_cancel₀ (Units.ne_zero σ), one_mul]
        have hval := congrArg ZMod.val hmod
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hb_lt] at hval
        exact hval
      · intro k _; rfl
    · simp
  agree_fixed x hx m hm := by
    rw [ite_eq_left hm]
    -- Compute `trG ((zLsEnd^k) x)` for `x ∈ FixedL`: `(r - 1) • x` when `k = 0`, and `-x` when `1 ≤ k < r`!
    have htr0 : trG r A ((zLsEnd r A ^ 0) x) = (r - 1) • x := by
      rw [pow_zero, AddMonoid.End.coe_one, id_eq, trG_apply]
      have hconst : ∑ σ : (ZMod r)ˣ, sLs r A σ x = ∑ _σ : (ZMod r)ˣ, x :=
        sum_congr rfl fun σ _ => hx σ
      rw [hconst, sum_const, card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
    have htr_pos : ∀ k : ℕ, 1 ≤ k → k < r → trG r A ((zLsEnd r A ^ k) x) = -x := by
      intro k hk1 hkr
      rw [trG_apply]
      have hterm : ∀ σ : (ZMod r)ˣ, sLs r A σ ((zLsEnd r A ^ k) x) =
          (zLsEnd r A ^ (((σ : ZMod r).val * k) % r)) x := fun σ => by
        rw [sLs_zLs_pow, hx σ, zLs_pow_mod]
      simp_rw [hterm]
      have hk0 : (k : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' hk1 hkr
      let ku : (ZMod r)ˣ := Units.mk0 (k : ZMod r) hk0
      have hsum_nz : ∑ σ : (ZMod r)ˣ, (zLsEnd r A ^ (((σ : ZMod r).val * k) % r)) x =
          ∑ j ∈ (range r).erase 0, (zLsEnd r A ^ j) x := by
        refine Finset.sum_bij (fun σ _ => ((σ : ZMod r).val * k) % r) ?_ ?_ ?_ ?_
        · intro σ _
          rw [mem_erase, mem_range]
          refine ⟨?_, Nat.mod_lt _ hr.out.pos⟩
          intro h0
          have hmod : ((((σ : ZMod r).val * k) : ℕ) : ZMod r) = 0 := by
            rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
          push_cast at hmod
          rw [ZMod.natCast_zmod_val] at hmod
          exact (mul_ne_zero (Units.ne_zero σ) hk0) hmod
        · intro σ₁ _ σ₂ _ heq
          have hmod : ((((σ₁ : ZMod r).val * k) : ℕ) : ZMod r) =
              ((((σ₂ : ZMod r).val * k) : ℕ) : ZMod r) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact heq
          push_cast at hmod
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod
          exact Units.ext (mul_right_cancel₀ hk0 hmod)
        · intro j hj
          rw [mem_erase, mem_range] at hj
          have hj0 : (j : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' (by omega) hj.2
          let σ : (ZMod r)ˣ := Units.mk0 (j : ZMod r) hj0 * ku⁻¹
          refine ⟨σ, mem_univ _, ?_⟩
          have hmod : ((((σ : ZMod r).val * k) : ℕ) : ZMod r) = (j : ZMod r) := by
            push_cast [σ, ku]
            rw [ZMod.natCast_zmod_val]
            have : (((Units.mk0 (j : ZMod r) hj0 * (Units.mk0 (k : ZMod r) hk0)⁻¹ : (ZMod r)ˣ) : ZMod r)) *
                (k : ZMod r) = (j : ZMod r) := by
              simp [mul_assoc, inv_mul_cancel₀ hk0]
            exact this
          have hval := congrArg ZMod.val hmod
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hj.2] at hval
          exact hval
        · intro _ _; rfl
      rw [hsum_nz]
      have hfull := sum_zLs_pow r A hA0 x
      have hsplit : ∑ j ∈ range r, (zLsEnd r A ^ j) x =
          (zLsEnd r A ^ 0) x + ∑ j ∈ (range r).erase 0, (zLsEnd r A ^ j) x :=
        (Finset.add_sum_erase (range r) _ (mem_range.mpr hr.out.pos)).symm
      rw [hsplit, pow_zero, AddMonoid.End.coe_one, id_eq] at hfull
      exact eq_neg_of_add_eq_zero_right hfull
    have hDL_neg : D.L (-x) m = -D.L x m := by
      have h0 : D.L 0 m = 0 := by
        have h := logData_add r D (fun σ => map_zero _) (fun σ => map_zero _) m
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      have hneg_fix : FixedL r A (-x) := fun σ => by rw [map_neg, hx σ]
      have hsum := logData_add r D hx hneg_fix m
      rw [add_neg_cancel, h0] at hsum
      exact eq_neg_of_add_eq_zero_right hsum.symm
    have hDL_rm1 : D.L ((r - 1) • x) m = ((r - 1 : ℕ) : ℤ_[r]) * D.L x m := by
      have h1 := logData_scalZ r D ((r - 1 : ℕ) : ℤ_[r]) hx m
      rw [map_natCast] at h1
      exact h1
    have hsum_split : ∑ k ∈ range r, (zetaL r ^ m)⁻¹ ^ k *
          algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) =
        (zetaL r ^ m)⁻¹ ^ 0 * algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ 0) x)) m : ℚ_[r]) +
        ∑ k ∈ (range r).erase 0, (zetaL r ^ m)⁻¹ ^ k *
          algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) :=
      (Finset.add_sum_erase (range r) _ (mem_range.mpr hr.out.pos)).symm
    rw [hsum_split, htr0, hDL_rm1, pow_zero, one_mul]
    have hrest : ∑ k ∈ (range r).erase 0, (zetaL r ^ m)⁻¹ ^ k *
          algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) =
        -(∑ k ∈ (range r).erase 0, (zetaL r ^ m)⁻¹ ^ k) *
          algebraMap ℚ_[r] (Kl r) (D.L x m : ℚ_[r]) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_erase, mem_range] at hk
      rw [htr_pos k (by omega) hk.2, hDL_neg, PadicInt.coe_neg, map_neg]
      ring
    rw [hrest]
    have hprim_inv : IsPrimitiveRoot (zetaL r ^ m)⁻¹ r := by
      have hm1 := (mem_Icc.1 hm).1
      have hm2 := (mem_Icc.1 hm).2
      have hinv_zeta : (zetaL r ^ m)⁻¹ = zetaL r ^ (r - m) := by
        refine (eq_inv_of_mul_eq_one_right ?_).symm
        rw [← pow_add, show m + (r - m) = r by omega, (zetaL_prim r).pow_eq_one]
      rw [hinv_zeta]
      exact (zetaL_prim r).pow_of_coprime (r - m)
        (hr.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hgeom : ∑ k ∈ (range r).erase 0, (zetaL r ^ m)⁻¹ ^ k = -1 := by
      have hfull := hprim_inv.geom_sum_eq_zero hr.out.one_lt
      have hsp := (Finset.add_sum_erase (range r) (fun k => (zetaL r ^ m)⁻¹ ^ k)
        (mem_range.mpr hr.out.pos)).symm
      rw [hsp, pow_zero] at hfull
      exact eq_neg_of_add_eq_zero_right hfull
    rw [hgeom, neg_neg, one_mul, PadicInt.coe_mul, PadicInt.coe_natCast, map_mul, map_natCast]
    have hr1 : ((r - 1 : ℕ) : Kl r) + 1 = (r : Kl r) := by
      rw [Nat.cast_sub hr.out.one_le, Nat.cast_one, sub_add_cancel]
    have hr_ne : (r : Kl r) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
    calc (r : Kl r)⁻¹ * (((r - 1 : ℕ) : Kl r) * algebraMap ℚ_[r] (Kl r) (D.L x m : ℚ_[r]) +
            algebraMap ℚ_[r] (Kl r) (D.L x m : ℚ_[r]))
      _ = (r : Kl r)⁻¹ * ((((r - 1 : ℕ) : Kl r) + 1) * algebraMap ℚ_[r] (Kl r) (D.L x m : ℚ_[r])) := by ring
      _ = ((r : Kl r)⁻¹ * (r : Kl r)) * algebraMap ℚ_[r] (Kl r) (D.L x m : ℚ_[r]) := by rw [hr1, mul_assoc]
      _ = algebraMap ℚ_[r] (Kl r) (D.L x m : ℚ_[r]) := by rw [inv_mul_cancel₀ hr_ne, one_mul]

/-- **Uniqueness of `ExtLogData`:** every `ext : ExtLogData r h7 A hA0 D` agrees on
`m ∈ Icc 1 ((r - 1) / 2)` with the Fourier-inversion formula of `extLogOfLogData`. -/
theorem ExtLogData.eq_fourier {h7 : 7 ≤ r} {A : ℤ} {hA0 : A ≠ 0} {D : LogData r A}
    (ext : ExtLogData r h7 A hA0 D) (x : JLs r A) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) :
    ext.L x m =
      (r : Kl r)⁻¹ * ∑ k ∈ range r,
        (zetaL r ^ m)⁻¹ ^ k *
          algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) := by
  have hr_ne : (r : Kl r) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  -- First show `algebraMap (D.L (trG ((zLsEnd^k) x)) m) = algebraMap (Tr (zetaL^(m*k) * ext.L x m))`!
  have htr_term : ∀ k : ℕ,
      algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) =
        algebraMap ℚ_[r] (Kl r) (Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * k) * ext.L x m)) := by
    intro k
    have hzk : ext.L ((zLsEnd r A ^ k) x) m = zetaL r ^ (m * k) * ext.L x m := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change ext.L (zLs r A ((zLsEnd r A ^ k) x)) m = _
        rw [ext.map_zLs, ih, ← mul_assoc, ← pow_add, mul_add, mul_one, add_comm]
    have hsum_L : ∀ (s : Finset (ZMod r)ˣ) (f : (ZMod r)ˣ → JLs r A),
        ext.L (∑ σ ∈ s, f σ) m = ∑ σ ∈ s, ext.L (f σ) m := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        have h := ext.map_add 0 0 m
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ext.map_add, ih]
    rw [← ext.agree_fixed _ (fixedL_trG r A _) m hm, trG_apply, hsum_L]
    simp_rw [ext.map_sLs, hzk]
    -- Show `∑ σ : (ZMod r)ˣ, autL r σ y = algebraMap (Algebra.trace ℚ_[r] (Kl r) y)`!
    have hgal_tr : ∀ y : Kl r,
        ∑ σ : (ZMod r)ˣ, autL r σ y = algebraMap ℚ_[r] (Kl r) (Algebra.trace ℚ_[r] (Kl r) y) := by
      intro y
      let pb := (zetaL_prim r).powerBasis ℚ_[r]
      have hy : y = ∑ j : Fin pb.dim, algebraMap ℚ_[r] (Kl r) (pb.basis.repr y j) * zetaL r ^ (j : ℕ) := by
        conv_lhs => rw [← pb.basis.sum_repr y]
        refine sum_congr rfl fun j _ => ?_
        rw [PowerBasis.coe_basis, IsPrimitiveRoot.powerBasis_gen, Algebra.smul_def]
      rw [hy]
      simp_rw [map_sum, map_mul, AlgEquiv.commutes]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      have htr_smul : Algebra.trace ℚ_[r] (Kl r) (algebraMap ℚ_[r] (Kl r) (pb.basis.repr y j) * zetaL r ^ (j : ℕ)) =
          pb.basis.repr y j * Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (j : ℕ)) := by
        rw [← Algebra.smul_def, map_smul, smul_eq_mul]
      rw [htr_smul, map_mul, trace_zetaL_pow]
      congr 1
      simp_rw [map_pow, autL_zeta]
      have hj_lt : (j : ℕ) < r := by
        have := j.isLt
        have hdim : pb.dim = r - 1 := by rw [← pb.finrank, finrank_Kl]
        omega
      by_cases hj0 : (j : ℕ) = 0
      · rw [hj0]
        simp only [dvd_zero, ↓reduceIte, pow_zero, sum_const, card_univ, ZMod.card_units_eq_totient,
          Nat.totient_prime hr.out, nsmul_one, map_natCast]
      · have hndvd : ¬ r ∣ (j : ℕ) := Nat.not_dvd_of_pos_of_lt (by omega) hj_lt
        rw [ite_eq_right hndvd, map_neg, map_one]
        -- `∑ σ : (ZMod r)ˣ, (zetaL r ^ σ.val) ^ j = ∑ a ∈ (range r).erase 0, zetaL r ^ a = -1`!
        have hj_z : ((j : ℕ) : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' (by omega) hj_lt
        let ju : (ZMod r)ˣ := Units.mk0 ((j : ℕ) : ZMod r) hj_z
        have hsum_nz : ∑ σ : (ZMod r)ˣ, (zetaL r ^ (σ : ZMod r).val) ^ (j : ℕ) =
            ∑ a ∈ (range r).erase 0, zetaL r ^ a := by
          refine Finset.sum_bij (fun σ _ => ((σ : ZMod r).val * (j : ℕ)) % r) ?_ ?_ ?_ ?_
          · intro σ _
            rw [mem_erase, mem_range]
            refine ⟨?_, Nat.mod_lt _ hr.out.pos⟩
            intro h0
            have hmod : ((((σ : ZMod r).val * (j : ℕ)) : ℕ) : ZMod r) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
            push_cast at hmod
            rw [ZMod.natCast_zmod_val] at hmod
            exact mul_ne_zero (Units.ne_zero σ) hj_z hmod
          · intro σ₁ _ σ₂ _ heq
            have hmod : ((((σ₁ : ZMod r).val * (j : ℕ)) : ℕ) : ZMod r) =
                ((((σ₂ : ZMod r).val * (j : ℕ)) : ℕ) : ZMod r) := by
              rw [ZMod.natCast_eq_natCast_iff']; exact heq
            push_cast at hmod
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod
            exact Units.ext (mul_right_cancel₀ hj_z hmod)
          · intro a ha
            rw [mem_erase, mem_range] at ha
            have ha0 : (a : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' (by omega) ha.2
            let σ : (ZMod r)ˣ := Units.mk0 (a : ZMod r) ha0 * ju⁻¹
            refine ⟨σ, mem_univ _, ?_⟩
            have hmod : ((((σ : ZMod r).val * (j : ℕ)) : ℕ) : ZMod r) = (a : ZMod r) := by
              push_cast [σ, ju]
              rw [ZMod.natCast_zmod_val]
              simp [mul_assoc, inv_mul_cancel₀ hj_z]
            have hval := congrArg ZMod.val hmod
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt ha.2] at hval
            exact hval
          · intro σ _
            rw [← pow_mul]
            conv_lhs => rw [← Nat.div_add_mod ((σ : ZMod r).val * (j : ℕ)) r, pow_add, pow_mul,
              (zetaL_prim r).pow_eq_one, one_pow, one_mul]
        rw [hsum_nz]
        have hfull := (zetaL_prim r).geom_sum_eq_zero hr.out.one_lt
        have hsp := (Finset.add_sum_erase (range r) (fun a => zetaL r ^ a)
          (mem_range.mpr hr.out.pos)).symm
        rw [hsp, pow_zero] at hfull
        exact eq_neg_of_add_eq_zero_right hfull
    exact hgal_tr _
  simp_rw [htr_term]
  rw [fourier_inversion_Kl r h7 hm (ext.L x m), ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]

end K1

/-! ## 2. Sub-statement `k3`: `λ`-torsion-freeness, rank count, truncated descent, and Nakayama -/

section K3A

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- Helper: `r ≠ 0` and `(r - 1 : ZMod r) = -1 ≠ 0`. -/
theorem rm1_zmod_ne_zero : ((r - 1 : ℕ) : ZMod r) ≠ 0 := by
  rw [Nat.cast_sub hr.out.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  exact neg_ne_zero.mpr one_ne_zero

/-- Helper: `PadicInt.toZMod c = 0 → (r : ℤ_[r]) ∣ c`. -/
theorem padicInt_dvd_of_toZMod_eq_zero (c : ℤ_[r]) (hc : PadicInt.toZMod c = 0) :
    (r : ℤ_[r]) ∣ c := by
  obtain ⟨a, d, rfl⟩ := padicInt_exists_nat_add_pow_mul r c 1
  rw [pow_one] at hc ⊢
  rw [map_add, map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero] at hc
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff a r).mp hc
  refine ⟨(q : ℤ_[r]) + d, ?_⟩
  rw [hq]; push_cast; ring

/-- Helper: for `AddCommGroup.zmodModule`, `c • x = c.val • x`. -/
theorem zmodModule_smul {M : Type*} [AddCommGroup M] (hM : ∀ x : M, r • x = 0)
    (c : ZMod r) (x : M) :
    letI : Module (ZMod r) M := AddCommGroup.zmodModule hM
    c • x = c.val • x := by
  letI : Module (ZMod r) M := AddCommGroup.zmodModule hM
  obtain ⟨n, hn⟩ : ∃ n, r = n + 1 := ⟨r - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos r)).symm⟩
  subst hn; rfl

/-- `psiTrunc r` is a unit in `TruncR r (ZMod r)` (its constant term is `1`). -/
theorem coeffPi_zero_psiTrunc (h3 : 3 ≤ r) : coeffPi r 0 (psiTrunc r) = 1 := by
  unfold psiTrunc
  rw [map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, map_smul, coeffPi, coeffN_one (r - 1) (by omega), ite_eq_left rfl, smul_eq_mul,
      mul_one, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one]
  · intro j hj h0
    rw [map_smul, coeffPi, piT, coeffN_piN_pow (r - 1) (by omega), ite_eq_right (Ne.symm h0),
      smul_zero]
  · intro h0; exfalso; exact h0 (mem_range.mpr (by omega))

/-- Every element of `TruncN N k` (`k` a field) with nonzero constant term is a unit. -/
theorem isUnit_truncN_of_coeffN_zero_ne {N : ℕ} (hN : 0 < N) {k : Type*} [Field k]
    (f : TruncN N k) (hf : coeffN N 0 f ≠ 0) : IsUnit f := by
  let c : k := coeffN N 0 f
  have hc : c ≠ 0 := hf
  let g : TruncN N k := 1 - algebraMap k (TruncN N k) c⁻¹ * f
  have hg0 : coeffN N 0 g = 0 := by
    dsimp only [g]
    rw [map_sub, coeffN_one N hN, ite_eq_left rfl, coeffN_zero_mul N hN, coeffN_of N hN,
      ite_eq_left rfl, inv_mul_cancel₀ hc, sub_self]
  have hgdvd : piN N k ∣ g := by
    have hsum := sum_coeffN_piN_pow N g
    have hrange : range N = insert 0 ((range (N - 1)).map
        ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext d; simp only [mem_range, mem_insert, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hd; rcases d with _ | d
        · left; rfl
        · right; exact ⟨d, by omega, rfl⟩
      · rintro (rfl | ⟨d, hd, rfl⟩) <;> omega
    rw [← hsum, hrange, sum_insert (by simp), hg0, zero_smul, zero_add, sum_map]
    refine ⟨∑ d ∈ range (N - 1), coeffN N (d + 1) g • piN N k ^ d, ?_⟩
    rw [Finset.mul_sum]
    refine sum_congr rfl fun d _ => ?_
    simp only [Function.Embedding.coeFn_mk, pow_succ', Algebra.mul_smul_comm]
  obtain ⟨h, hh⟩ := hgdvd
  have hgn : g ^ N = 0 := by rw [hh, mul_pow, piN_pow, zero_mul]
  have hgeom : (1 - g) * (∑ j ∈ range N, g ^ j) = 1 := by
    have := geom_sum_mul_neg g N
    rw [hgn, sub_zero] at this
    rw [mul_comm]; exact this
  have h1g : 1 - g = algebraMap k (TruncN N k) c⁻¹ * f := by simp [g]
  rw [h1g] at hgeom
  exact isUnit_iff_exists_inv.mpr ⟨algebraMap k (TruncN N k) c⁻¹ * ∑ j ∈ range N, g ^ j,
    by linear_combination hgeom⟩

theorem isUnit_psiTrunc (h3 : 3 ≤ r) : IsUnit (psiTrunc r) :=
  isUnit_truncN_of_coeffN_zero_ne (by omega) (psiTrunc r)
    (by rw [← coeffPi, coeffPi_zero_psiTrunc r h3]; exact one_ne_zero)

/-- `coeffN d (f * piN^m)`: shifts by `m`. -/
theorem coeffN_mul_piN_pow_of_lt {N : ℕ} {k : Type*} [CommRing k]
    (f : TruncN N k) (m d : ℕ) (hd : d < N) :
    coeffN N d (f * piN N k ^ m) = if d < m then 0 else coeffN N (d - m) f := by
  rw [coeffN_mul N hd]
  split_ifs with hlt
  · refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [coeffN_piN_pow N (by omega), ite_eq_right (by omega), mul_zero]
  · rw [Finset.sum_eq_single (d - m)]
    · rw [Nat.sub_sub_self (by omega), coeffN_piN_pow N (by omega), ite_eq_left rfl, mul_one]
    · intro i hi hne
      have hi' := mem_range.mp hi
      rw [coeffN_piN_pow N (by omega), ite_eq_right (by omega), mul_zero]
    · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))

/-- Every element of `OR r` is a `ℤ_[r]`-linear combination of `1, lamO, …, lamO^(r-2)`. -/
theorem or_lamO_basis (x : OR r) :
    ∃ c : Fin (r - 1) → ℤ_[r], x = ∑ j : Fin (r - 1), AdjoinRoot.of _ (c j) * lamO r ^ (j : ℕ) := by
  have hm : (cyclotomic r ℤ_[r]).Monic := cyclotomic.monic r ℤ_[r]
  have hdeg : (cyclotomic r ℤ_[r]).natDegree = r - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hr.out]
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  let q := p %ₘ cyclotomic r ℤ_[r]
  have hmk : AdjoinRoot.mk (cyclotomic r ℤ_[r]) p = AdjoinRoot.mk (cyclotomic r ℤ_[r]) q := by
    have hdiv := Polynomial.modByMonic_add_div p (cyclotomic r ℤ_[r])
    have := congrArg (AdjoinRoot.mk (cyclotomic r ℤ_[r])) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at this
    exact this.symm
  have hq_deg : q.natDegree < r - 1 := by
    by_cases hq0 : q = 0
    · rw [hq0, natDegree_zero]; have := hr.out.two_le; omega
    · have := Polynomial.degree_modByMonic_lt p hm
      rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hm.ne_zero, hdeg] at this
      exact WithBot.coe_lt_coe.mp this
  have hzeta_sum : AdjoinRoot.mk (cyclotomic r ℤ_[r]) q =
      ∑ i ∈ range (r - 1), AdjoinRoot.of _ (q.coeff i) * zetaO r ^ i := by
    conv_lhs => rw [q.as_sum_range' (r - 1) hq_deg]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, zetaO]
  have hzeta_lam : ∀ i : ℕ, zetaO r ^ i =
      ∑ j ∈ range (i + 1), AdjoinRoot.of _ (((-1 : ℤ_[r]) ^ j) * (i.choose j : ℤ_[r])) *
        lamO r ^ j := by
    intro i
    have h1 : zetaO r = 1 + (-lamO r) := by rw [lamO]; ring
    rw [h1, add_comm, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [hmk, hzeta_sum]
  simp_rw [hzeta_lam]
  refine ⟨fun j => ∑ i ∈ range (r - 1),
      if (j : ℕ) ≤ i then q.coeff i * ((-1 : ℤ_[r]) ^ (j : ℕ) * (i.choose (j : ℕ) : ℤ_[r])) else 0,
    ?_⟩
  have hrhs : ∑ j : Fin (r - 1),
      AdjoinRoot.of (cyclotomic r ℤ_[r])
        (∑ i ∈ range (r - 1),
          if (j : ℕ) ≤ i then q.coeff i * ((-1 : ℤ_[r]) ^ (j : ℕ) * (i.choose (j : ℕ) : ℤ_[r]))
          else 0) * lamO r ^ (j : ℕ) =
      ∑ i ∈ range (r - 1), ∑ j ∈ range (r - 1),
        (if j ≤ i then AdjoinRoot.of (cyclotomic r ℤ_[r]) (q.coeff i) *
          (AdjoinRoot.of (cyclotomic r ℤ_[r]) ((-1 : ℤ_[r]) ^ j * (i.choose j : ℤ_[r])) *
            lamO r ^ j)
        else 0) := by
    let gfun : ℕ → OR r := fun j =>
      AdjoinRoot.of (cyclotomic r ℤ_[r])
        (∑ i ∈ range (r - 1),
          if j ≤ i then q.coeff i * ((-1 : ℤ_[r]) ^ j * (i.choose j : ℤ_[r])) else 0) * lamO r ^ j
    change ∑ j : Fin (r - 1), gfun j.1 = _
    rw [Fin.sum_univ_eq_sum_range gfun]
    dsimp only [gfun]
    simp_rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [map_mul, mul_assoc]
    · rw [map_zero, zero_mul]
  rw [hrhs]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  have hi_lt : i < r - 1 := mem_range.1 hi
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_range, mem_filter]
  omega

/-- Divisibility by `lamO r ^ k` (`k ≤ r - 1`) in `OR r` is detected by the first `k` coefficients
of `modR`. -/
theorem lamO_pow_dvd_iff_coeffPi (h3 : 3 ≤ r) {k : ℕ} (hk : k ≤ r - 1) (x : OR r) :
    lamO r ^ k ∣ x ↔ ∀ d < k, coeffPi r d (modR r h3 x) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ d hd
    rw [map_mul, map_pow, modR_lamO r h3, neg_pow, mul_pow]
    have hre : (-1 : TruncR r (ZMod r)) ^ k * (piT r (ZMod r) ^ k * psiTrunc r ^ k) * modR r h3 y =
        ((-1 : TruncR r (ZMod r)) ^ k * psiTrunc r ^ k * modR r h3 y) * piT r (ZMod r) ^ k := by ring
    rw [hre, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ k d (by omega), ite_eq_left hd]
  · intro hzero
    obtain ⟨c, rfl⟩ := or_lamO_basis r x
    have hcdvd : ∀ j : Fin (r - 1), (j : ℕ) < k → (r : ℤ_[r]) ∣ c j := by
      intro j hj
      have hstrong : ∀ m : ℕ, (hm : m < r - 1) → m < k → (r : ℤ_[r]) ∣ c ⟨m, hm⟩ := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm hmk
          have hm0 := hzero m hmk
          rw [map_sum, map_sum] at hm0
          have hterm : ∀ i : Fin (r - 1),
              coeffPi r m (modR r h3 (AdjoinRoot.of _ (c i) * lamO r ^ (i : ℕ))) =
                if (i : ℕ) = m then PadicInt.toZMod (c i) * (-1 : ZMod r) ^ m else 0 := by
            intro i
            rw [map_mul, map_pow, modR_of, modR_lamO r h3, neg_pow, mul_pow]
            have hre : algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (c i)) *
                ((-1 : TruncR r (ZMod r)) ^ (i : ℕ) * (piT r (ZMod r) ^ (i : ℕ) *
                  psiTrunc r ^ (i : ℕ))) =
                (algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (c i)) *
                  (-1 : TruncR r (ZMod r)) ^ (i : ℕ) * psiTrunc r ^ (i : ℕ)) *
                  piT r (ZMod r) ^ (i : ℕ) := by ring
            rw [hre, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (i : ℕ) m (by omega)]
            by_cases hlt : m < (i : ℕ)
            · rw [ite_eq_left hlt, ite_eq_right (by omega)]
            · rw [ite_eq_right hlt]
              by_cases heq : (i : ℕ) = m
              · rw [ite_eq_left heq, heq, Nat.sub_self, coeffN_zero_mul (r - 1) (by omega),
                  coeffN_zero_mul (r - 1) (by omega), coeffN_of (r - 1) (by omega), ite_eq_left rfl]
                have hpsi0 : ∀ n : ℕ, coeffN (r - 1) 0 (psiTrunc r ^ n) = 1 := fun n => by
                  induction n with
                  | zero => rw [pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
                  | succ t iht =>
                    rw [pow_succ, coeffN_zero_mul (r - 1) (by omega), iht, ← coeffPi,
                      coeffPi_zero_psiTrunc r h3, mul_one]
                have hm1 : coeffN (r - 1) 0 ((-1 : TruncR r (ZMod r)) ^ m) = (-1 : ZMod r) ^ m := by
                  have : (-1 : TruncR r (ZMod r)) ^ m =
                      algebraMap (ZMod r) (TruncR r (ZMod r)) ((-1 : ZMod r) ^ m) := by
                    simp [map_pow, map_neg, map_one]
                  rw [this, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
                rw [hm1, hpsi0 m, mul_one]
              · rw [ite_eq_right heq]
                have hi_lt : (i : ℕ) < m := by omega
                obtain ⟨b, hb⟩ := ih (i : ℕ) hi_lt i.2 (by omega)
                have hcz : PadicInt.toZMod (c i) = 0 := by
                  rw [show c i = c ⟨i.1, i.2⟩ from rfl, hb, map_mul, map_natCast,
                    ZMod.natCast_self, zero_mul]
                rw [hcz, map_zero, zero_mul, zero_mul, map_zero]
          simp_rw [hterm] at hm0
          rw [Finset.sum_eq_single ⟨m, hm⟩] at hm0
          · rw [ite_eq_left rfl] at hm0
            have hsign : (-1 : ZMod r) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
            have hcz : PadicInt.toZMod (c ⟨m, hm⟩) = 0 :=
              (mul_eq_zero.mp hm0).resolve_right hsign
            exact padicInt_dvd_of_toZMod_eq_zero r _ hcz
          · intro i _ hne
            have hne' : (i : ℕ) ≠ m := fun h => hne (Fin.ext h)
            rw [ite_eq_right hne']
          · intro hmem; exfalso; exact hmem (mem_univ _)
      exact hstrong j.1 j.2 hj
    refine Finset.dvd_sum fun j _ => ?_
    by_cases hjk : (j : ℕ) < k
    · obtain ⟨b, hb⟩ := hcdvd j hjk
      have hr_or : AdjoinRoot.of (cyclotomic r ℤ_[r]) (c j) =
          (vO r h3 : OR r) * lamO r ^ (r - 1) * AdjoinRoot.of _ b := by
        rw [hb, map_mul, map_natCast, natCast_eq_vO r h3]
      rw [hr_or]
      have hdvd_pow : lamO r ^ k ∣ lamO r ^ (r - 1) := pow_dvd_pow (lamO r) hk
      obtain ⟨w, hw⟩ := hdvd_pow
      exact ⟨(vO r h3 : OR r) * w * AdjoinRoot.of _ b * lamO r ^ (j : ℕ), by rw [hw]; ring⟩
    · have hdvd_pow : lamO r ^ k ∣ lamO r ^ (j : ℕ) := pow_dvd_pow (lamO r) (by omega)
      obtain ⟨w, hw⟩ := hdvd_pow
      exact ⟨AdjoinRoot.of _ (c j) * w, by rw [hw]; ring⟩

/-- `modR x = 0` iff `(r : OR r) ∣ x`. -/
theorem modR_eq_zero_iff (h3 : 3 ≤ r) (x : OR r) :
    modR r h3 x = 0 ↔ (r : OR r) ∣ x := by
  have h1 : modR r h3 x = 0 ↔ ∀ d < r - 1, coeffPi r d (modR r h3 x) = 0 := by
    constructor
    · intro h d _; rw [h, map_zero]
    · intro h; exact ext_coeffN (r - 1) fun d hd => by rw [map_zero]; exact h d hd
  rw [h1, ← lamO_pow_dvd_iff_coeffPi r h3 le_rfl x, natCast_eq_vO r h3]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨↑(vO r h3)⁻¹ * y, by
      calc lamO r ^ (r - 1) * y = ((vO r h3 : OR r) * ↑(vO r h3)⁻¹) * (lamO r ^ (r - 1) * y) := by
            rw [Units.mul_inv, one_mul]
        _ = (vO r h3 : OR r) * lamO r ^ (r - 1) * (↑(vO r h3)⁻¹ * y) := by ring⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(vO r h3 : OR r) * y, by ring⟩

/-- `modR r h3` is surjective onto `TruncR r (ZMod r)`. -/
theorem modR_surjective (h3 : 3 ≤ r) : Function.Surjective (modR r h3) := by
  intro f
  have hpsi0 : ∀ n : ℕ, coeffN (r - 1) 0 (psiTrunc r ^ n) = 1 := fun n => by
    induction n with
    | zero => rw [pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
    | succ t iht =>
      rw [pow_succ, coeffN_zero_mul (r - 1) (by omega), iht, ← coeffPi,
        coeffPi_zero_psiTrunc r h3, mul_one]
  have hstep : ∀ (N : ℕ), N ≤ r - 1 → ∀ g : TruncR r (ZMod r),
      ∃ x : OR r, ∀ d < N, coeffPi r d (g - modR r h3 x) = 0 := by
    intro N
    induction N with
    | zero => intro _ _; exact ⟨0, fun d hd => (Nat.not_lt_zero d hd).elim⟩
    | succ N ih =>
      intro hN g
      obtain ⟨x₀, hx₀⟩ := ih (by omega) g
      let rem := g - modR r h3 x₀
      let a0 : ZMod r := coeffPi r N rem * (-1 : ZMod r) ^ N
      let a : ℤ_[r] := (a0.val : ℤ_[r])
      refine ⟨x₀ + AdjoinRoot.of _ a * lamO r ^ N, fun d hd => ?_⟩
      have ha_mod : PadicInt.toZMod a = a0 := by simp [a]
      have hdiff : g - modR r h3 (x₀ + AdjoinRoot.of _ a * lamO r ^ N) =
          rem - (algebraMap (ZMod r) (TruncR r (ZMod r)) a0 *
            (-1 : TruncR r (ZMod r)) ^ N * psiTrunc r ^ N) * piT r (ZMod r) ^ N := by
        dsimp only [rem]
        rw [map_add, map_mul, map_pow, modR_of, ha_mod, modR_lamO r h3, neg_pow, mul_pow]
        ring
      rw [hdiff, map_sub, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ N d (by omega)]
      by_cases hlt : d < N
      · rw [ite_eq_left hlt, sub_zero]; exact hx₀ d hlt
      · have hdeq : d = N := by omega
        subst hdeq
        rw [ite_eq_right (lt_irrefl _), Nat.sub_self, coeffN_zero_mul (r - 1) (by omega),
          coeffN_zero_mul (r - 1) (by omega), coeffN_of (r - 1) (by omega), ite_eq_left rfl]
        have hm1 : coeffN (r - 1) 0 ((-1 : TruncR r (ZMod r)) ^ d) = (-1 : ZMod r) ^ d := by
          have : (-1 : TruncR r (ZMod r)) ^ d =
              algebraMap (ZMod r) (TruncR r (ZMod r)) ((-1 : ZMod r) ^ d) := by
            simp [map_pow, map_neg, map_one]
          rw [this, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
        rw [hm1, hpsi0 d, mul_one]
        change coeffPi r d rem - (coeffPi r d rem * (-1 : ZMod r) ^ d) * (-1 : ZMod r) ^ d = 0
        rw [mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one, sub_self]
  obtain ⟨x, hx⟩ := hstep (r - 1) le_rfl f
  refine ⟨x, ?_⟩
  exact (sub_eq_zero.mp (ext_coeffN (r - 1) fun d hd => by rw [map_zero]; exact hx d hd)).symm

/-- An element of `OR r` is a unit iff its constant term under `modR` is nonzero. -/
theorem isUnit_or_of_coeffPi_zero_ne (h3 : 3 ≤ r) (x : OR r)
    (hx : coeffPi r 0 (modR r h3 x) ≠ 0) : IsUnit x := by
  have hu : IsUnit (modR r h3 x) := isUnit_truncN_of_coeffN_zero_ne (by omega) _ hx
  obtain ⟨u, hu_eq⟩ := hu
  obtain ⟨y₀, hy₀⟩ := modR_surjective r h3 (u⁻¹ : (TruncR r (ZMod r))ˣ)
  have hmod1 : modR r h3 (1 - x * y₀) = 0 := by
    rw [map_sub, map_one, map_mul, ← hu_eq, hy₀, Units.mul_inv, sub_self]
  obtain ⟨w, hw⟩ := (modR_eq_zero_iff r h3 (1 - x * y₀)).mp hmod1
  let s : ℕ → OR r := fun n => ∑ k ∈ range n, ((r : OR r) * w) ^ k
  have hs_cauchy : ∀ n : ℕ, (r : OR r) ^ n ∣ s (n + 1) - s n := fun n => by
    have hdiff : s (n + 1) - s n = ((r : OR r) * w) ^ n := by
      simp [s, sum_range_succ]
    rw [hdiff, mul_pow]
    exact dvd_mul_right _ _
  obtain ⟨z, hz⟩ := or_lim r s hs_cauchy
  have hmul : (1 - (r : OR r) * w) * z = 1 := by
    apply sub_eq_zero.mp
    apply or_haus r
    intro n
    obtain ⟨d, hd⟩ := hz n
    have hgeom : (1 - (r : OR r) * w) * s n = 1 - ((r : OR r) * w) ^ n := by
      rw [mul_comm]; exact geom_sum_mul_neg ((r : OR r) * w) n
    have hcalc : (1 - (r : OR r) * w) * z - 1 =
        (r : OR r) ^ n * (-(1 - (r : OR r) * w) * d - w ^ n) := by
      have hz_eq : z = s n - (r : OR r) ^ n * d := by linear_combination -hd
      rw [hz_eq, mul_sub, hgeom, mul_pow]
      ring
    rw [hcalc]
    exact dvd_mul_right _ _
  have hxy : x * y₀ = 1 - (r : OR r) * w := by linear_combination -hw
  exact isUnit_iff_exists_inv.mpr ⟨y₀ * z, by rw [← mul_assoc, hxy, hmul]⟩

/-- `gaussSumOR r = lamO r ^ g * w` for a unit `w : (OR r)ˣ`. -/
theorem gaussSumOR_eq_lamO_pow_g_mul_unit (h3 : 3 ≤ r) :
    ∃ w : (OR r)ˣ, gaussSumOR r = lamO r ^ ((r - 1) / 2) * (w : OR r) := by
  have hg_lt : (r - 1) / 2 ≤ r - 1 := Nat.div_le_self _ _
  have h2g : 2 * ((r - 1) / 2) = r - 1 := by
    obtain ⟨k, hk⟩ := (Fact.out : Odd r)
    omega
  have hsq_mod : modR r h3 (gaussSumOR r) ^ 2 = 0 := by
    rw [← map_pow, gaussSumOR_sq r h3, map_mul, modR_natCast_r, mul_zero]
  have hzero : ∀ d < (r - 1) / 2, coeffPi r d (modR r h3 (gaussSumOR r)) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      have h2d : 2 * d < r - 1 := by omega
      have hcoeff := congrArg (coeffPi r (2 * d)) hsq_mod
      rw [map_zero, sq, coeffPi, coeffN_mul (r - 1) h2d] at hcoeff
      rw [Finset.sum_eq_single d] at hcoeff
      · rw [show 2 * d - d = d by omega] at hcoeff
        exact mul_self_eq_zero.mp hcoeff
      · intro i hi hne
        have hi' := mem_range.mp hi
        by_cases h1 : i < d
        · rw [← coeffPi, ih i h1 (by omega), zero_mul]
        · have h2 : 2 * d - i < d := by omega
          change coeffN (r - 1) i _ * coeffPi r (2 * d - i) (modR r h3 (gaussSumOR r)) = 0
          rw [ih (2 * d - i) h2 (by omega), mul_zero]
      · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))
  obtain ⟨w, hw⟩ := (lamO_pow_dvd_iff_coeffPi r h3 hg_lt (gaussSumOR r)).mpr hzero
  have hw_sq : w ^ 2 = (legendreSym r (-1) : OR r) * (vO r h3 : OR r) := by
    have h1 := gaussSumOR_sq r h3
    rw [hw, mul_pow, ← pow_mul, mul_comm ((r - 1) / 2) 2, h2g, natCast_eq_vO r h3] at h1
    have h2 : lamO r ^ (r - 1) * (w ^ 2 - (legendreSym r (-1) : OR r) * (vO r h3 : OR r)) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (lamO_ne_zero r h3)))
  have hpm_unit : IsUnit (legendreSym r (-1) : OR r) := by
    have hpm : legendreSym r (-1) * legendreSym r (-1) = 1 := by
      rw [← legendreSym.mul, neg_one_mul, neg_neg]; simp
    exact isUnit_iff_exists_inv.mpr ⟨(legendreSym r (-1) : OR r),
      by rw [← Int.cast_mul, hpm, Int.cast_one]⟩
  have hw_unit : IsUnit w := by
    have hsq_u : IsUnit (w * w) := by rw [← sq, hw_sq]; exact hpm_unit.mul (vO r h3).isUnit
    exact isUnit_of_mul_isUnit_left hsq_u
  exact ⟨hw_unit.unit, hw⟩

/-- `coeffPi 0 (modR (uO σ)) = (σ : ZMod r)`. -/
theorem coeffPi_zero_uO (h3 : 3 ≤ r) (σ : (ZMod r)ˣ) :
    coeffPi r 0 (modR r h3 (uO r h3 σ : OR r)) = (σ : ZMod r) := by
  have h1 := congrArg (modR r h3) (sOR_lam r h3 σ)
  rw [modR_sOR, map_mul, modR_lamO r h3] at h1
  have h2 := congrArg (coeffPi r 1) h1
  have hlhs : coeffPi r 1 (scalePiN (r - 1) (σ : ZMod r) (-(piT r (ZMod r) * psiTrunc r))) =
      -(σ : ZMod r) := by
    rw [coeffPi, coeffN_scalePiN (r - 1) (by omega), pow_one, map_neg, mul_neg,
      show piT r (ZMod r) * psiTrunc r = psiTrunc r * piT r (ZMod r) ^ 1 by ring,
      piT, coeffN_mul_piN_pow_of_lt (psiTrunc r) 1 1 (by omega), ite_eq_right (lt_irrefl _),
      Nat.sub_self, ← coeffPi, coeffPi_zero_psiTrunc r h3, mul_one]
  have hrhs : coeffPi r 1 (modR r h3 (uO r h3 σ : OR r) * -(piT r (ZMod r) * psiTrunc r)) =
      -coeffPi r 0 (modR r h3 (uO r h3 σ : OR r)) := by
    rw [show modR r h3 (uO r h3 σ : OR r) * -(piT r (ZMod r) * psiTrunc r) =
        -(modR r h3 (uO r h3 σ : OR r) * psiTrunc r) * piT r (ZMod r) ^ 1 by ring,
      coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 1 (by omega), ite_eq_right (lt_irrefl _),
      Nat.sub_self, map_neg, coeffN_zero_mul (r - 1) (by omega), ← coeffPi,
      coeffPi_zero_psiTrunc r h3, mul_one]
  rw [hlhs, hrhs] at h2
  exact neg_injective h2.symm

/-- `sLs σ` intertwines `actOR c` with `actOR (sOR σ c)`. -/
theorem sLs_actOR (h3 : 3 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (σ : (ZMod r)ˣ) (c : OR r) (x : JLs r A) :
    sLs r A σ (actOR r A hA0 c x) = actOR r A hA0 (sOR r h3 σ c) (sLs r A σ x) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [_root_.map_add (AdjoinRoot.mk _), _root_.map_add (actOR r A hA0),
      _root_.map_add (sOR r h3 σ), _root_.map_add (actOR r A hA0)]
    change sLs r A σ (actOR r A hA0 (AdjoinRoot.mk _ p₁) x + actOR r A hA0 (AdjoinRoot.mk _ p₂) x) =
      actOR r A hA0 (sOR r h3 σ (AdjoinRoot.mk _ p₁)) (sLs r A σ x) +
      actOR r A hA0 (sOR r h3 σ (AdjoinRoot.mk _ p₂)) (sLs r A σ x)
    rw [map_add, ih₁, ih₂]
  | monomial n a =>
    have hmk : AdjoinRoot.mk (cyclotomic r ℤ_[r]) (monomial n a) =
        AdjoinRoot.of _ a * zetaO r ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, zetaO]
    rw [hmk, map_mul (actOR r A hA0), map_pow (actOR r A hA0),
      map_mul (sOR r h3 σ), sOR_of, map_pow (sOR r h3 σ), sOR_zeta,
      map_mul (actOR r A hA0), map_pow (actOR r A hA0), map_pow (actOR r A hA0)]
    change sLs r A σ (actOR r A hA0 (AdjoinRoot.of _ a) ((actOR r A hA0 (zetaO r) ^ n) x)) =
      actOR r A hA0 (AdjoinRoot.of _ a)
        (((actOR r A hA0 (zetaO r) ^ (σ : ZMod r).val) ^ n) (sLs r A σ x))
    rw [actOR_of, actOR_of, sLs_scalZ]
    congr 1
    have hz : actOR r A hA0 (zetaO r) = zLsEnd r A := AddMonoidHom.ext (actOR_zetaO r A hA0)
    rw [hz, ← pow_mul, sLs_zLs_pow]

/-- `actOR (AdjoinRoot.of _ (r : ℤ_[r])) x = (r : ℤ) • x` and similarly for powers. -/
theorem actOR_natCast (A : ℤ) (hA0 : A ≠ 0) (n : ℕ) (x : JLs r A) :
    actOR r A hA0 (n : OR r) x = n • x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, map_add, map_one]
    change actOR r A hA0 (k : OR r) x + x = (k + 1) • x
    rw [ih, succ_nsmul]

theorem actOR_intCast (A : ℤ) (hA0 : A ≠ 0) (n : ℤ) (x : JLs r A) :
    actOR r A hA0 (n : OR r) x = n • x := by
  cases n with
  | ofNat m => exact actOR_natCast r A hA0 m x
  | negSucc m =>
    rw [Int.cast_negSucc, map_neg, negSucc_zsmul]
    change -actOR r A hA0 ((m + 1 : ℕ) : OR r) x = -((m + 1) • x)
    rw [actOR_natCast]

/-- **`JLs r A` is `λ`-torsion-free** (from `C04_torsionFree_local` and `r = v · (1 - ζ)^{r-1}`
in `ℤ[ζ_r]`). -/
theorem actOR_lamO_injective (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) :
    Function.Injective (actOR r A (ne_zero_of_legendre hA) (lamO r)) := by
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  let E := AddMonoid.End (J (Kl r) r (A : Kl r))
  let L_end : E := 1 - TL r A
  have hL_apply : ∀ D : J (Kl r) r (A : Kl r), L_end D = J.lam (zetaL r) (zetaL_prim r).pow_eq_one D := by
    intro D
    change D - TL r A D = J.lam (zetaL r) (zetaL_prim r).pow_eq_one D
    rw [J.lam_apply]; rfl
  let Q : E := ∑ j ∈ range r, ∑ i ∈ range j, TL r A ^ i
  have hL_mul_Q : L_end * Q = (r : E) := by
    have hterm : ∀ j : ℕ, L_end * (∑ i ∈ range j, TL r A ^ i) = 1 - TL r A ^ j := fun j => by
      dsimp only [L_end]
      have hcomm : (1 - TL r A) * (∑ i ∈ range j, TL r A ^ i) =
          (∑ i ∈ range j, TL r A ^ i) * (1 - TL r A) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sub_mul, mul_sub, one_mul, mul_one, ← pow_succ', ← pow_succ]
      rw [hcomm, geom_sum_mul_neg]
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one, sum_TL r hA0,
      sub_zero]
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  funext n
  let I : Ideal ℤ := Ideal.span {(r : ℤ)}
  obtain ⟨D, hD⟩ := Submodule.Quotient.mk_surjective (I ^ (n + 1) • ⊤ : Submodule ℤ _) (x.val (n + 1))
  have hker_x : x - Compl.of r _ D ∈ LinearMap.ker (AdicCompletion.eval I _ (n + 1)) := by
    rw [LinearMap.mem_ker, AdicCompletion.eval_apply, AdicCompletion.val_sub_apply]
    change x.val (n + 1) - Submodule.Quotient.mk D = 0
    rw [hD, sub_self]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval ⟨{(r : ℤ)}, by simp [I]⟩,
    Ideal.span_singleton_pow] at hker_x
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : JLs r A, x - Compl.of r _ D = ((r : ℤ) ^ (n + 1)) • z₀ := by
    refine Submodule.smul_induction_on hker_x
      (fun a ha u _ => ?_) (fun u₁ u₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ?_)
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨c • u, mul_smul _ _ _⟩
    · exact ⟨z₁ + z₂, by rw [hz₁, hz₂, ← smul_add]⟩
  have hx_eq : x = Compl.of r _ D + ((r : ℤ) ^ (n + 1)) • z₀ := by rw [← hz₀, add_sub_cancel]
  have hlam_of : actOR r A hA0 (lamO r) (Compl.of r _ D) = Compl.of r _ (L_end D) := by
    rw [actOR_lamO]
    have hzof : zLs r A (Compl.of r _ D) = Compl.of r _ ((TL r A : _ →+ _) D) :=
      Compl.map_of_apply r (TL r A : _ →+ _) D
    rw [hzof, ← map_sub]
    rfl
  have hLD_compl : Compl.of r _ (L_end D) =
      ((r : ℤ) ^ (n + 1)) • (-(actOR r A hA0 (lamO r) z₀)) := by
    have h0 := congrArg (actOR r A hA0 (lamO r)) hx_eq
    rw [hx, map_add, hlam_of, map_zsmul] at h0
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_left h0.symm
  obtain ⟨W, hW⟩ := Compl.exists_eq_pow_smul_of_of_eq r (L_end D) (n + 1) _ hLD_compl
  have hLD_eq : L_end D = L_end (Q (((r : ℤ) ^ n) • W)) := by
    have h1 : L_end (Q (((r : ℤ) ^ n) • W)) = (L_end * Q) (((r : ℤ) ^ n) • W) := rfl
    rw [h1, hL_mul_Q]
    have h2 : (r : E) (((r : ℤ) ^ n) • W) = (r : ℤ) • (((r : ℤ) ^ n) • W) := by
      change r • (((r : ℤ) ^ n) • W) = _; rw [natCast_zsmul]
    rw [h2, ← mul_smul, ← pow_succ', hW]
  have hD_eq : D = Q (((r : ℤ) ^ n) • W) := by
    have hsub : J.lam (zetaL r) (zetaL_prim r).pow_eq_one (D - Q (((r : ℤ) ^ n) • W)) = 0 := by
      rw [← hL_apply, map_sub, hLD_eq, sub_self]
    exact sub_eq_zero.mp (C04_torsionFree_local r h7 A hA (zetaL r)
      (zetaL_prim r).pow_eq_one ((zetaL_prim r).ne_one hr.out.one_lt) _ hsub)
  have hDn : D = ((r : ℤ) ^ n) • (Q W) := by rw [hD_eq, map_zsmul]
  have hkill : ∀ u : J (Kl r) r (A : Kl r) ⧸ (I ^ n • ⊤ : Submodule ℤ _),
      ((r : ℤ) ^ n) • u = 0 := fun u => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (r : ℤ)) n) Submodule.mem_top
  change AdicCompletion.eval I _ n x = 0
  rw [hx_eq, map_add, show AdicCompletion.eval I _ n (Compl.of r _ D) =
      Submodule.Quotient.mk D from rfl, hDn, pow_succ, mul_smul, map_zsmul, map_zsmul,
    Submodule.Quotient.mk_smul, hkill, hkill, add_zero]

/-- Powers of `actOR (lamO r)` are injective on `JLs r A`. -/
theorem actOR_lamO_pow_injective (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) (k : ℕ) :
    Function.Injective (actOR r A (ne_zero_of_legendre hA) (lamO r ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero, map_one]; exact Function.injective_id
  | succ k ih =>
    rw [pow_succ, map_mul]
    exact ih.comp (actOR_lamO_injective r h7 A hA)

/-- Multiplication by `(r : ℤ)` is injective on `JLs r A`. -/
theorem zsmul_r_injective (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) :
    Function.Injective (fun x : JLs r A => (r : ℤ) • x) := by
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  have h3 : 3 ≤ r := by omega
  have heq : (fun x : JLs r A => (r : ℤ) • x) =
      fun x => actOR r A hA0 (vO r h3 : OR r) (actOR r A hA0 (lamO r ^ (r - 1)) x) := by
    funext x
    change (r : ℤ) • x = (actOR r A hA0 (vO r h3 : OR r) * actOR r A hA0 (lamO r ^ (r - 1))) x
    rw [← map_mul, ← natCast_eq_vO r h3, actOR_natCast, natCast_zsmul]
  rw [heq]
  have hv_inj : Function.Injective (actOR r A hA0 (vO r h3 : OR r)) := by
    refine Function.LeftInverse.injective (g := actOR r A hA0 ↑(vO r h3)⁻¹) fun x => ?_
    change (actOR r A hA0 ↑(vO r h3)⁻¹ * actOR r A hA0 (vO r h3 : OR r)) x = x
    rw [← map_mul, Units.inv_mul, map_one]; rfl
  exact hv_inj.comp (actOR_lamO_pow_injective r h7 A hA (r - 1))

/-- The `AddSubgroup` `(lamO r ^ k) · JLs r A`. -/
noncomputable def lamPowSub (A : ℤ) (hA0 : A ≠ 0) (k : ℕ) : AddSubgroup (JLs r A) :=
  (actOR r A hA0 (lamO r ^ k)).range

/-- `lamPowSub (r - 1)` equals the range of multiplication by `(r : ℤ)`. -/
theorem mem_lamPowSub_rm1_iff (h3 : 3 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (x : JLs r A) :
    x ∈ lamPowSub r A hA0 (r - 1) ↔ ∃ y : JLs r A, (r : ℤ) • y = x := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨actOR r A hA0 ↑(vO r h3)⁻¹ y, ?_⟩
    rw [← actOR_intCast r A hA0 r, Int.cast_natCast, natCast_eq_vO r h3]
    change (actOR r A hA0 ((vO r h3 : OR r) * lamO r ^ (r - 1)) *
        actOR r A hA0 ↑(vO r h3)⁻¹) y = _
    rw [← map_mul, show (vO r h3 : OR r) * lamO r ^ (r - 1) * ↑(vO r h3)⁻¹ =
        ((vO r h3 : OR r) * ↑(vO r h3)⁻¹) * lamO r ^ (r - 1) by ring, Units.mul_inv, one_mul]
    rfl
  · rintro ⟨y, rfl⟩
    refine ⟨actOR r A hA0 (vO r h3 : OR r) y, ?_⟩
    rw [← actOR_intCast r A hA0 r, Int.cast_natCast, natCast_eq_vO r h3]
    change (actOR r A hA0 (lamO r ^ (r - 1)) * actOR r A hA0 (vO r h3 : OR r)) y = _
    rw [← map_mul, mul_comm]

/-- Helper: `QuotientAddGroup.mk' H x = 0 ↔ x ∈ H`. -/
theorem mk'_eq_zero_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (x : G) :
    QuotientAddGroup.mk' H x = 0 ↔ x ∈ H := by
  rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']

/-- **Rank count from `LogData`:** `JLs r A ⧸ lamO · JLs r A` is finite of cardinality
`r ^ ((r - 1) / 2)`. -/
theorem card_quot_lamO_eq (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) (D : LogData r A) :
    Finite (JLs r A ⧸ lamPowSub r A (ne_zero_of_legendre hA) 1) ∧
    Nat.card (JLs r A ⧸ lamPowSub r A (ne_zero_of_legendre hA) 1) = r ^ ((r - 1) / 2) := by
  have h3 : 3 ≤ r := by omega
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  set g : ℕ := (r - 1) / 2
  set F : ℕ → AddSubgroup (JLs r A) := lamPowSub r A hA0
  have hF_le : ∀ {a b : ℕ}, a ≤ b → F b ≤ F a := fun {a b} hab x ⟨y, hy⟩ => by
    refine ⟨actOR r A hA0 (lamO r ^ (b - a)) y, ?_⟩
    change (actOR r A hA0 (lamO r ^ a) * actOR r A hA0 (lamO r ^ (b - a))) y = x
    rw [← map_mul, ← pow_add, Nat.add_sub_of_le hab]; exact hy
  have hF_sLs : ∀ (k : ℕ) (σ : (ZMod r)ˣ) {x : JLs r A}, x ∈ F k → sLs r A σ x ∈ F k := by
    rintro k σ _ ⟨y, rfl⟩
    refine ⟨actOR r A hA0 ((uO r h3 σ : OR r) ^ k) (sLs r A σ y), ?_⟩
    change (actOR r A hA0 (lamO r ^ k) * actOR r A hA0 ((uO r h3 σ : OR r) ^ k)) (sLs r A σ y) =
      sLs r A σ (actOR r A hA0 (lamO r ^ k) y)
    rw [sLs_actOR r h3 A hA0 σ, map_pow (sOR r h3 σ), sOR_lam, mul_pow, ← map_mul, mul_comm]
  -- Step 1: Quotient `Mbar := JLs r A ⧸ F (r - 1)` is killed by `r` and carries `G`-action `sbar`.
  let Mbar := JLs r A ⧸ F (r - 1)
  let mkM : JLs r A →+ Mbar := QuotientAddGroup.mk' (F (r - 1))
  have hMbar_r : ∀ z : Mbar, r • z = 0 := fun z => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (F (r - 1)) z
    rw [← map_nsmul, mk'_eq_zero_iff]
    exact (mem_lamPowSub_rm1_iff r h3 A hA0 _).mpr ⟨x, natCast_zsmul x r⟩
  letI : Module (ZMod r) Mbar := AddCommGroup.zmodModule hMbar_r
  let sbar : (ZMod r)ˣ → Mbar →+ Mbar := fun σ =>
    QuotientAddGroup.lift (F (r - 1)) (mkM.comp (sLs r A σ)) (fun x hx => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, mk'_eq_zero_iff]
      exact hF_sLs (r - 1) σ hx)
  have hsbar_mk : ∀ σ x, sbar σ (mkM x) = mkM (sLs r A σ x) := fun _ _ => rfl
  have hsbar_mul : ∀ σ τ z, sbar (σ * τ) z = sbar σ (sbar τ z) := fun σ τ z => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (F (r - 1)) z
    change mkM (sLs r A (σ * τ) x) = mkM (sLs r A σ (sLs r A τ x))
    rw [sLs_mul]
  have hsbar_one : ∀ z, sbar 1 z = z := fun z => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (F (r - 1)) z
    change mkM (sLs r A 1 x) = mkM x
    rw [sLs_one]
  -- Step 2: `InvMbar := { z : Mbar // ∀ σ, sbar σ z = z } ≃ (Fin g → ZMod r)`!
  let InvMbar := { z : Mbar // ∀ σ : (ZMod r)ˣ, sbar σ z = z }
  have hcard_InvMbar : Finite InvMbar ∧ Nat.card InvMbar = r ^ g := by
    have hFixed_eq : ∀ v : Fin g → ℤ_[r],
        ∃! x : JLs r A, FixedL r A x ∧ ∀ i : Fin g, D.L x (i.1 + 1) = v i := fun v => by
      let w : ℕ → ℤ_[r] := fun m => if h : 1 ≤ m ∧ m ≤ g then v ⟨m - 1, by omega⟩ else 0
      obtain ⟨x, hx_fix, hx_L⟩ := D.2.2.1 w
      refine ⟨x, ⟨hx_fix, fun i => ?_⟩, fun y ⟨hy_fix, hy_L⟩ => ?_⟩
      · have hmem : i.1 + 1 ∈ Icc 1 g := mem_Icc.mpr ⟨by omega, by omega⟩
        change D.1 x (i.1 + 1) = v i
        rw [hx_L _ hmem]
        have hcond : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ g := mem_Icc.mp hmem
        simp only [w, dite_eq_left hcond, Nat.add_sub_cancel]
      · refine D.2.2.2.1 y x hy_fix hx_fix fun m hm => ?_
        have h1 : 1 ≤ m ∧ m ≤ g := mem_Icc.mp hm
        have hy_m : D.1 y m = v ⟨m - 1, by omega⟩ := by
          have := hy_L ⟨m - 1, by omega⟩
          rwa [show (⟨m - 1, by omega⟩ : Fin g).1 + 1 = m by dsimp; omega] at this
        have hx_m : D.1 x m = v ⟨m - 1, by omega⟩ := by
          have := hx_L m hm
          rw [show w m = v ⟨m - 1, by omega⟩ from dite_eq_left h1] at this
          exact this
        exact hy_m.trans hx_m.symm
    let liftZ : (Fin g → ZMod r) → JLs r A := fun v =>
      (hFixed_eq fun i => ((v i).val : ℤ_[r])).choose
    have hlift_fix : ∀ v, FixedL r A (liftZ v) := fun v =>
      (hFixed_eq _).choose_spec.1.1
    have hlift_L : ∀ v i, D.L (liftZ v) (i.1 + 1) = ((v i).val : ℤ_[r]) := fun v =>
      (hFixed_eq _).choose_spec.1.2
    let toInv : (Fin g → ZMod r) → InvMbar := fun v =>
      ⟨mkM (liftZ v), fun σ => by rw [hsbar_mk, hlift_fix v σ]⟩
    have htoInv_bij : Function.Bijective toInv := by
      constructor
      · intro v₁ v₂ hEq
        have hmem : liftZ v₁ - liftZ v₂ ∈ F (r - 1) := by
          rw [← mk'_eq_zero_iff, map_sub, sub_eq_zero]
          exact congrArg Subtype.val hEq
        obtain ⟨y, hy⟩ := (mem_lamPowSub_rm1_iff r h3 A hA0 _).mp hmem
        have hy_fix : FixedL r A y := fun σ => by
          apply zsmul_r_injective r h7 A hA
          dsimp only
          rw [← map_zsmul, hy, map_sub, hlift_fix v₁ σ, hlift_fix v₂ σ]
        funext i
        have hD_sub : D.L (liftZ v₁ - liftZ v₂) (i.1 + 1) =
            D.L (liftZ v₁) (i.1 + 1) - D.L (liftZ v₂) (i.1 + 1) := by
          have hfx : FixedL r A (liftZ v₁ - liftZ v₂) := fun σ => by
            rw [map_sub, hlift_fix v₁ σ, hlift_fix v₂ σ]
          have := logData_add r D hfx (hlift_fix v₂) (i.1 + 1)
          rw [sub_add_cancel] at this
          linear_combination -this
        have hD_r : D.L ((r : ℤ) • y) (i.1 + 1) = (r : ℤ_[r]) * D.L y (i.1 + 1) := by
          have h1 : ((r : ℤ) • y) = scalZ r (r : ℤ_[r]) y := by
            have hnat : ∀ (k : ℕ) (z : JLs r A), scalZ r (k : ℤ_[r]) z = k • z := by
              intro k z; induction k with
              | zero => simp
              | succ k ih =>
                rw [Nat.cast_succ, map_add, map_one]
                change scalZ r (k : ℤ_[r]) z + z = (k + 1) • z; rw [ih, succ_nsmul]
            rw [hnat, natCast_zsmul]
          rw [h1, logData_scalZ r D (r : ℤ_[r]) hy_fix (i.1 + 1)]
        have hdiff : ((v₁ i).val : ℤ_[r]) - ((v₂ i).val : ℤ_[r]) = (r : ℤ_[r]) * D.L y (i.1 + 1) := by
          rw [← hlift_L v₁ i, ← hlift_L v₂ i, ← hD_sub, ← hy, hD_r]
        have hmod := congrArg PadicInt.toZMod hdiff
        rw [map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hmod
        exact sub_eq_zero.mp hmod
      · intro ⟨z, hz⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (F (r - 1)) z
        have hrm1_u : PadicInt.toZMod ((r - 1 : ℕ) : ℤ_[r]) ≠ 0 := by
          rw [map_natCast]; exact rm1_zmod_ne_zero r
        let invRm1 : ℤ_[r] := padicInv r ((r - 1 : ℕ) : ℤ_[r]) hrm1_u
        let x' : JLs r A := scalZ r invRm1 (trG r A x)
        have hx'_fix : FixedL r A x' := fixedL_scalZ r A invRm1 (fixedL_trG r A x)
        let v : Fin g → ZMod r := fun i => PadicInt.toZMod (D.L x' (i.1 + 1))
        refine ⟨v, Subtype.ext ?_⟩
        have hmk_eq1 : mkM (liftZ v) = mkM x' := by
          have hdvd : ∀ i : Fin g, ∃ d : ℤ_[r], D.L (liftZ v) (i.1 + 1) - D.L x' (i.1 + 1) = (r : ℤ_[r]) * d := by
            intro i
            have h0 : PadicInt.toZMod (D.L (liftZ v) (i.1 + 1) - D.L x' (i.1 + 1)) = 0 := by
              rw [map_sub, hlift_L, map_natCast, ZMod.natCast_zmod_val, sub_self]
            exact padicInt_dvd_of_toZMod_eq_zero r _ h0
          choose d hd using hdvd
          obtain ⟨y, ⟨hy_fix, hy_L⟩, _⟩ := hFixed_eq d
          have hEq : liftZ v - x' = (r : ℤ) • y := by
            refine D.2.2.2.1 _ _ (fun σ => by rw [map_sub, hlift_fix v σ, hx'_fix σ])
              (fun σ => by rw [map_zsmul, hy_fix σ]) fun m hm => ?_
            have h1 := mem_Icc.mp hm
            have hmeq : m = (m - 1) + 1 := by omega
            have hD_sub : D.L (liftZ v - x') m = D.L (liftZ v) m - D.L x' m := by
              have hfx : FixedL r A (liftZ v - x') := fun σ => by
                rw [map_sub, hlift_fix v σ, hx'_fix σ]
              have := logData_add r D hfx hx'_fix m
              rw [sub_add_cancel] at this; linear_combination -this
            have hD_r : D.L ((r : ℤ) • y) m = (r : ℤ_[r]) * D.L y m := by
              have hsc : ((r : ℤ) • y) = scalZ r (r : ℤ_[r]) y := by
                have hnat : ∀ (k : ℕ) (w : JLs r A), scalZ r (k : ℤ_[r]) w = k • w := by
                  intro k w; induction k with
                  | zero => simp
                  | succ k ih =>
                    rw [Nat.cast_succ, map_add, map_one]
                    change scalZ r (k : ℤ_[r]) w + w = (k + 1) • w; rw [ih, succ_nsmul]
                rw [hnat, natCast_zsmul]
              rw [hsc, logData_scalZ r D (r : ℤ_[r]) hy_fix m]
            change D.L (liftZ v - x') m = D.L ((r : ℤ) • y) m
            rw [hD_sub, hD_r, hmeq, hd ⟨m - 1, by omega⟩, hy_L ⟨m - 1, by omega⟩]
          apply sub_eq_zero.mp
          rw [← map_sub, hEq, mk'_eq_zero_iff]
          exact (mem_lamPowSub_rm1_iff r h3 A hA0 _).mpr ⟨y, rfl⟩
        have hmk_eq2 : mkM x' = mkM x := by
          have hrm1_x' : (r - 1) • x' = trG r A x := by
            have hnat : ∀ (k : ℕ) (w : JLs r A), scalZ r (k : ℤ_[r]) w = k • w := by
              intro k w; induction k with
              | zero => simp
              | succ k ih =>
                rw [Nat.cast_succ, map_add, map_one]
                change scalZ r (k : ℤ_[r]) w + w = (k + 1) • w; rw [ih, succ_nsmul]
            rw [← hnat]
            change (scalZ r ((r - 1 : ℕ) : ℤ_[r]) * scalZ r invRm1 : AddMonoid.End (JLs r A))
              (trG r A x) = trG r A x
            rw [← map_mul, mul_padicInv r _ hrm1_u, map_one]; rfl
          have htr_mk : mkM (trG r A x) = (r - 1) • mkM x := by
            rw [trG_apply, map_sum]
            have hconst : ∑ σ : (ZMod r)ˣ, mkM (sLs r A σ x) = ∑ _σ : (ZMod r)ˣ, mkM x :=
              sum_congr rfl fun σ _ => by rw [← hsbar_mk, hz σ]
            rw [hconst, sum_const, card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
          have hrm1_mk : ((r - 1 : ℕ) : ZMod r) • mkM x' = ((r - 1 : ℕ) : ZMod r) • mkM x := by
            rw [zmodModule_smul r hMbar_r, zmodModule_smul r hMbar_r,
              ZMod.val_natCast_of_lt (by omega), ← map_nsmul, hrm1_x', htr_mk]
          have h1 := congrArg (fun w : Mbar => (((r - 1 : ℕ) : ZMod r)⁻¹) • w) hrm1_mk
          rw [smul_smul, smul_smul, inv_mul_cancel₀ (rm1_zmod_ne_zero r), one_smul, one_smul] at h1
          exact h1
        exact hmk_eq1.trans hmk_eq2
    have hfin : Finite InvMbar := Finite.of_equiv (Fin g → ZMod r) (Equiv.ofBijective toInv htoInv_bij)
    refine ⟨hfin, ?_⟩
    rw [← Nat.card_congr (Equiv.ofBijective toInv htoInv_bij), Nat.card_pi]
    simp
  -- Step 3: Filtration `N k := (F k).map mkM` on `Mbar`.
  let N : ℕ → AddSubgroup Mbar := fun k => (F k).map mkM
  have hN_le : ∀ {a b : ℕ}, a ≤ b → N b ≤ N a := fun hab => AddSubgroup.map_mono (hF_le hab)
  have hN_sbar : ∀ (k : ℕ) (σ : (ZMod r)ˣ) {z : Mbar}, z ∈ N k → sbar σ z ∈ N k := by
    rintro k σ _ ⟨x, hx, rfl⟩
    exact ⟨sLs r A σ x, hF_sLs k σ hx, (hsbar_mk σ x).symm⟩
  -- Define `V := JLs r A ⧸ F 1` with its `ZMod r`-module structure and `G`-action `sV`.
  let V := JLs r A ⧸ F 1
  let mkV : JLs r A →+ V := QuotientAddGroup.mk' (F 1)
  have hV_r : ∀ v : V, r • v = 0 := fun v => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (F 1) v
    rw [← map_nsmul, mk'_eq_zero_iff]
    exact hF_le (by omega : 1 ≤ r - 1) ((mem_lamPowSub_rm1_iff r h3 A hA0 _).mpr ⟨x, natCast_zsmul x r⟩)
  letI : Module (ZMod r) V := AddCommGroup.zmodModule hV_r
  let sV : (ZMod r)ˣ → V →+ V := fun σ =>
    QuotientAddGroup.lift (F 1) (mkV.comp (sLs r A σ)) (fun x hx => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, mk'_eq_zero_iff]
      exact hF_sLs 1 σ hx)
  have hsV_mk : ∀ σ x, sV σ (mkV x) = mkV (sLs r A σ x) := fun _ _ => rfl
  have hsV_mul : ∀ σ τ v, sV (σ * τ) v = sV σ (sV τ v) := fun σ τ v => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (F 1) v
    change mkV (sLs r A (σ * τ) x) = mkV (sLs r A σ (sLs r A τ x))
    rw [sLs_mul]
  have hsV_one : ∀ v, sV 1 v = v := fun v => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (F 1) v
    change mkV (sLs r A 1 x) = mkV x
    rw [sLs_one]
  -- Eigenspaces `Veig k := { v : V // ∀ σ, (σ : ZMod r) ^ k • sV σ v = v }`.
  let Veig : ℕ → Type := fun k => { v : V // ∀ σ : (ZMod r)ˣ, ((σ : ZMod r) ^ k) • sV σ v = v }
  -- Step 4: Exact sequence `0 → InvN (k + 1) → InvN k → Veig k → 0` for `k < r - 1`!
  let InvN : ℕ → Type := fun k => { z : Mbar // z ∈ N k ∧ ∀ σ : (ZMod r)ˣ, sbar σ z = z }
  have hstep_card : ∀ k : ℕ, k < r - 1 →
      (Finite (InvN k) → Finite (InvN (k + 1)) ∧ Finite (Veig k) ∧
        Nat.card (InvN k) = Nat.card (InvN (k + 1)) * Nat.card (Veig k)) := by
    intro k hk hfin_k
    let psi : JLs r A →+ Mbar := mkM.comp (actOR r A hA0 (lamO r ^ k))
    have hpsi_mem : ∀ x : JLs r A, psi x ∈ N k := fun x =>
      ⟨actOR r A hA0 (lamO r ^ k) x, ⟨x, rfl⟩, rfl⟩
    have hpsi_surj : ∀ z ∈ N k, ∃ x : JLs r A, psi x = z := by
      rintro z ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    have hpsi_ker : ∀ x : JLs r A, psi x ∈ N (k + 1) ↔ x ∈ F 1 := fun x => by
      constructor
      · rintro ⟨w, ⟨y, rfl⟩, hw⟩
        have hsub : actOR r A hA0 (lamO r ^ k) x - actOR r A hA0 (lamO r ^ (k + 1)) y ∈ F (r - 1) := by
          rw [← mk'_eq_zero_iff, map_sub, sub_eq_zero]; exact hw.symm
        obtain ⟨u, hu⟩ := hF_le (by omega : k + 1 ≤ r - 1) hsub
        have heq : actOR r A hA0 (lamO r ^ k) x =
            actOR r A hA0 (lamO r ^ k) (actOR r A hA0 (lamO r ^ 1) (y + u)) := by
          have h1 : actOR r A hA0 (lamO r ^ (k + 1)) (y + u) =
              actOR r A hA0 (lamO r ^ (k + 1)) y + actOR r A hA0 (lamO r ^ (k + 1)) u := map_add _ _ _
          have h2 : actOR r A hA0 (lamO r ^ k) (actOR r A hA0 (lamO r ^ 1) (y + u)) =
              actOR r A hA0 (lamO r ^ (k + 1)) (y + u) := by
            change (actOR r A hA0 (lamO r ^ k) * actOR r A hA0 (lamO r ^ 1)) (y + u) = _
            rw [← map_mul, ← pow_add]
          rw [h2, h1]
          have hu' : actOR r A hA0 (lamO r ^ (k + 1)) u =
              actOR r A hA0 (lamO r ^ k) x - actOR r A hA0 (lamO r ^ (k + 1)) y := hu
          rw [hu']; abel
        exact ⟨y + u, (actOR_lamO_pow_injective r h7 A hA k heq).symm⟩
      · rintro ⟨y, rfl⟩
        refine ⟨actOR r A hA0 (lamO r ^ (k + 1)) y, ⟨y, rfl⟩, ?_⟩
        change mkM (actOR r A hA0 (lamO r ^ (k + 1)) y) =
          mkM ((actOR r A hA0 (lamO r ^ k) * actOR r A hA0 (lamO r ^ 1)) y)
        rw [← map_mul, ← pow_add]
    have hpsi_sbar : ∀ (σ : (ZMod r)ˣ) (x : JLs r A),
        sbar σ (psi x) - ((σ : ZMod r) ^ k) • psi (sLs r A σ x) ∈ N (k + 1) := by
      intro σ x
      let c0 : ℕ := ((σ : ZMod r) ^ k).val
      have hdiv : lamO r ^ 1 ∣ (uO r h3 σ : OR r) ^ k - (c0 : OR r) := by
        rw [lamO_pow_dvd_iff_coeffPi r h3 (by omega : 1 ≤ r - 1)]
        intro d hd
        have hd0 : d = 0 := by omega
        subst hd0
        rw [map_sub, map_pow, map_sub]
        have hc0 : coeffPi r 0 (modR r h3 (c0 : OR r)) = (σ : ZMod r) ^ k := by
          rw [← map_natCast (AdjoinRoot.of (cyclotomic r ℤ_[r])) c0, modR_of, map_natCast,
            coeffPi, coeffN_of (r - 1) (by omega), ite_eq_left rfl, ZMod.natCast_zmod_val]
        have hu_pow : ∀ n : ℕ, coeffPi r 0 (modR r h3 (uO r h3 σ : OR r) ^ n) = (σ : ZMod r) ^ n := by
          intro n
          induction n with
          | zero => rw [pow_zero, pow_zero, coeffPi, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
          | succ t iht =>
            rw [pow_succ, coeffPi, coeffN_zero_mul (r - 1) (by omega)]
            change coeffPi r 0 _ * coeffPi r 0 _ = _
            rw [iht, coeffPi_zero_uO r h3 σ, pow_succ]
        rw [hu_pow k, hc0, sub_self]
      obtain ⟨w, hw⟩ := hdiv
      have hsmul_c0 : ((σ : ZMod r) ^ k) • psi (sLs r A σ x) = c0 • psi (sLs r A σ x) :=
        zmodModule_smul r hMbar_r ((σ : ZMod r) ^ k) (psi (sLs r A σ x))
      rw [hsmul_c0]
      have hact : sLs r A σ (actOR r A hA0 (lamO r ^ k) x) -
          c0 • actOR r A hA0 (lamO r ^ k) (sLs r A σ x) =
          actOR r A hA0 (lamO r ^ (k + 1)) (actOR r A hA0 w (sLs r A σ x)) := by
        rw [sLs_actOR r h3 A hA0 σ, map_pow, sOR_lam, mul_pow, ← actOR_natCast r A hA0 c0]
        change (actOR r A hA0 ((uO r h3 σ : OR r) ^ k * lamO r ^ k) -
            actOR r A hA0 (c0 : OR r) * actOR r A hA0 (lamO r ^ k)) (sLs r A σ x) = _
        rw [← map_mul, ← map_sub,
          show (uO r h3 σ : OR r) ^ k * lamO r ^ k - (c0 : OR r) * lamO r ^ k =
              ((uO r h3 σ : OR r) ^ k - (c0 : OR r)) * lamO r ^ k by ring,
          hw, show lamO r ^ 1 * w * lamO r ^ k = lamO r ^ (k + 1) * w by ring, map_mul]
        rfl
      refine ⟨actOR r A hA0 (lamO r ^ (k + 1)) (actOR r A hA0 w (sLs r A σ x)),
        ⟨actOR r A hA0 w (sLs r A σ x), rfl⟩, ?_⟩
      rw [← hact, map_sub, map_nsmul]
      rfl
    have hq_wd : ∀ {x₁ x₂ : JLs r A}, psi x₁ = psi x₂ → mkV x₁ = mkV x₂ := fun {x₁ x₂} h => by
      apply sub_eq_zero.mp
      rw [← map_sub, mk'_eq_zero_iff, ← hpsi_ker, map_sub, h, sub_self]
      exact (N (k + 1)).zero_mem
    let qfun : InvN k → Veig k := fun z =>
      let x := (hpsi_surj z.1 z.2.1).choose
      have hx : psi x = z.1 := (hpsi_surj z.1 z.2.1).choose_spec
      ⟨mkV x, fun σ => by
        have h1 : psi x - ((σ : ZMod r) ^ k) • psi (sLs r A σ x) ∈ N (k + 1) := by
          have := hpsi_sbar σ x
          rwa [hx, z.2.2 σ, ← hx] at this
        let c0 : ℕ := ((σ : ZMod r) ^ k).val
        have hsm : ((σ : ZMod r) ^ k) • psi (sLs r A σ x) = psi (c0 • sLs r A σ x) := by
          rw [map_nsmul, zmodModule_smul r hMbar_r]
        rw [hsm, ← map_sub, hpsi_ker] at h1
        have h2 : mkV x - mkV (c0 • sLs r A σ x) = 0 := by
          rw [← map_sub, mk'_eq_zero_iff]; exact h1
        rw [map_nsmul, ← hsV_mk] at h2
        rw [zmodModule_smul r hV_r]
        exact (sub_eq_zero.mp h2).symm⟩
    let S_k : AddSubgroup Mbar :=
      { carrier := { z : Mbar | z ∈ N k ∧ ∀ σ : (ZMod r)ˣ, sbar σ z = z }
        add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
          ⟨(N k).add_mem ha1 hb1, fun σ => by rw [map_add, ha2 σ, hb2 σ]⟩
        zero_mem' := ⟨(N k).zero_mem, fun σ => map_zero _⟩
        neg_mem' := fun ⟨ha1, ha2⟩ =>
          ⟨(N k).neg_mem ha1, fun σ => by rw [map_neg, ha2 σ]⟩ }
    let V_k : AddSubgroup V :=
      { carrier := { v : V | ∀ σ : (ZMod r)ˣ, ((σ : ZMod r) ^ k) • sV σ v = v }
        add_mem' := fun ha hb σ => by rw [map_add, smul_add, ha σ, hb σ]
        zero_mem' := fun σ => by rw [map_zero, smul_zero]
        neg_mem' := fun ha σ => by rw [map_neg, smul_neg, ha σ] }
    have hq_add : ∀ z₁ z₂ : S_k, (qfun z₁).1 + (qfun z₂).1 = (qfun (z₁ + z₂)).1 := fun z₁ z₂ => by
      dsimp only [qfun]
      set x₁ := (hpsi_surj z₁.1 z₁.2.1).choose
      set x₂ := (hpsi_surj z₂.1 z₂.2.1).choose
      set x₁₂ := (hpsi_surj (z₁ + z₂).1 (z₁ + z₂).2.1).choose
      have hx₁ : psi x₁ = z₁.1 := (hpsi_surj z₁.1 z₁.2.1).choose_spec
      have hx₂ : psi x₂ = z₂.1 := (hpsi_surj z₂.1 z₂.2.1).choose_spec
      have hx₁₂ : psi x₁₂ = z₁.1 + z₂.1 := (hpsi_surj (z₁ + z₂).1 (z₁ + z₂).2.1).choose_spec
      rw [← map_add]
      exact hq_wd (by rw [map_add, hx₁, hx₂, hx₁₂])
    let qhom : S_k →+ V_k := AddMonoidHom.mk' (fun z => ⟨(qfun z).1, (qfun z).2⟩)
      fun z₁ z₂ => Subtype.ext (hq_add z₁ z₂).symm
    have hqhom_surj : Function.Surjective qhom := by
      intro ⟨v, hv⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (F 1) v
      let invRm1 : ZMod r := (((r - 1 : ℕ) : ZMod r)⁻¹)
      let z : Mbar := invRm1 • ∑ σ : (ZMod r)ˣ, sbar σ (psi x)
      have hz_N : z ∈ N k := by
        rw [show z = invRm1.val • ∑ σ : (ZMod r)ˣ, sbar σ (psi x) from zmodModule_smul r hMbar_r _ _]
        exact (N k).nsmul_mem ((N k).sum_mem fun σ _ => hN_sbar k σ (hpsi_mem x)) _
      have hz_inv : ∀ τ : (ZMod r)ˣ, sbar τ z = z := fun τ => by
        have hsm : ∀ w : Mbar, sbar τ (invRm1 • w) = invRm1 • sbar τ w := fun w => by
          rw [zmodModule_smul r hMbar_r, zmodModule_smul r hMbar_r, map_nsmul]
        rw [hsm, map_sum]
        congr 1
        simp_rw [← hsbar_mul]
        exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
      refine ⟨⟨z, hz_N, hz_inv⟩, Subtype.ext ?_⟩
      set y := (hpsi_surj z hz_N).choose
      have hy : psi y = z := (hpsi_surj z hz_N).choose_spec
      change mkV y = mkV x
      apply sub_eq_zero.mp
      rw [← map_sub, mk'_eq_zero_iff, ← hpsi_ker, map_sub, hy]
      have hterm : ∀ σ : (ZMod r)ˣ, sbar σ (psi x) - psi x ∈ N (k + 1) := fun σ => by
        have h1 := hpsi_sbar σ x
        let c0 : ℕ := ((σ : ZMod r) ^ k).val
        have h2 : c0 • mkV (sLs r A σ x) = mkV x := by
          rw [← hsV_mk, ← zmodModule_smul r hV_r]; exact hv σ
        have h3' : c0 • sLs r A σ x - x ∈ F 1 := by
          rw [← mk'_eq_zero_iff, map_sub, map_nsmul, h2, sub_self]
        have h4 : ((σ : ZMod r) ^ k) • psi (sLs r A σ x) - psi x ∈ N (k + 1) := by
          have : ((σ : ZMod r) ^ k) • psi (sLs r A σ x) - psi x = psi (c0 • sLs r A σ x - x) := by
            rw [map_sub, map_nsmul, zmodModule_smul r hMbar_r]
          rw [this, hpsi_ker]; exact h3'
        have hsum_eq : sbar σ (psi x) - psi x =
            (sbar σ (psi x) - ((σ : ZMod r) ^ k) • psi (sLs r A σ x)) +
            (((σ : ZMod r) ^ k) • psi (sLs r A σ x) - psi x) := by abel
        rw [hsum_eq]
        exact (N (k + 1)).add_mem h1 h4
      have hsum_in : ∑ σ : (ZMod r)ˣ, (sbar σ (psi x) - psi x) ∈ N (k + 1) :=
        (N (k + 1)).sum_mem fun σ _ => hterm σ
      have hdiff_eq : z - psi x = invRm1.val • ∑ σ : (ZMod r)ˣ, (sbar σ (psi x) - psi x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ZMod.card_units_eq_totient, Nat.totient_prime hr.out,
          ← zmodModule_smul r hMbar_r, smul_sub]
        have hcancel : invRm1 • ((r - 1) • psi x) = psi x := by
          have : (r - 1) • psi x = (((r - 1 : ℕ) : ZMod r)) • psi x := by
            rw [zmodModule_smul r hMbar_r, ZMod.val_natCast_of_lt (by omega)]
          rw [this, smul_smul, inv_mul_cancel₀ (rm1_zmod_ne_zero r), one_smul]
        rw [hcancel]
      rw [hdiff_eq]
      exact (N (k + 1)).nsmul_mem hsum_in _
    have hker_equiv : qhom.ker ≃ InvN (k + 1) :=
      { toFun := fun ⟨z, hz⟩ => ⟨z.1, by
          have hmem : z.1 ∈ N (k + 1) := by
            have h0 : (qfun z).1 = 0 := congrArg Subtype.val hz
            dsimp only [qfun] at h0
            set x := (hpsi_surj z.1 z.2.1).choose
            have hx : psi x = z.1 := (hpsi_surj z.1 z.2.1).choose_spec
            rw [← hx, hpsi_ker]
            exact (mk'_eq_zero_iff (F 1) x).mp h0
          exact ⟨hmem, z.2.2⟩⟩
        invFun := fun z => ⟨⟨z.1, hN_le (Nat.le_succ k) z.2.1, z.2.2⟩, by
          apply Subtype.ext
          set x := (hpsi_surj z.1 (hN_le (Nat.le_succ k) z.2.1)).choose
          have hx : psi x = z.1 := (hpsi_surj z.1 (hN_le (Nat.le_succ k) z.2.1)).choose_spec
          change mkV x = 0
          rw [mk'_eq_zero_iff, ← hpsi_ker, hx]
          exact z.2.1⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    haveI : Finite S_k := hfin_k
    have hfin_ker : Finite qhom.ker := Subtype.finite
    have hfin_next : Finite (InvN (k + 1)) := Finite.of_equiv qhom.ker hker_equiv
    have hfin_v : Finite (Veig k) := Finite.of_surjective qhom hqhom_surj
    refine ⟨hfin_next, hfin_v, ?_⟩
    have hquot_equiv : S_k ⧸ qhom.ker ≃+ V_k := QuotientAddGroup.quotientKerEquivOfSurjective qhom hqhom_surj
    have hcard_eq : Nat.card S_k = Nat.card qhom.ker * Nat.card (S_k ⧸ qhom.ker) := by
      rw [mul_comm]
      exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup qhom.ker)
    rw [show Nat.card (InvN k) = Nat.card S_k from rfl, hcard_eq,
      Nat.card_congr hker_equiv, Nat.card_congr hquot_equiv.toEquiv]
    rfl
  -- Step 5: Inductively peel `k = 0, 1, …, r - 2` starting from `InvN 0 ≃ InvMbar`.
  have hInvN0 : InvN 0 ≃ InvMbar :=
    { toFun := fun z => ⟨z.1, z.2.2⟩
      invFun := fun z => ⟨z.1, by
        refine ⟨?_, z.2⟩
        obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective (F (r - 1)) z.1
        exact ⟨x, ⟨x, by rw [pow_zero, map_one]; rfl⟩, hx⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hInvN_top : Nat.card (InvN (r - 1)) = 1 := by
    haveI : Unique (InvN (r - 1)) :=
      { default := ⟨0, (N (r - 1)).zero_mem, fun σ => map_zero _⟩
        uniq := fun ⟨z, hz, _⟩ => by
          apply Subtype.ext
          rcases hz with ⟨x, hx, rfl⟩
          exact (mk'_eq_zero_iff (F (r - 1)) x).mpr hx }
    exact Nat.card_unique
  have hind : ∀ k : ℕ, k ≤ r - 1 →
      Finite (InvN k) ∧ (∀ j < k, Finite (Veig j)) ∧
      Nat.card (InvN 0) = Nat.card (InvN k) * ∏ j ∈ range k, Nat.card (Veig j) := by
    intro k
    induction k with
    | zero =>
      intro _
      haveI : Finite InvMbar := hcard_InvMbar.1
      refine ⟨Finite.of_equiv InvMbar hInvN0.symm, fun j hj => (Nat.not_lt_zero j hj).elim, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hfin_k, hfin_prev, hprod⟩ := ih (by omega)
      obtain ⟨hfin_k1, hfin_vk, hstep⟩ := hstep_card k (by omega) hfin_k
      refine ⟨hfin_k1, fun j hj => ?_, ?_⟩
      · by_cases hjk : j < k
        · exact hfin_prev j hjk
        · have : j = k := by omega
          subst this; exact hfin_vk
      · rw [hprod, hstep, Finset.prod_range_succ]
        ring
  obtain ⟨_, hfin_Veig, hprod_all⟩ := hind (r - 1) le_rfl
  rw [hInvN_top, one_mul, Nat.card_congr hInvN0, hcard_InvMbar.2] at hprod_all
  -- Step 6: Character decomposition `V ≃ (Π k : Fin (r - 1), Veig k.1)`!
  let invRm1 : ZMod r := (((r - 1 : ℕ) : ZMod r)⁻¹)
  let toEigs : V → (Π k : Fin (r - 1), Veig k.1) := fun v k =>
    ⟨invRm1 • ∑ σ : (ZMod r)ˣ, ((σ : ZMod r) ^ k.1) • sV σ v, fun τ => by
      have hsm : ∀ (c : ZMod r) (w : V), sV τ (c • w) = c • sV τ w := fun c w => by
        rw [zmodModule_smul r hV_r, zmodModule_smul r hV_r, map_nsmul]
      rw [hsm, smul_comm, map_sum, Finset.smul_sum]
      congr 1
      have hterm : ∀ σ : (ZMod r)ˣ,
          ((τ : ZMod r) ^ k.1) • sV τ (((σ : ZMod r) ^ k.1) • sV σ v) =
            (((τ * σ : (ZMod r)ˣ) : ZMod r) ^ k.1) • sV (τ * σ) v := fun σ => by
        rw [hsm, smul_smul, ← mul_pow, ← hsV_mul]; rfl
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl⟩
  let fromEigs : (Π k : Fin (r - 1), Veig k.1) → V := fun f =>
    ∑ k : Fin (r - 1), (f k).1
  have hleft : Function.LeftInverse fromEigs toEigs := fun v => by
    dsimp only [fromEigs, toEigs]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner : ∀ σ : (ZMod r)ˣ,
        ∑ k : Fin (r - 1), ((σ : ZMod r) ^ k.1) • sV σ v =
          if σ = 1 then ((r - 1 : ℕ) : ZMod r) • v else 0 := fun σ => by
      rw [← Finset.sum_smul]
      split_ifs with h1
      · subst h1
        rw [hsV_one, Units.val_one]
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      · have hne : (σ : ZMod r) - 1 ≠ 0 := sub_ne_zero.mpr fun h => h1 (Units.ext h)
        have hgeom : ∑ k : Fin (r - 1), (σ : ZMod r) ^ k.1 = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (σ : ZMod r) ^ k)]
          apply mul_right_cancel₀ hne
          rw [geom_sum_mul, zero_mul]
          have hferm : (σ : ZMod r) ^ (r - 1) = 1 :=
            ZMod.pow_card_sub_one_eq_one (Units.ne_zero σ)
          rw [hferm, sub_self]
        rw [hgeom, zero_smul]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq', ite_eq_left (mem_univ 1), smul_smul,
      inv_mul_cancel₀ (rm1_zmod_ne_zero r), one_smul]
  have hright : Function.RightInverse fromEigs toEigs := fun f => by
    funext j
    apply Subtype.ext
    dsimp only [toEigs, fromEigs]
    have hsm : ∀ (σ : (ZMod r)ˣ), sV σ (∑ k : Fin (r - 1), (f k).1) =
        ∑ k : Fin (r - 1), (((σ⁻¹ : (ZMod r)ˣ) : ZMod r) ^ k.1) • (f k).1 := fun σ => by
      rw [map_sum]
      refine sum_congr rfl fun k _ => ?_
      have h1 := (f k).2 σ
      have h2 := congrArg (fun w : V => (((σ⁻¹ : (ZMod r)ˣ) : ZMod r) ^ k.1) • w) h1
      rw [smul_smul, ← mul_pow, show ((σ⁻¹ : (ZMod r)ˣ) : ZMod r) * (σ : ZMod r) = 1 by
        exact_mod_cast Units.inv_mul σ, one_pow, one_smul] at h2
      exact h2
    simp_rw [hsm, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin (r - 1),
        ∑ σ : (ZMod r)ˣ,
          invRm1 • (((σ : ZMod r) ^ j.1) • ((((σ⁻¹ : (ZMod r)ˣ) : ZMod r) ^ k.1) • (f k).1)) =
          if k = j then (f k).1 else 0 := fun k => by
      rw [← Finset.smul_sum]
      have hcomb : ∀ σ : (ZMod r)ˣ,
          ((σ : ZMod r) ^ j.1) • ((((σ⁻¹ : (ZMod r)ˣ) : ZMod r) ^ k.1) • (f k).1) =
            ((σ : ZMod r) ^ ((j.1 + (r - 1) - k.1) % (r - 1))) • (f k).1 := fun σ => by
        rw [smul_smul]
        congr 1
        have hferm : ∀ a : ℕ, (σ : ZMod r) ^ a = (σ : ZMod r) ^ (a % (r - 1)) := fun a => by
          conv_lhs => rw [← Nat.div_add_mod a (r - 1), pow_add, pow_mul,
            ZMod.pow_card_sub_one_eq_one (Units.ne_zero σ), one_pow, one_mul]
        have hinv : ((σ⁻¹ : (ZMod r)ˣ) : ZMod r) ^ k.1 = (σ : ZMod r) ^ (r - 1 - k.1) := by
          apply mul_left_cancel₀ (pow_ne_zero k.1 (Units.ne_zero σ))
          rw [← mul_pow, show (σ : ZMod r) * ((σ⁻¹ : (ZMod r)ˣ) : ZMod r) = 1 by
            exact_mod_cast Units.mul_inv σ, one_pow, ← pow_add, Nat.add_sub_of_le k.2.le,
            ZMod.pow_card_sub_one_eq_one (Units.ne_zero σ)]
        rw [hinv, ← pow_add, ← Nat.add_sub_assoc k.2.le, hferm]
      simp_rw [hcomb, ← Finset.sum_smul]
      split_ifs with hkj
      · subst hkj
        have hmod : (k.1 + (r - 1) - k.1) % (r - 1) = 0 := by
          rw [Nat.add_sub_cancel_left, Nat.mod_self]
        rw [hmod]
        simp only [pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
          Nat.totient_prime hr.out, nsmul_eq_mul, mul_one, smul_smul]
        dsimp only [invRm1]
        rw [inv_mul_cancel₀ (rm1_zmod_ne_zero r), one_smul]
      · set d : ℕ := (j.1 + (r - 1) - k.1) % (r - 1)
        have hd_pos : 0 < d := by
          have : ¬ (r - 1) ∣ (j.1 + (r - 1) - k.1) := by
            intro ⟨q, hq⟩
            have hj_lt := j.2; have hk_lt := k.2
            have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
            rcases q with _ | _ | q
            · omega
            · omega
            · have hq2 : 2 * (r - 1) ≤ (r - 1) * (q + 1 + 1) := by nlinarith
              omega
          exact Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero this)
        have hd_lt : d < r - 1 := Nat.mod_lt _ (by omega)
        obtain ⟨τ, hτ⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
        have hord : orderOf τ = r - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hτ, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
        have hτd_ne : (τ : ZMod r) ^ d ≠ 1 := by
          intro h1
          have h1u : τ ^ d = 1 := Units.ext (by push_cast; exact h1)
          have hdvd := orderOf_dvd_of_pow_eq_one h1u
          rw [hord] at hdvd
          exact absurd (Nat.le_of_dvd hd_pos hdvd) (not_le.mpr hd_lt)
        have hsum_zero : ∑ σ : (ZMod r)ˣ, (σ : ZMod r) ^ d = 0 := by
          apply mul_left_cancel₀ (sub_ne_zero.mpr hτd_ne)
          rw [mul_zero, sub_mul, one_mul, Finset.mul_sum]
          have hshift : ∑ σ : (ZMod r)ˣ, (τ : ZMod r) ^ d * (σ : ZMod r) ^ d =
              ∑ σ : (ZMod r)ˣ, (σ : ZMod r) ^ d := by
            simp_rw [← mul_pow]
            exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
          rw [hshift, sub_self]
        rw [hsum_zero, zero_smul, smul_zero]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq', ite_eq_left (mem_univ j)]
  let eV : V ≃ (Π k : Fin (r - 1), Veig k.1) := ⟨toEigs, fromEigs, hleft, hright⟩
  haveI : ∀ k : Fin (r - 1), Finite (Veig k.1) := fun k => hfin_Veig k.1 k.2
  haveI : Finite (Π k : Fin (r - 1), Veig k.1) := Pi.finite
  refine ⟨Finite.of_equiv _ eV.symm, ?_⟩
  rw [Nat.card_congr eV, Nat.card_pi, Fin.prod_univ_eq_prod_range (fun k => Nat.card (Veig k)),
    ← hprod_all]

/-- **Complete Nakayama for `JLs r A` over `OR r`:** if `g` elements `e_0, …, e_{g-1} ∈ JLs r A`
have `𝔽_r`-linearly independent images modulo `lamO · JLs r A`, then they generate `JLs r A`
over `OR r`. -/
theorem nakayama_span_OR (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) (D : LogData r A)
    (e : Fin ((r - 1) / 2) → JLs r A)
    (hind : ∀ a : Fin ((r - 1) / 2) → ZMod r,
      (∑ i : Fin ((r - 1) / 2), (a i).val • e i) ∈ lamPowSub r A (ne_zero_of_legendre hA) 1 →
      a = 0) :
    ∀ y : JLs r A, ∃ c : Fin ((r - 1) / 2) → OR r,
      y = ∑ i : Fin ((r - 1) / 2), actOR r A (ne_zero_of_legendre hA) (c i) (e i) := by
  have h3 : 3 ≤ r := by omega
  have hA0 : A ≠ 0 := ne_zero_of_legendre hA
  let g : ℕ := (r - 1) / 2
  let V := JLs r A ⧸ lamPowSub r A hA0 1
  let mkV : JLs r A →+ V := QuotientAddGroup.mk' (lamPowSub r A hA0 1)
  have hV_r : ∀ v : V, r • v = 0 := fun v => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    rw [← map_nsmul, mk'_eq_zero_iff]
    obtain ⟨u, hu⟩ := (mem_lamPowSub_rm1_iff r h3 A hA0 _).mpr ⟨x, natCast_zsmul x r⟩
    refine ⟨actOR r A hA0 (lamO r ^ (r - 2)) u, ?_⟩
    change (actOR r A hA0 (lamO r ^ 1) * actOR r A hA0 (lamO r ^ (r - 2))) u = _
    rw [← map_mul, ← pow_add, show 1 + (r - 2) = r - 1 by omega]; exact hu
  let Φ : (Fin g → ZMod r) → V := fun a => mkV (∑ i : Fin g, (a i).val • e i)
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have hdiff : ∑ i : Fin g, ((a i - b i).val) • e i ∈ lamPowSub r A hA0 1 := by
      have h0 : mkV (∑ i : Fin g, (a i).val • e i) - mkV (∑ i : Fin g, (b i).val • e i) = 0 :=
        sub_eq_zero.mpr hab
      rw [← map_sub] at h0
      have hcongr : mkV (∑ i : Fin g, (a i - b i).val • e i) =
          mkV (∑ i : Fin g, (a i).val • e i - ∑ i : Fin g, (b i).val • e i) := by
        rw [← Finset.sum_sub_distrib, map_sum, map_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [map_sub, map_nsmul, map_nsmul, map_nsmul]
        letI : Module (ZMod r) V := AddCommGroup.zmodModule hV_r
        rw [← zmodModule_smul r hV_r (a i - b i), ← zmodModule_smul r hV_r (a i),
          ← zmodModule_smul r hV_r (b i), sub_smul]
      rw [← mk'_eq_zero_iff, hcongr, h0]
    exact sub_eq_zero.mp (hind (a - b) hdiff)
  obtain ⟨hfinV, hcardV⟩ := card_quot_lamO_eq r h7 A hA D
  haveI : Finite V := hfinV
  letI : Fintype V := Fintype.ofFinite V
  have hcard_eq : Fintype.card (Fin g → ZMod r) = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardV, Nat.card_pi]
    simp [g]
  have hΦ_surj : Function.Surjective Φ :=
    ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_eq⟩).2
  have hstep : ∀ z : JLs r A, ∃ (a : Fin g → ZMod r) (z' : JLs r A),
      z = (∑ i : Fin g, actOR r A hA0 (AdjoinRoot.of _ ((a i).val : ℤ_[r])) (e i)) +
        actOR r A hA0 (lamO r) z' := fun z => by
    obtain ⟨a, ha⟩ := hΦ_surj (mkV z)
    have hmem : z - ∑ i : Fin g, (a i).val • e i ∈ lamPowSub r A hA0 1 := by
      rw [← mk'_eq_zero_iff, map_sub]
      change mkV z - Φ a = 0
      rw [ha, sub_self]
    obtain ⟨z', hz'⟩ := hmem
    refine ⟨a, z', ?_⟩
    have hsum_eq : ∑ i : Fin g, actOR r A hA0 (AdjoinRoot.of _ ((a i).val : ℤ_[r])) (e i) =
        ∑ i : Fin g, (a i).val • e i := by
      refine sum_congr rfl fun i _ => ?_
      rw [map_natCast (AdjoinRoot.of _), actOR_natCast]
    rw [hsum_eq]
    have hz'1 : actOR r A hA0 (lamO r) z' = z - ∑ i : Fin g, (a i).val • e i := by
      rw [← pow_one (lamO r)]; exact hz'
    rw [hz'1, add_sub_cancel]
  intro y
  let stepFn : JLs r A → (Fin g → ZMod r) × JLs r A := fun z =>
    ((hstep z).choose, (hstep z).choose_spec.choose)
  have hstepFn : ∀ z : JLs r A,
      z = (∑ i : Fin g, actOR r A hA0 (AdjoinRoot.of _ (((stepFn z).1 i).val : ℤ_[r])) (e i)) +
        actOR r A hA0 (lamO r) (stepFn z).2 := fun z =>
    (hstep z).choose_spec.choose_spec
  let zseq : ℕ → JLs r A := Nat.rec y (fun _ z => (stepFn z).2)
  let aseq : ℕ → Fin g → OR r := fun n i =>
    AdjoinRoot.of _ (((stepFn (zseq n)).1 i).val : ℤ_[r])
  have hy_iter : ∀ N : ℕ,
      y = (∑ i : Fin g, actOR r A hA0 (∑ n ∈ range N, aseq n i * lamO r ^ n) (e i)) +
        actOR r A hA0 (lamO r ^ N) (zseq N) := by
    intro N
    induction N with
    | zero => simp [zseq]
    | succ N ih =>
      rw [ih]
      have hzN : zseq N = (∑ i : Fin g, actOR r A hA0 (aseq N i) (e i)) +
          actOR r A hA0 (lamO r) (zseq (N + 1)) := hstepFn (zseq N)
      rw [hzN, map_add, map_sum, ← add_assoc]
      congr 1
      · rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_range_succ, map_add]
        change actOR r A hA0 (∑ n ∈ range N, aseq n i * lamO r ^ n) (e i) +
            (actOR r A hA0 (lamO r ^ N) * actOR r A hA0 (aseq N i)) (e i) =
          actOR r A hA0 (∑ n ∈ range N, aseq n i * lamO r ^ n) (e i) +
            actOR r A hA0 (aseq N i * lamO r ^ N) (e i)
        rw [← map_mul, mul_comm (lamO r ^ N)]
      · change (actOR r A hA0 (lamO r ^ N) * actOR r A hA0 (lamO r)) (zseq (N + 1)) =
          actOR r A hA0 (lamO r ^ (N + 1)) (zseq (N + 1))
        rw [← map_mul, pow_succ]
  let partSum : Fin g → ℕ → OR r := fun i K =>
    ∑ n ∈ range ((r - 1) * K), aseq n i * lamO r ^ n
  have hpart_cauchy : ∀ (i : Fin g) (K : ℕ), (r : OR r) ^ K ∣ partSum i (K + 1) - partSum i K := by
    intro i K
    have hsplit : partSum i (K + 1) - partSum i K =
        ∑ n ∈ Ico ((r - 1) * K) ((r - 1) * (K + 1)), aseq n i * lamO r ^ n := by
      dsimp only [partSum]
      have hle : (r - 1) * K ≤ (r - 1) * (K + 1) := Nat.mul_le_mul_left _ (Nat.le_succ K)
      rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
    rw [hsplit]
    refine Finset.dvd_sum fun n hn => ?_
    have hn_ge : (r - 1) * K ≤ n := (mem_Ico.mp hn).1
    have hrK : (r : OR r) ^ K = (vO r h3 : OR r) ^ K * lamO r ^ ((r - 1) * K) := by
      rw [natCast_eq_vO r h3, mul_pow, ← pow_mul]
    obtain ⟨w, hw⟩ := pow_dvd_pow (lamO r) hn_ge
    refine ⟨aseq n i * (↑(vO r h3)⁻¹ : OR r) ^ K * w, ?_⟩
    rw [hrK, hw]
    calc aseq n i * (lamO r ^ ((r - 1) * K) * w)
        = ((vO r h3 : OR r) * ↑(vO r h3)⁻¹) ^ K *
            (aseq n i * (lamO r ^ ((r - 1) * K) * w)) := by rw [Units.mul_inv, one_pow, one_mul]
      _ = (vO r h3 : OR r) ^ K * lamO r ^ ((r - 1) * K) *
            (aseq n i * (↑(vO r h3)⁻¹ : OR r) ^ K * w) := by rw [mul_pow]; ring
  choose c hc using fun i => or_lim r (partSum i) (hpart_cauchy i)
  refine ⟨c, ?_⟩
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext K
  have hrK_div : ∃ W : JLs r A, y - ∑ i : Fin g, actOR r A hA0 (c i) (e i) =
      ((r : ℤ) ^ K) • W := by
    have hdiff_i : ∀ i : Fin g, ∃ d : OR r, partSum i K - c i = (r : OR r) ^ K * d := fun i =>
      hc i K
    choose d hd using hdiff_i
    have hlamK : lamO r ^ ((r - 1) * K) = (r : OR r) ^ K * (↑(vO r h3)⁻¹ : OR r) ^ K := by
      rw [natCast_eq_vO r h3, mul_pow, ← pow_mul]
      calc lamO r ^ ((r - 1) * K)
          = ((vO r h3 : OR r) * ↑(vO r h3)⁻¹) ^ K * lamO r ^ ((r - 1) * K) := by
            rw [Units.mul_inv, one_pow, one_mul]
        _ = (vO r h3 : OR r) ^ K * lamO r ^ ((r - 1) * K) * (↑(vO r h3)⁻¹ : OR r) ^ K := by
            rw [mul_pow]; ring
    refine ⟨(∑ i : Fin g, actOR r A hA0 (d i) (e i)) +
        actOR r A hA0 ((↑(vO r h3)⁻¹ : OR r) ^ K) (zseq ((r - 1) * K)), ?_⟩
    rw [hy_iter ((r - 1) * K), add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hact_rK : ∀ w : JLs r A, ((r : ℤ) ^ K) • w = actOR r A hA0 ((r : OR r) ^ K) w := fun w => by
      rw [show ((r : ℤ) ^ K) = ((r ^ K : ℕ) : ℤ) by push_cast; rfl,
        natCast_zsmul, ← actOR_natCast r A hA0 (r ^ K), Nat.cast_pow]
    rw [hact_rK, map_add, map_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      change actOR r A hA0 (partSum i K) (e i) - actOR r A hA0 (c i) (e i) =
        (actOR r A hA0 ((r : OR r) ^ K) * actOR r A hA0 (d i)) (e i)
      rw [← map_mul, ← hd i, map_sub]; rfl
    · change actOR r A hA0 (lamO r ^ ((r - 1) * K)) _ =
        (actOR r A hA0 ((r : OR r) ^ K) * actOR r A hA0 ((↑(vO r h3)⁻¹ : OR r) ^ K)) _
      rw [← map_mul, ← hlamK]
  obtain ⟨W, hW⟩ := hrK_div
  change AdicCompletion.eval (Ideal.span {(r : ℤ)}) _ K
      (y - ∑ i : Fin g, actOR r A hA0 (c i) (e i)) =
    AdicCompletion.eval (Ideal.span {(r : ℤ)}) _ K 0
  rw [map_zero, hW, map_zsmul]
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {(r : ℤ)}) _ K W)
  rw [← hv, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (r : ℤ)) K) Submodule.mem_top

end K3A

section K3B

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-! ### 2B. The truncated logarithmic descent map `d_JLs : JLs r A →+ TruncR r (UAbar r A)` -/

section TruncLogN

variable {k : Type*} [CommRing k] [Algebra (ZMod r) k]

/-- Reduction `TruncN r k →ₐ[k] TruncN (r - 1) k` modulo `π^(r-1)`. -/
noncomputable def redTruncN (h3 : 3 ≤ r) : TruncN r k →ₐ[k] TruncN (r - 1) k :=
  AdjoinRoot.liftAlgHom (X ^ r : k[X]) (Algebra.ofId k (TruncN (r - 1) k))
    (piN (r - 1) k) (by
      rw [eval₂_X_pow]
      have hr1 : piN (r - 1) k ^ r = piN (r - 1) k ^ (r - 1) * piN (r - 1) k := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hr1, piN_pow, zero_mul])

@[simp] theorem redTruncN_mk (h3 : 3 ≤ r) (P : k[X]) :
    redTruncN r h3 (AdjoinRoot.mk (X ^ r : k[X]) P) =
      AdjoinRoot.mk (X ^ (r - 1) : k[X]) P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      map_mul, map_pow, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    simp [redTruncN, piN, ← AdjoinRoot.algebraMap_eq]

@[simp] theorem redTruncN_piN (h3 : 3 ≤ r) :
    redTruncN r h3 (piN r k) = piN (r - 1) k := by
  simp [redTruncN, piN]

theorem coeffN_redTruncN (h3 : 3 ≤ r) {d : ℕ} (hd : d < r - 1) (f : TruncN r k) :
    coeffN (r - 1) d (redTruncN r h3 f) = coeffN r d f := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  rw [redTruncN_mk, coeffN_mk_of_lt (r - 1) hd, coeffN_mk_of_lt r (by omega)]

/-- Formal derivative `TruncN r k →ₗ[k] TruncN (r - 1) k`. -/
noncomputable def derivTruncN (_h3 : 3 ≤ r) : TruncN r k →ₗ[k] TruncN (r - 1) k :=
  (AdjoinRoot.mkₐ (X ^ (r - 1) : k[X])).toLinearMap.comp
    (Polynomial.derivative.comp (AdjoinRoot.modByMonicHom (monic_X_pow r)))

theorem derivTruncN_mk (h3 : 3 ≤ r) (P : k[X]) :
    derivTruncN r h3 (AdjoinRoot.mk (X ^ r : k[X]) P) =
      AdjoinRoot.mk (X ^ (r - 1) : k[X]) (Polynomial.derivative P) := by
  show AdjoinRoot.mk (X ^ (r - 1) : k[X])
    (Polynomial.derivative (AdjoinRoot.modByMonicHom (monic_X_pow r)
      (AdjoinRoot.mk _ P))) = _
  rw [AdjoinRoot.modByMonicHom_mk]
  conv_rhs => rw [← modByMonic_add_div P (X ^ r : k[X])]
  have hpow : (X ^ r : k[X]) = X ^ (r - 1) * X := by
    rw [← pow_succ, show r - 1 + 1 = r by omega]
  rw [derivative_add, derivative_mul, derivative_X_pow, map_add, map_add,
    map_mul, map_mul, map_mul, hpow, map_mul, AdjoinRoot.mk_self]
  simp

theorem derivTruncN_mul (h3 : 3 ≤ r) (f g : TruncN r k) :
    derivTruncN r h3 (f * g) =
      derivTruncN r h3 f * redTruncN r h3 g + redTruncN r h3 f * derivTruncN r h3 g := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective g
  rw [← map_mul, derivTruncN_mk, derivTruncN_mk, derivTruncN_mk, redTruncN_mk, redTruncN_mk,
    derivative_mul, map_add, map_mul, map_mul]

theorem derivTruncN_one (h3 : 3 ≤ r) : derivTruncN r h3 (1 : TruncN r k) = 0 := by
  rw [show (1 : TruncN r k) = AdjoinRoot.mk (X ^ r : k[X]) 1 from (map_one _).symm,
    derivTruncN_mk, derivative_one, map_zero]

theorem derivTruncN_pow (h3 : 3 ≤ r) (f : TruncN r k) (j : ℕ) :
    derivTruncN r h3 (f ^ j) = (j : k) • (redTruncN r h3 f ^ (j - 1) * derivTruncN r h3 f) := by
  induction j with
  | zero => simp [derivTruncN_one r h3]
  | succ j ih =>
    rw [pow_succ, derivTruncN_mul r h3, ih, map_pow, Nat.add_sub_cancel]
    cases j with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      have h1 : ((m + 1 : ℕ) : k) • (redTruncN r h3 f ^ m * derivTruncN r h3 f) * redTruncN r h3 f =
          ((m + 1 : ℕ) : k) • (redTruncN r h3 f ^ (m + 1) * derivTruncN r h3 f) := by
        rw [smul_mul_assoc]; congr 1; rw [pow_succ]; ring
      rw [h1, show ((m + 2 : ℕ) : k) = ((m + 1 : ℕ) : k) + 1 by push_cast; ring, add_smul, one_smul]

theorem coeffN_derivTruncN (h3 : 3 ≤ r) {d : ℕ} (hd : d < r - 1) (f : TruncN r k) :
    coeffN (r - 1) d (derivTruncN r h3 f) = ((d + 1 : ℕ) : k) * coeffN r (d + 1) f := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  rw [derivTruncN_mk, coeffN_mk_of_lt (r - 1) hd, coeffN_mk_of_lt r (by omega), coeff_derivative,
    mul_comm, Nat.cast_succ]

/-- Degree-`(r-1)` logarithm `logN u = ∑_{n=1}^{r-1} (-1)^{n-1} n⁻¹ u^n` in `TruncN r k`. -/
noncomputable def logTruncN (u : TruncN r k) : TruncN r k :=
  ∑ n ∈ Icc 1 (r - 1), ((-1 : ZMod r) ^ (n - 1) * (n : ZMod r)⁻¹) • u ^ n

theorem deriv_expTruncN_r (h3 : 3 ≤ r) (f₀ : TruncN r k) :
    derivTruncN r h3 (expTruncN r r (piN r k * f₀)) =
      derivTruncN r h3 (piN r k * f₀) * redTruncN r h3 (expTruncN r r (piN r k * f₀)) := by
  set f := piN r k * f₀
  unfold expTruncN
  have hrange : range r = range ((r - 1) + 1) := by congr 1; omega
  conv_lhs =>
    rw [hrange, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  rw [map_add, derivTruncN_one r h3, add_zero, map_sum]
  have hlhs : ∀ i ∈ range (r - 1),
      derivTruncN r h3 ((((Nat.factorial (i + 1)) : ZMod r)⁻¹) • f ^ (i + 1)) =
        (((Nat.factorial i : ℕ) : ZMod r)⁻¹) • (redTruncN r h3 f ^ i * derivTruncN r h3 f) := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [LinearMap.map_smul_of_tower, derivTruncN_pow r h3, Nat.add_sub_cancel]
    have hkc : ((i + 1 : ℕ) : k) • (redTruncN r h3 f ^ i * derivTruncN r h3 f) =
        ((i + 1 : ℕ) : ZMod r) • (redTruncN r h3 f ^ i * derivTruncN r h3 f) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_natCast, map_natCast]
    rw [hkc, smul_smul]
    congr 1
    have h1 : ((i + 1 : ℕ) : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' (by omega) (by omega)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ h1, one_mul]
  rw [sum_congr rfl hlhs]
  conv_rhs => rw [hrange, sum_range_succ]
  rw [map_add, map_sum]
  have htop : redTruncN r h3 ((((Nat.factorial (r - 1) : ℕ) : ZMod r)⁻¹) • f ^ (r - 1)) = 0 := by
    rw [AlgHom.map_smul_of_tower, map_pow, show f = piN r k * f₀ from rfl,
      map_mul, redTruncN_piN, mul_pow, piN_pow, zero_mul, smul_zero]
  rw [htop, add_zero, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [AlgHom.map_smul_of_tower, map_pow, mul_smul_comm, mul_comm]

theorem expTruncN_logTruncN (h3 : 3 ≤ r) (u₀ : TruncN r k) :
    expTruncN r r (logTruncN r (piN r k * u₀)) = 1 + piN r k * u₀ := by
  set u : TruncN r k := piN r k * u₀
  set L : TruncN r k := logTruncN r u
  have hL_pi : ∃ L₀, L = piN r k * L₀ := by
    dsimp only [L, logTruncN]
    refine ⟨∑ j ∈ Icc 1 (r - 1), ((-1 : ZMod r) ^ (j - 1) * (j : ZMod r)⁻¹) •
      (u₀ * u ^ (j - 1)), ?_⟩
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 := (mem_Icc.1 hj).1
    rw [mul_smul_comm, ← mul_assoc, show piN r k * u₀ = u from rfl, ← pow_succ',
      Nat.sub_add_cancel hj1]
  obtain ⟨L₀, hL₀⟩ := hL_pi
  have hdL : (1 + redTruncN r h3 u) * derivTruncN r h3 L = derivTruncN r h3 u := by
    have hL_sum : L = ∑ i ∈ range (r - 1),
        ((-1 : ZMod r) ^ i * ((i + 1 : ℕ) : ZMod r)⁻¹) • u ^ (i + 1) := by
      dsimp only [L, logTruncN]
      have hIcc : Icc 1 (r - 1) = (range (r - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext n; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [hIcc, sum_map]
      refine sum_congr rfl fun i _ => by simp
    rw [hL_sum, map_sum]
    have hterm : ∀ i ∈ range (r - 1),
        derivTruncN r h3 (((-1 : ZMod r) ^ i * ((i + 1 : ℕ) : ZMod r)⁻¹) • u ^ (i + 1)) =
          ((-1 : ZMod r) • redTruncN r h3 u) ^ i * derivTruncN r h3 u := by
      intro i hi
      have hi' := mem_range.1 hi
      rw [LinearMap.map_smul_of_tower, derivTruncN_pow r h3, Nat.add_sub_cancel]
      have hkc : ((i + 1 : ℕ) : k) • (redTruncN r h3 u ^ i * derivTruncN r h3 u) =
          ((i + 1 : ℕ) : ZMod r) • (redTruncN r h3 u ^ i * derivTruncN r h3 u) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_natCast, map_natCast]
      have h1 : ((i + 1 : ℕ) : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' (by omega) (by omega)
      rw [hkc, smul_smul, mul_assoc, inv_mul_cancel₀ h1, mul_one, _root_.smul_pow, smul_mul_assoc]
    rw [sum_congr rfl hterm, ← sum_mul, ← mul_assoc]
    set z := (-1 : ZMod r) • redTruncN r h3 u
    have h1u : 1 + redTruncN r h3 u = 1 - z := by simp [z]
    have hzM : z ^ (r - 1) = 0 := by
      dsimp only [z, u]
      rw [map_mul, redTruncN_piN, _root_.smul_pow, mul_pow, piN_pow, zero_mul, smul_zero]
    have hg := mul_neg_geom_sum z (r - 1)
    rw [hzM, sub_zero] at hg
    rw [h1u, hg, one_mul]
  set E := expTruncN r r L
  have hdE : derivTruncN r h3 E = derivTruncN r h3 L * redTruncN r h3 E := by
    dsimp only [E]; rw [hL₀]; exact deriv_expTruncN_r r h3 L₀
  let V : TruncN r k := ∑ j ∈ range r, (-u) ^ j
  have hV : (1 + u) * V = 1 := by
    have hu_r : (-u) ^ r = 0 := by
      rw [neg_pow, show u = piN r k * u₀ from rfl, mul_pow, piN_pow, zero_mul, mul_zero]
    have h1u : 1 + u = 1 - (-u) := by ring
    rw [h1u]
    have hg := mul_neg_geom_sum (-u) r
    rwa [hu_r, sub_zero] at hg
  have hd_prod := congrArg (derivTruncN r h3) hV
  rw [derivTruncN_mul r h3, derivTruncN_one r h3, map_add, derivTruncN_one r h3, zero_add,
    map_add, map_one] at hd_prod
  have hredV : (1 + redTruncN r h3 u) * redTruncN r h3 V = 1 := by
    have := congrArg (redTruncN r h3) hV
    simpa using this
  have hdEV_mul : (1 + redTruncN r h3 u) * derivTruncN r h3 (E * V) = 0 := by
    rw [derivTruncN_mul r h3, hdE]
    calc (1 + redTruncN r h3 u) * (derivTruncN r h3 L * redTruncN r h3 E * redTruncN r h3 V +
            redTruncN r h3 E * derivTruncN r h3 V)
        = ((1 + redTruncN r h3 u) * derivTruncN r h3 L) * redTruncN r h3 E * redTruncN r h3 V +
            redTruncN r h3 E * ((1 + redTruncN r h3 u) * derivTruncN r h3 V) := by ring
      _ = derivTruncN r h3 u * redTruncN r h3 E * redTruncN r h3 V +
            redTruncN r h3 E * ((1 + redTruncN r h3 u) * derivTruncN r h3 V) := by rw [hdL]
      _ = redTruncN r h3 E * (derivTruncN r h3 u * redTruncN r h3 V +
            (1 + redTruncN r h3 u) * derivTruncN r h3 V) := by ring
      _ = 0 := by rw [hd_prod, mul_zero]
  have hdEV : derivTruncN r h3 (E * V) = 0 := by
    calc derivTruncN r h3 (E * V)
        = (redTruncN r h3 V * (1 + redTruncN r h3 u)) * derivTruncN r h3 (E * V) := by
            rw [mul_comm (redTruncN r h3 V), hredV, one_mul]
      _ = redTruncN r h3 V * ((1 + redTruncN r h3 u) * derivTruncN r h3 (E * V)) := by ring
      _ = 0 := by rw [hdEV_mul, mul_zero]
  have hEV1 : E * V = 1 := by
    apply ext_coeffN r
    intro d hd
    cases d with
    | zero =>
      rw [coeffN_zero_mul r (by omega), coeffN_one r hd, ite_eq_left rfl]
      have hcE : coeffN r 0 E = 1 := by
        dsimp only [E, expTruncN]
        rw [map_sum, Finset.sum_eq_single 0]
        · rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
            coeffN_one r (by omega), ite_eq_left rfl]
        · intro j hj hj0
          rw [LinearMap.map_smul_of_tower, hL₀, mul_pow, mul_comm (piN r k ^ j),
            coeffN_mul_piN_pow_of_lt _ j 0 (by omega), ite_eq_left (Nat.pos_of_ne_zero hj0),
            smul_zero]
        · intro h0; exfalso; exact h0 (mem_range.mpr (by omega))
      have hcV : coeffN r 0 V = 1 := by
        dsimp only [V]
        rw [map_sum, Finset.sum_eq_single 0]
        · rw [pow_zero, coeffN_one r (by omega), ite_eq_left rfl]
        · intro j hj hj0
          rw [neg_pow, show u = piN r k * u₀ from rfl, mul_pow,
            show (-1 : TruncN r k) ^ j * (piN r k ^ j * u₀ ^ j) =
              ((-1 : TruncN r k) ^ j * u₀ ^ j) * piN r k ^ j by ring,
            coeffN_mul_piN_pow_of_lt _ j 0 (by omega), ite_eq_left (Nat.pos_of_ne_zero hj0)]
        · intro h0; exfalso; exact h0 (mem_range.mpr (by omega))
      rw [hcE, hcV, mul_one]
    | succ d =>
      have hd' : d < r - 1 := by omega
      have h0 := congrArg (coeffN (r - 1) d) hdEV
      rw [map_zero, coeffN_derivTruncN r h3 hd'] at h0
      have hd1_ne : ((d + 1 : ℕ) : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' (by omega) (by omega)
      have hinv : algebraMap (ZMod r) k (((d + 1 : ℕ) : ZMod r)⁻¹) * ((d + 1 : ℕ) : k) = 1 := by
        rw [← map_natCast (algebraMap (ZMod r) k) (d + 1), ← map_mul, inv_mul_cancel₀ hd1_ne,
          map_one]
      have hc0 : coeffN r (d + 1) (E * V) = 0 := by
        calc coeffN r (d + 1) (E * V)
            = (algebraMap (ZMod r) k (((d + 1 : ℕ) : ZMod r)⁻¹) * ((d + 1 : ℕ) : k)) *
                coeffN r (d + 1) (E * V) := by rw [hinv, one_mul]
          _ = algebraMap (ZMod r) k (((d + 1 : ℕ) : ZMod r)⁻¹) *
                (((d + 1 : ℕ) : k) * coeffN r (d + 1) (E * V)) := by ring
          _ = 0 := by rw [h0, mul_zero]
      rw [hc0, coeffN_one r hd, ite_eq_right (Nat.succ_ne_zero d)]
  calc E = E * ((1 + u) * V) := by rw [hV, mul_one]
    _ = (1 + u) * (E * V) := by ring
    _ = 1 + u := by rw [hEV1, mul_one]

theorem expTruncN_injective_of_dvd_piN (h3 : 3 ≤ r) {x₀ y₀ : TruncN r k}
    (h : expTruncN r r (piN r k * x₀) = expTruncN r r (piN r k * y₀)) :
    piN r k * x₀ = piN r k * y₀ := by
  set z₀ : TruncN r k := x₀ - y₀
  set z : TruncN r k := piN r k * z₀
  have hexp1 : expTruncN r r z = 1 := by
    have hadd := expTruncN_add r (N := r) le_rfl z₀ y₀
    have hsum : piN r k * z₀ + piN r k * y₀ = piN r k * x₀ := by simp [z₀, mul_sub]
    rw [hsum, h] at hadd
    have hinv : expTruncN r r (piN r k * y₀) * expTruncN r r (piN r k * (-y₀)) = 1 := by
      rw [← expTruncN_add r (N := r) le_rfl, ← mul_add, add_neg_cancel, mul_zero,
        expTruncN_zero r (by omega)]
    calc expTruncN r r z = expTruncN r r z * (expTruncN r r (piN r k * y₀) * expTruncN r r (piN r k * (-y₀))) := by
          rw [hinv, mul_one]
      _ = (expTruncN r r z * expTruncN r r (piN r k * y₀)) * expTruncN r r (piN r k * (-y₀)) := by ring
      _ = expTruncN r r (piN r k * y₀) * expTruncN r r (piN r k * (-y₀)) := by rw [← hadd]
      _ = 1 := hinv
  have hz0 : z = 0 := by
    apply ext_coeffN r
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      rw [map_zero]
      cases d with
      | zero =>
        rw [show z = z₀ * piN r k ^ 1 by simp [z, mul_comm],
          coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega)]
      | succ d =>
        have h1 := congrArg (coeffN r (d + 1)) hexp1
        rw [coeffN_one r hd, ite_eq_right (Nat.succ_ne_zero d)] at h1
        dsimp only [expTruncN] at h1
        rw [map_sum] at h1
        rw [Finset.sum_eq_single 1] at h1
        · rwa [pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at h1
        · intro j hj hj1
          rw [LinearMap.map_smul_of_tower]
          cases j with
          | zero =>
            rw [pow_zero, coeffN_one r hd, ite_eq_right (Nat.succ_ne_zero d), smul_zero]
          | succ j =>
            cases j with
            | zero => exact absurd rfl hj1
            | succ m =>
              have hpow_zero : ∀ t : ℕ, 2 ≤ t → coeffN r (d + 1) (z ^ t) = 0 := by
                intro t ht
                obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
                have hz_lt : ∀ a ≤ d, coeffN r a z = 0 := fun a ha => by
                  have := ih a (by omega) (by omega)
                  rwa [map_zero] at this
                have hpow_le : ∀ (q a : ℕ), a ≤ d → coeffN r a (z ^ (q + 1)) = 0 := by
                  intro q
                  induction q with
                  | zero => intro a ha; rw [pow_one]; exact hz_lt a ha
                  | succ q ihq =>
                    intro a ha
                    rw [pow_succ, coeffN_mul r (by omega)]
                    refine sum_eq_zero fun i hi => ?_
                    have hi' := mem_range.mp hi
                    rw [ihq i (by omega), zero_mul]
                rw [pow_succ, coeffN_mul r (by omega)]
                refine sum_eq_zero fun i hi => ?_
                have hi' := mem_range.mp hi
                by_cases hid : i ≤ d
                · rw [hpow_le s i hid, zero_mul]
                · have hsub0 : d + 1 - i = 0 := by omega
                  rw [hsub0, hz_lt 0 (Nat.zero_le d), mul_zero]
              rw [hpow_zero (m + 2) (by omega), smul_zero]
        · intro h1mem; exfalso; exact h1mem (mem_range.mpr (by omega))
  exact sub_eq_zero.mp (by rw [← mul_sub]; exact hz0)

/-- The truncated degree-`(r-1)` logarithm divided by `L`:
`F0 r L a = ∑_{n=1}^{r-1} (-1)^{n-1} n⁻¹ L^{n-1} a^n` in `TruncR r k`. -/
noncomputable def F0 (L a : TruncR r k) : TruncR r k :=
  ∑ n ∈ Icc 1 (r - 1), ((-1 : ZMod r) ^ (n - 1) * (n : ZMod r)⁻¹) • (L ^ (n - 1) * a ^ n)

/-- **Homomorphism identity for `F0`:** when `L = piT * u` with `u` a unit in `TruncR r k`,
`F0 r L (a + b + L * a * b) = F0 r L a + F0 r L b`. -/
theorem F0_mul_add (h3 : 3 ≤ r) {u : TruncR r k} (hu : IsUnit u) (a b : TruncR r k) :
    let L := piT r k * u
    F0 r L (a + b + L * a * b) = F0 r L a + F0 r L b := by
  intro L
  have hlift : ∀ f : TruncR r k, ∃ F : TruncN r k, redTruncN r h3 F = f := fun f => by
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
    exact ⟨AdjoinRoot.mk (X ^ r : k[X]) P, redTruncN_mk r h3 P⟩
  obtain ⟨U, hU⟩ := hlift u
  obtain ⟨A, hA⟩ := hlift a
  obtain ⟨B, hB⟩ := hlift b
  let Lhat : TruncN r k := piN r k * U
  have hLhat : redTruncN r h3 Lhat = L := by
    simp only [Lhat, L, map_mul, redTruncN_piN, hU, piT]
  have hlog_add : logTruncN r (Lhat * (A + B + Lhat * A * B)) =
      logTruncN r (Lhat * A) + logTruncN r (Lhat * B) := by
    have hdvd_log : ∀ W : TruncN r k, ∃ Z : TruncN r k, logTruncN r (Lhat * W) = piN r k * Z :=
      fun W => by
        refine ⟨U * ∑ n ∈ Icc 1 (r - 1), ((-1 : ZMod r) ^ (n - 1) * (n : ZMod r)⁻¹) •
            (Lhat ^ (n - 1) * W ^ n), ?_⟩
        dsimp only [logTruncN]
        rw [← mul_assoc, show piN r k * U = Lhat from rfl, Finset.mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hn1 := (mem_Icc.1 hn).1
        rw [mul_smul_comm, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn1]
    obtain ⟨Z1, hZ1⟩ := hdvd_log (A + B + Lhat * A * B)
    obtain ⟨Z2, hZ2⟩ := hdvd_log A
    obtain ⟨Z3, hZ3⟩ := hdvd_log B
    have hexp : expTruncN r r (piN r k * Z1) = expTruncN r r (piN r k * (Z2 + Z3)) := by
      rw [mul_add (piN r k) Z2 Z3, expTruncN_add r (N := r) le_rfl Z2 Z3, ← hZ1, ← hZ2, ← hZ3,
        show Lhat * (A + B + Lhat * A * B) = piN r k * (U * (A + B + Lhat * A * B)) by
            simp only [Lhat]; ring,
        show Lhat * A = piN r k * (U * A) by simp only [Lhat]; ring,
        show Lhat * B = piN r k * (U * B) by simp only [Lhat]; ring,
        expTruncN_logTruncN r h3, expTruncN_logTruncN r h3, expTruncN_logTruncN r h3]
      ring
    rw [hZ1, hZ2, hZ3, ← mul_add]
    exact expTruncN_injective_of_dvd_piN r h3 hexp
  -- Factor `Lhat = piN r k * U` out of `logTruncN r (Lhat * W)`!
  let F0hat : TruncN r k → TruncN r k := fun W =>
    ∑ n ∈ Icc 1 (r - 1), ((-1 : ZMod r) ^ (n - 1) * (n : ZMod r)⁻¹) • (Lhat ^ (n - 1) * W ^ n)
  have hlog_eq : ∀ W : TruncN r k, logTruncN r (Lhat * W) = Lhat * F0hat W := fun W => by
    dsimp only [logTruncN, F0hat]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn1 := (mem_Icc.1 hn).1
    rw [mul_smul_comm, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn1]
  have hred_F0hat : ∀ W : TruncN r k, redTruncN r h3 (F0hat W) = F0 r L (redTruncN r h3 W) :=
    fun W => by
      dsimp only [F0hat, F0]
      rw [map_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [AlgHom.map_smul_of_tower, map_mul, map_pow, map_pow, hLhat]
  have hzero_mul : piN r k * (U * (F0hat (A + B + Lhat * A * B) - F0hat A - F0hat B)) = 0 := by
    have := sub_eq_zero.mpr hlog_add
    rw [hlog_eq, hlog_eq, hlog_eq] at this
    calc piN r k * (U * (F0hat (A + B + Lhat * A * B) - F0hat A - F0hat B))
        = Lhat * F0hat (A + B + Lhat * A * B) - (Lhat * F0hat A + Lhat * F0hat B) := by
            simp only [Lhat]; ring
      _ = 0 := this
  -- In `TruncN r k`, `piN r k * G = 0` implies `redTruncN r h3 G = 0`!
  have hred_zero : redTruncN r h3 (U * (F0hat (A + B + Lhat * A * B) - F0hat A - F0hat B)) = 0 := by
    apply ext_coeffN (r - 1)
    intro d hd
    rw [map_zero, coeffN_redTruncN r h3 hd]
    have h1 := congrArg (coeffN r (d + 1)) hzero_mul
    rw [map_zero, mul_comm, show piN r k = piN r k ^ 1 from (pow_one _).symm,
      coeffN_mul_piN_pow_of_lt _ 1 (d + 1) (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel] at h1
    exact h1
  rw [map_mul, hU, map_sub, map_sub, hred_F0hat, hred_F0hat, hred_F0hat,
    map_add, map_add, map_mul, map_mul, hLhat, hA, hB] at hred_zero
  -- Cancel the unit `u`!
  obtain ⟨u', hu'⟩ := hu
  have hsub0 : F0 r L (a + b + L * a * b) - F0 r L a - F0 r L b = 0 := by
    calc F0 r L (a + b + L * a * b) - F0 r L a - F0 r L b
        = (↑u'⁻¹ * u) * (F0 r L (a + b + L * a * b) - F0 r L a - F0 r L b) := by
            rw [← hu', Units.inv_mul, one_mul]
      _ = ↑u'⁻¹ * (u * (F0 r L (a + b + L * a * b) - F0 r L a - F0 r L b)) := by ring
      _ = 0 := by rw [hred_zero, mul_zero]
  linear_combination hsub0

end TruncLogN

/-! ### Local structure of `OL r A` inside `DescentAlg (Kl r) A` and definition of `d_JLs` -/

/-- Embedding `OL r A →+* DescentAlg (Kl r) A` extending `embOR : OR r → Kl r`. -/
noncomputable def embOL (A : ℤ) : OL r A →+* DescentAlg (Kl r) (A : Kl r) :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])).comp (embOR r : OR r →+* Kl r))
    (sqrtA (Kl r) (A : Kl r)) (by
      have hmap : ((X ^ 2 - C (A : OR r) : (OR r)[X]).map
          ((AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])).comp (embOR r : OR r →+* Kl r))) =
          X ^ 2 - C (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (A : Kl r)) := by
        simp [Polynomial.map_sub, Polynomial.map_pow, map_intCast]
      rw [← eval_map, hmap, eval_sub, eval_pow, eval_X, eval_C, sqrtA_sq, sub_self])

@[simp] theorem embOL_of (A : ℤ) (x : OR r) :
    embOL r A (AdjoinRoot.of _ x) = AdjoinRoot.of _ (embOR r x) := AdjoinRoot.lift_of _

@[simp] theorem embOL_s (A : ℤ) :
    embOL r A (OL.s r A) = sqrtA (Kl r) (A : Kl r) := AdjoinRoot.lift_root _

theorem quadRe_of_mul_root' {R : Type*} [CommRing R] (c x : R) :
    quadRe c (AdjoinRoot.of (X ^ 2 - C c : R[X]) x * AdjoinRoot.root _) = 0 := by
  have hsm : AdjoinRoot.of (X ^ 2 - C c : R[X]) x * AdjoinRoot.root (X ^ 2 - C c : R[X]) =
      x • AdjoinRoot.root (X ^ 2 - C c : R[X]) := by
    rw [Algebra.smul_def]; rfl
  rw [hsm, LinearMap.map_smul, quadRe_root, smul_zero]

theorem quadIm_of_mul_root' {R : Type*} [CommRing R] (c x : R) :
    quadIm c (AdjoinRoot.of (X ^ 2 - C c : R[X]) x * AdjoinRoot.root _) = x := by
  have hsm : AdjoinRoot.of (X ^ 2 - C c : R[X]) x * AdjoinRoot.root (X ^ 2 - C c : R[X]) =
      x • AdjoinRoot.root (X ^ 2 - C c : R[X]) := by
    rw [Algebra.smul_def]; rfl
  rw [hsm, LinearMap.map_smul, quadIm_root, smul_eq_mul, mul_one]

theorem embOL_injective (A : ℤ) : Function.Injective (embOL r A) := by
  intro z₁ z₂ hz
  have h1 := quad_decomp (c := (A : OR r)) z₁
  have h2 := quad_decomp (c := (A : OR r)) z₂
  rw [h1, h2] at hz ⊢
  simp only [map_add, map_mul, embOL_of] at hz
  have hs : embOL r A (AdjoinRoot.root (X ^ 2 - C (A : OR r) : (OR r)[X])) =
      AdjoinRoot.root (X ^ 2 - C (A : Kl r) : (Kl r)[X]) := embOL_s r A
  rw [hs] at hz
  have hre := congrArg (quadRe (c := (A : Kl r))) hz
  have him := congrArg (quadIm (c := (A : Kl r))) hz
  simp only [map_add, quadRe_of, quadIm_of, quadRe_of_mul_root', quadIm_of_mul_root',
    add_zero, zero_add] at hre him
  rw [embOR_injective r hre, embOR_injective r him]

/-- Conjugation `s ↦ -s` on `OL r A`. -/
noncomputable def conjOL (A : ℤ) : OL r A →+* OL r A :=
  AdjoinRoot.lift (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])) (-(OL.s r A)) (by
    rw [← eval_map]
    simp [Polynomial.map_sub, Polynomial.map_pow, OL.s, quad_root_sq])

@[simp] theorem conjOL_of (A : ℤ) (x : OR r) :
    conjOL r A (AdjoinRoot.of _ x) = AdjoinRoot.of _ x := AdjoinRoot.lift_of _

@[simp] theorem conjOL_s (A : ℤ) : conjOL r A (OL.s r A) = -(OL.s r A) := AdjoinRoot.lift_root _

theorem conjOL_conjOL (A : ℤ) (z : OL r A) : conjOL r A (conjOL r A z) = z := by
  have hext : (conjOL r A).comp (conjOL r A) = RingHom.id (OL r A) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x => by simp) ?_
    change conjOL r A (conjOL r A (OL.s r A)) = OL.s r A
    simp
  exact RingHom.congr_fun hext z

/-- Conjugation `√A ↦ -√A` on `DescentAlg (Kl r) A`. -/
noncomputable def conjL (A : ℤ) :
    DescentAlg (Kl r) (A : Kl r) →+* DescentAlg (Kl r) (A : Kl r) :=
  AdjoinRoot.lift (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))
    (-(sqrtA (Kl r) (A : Kl r))) (by
      rw [← eval_map]
      simp [Polynomial.map_sub, Polynomial.map_pow, sqrtA_sq])

@[simp] theorem conjL_of (A : ℤ) (x : Kl r) :
    conjL r A (AdjoinRoot.of _ x) = AdjoinRoot.of _ x := AdjoinRoot.lift_of _

@[simp] theorem conjL_sqrtA (A : ℤ) :
    conjL r A (sqrtA (Kl r) (A : Kl r)) = -(sqrtA (Kl r) (A : Kl r)) := AdjoinRoot.lift_root _

theorem conjL_conjL (A : ℤ) (z : DescentAlg (Kl r) (A : Kl r)) : conjL r A (conjL r A z) = z := by
  have hext : (conjL r A).comp (conjL r A) = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x => by simp) (by simp)
  exact RingHom.congr_fun hext z

theorem embOL_conjOL (A : ℤ) (z : OL r A) :
    embOL r A (conjOL r A z) = conjL r A (embOL r A z) := by
  have hext : (embOL r A).comp (conjOL r A) = (conjL r A).comp (embOL r A) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x => by simp) ?_
    change embOL r A (conjOL r A (OL.s r A)) = conjL r A (embOL r A (OL.s r A))
    simp
  exact RingHom.congr_fun hext z

/-- Compatibility of `conjOL` with `modRL` and `conjUAbar` at every coefficient. -/
theorem coeffPi_modRL_conjOL (h3 : 3 ≤ r) (A : ℤ) {d : ℕ} (hd : d < r - 1) (z : OL r A) :
    coeffPi r d (modRL r h3 A (conjOL r A z)) =
      conjUAbar r A (coeffPi r d (modRL r h3 A z)) := by
  rw [quad_decomp (c := (A : OR r)) z]
  have hs_conj : conjOL r A (AdjoinRoot.root (X ^ 2 - C (A : OR r) : (OR r)[X])) = -(OL.s r A) :=
    conjOL_s r A
  have hs_mod : modRL r h3 A (AdjoinRoot.root (X ^ 2 - C (A : OR r) : (OR r)[X])) =
      algebraMap (UAbar r A) _ (sBar r A) := modRL_s r h3 A
  simp only [map_add, map_mul, conjOL_of, hs_conj, mul_neg, map_neg, modRL_ofOR, modRL_s, hs_mod]
  have h1 : ∀ x : OR r,
      coeffPi r d (incTruncR r A (modR r h3 x)) =
        algebraMap (ZMod r) (UAbar r A) (coeffPi r d (modR r h3 x)) := fun x =>
    coeffPi_incTruncR r A hd (modR r h3 x)
  have h2 : ∀ x : OR r,
      coeffPi r d (incTruncR r A (modR r h3 x) * algebraMap (UAbar r A) _ (sBar r A)) =
        algebraMap (ZMod r) (UAbar r A) (coeffPi r d (modR r h3 x)) * sBar r A := fun x => by
    rw [mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, h1 x, mul_comm]
  rw [h1, h2, map_mul, AlgHom.commutes, AlgHom.commutes,
    show conjUAbar r A (sBar r A) = -(sBar r A) from conjUAbar_root r A]
  ring

/-- `UAbar.re` at `coeffPi d (modRL z)` equals `coeffPi d (modR (OL.re z))`. -/
theorem UAbar_re_coeffPi_modRL (h3 : 3 ≤ r) (A : ℤ) {d : ℕ} (hd : d < r - 1) (z : OL r A) :
    UAbar.re r A (coeffPi r d (modRL r h3 A z)) = coeffPi r d (modR r h3 (OL.re r A z)) := by
  conv_lhs => rw [quad_decomp (c := (A : OR r)) z]
  have hs_mod : modRL r h3 A (AdjoinRoot.root (X ^ 2 - C (A : OR r) : (OR r)[X])) =
      algebraMap (UAbar r A) _ (sBar r A) := modRL_s r h3 A
  simp only [map_add, map_mul, modRL_ofOR, hs_mod]
  have h1 : coeffPi r d (incTruncR r A (modR r h3 (quadRe (A : OR r) z))) =
      AdjoinRoot.of _ (coeffPi r d (modR r h3 (quadRe (A : OR r) z))) :=
    coeffPi_incTruncR r A hd _
  have h2 : coeffPi r d (incTruncR r A (modR r h3 (quadIm (A : OR r) z)) *
      algebraMap (UAbar r A) _ (sBar r A)) =
      AdjoinRoot.of _ (coeffPi r d (modR r h3 (quadIm (A : OR r) z))) * sBar r A := by
    rw [mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul,
      coeffPi_incTruncR r A hd, mul_comm]; rfl
  rw [h1, h2, UAbar.re, quadRe_of, sBar, quadRe_of_mul_root', add_zero]
  rfl

/-- Divisibility by `AdjoinRoot.of _ (lamO r ^ k)` (`k ≤ r - 1`) in `OL r A`. -/
theorem ol_lamO_pow_dvd_iff_coeffPi (h3 : 3 ≤ r) (A : ℤ) {k : ℕ} (hk : k ≤ r - 1) (z : OL r A) :
    AdjoinRoot.of _ (lamO r ^ k) ∣ z ↔ ∀ d < k, coeffPi r d (modRL r h3 A z) = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ d hd
    rw [map_mul (modRL r h3 A), modRL_ofOR, map_pow (modR r h3), modR_lamO r h3, neg_pow, mul_pow,
      map_mul (incTruncR r A), map_mul (incTruncR r A), map_pow (incTruncR r A),
      map_pow (incTruncR r A), map_pow (incTruncR r A), map_neg, map_one, incTruncR_piT]
    have hre : (-1 : TruncR r (UAbar r A)) ^ k *
        (piT r (UAbar r A) ^ k * incTruncR r A (psiTrunc r) ^ k) * modRL r h3 A w =
        ((-1 : TruncR r (UAbar r A)) ^ k * incTruncR r A (psiTrunc r) ^ k * modRL r h3 A w) *
          piT r (UAbar r A) ^ k := by ring
    rw [hre, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ k d (by omega), ite_eq_left hd]
  · intro hzero
    have hre_dvd : lamO r ^ k ∣ OL.re r A z := by
      rw [lamO_pow_dvd_iff_coeffPi r h3 hk]
      intro d hd
      rw [← UAbar_re_coeffPi_modRL r h3 A (by omega) z, hzero d hd, map_zero]
    have him_dvd : lamO r ^ k ∣ OL.im r A z := by
      rw [lamO_pow_dvd_iff_coeffPi r h3 hk]
      intro d hd
      rw [← UAbar_im_coeffPi_modRL r h3 A (by omega) z, hzero d hd, map_zero]
    obtain ⟨a, ha⟩ := hre_dvd
    obtain ⟨b, hb⟩ := him_dvd
    refine ⟨AdjoinRoot.of _ a + AdjoinRoot.of _ b * OL.s r A, ?_⟩
    conv_lhs => rw [quad_decomp (c := (A : OR r)) z]
    change AdjoinRoot.of _ (OL.re r A z) + AdjoinRoot.of _ (OL.im r A z) * OL.s r A = _
    rw [ha, hb, map_mul, map_mul]
    ring

theorem modRL_eq_zero_iff (h3 : 3 ≤ r) (A : ℤ) (z : OL r A) :
    modRL r h3 A z = 0 ↔ (r : OL r A) ∣ z := by
  have h1 : modRL r h3 A z = 0 ↔ ∀ d < r - 1, coeffPi r d (modRL r h3 A z) = 0 := by
    constructor
    · intro h d _; rw [h, map_zero]
    · intro h; exact ext_coeffN (r - 1) fun d hd => by rw [map_zero]; exact h d hd
  rw [h1, ← ol_lamO_pow_dvd_iff_coeffPi r h3 A le_rfl z, r_eq_vOL r h3 A]
  set uV : (OL r A)ˣ := Units.map (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) : OR r →+* OL r A).toMonoidHom (vO r h3)
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(↑uV⁻¹ : OL r A) * w, ?_⟩
    rw [← map_pow]
    calc AdjoinRoot.of _ (lamO r ^ (r - 1)) * w
        = ((uV : OL r A) * (↑uV⁻¹ : OL r A)) * (AdjoinRoot.of _ (lamO r ^ (r - 1)) * w) := by
            rw [Units.mul_inv, one_mul]
      _ = (uV : OL r A) * AdjoinRoot.of _ (lamO r ^ (r - 1)) * ((↑uV⁻¹ : OL r A) * w) := by ring
  · rintro ⟨w, rfl⟩
    rw [← map_pow]
    exact ⟨(uV : OL r A) * w, by ring⟩

/-- When `(A/r) = -1`, `z ∈ OL r A` is a unit iff `coeffPi 0 (modRL z) ≠ 0`. -/
theorem isUnit_ol_of_coeffPi_zero_ne (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (z : OL r A) (hz : coeffPi r 0 (modRL r h3 A z) ≠ 0) : IsUnit z := by
  let a := OL.re r A z
  let b := OL.im r A z
  let a0 := coeffPi r 0 (modR r h3 a)
  let b0 := coeffPi r 0 (modR r h3 b)
  have hab0 : a0 ^ 2 - (A : ZMod r) * b0 ^ 2 ≠ 0 := by
    intro h0
    have hnsq : ¬ IsSquare (A : ZMod r) := (legendreSym.eq_neg_one_iff r).mp hA
    have hb0_zero : b0 = 0 := by
      by_contra hbn
      apply hnsq
      refine ⟨a0 * b0⁻¹, ?_⟩
      have hsq : a0 ^ 2 = (A : ZMod r) * b0 ^ 2 := sub_eq_zero.mp h0
      have : (a0 * b0⁻¹) * (a0 * b0⁻¹) = a0 ^ 2 * (b0 ^ 2)⁻¹ := by ring
      rw [this, hsq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hbn), mul_one]
    have ha0_zero : a0 = 0 := by
      rw [hb0_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h0
      exact sq_eq_zero_iff.mp h0
    apply hz
    rw [quad_decomp (c := (A : ZMod r)) (coeffPi r 0 (modRL r h3 A z))]
    change AdjoinRoot.of _ (UAbar.re r A (coeffPi r 0 (modRL r h3 A z))) +
        AdjoinRoot.of _ (UAbar.im r A (coeffPi r 0 (modRL r h3 A z))) * sBar r A = 0
    rw [UAbar_re_coeffPi_modRL r h3 A (by omega), UAbar_im_coeffPi_modRL r h3 A (by omega),
      show coeffPi r 0 (modR r h3 (OL.re r A z)) = a0 from rfl,
      show coeffPi r 0 (modR r h3 (OL.im r A z)) = b0 from rfl,
      ha0_zero, hb0_zero, map_zero, zero_mul, add_zero]
  have hnorm_unit : IsUnit (a ^ 2 - (A : OR r) * b ^ 2) := by
    apply isUnit_or_of_coeffPi_zero_ne r h3
    have hmodA : modR r h3 (A : OR r) = algebraMap (ZMod r) _ (A : ZMod r) := by
      rw [← map_intCast (AdjoinRoot.of (cyclotomic r ℤ_[r])) A, modR_of, map_intCast]
    rw [map_sub, map_pow, map_mul, hmodA, map_pow, map_sub,
      sq, coeffPi, coeffN_zero_mul (r - 1) (by omega),
      coeffN_zero_mul (r - 1) (by omega), coeffN_of (r - 1) (by omega), ite_eq_left rfl,
      sq, coeffN_zero_mul (r - 1) (by omega)]
    change a0 * a0 - (A : ZMod r) * (b0 * b0) ≠ 0
    simpa only [sq] using hab0
  obtain ⟨u, hu⟩ := hnorm_unit
  have hz_mul : z * conjOL r A z = AdjoinRoot.of _ (a ^ 2 - (A : OR r) * b ^ 2) := by
    have hzd : z = AdjoinRoot.of _ a + AdjoinRoot.of _ b * OL.s r A := quad_decomp (c := (A : OR r)) z
    conv_lhs => rw [hzd]
    simp only [map_add, map_mul, conjOL_of, conjOL_s, map_sub, map_pow]
    have hss : OL.s r A * OL.s r A = AdjoinRoot.of _ (A : OR r) := by
      rw [← sq]; exact quad_root_sq (c := (A : OR r))
    calc (AdjoinRoot.of _ a + AdjoinRoot.of _ b * OL.s r A) *
            (AdjoinRoot.of _ a + AdjoinRoot.of _ b * -(OL.s r A))
        = AdjoinRoot.of _ a ^ 2 - AdjoinRoot.of _ b ^ 2 * (OL.s r A * OL.s r A) := by ring
      _ = AdjoinRoot.of _ a ^ 2 - AdjoinRoot.of _ (A : OR r) * AdjoinRoot.of _ b ^ 2 := by
            rw [hss]; ring
  exact isUnit_iff_exists_inv.mpr ⟨conjOL r A z * AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (↑u⁻¹ : OR r), by
    rw [← mul_assoc, hz_mul, ← hu, ← map_mul, Units.mul_inv, map_one]⟩

/-- Clearing denominators in `Kl r`: for any `x : Kl r`, `∃ N : ℕ, ∃ y : OR r, (r : Kl r)^N * x = embOR y`. -/
theorem exists_pow_r_mul_mem_embOR (x : Kl r) :
    ∃ (N : ℕ) (y : OR r), (r : Kl r) ^ N * x = embOR r y := by
  let pb := IsPrimitiveRoot.powerBasis ℚ_[r] (zetaL_prim r)
  have hx : x = ∑ j : Fin pb.dim, algebraMap ℚ_[r] (Kl r) (pb.basis.repr x j) * zetaL r ^ (j : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr x]
    refine sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, pb.basis_eq_pow]; rfl
  have hval_rpow : ∀ n : ℕ, ((r : ℚ_[r]) ^ n).valuation = (n : ℤ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Padic.valuation_mul (pow_ne_zero n (Nat.cast_ne_zero.mpr hr.out.ne_zero))
        (Nat.cast_ne_zero.mpr hr.out.ne_zero), ih, Padic.valuation_p, Nat.cast_succ]
  have hclear_q : ∀ q : ℚ_[r], ∃ (n : ℕ) (c : ℤ_[r]), (r : ℚ_[r]) ^ n * q = (c : ℚ_[r]) := by
    intro q
    by_cases hq0 : q = 0
    · exact ⟨0, 0, by simp [hq0]⟩
    · let n : ℕ := (-q.valuation).toNat
      have hn : (0 : ℤ) ≤ ((r : ℚ_[r]) ^ n * q).valuation := by
        rw [Padic.valuation_mul (pow_ne_zero n (Nat.cast_ne_zero.mpr hr.out.ne_zero)) hq0,
          hval_rpow n]
        omega
      have hle : ‖(r : ℚ_[r]) ^ n * q‖ ≤ 1 := by
        rw [Padic.norm_eq_zpow_neg_valuation (mul_ne_zero
          (pow_ne_zero n (Nat.cast_ne_zero.mpr hr.out.ne_zero)) hq0)]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.out.one_le
        exact zpow_le_one_of_nonpos₀ hr1 (by omega)
      exact ⟨n, ⟨(r : ℚ_[r]) ^ n * q, hle⟩, rfl⟩
  choose n_j c_j hc_j using fun j : Fin pb.dim => hclear_q (pb.basis.repr x j)
  let N : ℕ := Finset.univ.sup n_j
  refine ⟨N, ∑ j : Fin pb.dim,
      AdjoinRoot.of _ ((r : ℤ_[r]) ^ (N - n_j j) * c_j j) * zetaO r ^ (j : ℕ), ?_⟩
  rw [hx, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have hle : n_j j ≤ N := Finset.le_sup (mem_univ j)
  rw [map_mul, map_pow, embOR_of, embOR_zetaO, PadicInt.coe_mul, PadicInt.coe_pow,
    PadicInt.coe_natCast, map_mul, map_pow, map_natCast, ← hc_j j, map_mul, map_pow, map_natCast,
    ← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

/-- **Unit ratio lemma:** for every `x : (DescentAlg (Kl r) A)ˣ`, `conjL x * x⁻¹` is the image
of `conjOL u * u⁻¹` for a unit `u : (OL r A)ˣ`. -/
theorem exists_ol_unit_ratio (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (x : (DescentAlg (Kl r) (A : Kl r))ˣ) :
    ∃ u : (OL r A)ˣ,
      embOL r A (conjOL r A (u : OL r A) * (↑u⁻¹ : OL r A)) =
        conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r)) := by
  let α : Kl r := quadRe (c := (A : Kl r)) (x : DescentAlg (Kl r) (A : Kl r))
  let β : Kl r := quadIm (c := (A : Kl r)) (x : DescentAlg (Kl r) (A : Kl r))
  obtain ⟨N₁, a₁, ha₁⟩ := exists_pow_r_mul_mem_embOR r α
  obtain ⟨N₂, b₂, hb₂⟩ := exists_pow_r_mul_mem_embOR r β
  let N := max N₁ N₂
  let a : OR r := (r : OR r) ^ (N - N₁) * a₁
  let b : OR r := (r : OR r) ^ (N - N₂) * b₂
  let z : OL r A := AdjoinRoot.of _ a + AdjoinRoot.of _ b * OL.s r A
  have hz_eq : embOL r A z = AdjoinRoot.of _ ((r : Kl r) ^ N) * (x : DescentAlg (Kl r) (A : Kl r)) := by
    have ha_emb : embOR r a = (r : Kl r) ^ N * α := by
      dsimp only [a]
      rw [map_mul, map_pow, map_natCast, ← ha₁, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (le_max_left N₁ N₂)]
    have hb_emb : embOR r b = (r : Kl r) ^ N * β := by
      dsimp only [b]
      rw [map_mul, map_pow, map_natCast, ← hb₂, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (le_max_right N₁ N₂)]
    dsimp only [z]
    rw [map_add (embOL r A), map_mul (embOL r A), embOL_of, embOL_of, embOL_s, ha_emb, hb_emb]
    conv_rhs => rw [quad_decomp (c := (A : Kl r)) (x : DescentAlg (Kl r) (A : Kl r))]
    change AdjoinRoot.of _ ((r : Kl r) ^ N * α) +
        AdjoinRoot.of _ ((r : Kl r) ^ N * β) * sqrtA (Kl r) (A : Kl r) =
      AdjoinRoot.of _ ((r : Kl r) ^ N) *
        (AdjoinRoot.of _ α + AdjoinRoot.of _ β * sqrtA (Kl r) (A : Kl r))
    rw [map_mul, map_mul]; ring
  haveI : Nontrivial (DescentAlg (Kl r) (A : Kl r)) :=
    ⟨⟨1, 0, fun h => one_ne_zero (by
      have hq := congrArg (quadRe (c := (A : Kl r))) h
      rw [show (1 : DescentAlg (Kl r) (A : Kl r)) = AdjoinRoot.of _ 1 from (map_one _).symm,
        quadRe_of, map_zero] at hq
      exact hq)⟩⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hz_eq
    have hrN_unit : IsUnit (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((r : Kl r) ^ N)) :=
      ((IsUnit.mk0 _ (pow_ne_zero N (Nat.cast_ne_zero.mpr hr.out.ne_zero))).map _)
    have hprod_unit : IsUnit (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((r : Kl r) ^ N) *
        (x : DescentAlg (Kl r) (A : Kl r))) := hrN_unit.mul x.isUnit
    rw [← hz_eq] at hprod_unit
    exact not_isUnit_zero hprod_unit
  have hex_not_dvd : ∃ m : ℕ, ¬ ((r : OL r A) ^ (m + 1) ∣ z) := by
    by_contra hall
    push Not at hall
    apply hz_ne
    apply ol_haus r A z
    intro n
    cases n with
    | zero => simp
    | succ n => exact hall n
  classical
  let m : ℕ := Nat.find hex_not_dvd
  have hm_not : ¬ ((r : OL r A) ^ (m + 1) ∣ z) := Nat.find_spec hex_not_dvd
  have hm_dvd : (r : OL r A) ^ m ∣ z := by
    cases hm0 : m with
    | zero => simp
    | succ k =>
      have hk : k < m := by omega
      have := Nat.find_min hex_not_dvd hk
      push Not at this
      exact this
  obtain ⟨z₁, hz₁⟩ := hm_dvd
  have hz₁_not : ¬ ((r : OL r A) ∣ z₁) := by
    rintro ⟨w, rfl⟩
    exact hm_not ⟨w, by rw [hz₁, pow_succ (r : OL r A) m]; ring⟩
  have hmod_ne : modRL r h3 A z₁ ≠ 0 := mt (modRL_eq_zero_iff r h3 A z₁).mp hz₁_not
  have hex_coeff : ∃ j : ℕ, j < r - 1 ∧ coeffPi r j (modRL r h3 A z₁) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmod_ne (ext_coeffN (r - 1) fun d hd => by rw [map_zero]; exact hall d hd)
  let j : ℕ := Nat.find hex_coeff
  have hj_spec := Nat.find_spec hex_coeff
  have hj_lt : j < r - 1 := hj_spec.1
  have hj_ne : coeffPi r j (modRL r h3 A z₁) ≠ 0 := hj_spec.2
  have hj_zero : ∀ d < j, coeffPi r d (modRL r h3 A z₁) = 0 := fun d hd => by
    by_contra hne
    exact Nat.find_min hex_coeff hd ⟨by omega, hne⟩
  obtain ⟨u₀, hu₀⟩ := (ol_lamO_pow_dvd_iff_coeffPi r h3 A (by omega) z₁).mpr hj_zero
  have hu₀_coeff : coeffPi r 0 (modRL r h3 A u₀) ≠ 0 := by
    intro h0
    apply hj_ne
    rw [hu₀, map_mul (modRL r h3 A), modRL_ofOR, map_pow (modR r h3), modR_lamO r h3, neg_pow,
      mul_pow, map_mul (incTruncR r A), map_mul (incTruncR r A), map_pow (incTruncR r A),
      map_pow (incTruncR r A), map_pow (incTruncR r A), map_neg, map_one, incTruncR_piT]
    have hre : (-1 : TruncR r (UAbar r A)) ^ j *
        (piT r (UAbar r A) ^ j * incTruncR r A (psiTrunc r) ^ j) * modRL r h3 A u₀ =
        ((-1 : TruncR r (UAbar r A)) ^ j * incTruncR r A (psiTrunc r) ^ j * modRL r h3 A u₀) *
          piT r (UAbar r A) ^ j := by ring
    rw [hre, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ j j hj_lt, ite_eq_right (lt_irrefl _),
      Nat.sub_self, coeffN_zero_mul (r - 1) (by omega), show coeffN (r - 1) 0 (modRL r h3 A u₀) =
        coeffPi r 0 (modRL r h3 A u₀) from rfl, h0, mul_zero]
  have hu_unit : IsUnit u₀ := isUnit_ol_of_coeffPi_zero_ne r h3 A hA u₀ hu₀_coeff
  let u : (OL r A)ˣ := hu_unit.unit
  refine ⟨u, ?_⟩
  let cK : Kl r := (r : Kl r) ^ m * embOR r (lamO r) ^ j
  have hcK_ne : cK ≠ 0 := mul_ne_zero
    (pow_ne_zero m (Nat.cast_ne_zero.mpr hr.out.ne_zero))
    (pow_ne_zero j (fun h => lamO_ne_zero r h3 (embOR_injective r (h.trans (map_zero _).symm))))
  have hc_emb : embOL r A z = AdjoinRoot.of _ cK * embOL r A (u : OL r A) := by
    rw [hz₁, hu₀, map_mul (embOL r A), map_pow (embOL r A), map_natCast (embOL r A),
      map_mul (embOL r A), embOL_of, map_pow (embOR r)]
    have h1 : (r : DescentAlg (Kl r) (A : Kl r)) ^ m =
        AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((r : Kl r) ^ m) := by
      rw [map_pow, map_natCast]
    rw [h1, ← mul_assoc, ← map_mul]; rfl
  have hrel : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((r : Kl r) ^ N) *
      (x : DescentAlg (Kl r) (A : Kl r)) =
      AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) cK * embOL r A (u : OL r A) :=
    hz_eq.symm.trans hc_emb
  have hrel_conj := congrArg (conjL r A) hrel
  simp only [map_mul, conjL_of, ← embOL_conjOL] at hrel_conj
  have h1 : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((r : Kl r) ^ N) *
      (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) cK *
        (embOL r A (conjOL r A (u : OL r A)) * (x : DescentAlg (Kl r) (A : Kl r)))) =
      AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((r : Kl r) ^ N) *
      (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) cK *
        (conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * embOL r A (u : OL r A))) := by
    calc _ = (AdjoinRoot.of _ ((r : Kl r) ^ N) * (x : DescentAlg (Kl r) (A : Kl r))) *
            (AdjoinRoot.of _ cK * embOL r A (conjOL r A (u : OL r A))) := by ring
      _ = (AdjoinRoot.of _ cK * embOL r A (u : OL r A)) *
            (AdjoinRoot.of _ ((r : Kl r) ^ N) * conjL r A (x : DescentAlg (Kl r) (A : Kl r))) := by
              rw [hrel, ← hrel_conj]
      _ = _ := by ring
  have hrN_inv : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (((r : Kl r) ^ N)⁻¹) *
      AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((r : Kl r) ^ N) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero N (Nat.cast_ne_zero.mpr hr.out.ne_zero)), map_one]
  have hcK_inv : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) cK⁻¹ *
      AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) cK = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hcK_ne, map_one]
  have h2 : embOL r A (conjOL r A (u : OL r A)) * (x : DescentAlg (Kl r) (A : Kl r)) =
      conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * embOL r A (u : OL r A) := by
    have hstep1 := congrArg (fun t =>
      AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (((r : Kl r) ^ N)⁻¹) *
        (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) cK⁻¹ * t)) h1
    have hsimp : ∀ w : DescentAlg (Kl r) (A : Kl r),
        AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (((r : Kl r) ^ N)⁻¹) *
          (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) cK⁻¹ *
            (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((r : Kl r) ^ N) *
              (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) cK * w))) = w := fun w => by
      calc _ = (AdjoinRoot.of _ (((r : Kl r) ^ N)⁻¹) * AdjoinRoot.of _ ((r : Kl r) ^ N)) *
              (AdjoinRoot.of _ cK⁻¹ * AdjoinRoot.of _ cK) * w := by ring
        _ = w := by rw [hrN_inv, hcK_inv, one_mul, one_mul]
    rwa [hsimp, hsimp] at hstep1
  have hu_emb_inv : embOL r A (u : OL r A) * embOL r A (↑u⁻¹ : OL r A) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc embOL r A (conjOL r A (u : OL r A) * (↑u⁻¹ : OL r A))
      = (embOL r A (conjOL r A (u : OL r A)) * (x : DescentAlg (Kl r) (A : Kl r))) *
          ((↑x⁻¹ : DescentAlg (Kl r) (A : Kl r)) * embOL r A (↑u⁻¹ : OL r A)) := by
            rw [map_mul]
            calc _ = embOL r A (conjOL r A (u : OL r A)) *
                ((x : DescentAlg (Kl r) (A : Kl r)) * ↑x⁻¹) * embOL r A (↑u⁻¹ : OL r A) := by
                  rw [Units.mul_inv, mul_one]
              _ = _ := by ring
    _ = (conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * embOL r A (u : OL r A)) *
          ((↑x⁻¹ : DescentAlg (Kl r) (A : Kl r)) * embOL r A (↑u⁻¹ : OL r A)) := by rw [h2]
    _ = conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r)) *
          (embOL r A (u : OL r A) * embOL r A (↑u⁻¹ : OL r A)) := by ring
    _ = conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r)) := by
          rw [hu_emb_inv, mul_one]

/-- For `u : (OL r A)ˣ`, `(conjOL u * u⁻¹)^(r + 1) = 1 + lamO * a` for a unique `a : OL r A`. -/
theorem exists_unique_one_add_lamO_ratio (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (u : (OL r A)ˣ) :
    ∃! a : OL r A,
      (conjOL r A (u : OL r A) * (↑u⁻¹ : OL r A)) ^ (r + 1) =
        1 + AdjoinRoot.of _ (lamO r) * a := by
  let w : OL r A := conjOL r A (u : OL r A) * (↑u⁻¹ : OL r A)
  have hcoeff0 : coeffPi r 0 (modRL r h3 A (w ^ (r + 1) - 1)) = 0 := by
    rw [map_sub, map_pow, map_one, map_sub, coeffPi, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
    have hpow0 : ∀ (n : ℕ) (f : TruncR r (UAbar r A)),
        coeffN (r - 1) 0 (f ^ n) = (coeffN (r - 1) 0 f) ^ n := fun n f => by
      induction n with
      | zero => rw [pow_zero, pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
      | succ n ih => rw [pow_succ f n, pow_succ _ n, coeffN_zero_mul (r - 1) (by omega), ih]
    rw [hpow0]
    let c0 : UAbar r A := coeffPi r 0 (modRL r h3 A (u : OL r A))
    let c1 : UAbar r A := coeffPi r 0 (modRL r h3 A (↑u⁻¹ : OL r A))
    have hc01 : c0 * c1 = 1 := by
      change coeffN (r - 1) 0 (modRL r h3 A (u : OL r A)) *
          coeffN (r - 1) 0 (modRL r h3 A (↑u⁻¹ : OL r A)) = 1
      rw [← coeffN_zero_mul (r - 1) (by omega), ← map_mul, Units.mul_inv, map_one,
        coeffN_one (r - 1) (by omega), ite_eq_left rfl]
    have hw0 : coeffN (r - 1) 0 (modRL r h3 A w) = conjUAbar r A c0 * c1 := by
      dsimp only [w]
      rw [map_mul, coeffN_zero_mul (r - 1) (by omega)]
      change coeffPi r 0 (modRL r h3 A (conjOL r A (u : OL r A))) * c1 = _
      rw [coeffPi_modRL_conjOL r h3 A (by omega)]
    have hconj_r : conjUAbar r A c0 = c0 ^ r := (UAbar_pow_r r A hA c0).symm
    have hconj2 : (c0 ^ r) ^ r = c0 := by
      rw [← hconj_r, UAbar_pow_r r A hA]
      have hcc : ∀ z : UAbar r A, conjUAbar r A (conjUAbar r A z) = z := fun z => by
        rw [quad_decomp (c := (A : ZMod r)) z]
        simp [conjUAbar_of, conjUAbar_root]
      exact hcc c0
    rw [hw0, hconj_r, mul_pow, pow_succ (c0 ^ r) r, pow_succ c1 r, hconj2]
    have hcancel : (c0 * c0 ^ r) * (c1 ^ r * c1) = 1 := by
      calc (c0 * c0 ^ r) * (c1 ^ r * c1) = (c0 * c1) * (c0 * c1) ^ r := by rw [mul_pow]; ring
        _ = 1 := by rw [hc01, one_pow, mul_one]
    rw [hcancel, sub_self]
  obtain ⟨a, ha⟩ := (ol_lamO_pow_dvd_iff_coeffPi r h3 A (by omega : 1 ≤ r - 1) (w ^ (r + 1) - 1)).mpr
    (fun d hd => by rw [show d = 0 by omega]; exact hcoeff0)
  rw [pow_one] at ha
  refine ⟨a, by linear_combination ha, fun b hb => ?_⟩
  have hsub : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) * (b - a) = 0 := by
    linear_combination -hb + ha
  have hemb := congrArg (embOL r A) hsub
  rw [map_mul, map_zero, embOL_of] at hemb
  have hlam_unit : IsUnit (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (embOR r (lamO r))) :=
    (IsUnit.mk0 _ (fun h => lamO_ne_zero r h3 (embOR_injective r (h.trans (map_zero _).symm)))).map _
  have hba0 : embOL r A (b - a) = 0 := hlam_unit.mul_right_eq_zero.mp hemb
  exact sub_eq_zero.mp (embOL_injective r A (hba0.trans (map_zero _).symm))

/-- Unique `a ∈ OL r A` with `embOL (1 + lamO * a) = (conjL x * x⁻¹)^(r + 1)`. -/
theorem exists_unique_ratio_log_arg (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (x : (DescentAlg (Kl r) (A : Kl r))ˣ) :
    ∃! a : OL r A,
      embOL r A (1 + AdjoinRoot.of _ (lamO r) * a) =
        (conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r))) ^ (r + 1) := by
  obtain ⟨u, hu⟩ := exists_ol_unit_ratio r h3 A hA x
  obtain ⟨a, ha, _⟩ := exists_unique_one_add_lamO_ratio r h3 A hA u
  refine ⟨a, ?_, fun b hb => ?_⟩
  · dsimp only
    rw [← ha, map_pow, hu]
  · dsimp only at hb
    have heq : embOL r A (1 + AdjoinRoot.of _ (lamO r) * b) =
        embOL r A (1 + AdjoinRoot.of _ (lamO r) * a) := by
      rw [hb, ← ha, map_pow, hu]
    have h1 := embOL_injective r A heq
    have hsub : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) * (b - a) = 0 := by
      linear_combination h1
    have hemb := congrArg (embOL r A) hsub
    rw [map_mul, map_zero, embOL_of] at hemb
    have hlam_unit : IsUnit (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (embOR r (lamO r))) :=
      (IsUnit.mk0 _ (fun h => lamO_ne_zero r h3 (embOR_injective r (h.trans (map_zero _).symm)))).map _
    exact sub_eq_zero.mp (embOL_injective r A ((hlam_unit.mul_right_eq_zero.mp hemb).trans (map_zero _).symm))

/-- The truncated logarithmic descent on units `(DescentAlg (Kl r) A)ˣ →* Multiplicative (TruncR r (UAbar r A))`. -/
noncomputable def dUnits (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) :
    (DescentAlg (Kl r) (A : Kl r))ˣ →* Multiplicative (TruncR r (UAbar r A)) :=
  let lamT : TruncR r (UAbar r A) := modRL r h3 A (AdjoinRoot.of _ (lamO r))
  { toFun := fun x =>
      let a := (exists_unique_ratio_log_arg r h3 A hA x).choose
      Multiplicative.ofAdd (F0 r lamT (modRL r h3 A a))
    map_one' := by
      have ha : (exists_unique_ratio_log_arg r h3 A hA 1).choose = 0 :=
        ((exists_unique_ratio_log_arg r h3 A hA 1).choose_spec.2 0 (by simp)).symm
      dsimp only
      rw [ha, map_zero]
      have hF0 : F0 r lamT 0 = 0 := by
        dsimp only [F0]
        refine sum_eq_zero fun n hn => ?_
        have hn1 := (mem_Icc.1 hn).1
        rw [zero_pow (by omega), mul_zero, smul_zero]
      rw [hF0]; rfl
    map_mul' := fun x y => by
      let ax := (exists_unique_ratio_log_arg r h3 A hA x).choose
      let ay := (exists_unique_ratio_log_arg r h3 A hA y).choose
      let axy := (exists_unique_ratio_log_arg r h3 A hA (x * y)).choose
      have hax := (exists_unique_ratio_log_arg r h3 A hA x).choose_spec.1
      have hay := (exists_unique_ratio_log_arg r h3 A hA y).choose_spec.1
      have haxy_eq : axy = ax + ay + AdjoinRoot.of _ (lamO r) * ax * ay := by
        symm
        refine (exists_unique_ratio_log_arg r h3 A hA (x * y)).choose_spec.2 _ ?_
        dsimp only
        have h1 : 1 + AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) *
            (ax + ay + AdjoinRoot.of _ (lamO r) * ax * ay) =
            (1 + AdjoinRoot.of _ (lamO r) * ax) * (1 + AdjoinRoot.of _ (lamO r) * ay) := by ring
        rw [h1, map_mul, hax, hay, ← mul_pow]
        congr 1
        simp only [Units.val_mul, map_mul, mul_inv_rev]
        ring
      change Multiplicative.ofAdd (F0 r lamT (modRL r h3 A axy)) =
        Multiplicative.ofAdd (F0 r lamT (modRL r h3 A ax) + F0 r lamT (modRL r h3 A ay))
      congr 1
      rw [haxy_eq, map_add, map_add, map_mul, map_mul]
      have hlamT : lamT = piT r (UAbar r A) * (-incTruncR r A (psiTrunc r)) := by
        dsimp only [lamT]
        rw [modRL_ofOR, modR_lamO r h3, map_neg, map_mul, incTruncR_piT]
        ring
      have hu_psi : IsUnit (-incTruncR r A (psiTrunc r)) :=
        ((isUnit_psiTrunc r h3).map (incTruncR r A)).neg
      change F0 r lamT (modRL r h3 A ax + modRL r h3 A ay + lamT * modRL r h3 A ax * modRL r h3 A ay) =
        F0 r lamT (modRL r h3 A ax) + F0 r lamT (modRL r h3 A ay)
      rw [hlamT]
      exact F0_mul_add r h3 hu_psi (modRL r h3 A ax) (modRL r h3 A ay) }

theorem dUnits_pow_r (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (x : (DescentAlg (Kl r) (A : Kl r))ˣ) :
    dUnits r h3 A hA (x ^ r) = 1 := by
  rw [map_pow]
  change Multiplicative.ofAdd (r • Multiplicative.toAdd (dUnits r h3 A hA x)) = 1
  have hr0 : r • Multiplicative.toAdd (dUnits r h3 A hA x) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_self, zero_smul]
  rw [hr0]; rfl

theorem dUnits_eq_of_spec (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (x : (DescentAlg (Kl r) (A : Kl r))ˣ) (a : OL r A)
    (ha : embOL r A (1 + AdjoinRoot.of _ (lamO r) * a) =
      (conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r))) ^ (r + 1)) :
    Multiplicative.toAdd (dUnits r h3 A hA x) =
      F0 r (modRL r h3 A (AdjoinRoot.of _ (lamO r))) (modRL r h3 A a) := by
  have heq : (exists_unique_ratio_log_arg r h3 A hA x).choose = a :=
    ((exists_unique_ratio_log_arg r h3 A hA x).choose_spec.2 a ha).symm
  change F0 r (modRL r h3 A (AdjoinRoot.of _ (lamO r)))
      (modRL r h3 A (exists_unique_ratio_log_arg r h3 A hA x).choose) = _
  rw [heq]

/-- The truncated logarithmic descent on `DescentTarget (Kl r) A r`. -/
noncomputable def dTarget (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) :
    DescentTarget (Kl r) (A : Kl r) r →+ TruncR r (UAbar r A) :=
  DescentTarget.lift r (dUnits r h3 A hA) (dUnits_pow_r r h3 A hA)

theorem dTarget_unitClass (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (u : (DescentAlg (Kl r) (A : Kl r))ˣ) :
    dTarget r h3 A hA (unitClass r u) = Multiplicative.toAdd (dUnits r h3 A hA u) :=
  DescentTarget.lift_unitClass r (dUnits r h3 A hA) (dUnits_pow_r r h3 A hA) u

/-- **The truncated logarithmic descent homomorphism `dJLs : JLs r A →+ TruncR r (UAbar r A)`**,
factoring through `JLs r A ⧸ lamO · JLs r A`. -/
noncomputable def dJLs (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) :
    JLs r A →+ TruncR r (UAbar r A) :=
  haveI : IsSmooth (Kl r) r (A : Kl r) :=
    isSmooth_intCast (Kl r) (NeZero.ne r) (ne_zero_of_legendre hA)
  Compl.liftMod r ((dTarget r h3 A hA).comp (J.descent (K := Kl r) (ℓ := r) (A := (A : Kl r))))
    (fun t => by
      rw [← Int.cast_smul_eq_zsmul (ZMod r), Int.cast_natCast, ZMod.natCast_self, zero_smul])

theorem dJLs_of (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (D : J (Kl r) r (A : Kl r)) :
    haveI : IsSmooth (Kl r) r (A : Kl r) :=
      isSmooth_intCast (Kl r) (NeZero.ne r) (ne_zero_of_legendre hA)
    dJLs r h3 A hA (Compl.of r _ D) = dTarget r h3 A hA (J.descent D) := by
  unfold dJLs
  exact Compl.liftMod_of r _ _ D

theorem dJLs_actOR_lamO (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) (y : JLs r A) :
    dJLs r h3 A hA (actOR r A (ne_zero_of_legendre hA) (lamO r) y) = 0 := by
  haveI : IsSmooth (Kl r) r (A : Kl r) :=
    isSmooth_intCast (Kl r) (NeZero.ne r) (ne_zero_of_legendre hA)
  -- Write `y = Compl.of D + (r : ℤ) • z` using `AdicCompletion.pow_smul_top_eq_ker_eval`!
  let I : Ideal ℤ := Ideal.span {(r : ℤ)}
  obtain ⟨D, hD⟩ := Submodule.Quotient.mk_surjective (I ^ 1 • ⊤ : Submodule ℤ _) (y.val 1)
  have hker : y - Compl.of r _ D ∈ LinearMap.ker (AdicCompletion.eval I _ 1) := by
    rw [LinearMap.mem_ker, AdicCompletion.eval_apply, AdicCompletion.val_sub_apply]
    change y.val 1 - Submodule.Quotient.mk D = 0
    rw [hD, sub_self]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval ⟨{(r : ℤ)}, by simp [I]⟩,
    Ideal.span_singleton_pow, pow_one] at hker
  obtain ⟨z, hz⟩ : ∃ z : JLs r A, y - Compl.of r _ D = (r : ℤ) • z := by
    refine Submodule.smul_induction_on hker
      (fun a ha u _ => ?_) (fun u₁ u₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ?_)
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨c • u, mul_smul _ _ _⟩
    · exact ⟨z₁ + z₂, by rw [hz₁, hz₂, ← smul_add]⟩
  have hy_eq : y = Compl.of r _ D + (r : ℤ) • z := by rw [← hz, add_sub_cancel]
  have hlam_of : actOR r A (ne_zero_of_legendre hA) (lamO r) (Compl.of r _ D) =
      Compl.of r _ (J.lam (zetaL r) (zetaL_prim r).pow_eq_one D) := by
    rw [actOR_lamO]
    have hzof : zLs r A (Compl.of r _ D) = Compl.of r _ ((TL r A : _ →+ _) D) :=
      Compl.map_of_apply r (TL r A : _ →+ _) D
    rw [hzof, ← map_sub, J.lam_apply]; rfl
  rw [hy_eq, map_add, hlam_of, map_zsmul, map_add, dJLs_of, J.descent_lam, map_zero, zero_add]
  unfold dJLs
  exact Compl.liftMod_zsmul r _ _ _

theorem dJLs_eq_zero_of_mem_lamPowSub (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    {x : JLs r A} (hx : x ∈ lamPowSub r A (ne_zero_of_legendre hA) 1) :
    dJLs r h3 A hA x = 0 := by
  rcases hx with ⟨y, rfl⟩
  rw [pow_one]
  exact dJLs_actOR_lamO r h3 A hA y

end K3B

section K3C

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-! ### 2C. Evaluating `dJLs` on `cuspGenNeg` and `cuspGenPos` and proving `LOGk3_of_logData` -/

/-- Vectors in `TruncR r (UAbar r A)` with distinct lowest `piT`-orders `< r - 1` are
`𝔽_r`-linearly independent. -/
theorem linIndep_of_distinct_orders (h3 : 3 ≤ r) (A : ℤ) {m : ℕ}
    (v : Fin m → TruncR r (UAbar r A)) (ord : Fin m → ℕ)
    (hinj : Function.Injective ord) (hlt : ∀ i, ord i < r - 1)
    (hzero : ∀ i d, d < ord i → coeffPi r d (v i) = 0)
    (hne : ∀ i, coeffPi r (ord i) (v i) ≠ 0) :
    ∀ a : Fin m → ZMod r, (∑ i : Fin m, (a i).val • v i) = 0 → a = 0 := by
  intro a hsum
  by_contra ha
  have hne_ex : ∃ i : Fin m, a i ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  let S : Finset (Fin m) := Finset.univ.filter fun i => a i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne_ex
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image S ord hS
  have ha0 : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hc := congrArg (coeffPi r (ord i₀)) hsum
  rw [map_zero, map_sum] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_zmod_val,
      Algebra.smul_def] at hc
    -- Multiply by `algebraMap (ZMod r) (UAbar r A) (a i₀)⁻¹`!
    have hinv : algebraMap (ZMod r) (UAbar r A) (a i₀)⁻¹ *
        algebraMap (ZMod r) (UAbar r A) (a i₀) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
    have hv0 : coeffPi r (ord i₀) (v i₀) = 0 := by
      calc coeffPi r (ord i₀) (v i₀)
          = (algebraMap (ZMod r) (UAbar r A) (a i₀)⁻¹ *
              algebraMap (ZMod r) (UAbar r A) (a i₀)) * coeffPi r (ord i₀) (v i₀) := by
                rw [hinv, one_mul]
        _ = algebraMap (ZMod r) (UAbar r A) (a i₀)⁻¹ *
              (algebraMap (ZMod r) (UAbar r A) (a i₀) * coeffPi r (ord i₀) (v i₀)) := by ring
        _ = 0 := by rw [hc, mul_zero]
    exact hne i₀ hv0
  · intro i _ hne_i
    by_cases hai : a i = 0
    · rw [hai, ZMod.val_zero, zero_smul, map_zero]
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨mem_univ i, hai⟩
      have hle : ord i₀ ≤ ord i := hi₀_min i hiS
      have hlt' : ord i₀ < ord i := lt_of_le_of_ne hle (fun h => hne_i (hinj h.symm))
      rw [map_nsmul, hzero i (ord i₀) hlt', smul_zero]
  · intro hmem; exfalso; exact hmem (mem_univ i₀)

/-- Helper: lowest `piT`-order of a product in `TruncR r (ZMod r)`. -/
theorem coeffPi_mul_order (h3 : 3 ≤ r) {f g : TruncR r (ZMod r)} {a b : ℕ} (hab : a + b < r - 1)
    (hf0 : ∀ d < a, coeffPi r d f = 0) (hg0 : ∀ d < b, coeffPi r d g = 0) :
    (∀ d < a + b, coeffPi r d (f * g) = 0) ∧
      coeffPi r (a + b) (f * g) = coeffPi r a f * coeffPi r b g := by
  constructor
  · intro d hd
    rw [coeffPi, coeffN_mul (r - 1) (by omega)]
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    by_cases hia : i < a
    · rw [show coeffN (r - 1) i f = coeffPi r i f from rfl, hf0 i hia, zero_mul]
    · rw [show coeffN (r - 1) (d - i) g = coeffPi r (d - i) g from rfl, hg0 (d - i) (by omega),
        mul_zero]
  · rw [coeffPi, coeffN_mul (r - 1) hab]
    rw [Finset.sum_eq_single a]
    · rw [Nat.add_sub_cancel_left]; rfl
    · intro i hi hne
      have hi' := mem_range.mp hi
      by_cases hia : i < a
      · rw [show coeffN (r - 1) i f = coeffPi r i f from rfl, hf0 i hia, zero_mul]
      · rw [show coeffN (r - 1) (a + b - i) g = coeffPi r (a + b - i) g from rfl,
          hg0 (a + b - i) (by omega), mul_zero]
    · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))

/-- Helper: `1 + lamO * t` is a unit in `OL r A`. -/
theorem isUnit_one_add_lamO_mul (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1) (t : OL r A) :
    IsUnit (1 + AdjoinRoot.of _ (lamO r) * t) := by
  apply isUnit_ol_of_coeffPi_zero_ne r h3 A hA
  rw [map_add, map_one, map_mul, modRL_ofOR, modR_lamO r h3, map_neg, map_mul, incTruncR_piT]
  have h0 : coeffPi r 0 (-(piT r (UAbar r A) * incTruncR r A (psiTrunc r)) * modRL r h3 A t) = 0 := by
    rw [show -(piT r (UAbar r A) * incTruncR r A (psiTrunc r)) * modRL r h3 A t =
        -(incTruncR r A (psiTrunc r) * modRL r h3 A t) * piT r (UAbar r A) ^ 1 by ring,
      coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega)]
  rw [map_add, h0, add_zero, coeffPi, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
  intro h10
  have hre := congrArg (UAbar.re r A) h10
  rw [show (1 : UAbar r A) = AdjoinRoot.of _ 1 from (map_one _).symm, UAbar.re, quadRe_of,
    map_zero] at hre
  exact one_ne_zero hre

/-- Helper: if `conjL x * x⁻¹ = sgn * embOL ((1 + lamO * t₁) * (1 + lamO * t₂)⁻¹)` (`sgn = ±1`),
then `dUnits x = F0 lamT (modRL t₁) - F0 lamT (modRL t₂)`. -/
theorem dUnits_eq_F0_sub_of_ratio (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (x : (DescentAlg (Kl r) (A : Kl r))ˣ) (t₁ t₂ : OL r A) (sgn : DescentAlg (Kl r) (A : Kl r))
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hrel : conjL r A (x : DescentAlg (Kl r) (A : Kl r)) *
        embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₂) =
      sgn * (x : DescentAlg (Kl r) (A : Kl r)) * embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₁)) :
    Multiplicative.toAdd (dUnits r h3 A hA x) =
      F0 r (modRL r h3 A (AdjoinRoot.of _ (lamO r))) (modRL r h3 A t₁) -
      F0 r (modRL r h3 A (AdjoinRoot.of _ (lamO r))) (modRL r h3 A t₂) := by
  let lamT : TruncR r (UAbar r A) := modRL r h3 A (AdjoinRoot.of _ (lamO r))
  have hlamT : lamT = piT r (UAbar r A) * (-incTruncR r A (psiTrunc r)) := by
    dsimp only [lamT]; rw [modRL_ofOR, modR_lamO r h3, map_neg, map_mul, incTruncR_piT]; ring
  have hu_psi : IsUnit (-incTruncR r A (psiTrunc r)) :=
    ((isUnit_psiTrunc r h3).map (incTruncR r A)).neg
  have hF0_hom : ∀ a b : OL r A,
      F0 r lamT (modRL r h3 A (a + b + AdjoinRoot.of _ (lamO r) * a * b)) =
        F0 r lamT (modRL r h3 A a) + F0 r lamT (modRL r h3 A b) := fun a b => by
    rw [map_add, map_add, map_mul, map_mul]
    change F0 r lamT (modRL r h3 A a + modRL r h3 A b + lamT * modRL r h3 A a * modRL r h3 A b) = _
    rw [hlamT]; exact F0_mul_add r h3 hu_psi (modRL r h3 A a) (modRL r h3 A b)
  have hF0_zero : F0 r lamT 0 = 0 := by
    dsimp only [F0]
    refine sum_eq_zero fun n hn => ?_
    have hn1 := (mem_Icc.1 hn).1
    rw [zero_pow (by omega), mul_zero, smul_zero]
  -- Write `(1 + lamO * t₂)⁻¹ = 1 + lamO * t₂'`!
  let u₂ : (OL r A)ˣ := (isUnit_one_add_lamO_mul r h3 A hA t₂).unit
  have hu₂_inv_sub : coeffPi r 0 (modRL r h3 A ((↑u₂⁻¹ : OL r A) - 1)) = 0 := by
    have hmul1 : coeffPi r 0 (modRL r h3 A (1 + AdjoinRoot.of _ (lamO r) * t₂)) *
        coeffPi r 0 (modRL r h3 A (↑u₂⁻¹ : OL r A)) = 1 := by
      change coeffN (r - 1) 0 _ * coeffN (r - 1) 0 _ = 1
      rw [← coeffN_zero_mul (r - 1) (by omega), ← map_mul,
        show (1 + AdjoinRoot.of _ (lamO r) * t₂) * (↑u₂⁻¹ : OL r A) = (u₂ : OL r A) * ↑u₂⁻¹ from rfl,
        Units.mul_inv, map_one, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
    have h1_coeff : coeffPi r 0 (modRL r h3 A (1 + AdjoinRoot.of _ (lamO r) * t₂)) = 1 := by
      rw [map_add, map_one, map_mul, modRL_ofOR, modR_lamO r h3, map_neg, map_mul, incTruncR_piT,
        map_add, coeffPi, coeffN_one (r - 1) (by omega), ite_eq_left rfl,
        show -(piT r (UAbar r A) * incTruncR r A (psiTrunc r)) * modRL r h3 A t₂ =
          -(incTruncR r A (psiTrunc r) * modRL r h3 A t₂) * piT r (UAbar r A) ^ 1 by ring,
        piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega), add_zero]
    rw [h1_coeff, one_mul] at hmul1
    rw [map_sub, map_one, map_sub, hmul1, coeffPi, coeffN_one (r - 1) (by omega), ite_eq_left rfl,
      sub_self]
  obtain ⟨t₂', ht₂'⟩ := (ol_lamO_pow_dvd_iff_coeffPi r h3 A (by omega : 1 ≤ r - 1)
      ((↑u₂⁻¹ : OL r A) - 1)).mpr (fun d hd => by rw [show d = 0 by omega]; exact hu₂_inv_sub)
  rw [pow_one] at ht₂'
  have hu₂_inv : (↑u₂⁻¹ : OL r A) = 1 + AdjoinRoot.of _ (lamO r) * t₂' := by linear_combination ht₂'
  have ht₂'_add : t₂ + t₂' + AdjoinRoot.of _ (lamO r) * t₂ * t₂' = 0 := by
    have h1 : (1 + AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) * t₂) *
        (1 + AdjoinRoot.of _ (lamO r) * t₂') = 1 := by
      rw [← hu₂_inv]; exact Units.mul_inv u₂
    have h2 : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) *
        (t₂ + t₂' + AdjoinRoot.of _ (lamO r) * t₂ * t₂') = 0 := by linear_combination h1
    have hemb := congrArg (embOL r A) h2
    rw [map_mul, map_zero, embOL_of] at hemb
    have hlam_u : IsUnit (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (embOR r (lamO r))) :=
      (IsUnit.mk0 _ (fun h => lamO_ne_zero r h3 (embOR_injective r (h.trans (map_zero _).symm)))).map _
    exact embOL_injective r A ((hlam_u.mul_right_eq_zero.mp hemb).trans (map_zero _).symm)
  have hF0_t₂' : F0 r lamT (modRL r h3 A t₂') = -F0 r lamT (modRL r h3 A t₂) := by
    have := hF0_hom t₂ t₂'
    rw [ht₂'_add, map_zero, hF0_zero] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  -- Set `t := t₁ + t₂' + lamO * t₁ * t₂'`, so `(1 + lamO * t₁)(1 + lamO * t₂)⁻¹ = 1 + lamO * t`.
  let t : OL r A := t₁ + t₂' + AdjoinRoot.of _ (lamO r) * t₁ * t₂'
  have ht_mul : (1 + AdjoinRoot.of _ (lamO r) * t₁) * (↑u₂⁻¹ : OL r A) =
      1 + AdjoinRoot.of _ (lamO r) * t := by
    rw [hu₂_inv]; dsimp only [t]; ring
  have hF0_t : F0 r lamT (modRL r h3 A t) =
      F0 r lamT (modRL r h3 A t₁) - F0 r lamT (modRL r h3 A t₂) := by
    dsimp only [t]; rw [hF0_hom, hF0_t₂']; ring
  -- By induction on `n`, `(1 + lamO * t)^n = 1 + lamO * s_n` with `F0 (modRL s_n) = n • F0 (modRL t)`.
  have hpow_t : ∀ n : ℕ, ∃ s : OL r A,
      (1 + AdjoinRoot.of _ (lamO r) * t) ^ n = 1 + AdjoinRoot.of _ (lamO r) * s ∧
      F0 r lamT (modRL r h3 A s) = n • F0 r lamT (modRL r h3 A t) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp, by simp [hF0_zero]⟩
    | succ n ih =>
      obtain ⟨s, hs, hFs⟩ := ih
      refine ⟨s + t + AdjoinRoot.of _ (lamO r) * s * t, ?_, ?_⟩
      · rw [pow_succ _ n, hs]; ring
      · rw [hF0_hom, hFs, succ_nsmul]
  obtain ⟨s, hs, hFs⟩ := hpow_t (r + 1)
  have hsgn_pow : sgn ^ (r + 1) = 1 := by
    rcases hsgn with rfl | rfl
    · exact one_pow _
    · obtain ⟨k, hk⟩ := (Fact.out : Odd r)
      rw [show r + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
  have hratio : conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r)) =
      sgn * embOL r A (1 + AdjoinRoot.of _ (lamO r) * t) := by
    have hu₂_emb : embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₂) * embOL r A (↑u₂⁻¹ : OL r A) = 1 := by
      rw [← map_mul]; exact (congrArg (embOL r A) (Units.mul_inv u₂)).trans (map_one _)
    calc conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r))
        = conjL r A (x : DescentAlg (Kl r) (A : Kl r)) *
            (embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₂) * embOL r A (↑u₂⁻¹ : OL r A)) *
            (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r)) := by rw [hu₂_emb, mul_one]
      _ = (conjL r A (x : DescentAlg (Kl r) (A : Kl r)) *
            embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₂)) *
            (embOL r A (↑u₂⁻¹ : OL r A) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r))) := by ring
      _ = (sgn * (x : DescentAlg (Kl r) (A : Kl r)) *
            embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₁)) *
            (embOL r A (↑u₂⁻¹ : OL r A) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r))) := by rw [hrel]
      _ = sgn * ((x : DescentAlg (Kl r) (A : Kl r)) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r))) *
            (embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₁) * embOL r A (↑u₂⁻¹ : OL r A)) := by ring
      _ = sgn * embOL r A (1 + AdjoinRoot.of _ (lamO r) * t) := by
            rw [Units.mul_inv, mul_one, ← map_mul, ht_mul]
  have hspec : embOL r A (1 + AdjoinRoot.of _ (lamO r) * s) =
      (conjL r A (x : DescentAlg (Kl r) (A : Kl r)) * (↑x⁻¹ : DescentAlg (Kl r) (A : Kl r))) ^ (r + 1) := by
    rw [hratio, mul_pow, hsgn_pow, one_mul, ← map_pow, hs]
  rw [dUnits_eq_of_spec r h3 A hA x s hspec]
  change F0 r lamT (modRL r h3 A s) = _
  rw [hFs, add_smul, one_smul, ← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_self, zero_smul,
    zero_add, hF0_t]

/-- Helper: `F0 r lamT (u + w) - F0 r lamT (u - w) = 2 * w` whenever `u` is divisible by
`piT^(2g - 1)` (or `u = 0`) and `w` is divisible by `piT^(g - 1)`, for `7 ≤ r`. -/
theorem F0_sub_eq_two_mul (h7 : 7 ≤ r) (A : ℤ) {u w : TruncR r (UAbar r A)}
    (hu : ∃ u₀, u = piT r (UAbar r A) ^ (r - 2) * u₀)
    (hw : ∃ w₀, w = piT r (UAbar r A) ^ ((r - 1) / 2 - 1) * w₀) :
    let lamT := modRL r (by omega) A (AdjoinRoot.of _ (lamO r))
    F0 r lamT (u + w) - F0 r lamT (u - w) = 2 * w := by
  intro lamT
  have h3 : 3 ≤ r := by omega
  let g : ℕ := (r - 1) / 2
  have hg3 : 3 ≤ g := by omega
  have h2g : 2 * g = r - 1 := by obtain ⟨k, hk⟩ := (Fact.out : Odd r); omega
  obtain ⟨u₀, rfl⟩ := hu
  obtain ⟨w₀, rfl⟩ := hw
  have hlamT : ∃ l₀, lamT = piT r (UAbar r A) * l₀ :=
    ⟨-incTruncR r A (psiTrunc r), by
      dsimp only [lamT]; rw [modRL_ofOR, modR_lamO r h3, map_neg, map_mul, incTruncR_piT]; ring⟩
  obtain ⟨l₀, hl₀⟩ := hlamT
  dsimp only [F0]
  rw [← Finset.sum_sub_distrib]
  have h1mem : 1 ∈ Icc 1 (r - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.sub_self, pow_zero, Nat.cast_one, inv_one, mul_one, one_smul, pow_one, one_mul]
    ring
  · intro n hn hn1
    have hn_ge2 : 2 ≤ n := by have := (mem_Icc.1 hn).1; omega
    rw [← smul_sub, ← mul_sub]
    have hkill : lamT ^ (n - 1) *
        ((piT r (UAbar r A) ^ (r - 2) * u₀ + piT r (UAbar r A) ^ (g - 1) * w₀) ^ n -
         (piT r (UAbar r A) ^ (r - 2) * u₀ - piT r (UAbar r A) ^ (g - 1) * w₀) ^ n) = 0 := by
      -- Factor `piT^(g - 1)` from `u ± w`!
      have hfactor : ∀ s : TruncR r (UAbar r A),
          piT r (UAbar r A) ^ (r - 2) * u₀ + s * (piT r (UAbar r A) ^ (g - 1) * w₀) =
            piT r (UAbar r A) ^ (g - 1) * (piT r (UAbar r A) ^ g * u₀ + s * w₀) := fun s => by
        have hge : piT r (UAbar r A) ^ (r - 2) = piT r (UAbar r A) ^ (g - 1) * piT r (UAbar r A) ^ g := by
          rw [← pow_add, show (g - 1) + g = r - 2 by omega]
        rw [hge]; ring
      by_cases hn2 : n = 2
      · subst hn2
        rw [show 2 - 1 = 1 by rfl, pow_one, hl₀]
        have hdiff2 : (piT r (UAbar r A) ^ (r - 2) * u₀ + piT r (UAbar r A) ^ (g - 1) * w₀) ^ 2 -
            (piT r (UAbar r A) ^ (r - 2) * u₀ - piT r (UAbar r A) ^ (g - 1) * w₀) ^ 2 =
            4 * (piT r (UAbar r A) ^ (r - 2) * u₀) * (piT r (UAbar r A) ^ (g - 1) * w₀) := by ring
        rw [hdiff2]
        have hpow_ge : piT r (UAbar r A) * (piT r (UAbar r A) ^ (r - 2) * piT r (UAbar r A) ^ (g - 1)) = 0 := by
          rw [← mul_assoc, ← pow_succ', show (r - 2) + 1 = r - 1 by omega, piT, piN_pow, zero_mul]
        calc piT r (UAbar r A) * l₀ *
              (4 * (piT r (UAbar r A) ^ (r - 2) * u₀) * (piT r (UAbar r A) ^ (g - 1) * w₀))
            = (piT r (UAbar r A) * (piT r (UAbar r A) ^ (r - 2) * piT r (UAbar r A) ^ (g - 1))) *
                (4 * l₀ * u₀ * w₀) := by ring
          _ = 0 := by rw [hpow_ge, zero_mul]
      · have hn3 : 3 ≤ n := by omega
        have hp : ∀ s : TruncR r (UAbar r A),
            lamT ^ (n - 1) * (piT r (UAbar r A) ^ (r - 2) * u₀ + s * (piT r (UAbar r A) ^ (g - 1) * w₀)) ^ n = 0 := by
          intro s
          rw [hfactor s, hl₀, mul_pow, mul_pow]
          have hbig : r - 1 ≤ (n - 1) + (g - 1) * n := by
            have hgn : (g - 1) * 3 ≤ (g - 1) * n := Nat.mul_le_mul_left (g - 1) hn3
            omega
          have hzero : piT r (UAbar r A) ^ ((n - 1) + (g - 1) * n) = 0 := by
            rw [← Nat.add_sub_of_le hbig, pow_add, piT, piN_pow, zero_mul]
          calc piT r (UAbar r A) ^ (n - 1) * l₀ ^ (n - 1) *
                ((piT r (UAbar r A) ^ (g - 1)) ^ n * (piT r (UAbar r A) ^ g * u₀ + s * w₀) ^ n)
              = piT r (UAbar r A) ^ ((n - 1) + (g - 1) * n) *
                  (l₀ ^ (n - 1) * (piT r (UAbar r A) ^ g * u₀ + s * w₀) ^ n) := by
                    rw [← pow_mul, pow_add]; ring
            _ = 0 := by rw [hzero, zero_mul]
        rw [mul_sub]
        have hp1 := hp 1
        have hpm := hp (-1)
        simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hp1 hpm
        rw [hp1, hpm, sub_self]
    rw [hkill, smul_zero]
  · intro h; exact absurd h1mem h

/-- Helper: `logTrunc` of a `piT`-power has exact lowest order `d` when `1 ≤ d < r - 1`. -/
theorem coeffPi_logTrunc_order (h3 : 3 ≤ r) {k : Type*} [CommRing k] [Algebra (ZMod r) k]
    {f : TruncR r k} {d : ℕ} (hd1 : 1 ≤ d) (hd : d < r - 1)
    (hf0 : ∀ j < d, coeffPi r j f = 0) :
    (∀ j < d, coeffPi r j (logTrunc r f) = 0) ∧
      coeffPi r d (logTrunc r f) = coeffPi r d f := by
  have hdvd : ∃ f₀, f = piT r k ^ d * f₀ := by
    refine ⟨∑ j ∈ range (r - 1 - d), coeffPi r (j + d) f • piT r k ^ j, ?_⟩
    conv_lhs => rw [← sum_coeffN_piN_pow (r - 1) f]
    rw [Finset.mul_sum]
    let emb : ℕ ↪ ℕ := ⟨fun j => j + d, fun _ _ h => Nat.add_right_cancel h⟩
    have hsplit : range (r - 1) = range d ∪ (range (r - 1 - d)).map emb := by
      ext j
      simp only [mem_union, mem_range, mem_map]
      constructor
      · intro hj
        by_cases hjd : j < d
        · exact Or.inl hjd
        · refine Or.inr ⟨j - d, by omega, ?_⟩
          change j - d + d = j; omega
      · rintro (hjd | ⟨a, ha, hjeq⟩)
        · omega
        · change a + d = j at hjeq; omega
    have hdisj : Disjoint (range d) ((range (r - 1 - d)).map emb) := by
      rw [Finset.disjoint_left]
      intro j hj hm
      rw [mem_range] at hj
      rcases mem_map.mp hm with ⟨a, _, hjeq⟩
      change a + d = j at hjeq; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlow : ∑ j ∈ range d, coeffN (r - 1) j f • piN (r - 1) k ^ j = 0 :=
      sum_eq_zero fun j hj => by
        rw [show coeffN (r - 1) j f = coeffPi r j f from rfl, hf0 j (mem_range.mp hj), zero_smul]
    rw [hlow, zero_add, sum_map]
    refine sum_congr rfl fun j _ => ?_
    change coeffPi r (j + d) f • piT r k ^ (j + d) =
      piT r k ^ d * (coeffPi r (j + d) f • piT r k ^ j)
    rw [Algebra.mul_smul_comm, ← pow_add, add_comm d j]
  obtain ⟨f₀, hf₀⟩ := hdvd
  have hpow_ge2 : ∀ (n j : ℕ), 2 ≤ n → j ≤ d → coeffPi r j (f ^ n) = 0 := fun n j hn hj => by
    rw [hf₀, mul_pow, ← pow_mul, mul_comm (piT r k ^ (d * n)), coeffPi, piT,
      coeffN_mul_piN_pow_of_lt _ (d * n) j (by omega), ite_eq_left (by nlinarith)]
  constructor
  · intro j hj
    dsimp only [logTrunc]
    rw [map_sum]
    refine sum_eq_zero fun n hn => ?_
    rw [LinearMap.map_smul_of_tower]
    have hn1 := (mem_Icc.1 hn).1
    by_cases hne1 : n = 1
    · subst hne1; rw [pow_one, hf0 j hj, smul_zero]
    · rw [hpow_ge2 n j (by omega) (by omega), smul_zero]
  · dsimp only [logTrunc]
    rw [map_sum]
    have h1mem : 1 ∈ Icc 1 (r - 2) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [Finset.sum_eq_single 1]
    · simp only [Nat.sub_self, pow_zero, Nat.cast_one, inv_one, mul_one, one_smul, pow_one]
    · intro n hn hne1
      have hn1 := (mem_Icc.1 hn).1
      rw [LinearMap.map_smul_of_tower, hpow_ge2 n d (by omega) le_rfl, smul_zero]
    · intro h; exact absurd h1mem h

/-- **Case `δ = -1`:** linear independence of `cuspGenNeg` modulo `lamO · JLs r A`. -/
theorem cuspGenNeg_linIndep (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ : ℤ_[r]ˣ)
    (hρ : (ρ : ℤ_[r]) ^ 2 =
      -(legendreSym r (-1) : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r])) :
    let hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
    ∀ a : Fin ((r - 1) / 2) → ZMod r,
      (∑ i : Fin ((r - 1) / 2), (a i).val • cuspGenNeg r (by omega) A hA0 hq ρ i) ∈
        lamPowSub r A (ne_zero_of_legendre hA) 1 →
      a = 0 := by
  intro hA0 a hmem
  have h3 : 3 ≤ r := by omega
  have hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
  let g : ℕ := (r - 1) / 2
  have hg3 : 3 ≤ g := by omega
  have h2g : 2 * g = r - 1 := by obtain ⟨k, hk⟩ := (Fact.out : Odd r); omega
  obtain ⟨w_g, hw_g⟩ := gaussSumOR_eq_lamO_pow_g_mul_unit r h3
  set iq : ℤ_[r] := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  set iA : ℤ_[r] := padicInv r (A : ℤ_[r]) (by rwa [map_intCast])
  -- Define `s_i := (iq • cuspYOR t_i) * cuspInvSqrtOR t_i ∈ OR r`, so `y_i = lamO^g * (ρ • w_g) * s_i`.
  let sOR_pt : Fin g → OR r := fun i =>
    (iq • cuspYOR r h3 A hA0 (cuspParamNeg r i)) * cuspInvSqrtOR r h3 A hA0 hq (cuspParamNeg r i)
  let yDivLam : Fin g → OR r := fun i =>
    lamO r ^ (g - 1) * ((ρ : ℤ_[r]) • (w_g : OR r)) * sOR_pt i
  have hy_eq : ∀ i : Fin g,
      cuspPtYNeg r h3 A hA0 hq ρ (cuspParamNeg r i) = lamO r * yDivLam i := fun i => by
    unfold cuspPtYNeg
    dsimp only [yDivLam, sOR_pt]
    rw [hw_g, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    have hlg : lamO r ^ g = lamO r * lamO r ^ (g - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hlg]; ring
  -- Compute `dJLs (cuspGenNeg i) = (2 * A⁻¹) • (incTruncR (modR (yDivLam i)) * sBar)`!
  have hd_neg : ∀ i : Fin g,
      dJLs r h3 A hA (cuspGenNeg r h3 A hA0 hq ρ i) =
        ((2 : ZMod r) * (A : ZMod r)⁻¹) •
          (incTruncR r A (modR r h3 (yDivLam i)) * algebraMap (UAbar r A) _ (sBar r A)) := by
    intro i
    let xO : OR r := -(A : OR r) + lamO r * cuspParamNeg r i
    let yO : OR r := cuspPtYNeg r h3 A hA0 hq ρ (cuspParamNeg r i)
    have hcurve : embOR r yO ^ 2 = embOR r xO ^ r + (A : Kl r) := by
      have hsq := cuspPtYNeg_sq r h3 A hA0 hq ρ hρ (cuspParamNeg r i)
      have := congrArg (embOR r) hsq
      dsimp only [xO, yO]
      simpa only [map_pow, map_add, map_neg, map_intCast] using this
    have hx_ne : embOR r xO ≠ 0 := by
      intro hx0
      have hxO0 : xO = 0 := embOR_injective r (hx0.trans (map_zero _).symm)
      have hm := congrArg (fun z => coeffPi r 0 (modR r h3 z)) hxO0
      rw [map_zero, map_zero] at hm
      dsimp only [xO] at hm
      rw [map_add, map_neg, map_mul, modR_lamO r h3,
        show modR r h3 (A : OR r) = algebraMap (ZMod r) _ (A : ZMod r) by
          rw [← map_intCast (AdjoinRoot.of (cyclotomic r ℤ_[r])) A, modR_of, map_intCast],
        map_add, map_neg, coeffPi, coeffN_of (r - 1) (by omega), ite_eq_left rfl,
        show -(piT r (ZMod r) * psiTrunc r) * modR r h3 (cuspParamNeg r i) =
          -(psiTrunc r * modR r h3 (cuspParamNeg r i)) * piT r (ZMod r) ^ 1 by ring,
        piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega), add_zero] at hm
      exact hA0 (neg_eq_zero.mp hm)
    have hy_ne : embOR r yO ≠ 0 := by
      intro hy0
      have hyO0 : yO = 0 := embOR_injective r (hy0.trans (map_zero _).symm)
      have hsq := cuspPtYNeg_sq r h3 A hA0 hq ρ hρ (cuspParamNeg r i)
      rw [show cuspPtYNeg r h3 A hA0 hq ρ (cuspParamNeg r i) = yO from rfl, hyO0,
        zero_pow two_ne_zero] at hsq
      have hY0 : cuspYOR r h3 A hA0 (cuspParamNeg r i) = 0 := by
        have hmul := neg_r_A_mul_cuspYOR r h3 A hA0 (cuspParamNeg r i)
        rw [← hsq] at hmul
        have he := congrArg (embOR r) hmul.symm
        rw [map_mul, map_mul, map_neg, map_natCast, map_intCast, map_zero] at he
        have hneg_rA : -(r : Kl r) * (A : Kl r) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hr.out.ne_zero))
            (Int.cast_ne_zero.mpr hA_ne)
        exact embOR_injective r (((mul_eq_zero.mp he.symm).resolve_left hneg_rA).trans (map_zero _).symm)
      have hmod := congrArg (fun z => coeffPi r 0 (modR r h3 z)) hY0
      rw [map_zero, map_zero] at hmod
      have hYmod := (modR_cuspX_and_Y r h3 A hA0 (cuspParamNeg r i)).2
      rw [hYmod] at hmod
      -- `coeffPi 0 (q + η - (coeffPi 1 η)^r * piT) = q ≠ 0`!
      have hξ0 : coeffPi r 0 (modR r h3 (lamO r * cuspParamNeg r i)) = 0 := by
        rw [map_mul, modR_lamO r h3,
          show -(piT r (ZMod r) * psiTrunc r) * modR r h3 (cuspParamNeg r i) =
            -(psiTrunc r * modR r h3 (cuspParamNeg r i)) * piT r (ZMod r) ^ 1 by ring,
          coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega)]
      have hη0 : coeffPi r 0 (logTrunc r ((-((A : ZMod r)⁻¹)) • modR r h3 (lamO r * cuspParamNeg r i))) = 0 :=
        (coeffPi_logTrunc_order r h3 le_rfl (by omega)
          (fun j hj => by rw [show j = 0 by omega, LinearMap.map_smul, hξ0, smul_zero])).1 0 (by omega)
      have hpi0 : coeffPi r 0 (algebraMap (ZMod r) (TruncR r (ZMod r))
          ((coeffPi r 1 (logTrunc r ((-((A : ZMod r)⁻¹)) • modR r h3 (lamO r * cuspParamNeg r i)))) ^ r) *
          piT r (ZMod r)) = 0 := by
        rw [show _ * piT r (ZMod r) = _ * piT r (ZMod r) ^ 1 by rw [pow_one],
          coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega)]
      rw [map_sub, map_add, hη0, hpi0, add_zero, sub_zero, coeffPi, coeffN_of (r - 1) (by omega),
        ite_eq_left rfl] at hmod
      exact hq hmod
    have hpt : cuspGenNeg r h3 A hA0 hq ρ i =
        Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kl r)) (embOR r xO) (embOR r yO)) := rfl
    rw [hpt, dJLs_of, J.descent_ofPoint hcurve hx_ne hy_ne, dTarget_unitClass]
    -- Apply `dUnits_eq_F0_sub_of_ratio` with `sgn = -1`, `t₁ = t_i`, `t₂ = -t_i`!
    let t_i : OL r A := AdjoinRoot.of _ (iA • yDivLam i) * OL.s r A
    have ht_i_mul : embOL r A (AdjoinRoot.of _ (lamO r) * t_i) =
        AdjoinRoot.of _ ((A : Kl r)⁻¹ * embOR r yO) * sqrtA (Kl r) (A : Kl r) := by
      dsimp only [t_i]
      have hprod : lamO r * (iA • yDivLam i) = algebraMap ℤ_[r] (OR r) iA * yO := by
        rw [Algebra.smul_def, show yO = lamO r * yDivLam i from hy_eq i]; ring
      rw [← mul_assoc, ← map_mul (AdjoinRoot.of _), hprod, map_mul (embOL r A), embOL_of, embOL_s,
        map_mul (embOR r), show embOR r (algebraMap ℤ_[r] (OR r) iA) = algebraMap ℚ_[r] (Kl r) (iA : ℚ_[r]) from
          embOR_of r iA]
      have hiA_kl : (iA : ℚ_[r]) = (A : ℚ_[r])⁻¹ := by
        have h1 : (A : ℤ_[r]) * iA = 1 := mul_padicInv r (A : ℤ_[r]) (by rwa [map_intCast])
        have h2 := congrArg ((↑) : ℤ_[r] → ℚ_[r]) h1
        rw [PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_one] at h2
        exact eq_inv_of_mul_eq_one_right h2
      rw [hiA_kl, map_inv₀ (algebraMap ℚ_[r] (Kl r)), map_intCast (algebraMap ℚ_[r] (Kl r))]
    have hrel : conjL r A ((isUnit_pointValue hcurve hx_ne).unit : DescentAlg (Kl r) (A : Kl r)) *
          embOL r A (1 + AdjoinRoot.of _ (lamO r) * (-t_i)) =
        (-1 : DescentAlg (Kl r) (A : Kl r)) *
          ((isUnit_pointValue hcurve hx_ne).unit : DescentAlg (Kl r) (A : Kl r)) *
          embOL r A (1 + AdjoinRoot.of _ (lamO r) * t_i) := by
      change conjL r A (sqrtA (Kl r) (A : Kl r) - AdjoinRoot.of _ (embOR r yO)) *
          embOL r A (1 + AdjoinRoot.of _ (lamO r) * (-t_i)) =
        (-1) * (sqrtA (Kl r) (A : Kl r) - AdjoinRoot.of _ (embOR r yO)) *
          embOL r A (1 + AdjoinRoot.of _ (lamO r) * t_i)
      rw [map_sub, conjL_sqrtA, conjL_of, mul_neg, map_add, map_one, map_neg, ht_i_mul,
        map_add, map_one, ht_i_mul]
      have hsqA : sqrtA (Kl r) (A : Kl r) * sqrtA (Kl r) (A : Kl r) = AdjoinRoot.of _ (A : Kl r) := by
        rw [← sq]; exact sqrtA_sq (Kl r) (A : Kl r)
      have hAA : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((A : Kl r)⁻¹ * embOR r yO) *
          AdjoinRoot.of _ (A : Kl r) = AdjoinRoot.of _ (embOR r yO) := by
        rw [← map_mul, mul_right_comm, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hA_ne), one_mul]
      calc (-sqrtA (Kl r) (A : Kl r) - AdjoinRoot.of _ (embOR r yO)) *
            (1 + -(AdjoinRoot.of _ ((A : Kl r)⁻¹ * embOR r yO) * sqrtA (Kl r) (A : Kl r)))
          = -sqrtA (Kl r) (A : Kl r) - AdjoinRoot.of _ (embOR r yO) +
            AdjoinRoot.of _ ((A : Kl r)⁻¹ * embOR r yO) * (sqrtA (Kl r) (A : Kl r) * sqrtA (Kl r) (A : Kl r)) +
            AdjoinRoot.of _ (embOR r yO) * AdjoinRoot.of _ ((A : Kl r)⁻¹ * embOR r yO) * sqrtA (Kl r) (A : Kl r) := by ring
        _ = -sqrtA (Kl r) (A : Kl r) +
            AdjoinRoot.of _ (embOR r yO) * AdjoinRoot.of _ ((A : Kl r)⁻¹ * embOR r yO) * sqrtA (Kl r) (A : Kl r) := by
              rw [hsqA, hAA]; ring
        _ = (-1) * (sqrtA (Kl r) (A : Kl r) - AdjoinRoot.of _ (embOR r yO)) *
            (1 + AdjoinRoot.of _ ((A : Kl r)⁻¹ * embOR r yO) * sqrtA (Kl r) (A : Kl r)) := by
              have h2 : (-1) * (sqrtA (Kl r) (A : Kl r) - AdjoinRoot.of _ (embOR r yO)) *
                  (1 + AdjoinRoot.of _ ((A : Kl r)⁻¹ * embOR r yO) * sqrtA (Kl r) (A : Kl r)) =
                -sqrtA (Kl r) (A : Kl r) + AdjoinRoot.of _ (embOR r yO) -
                  AdjoinRoot.of _ ((A : Kl r)⁻¹ * embOR r yO) * (sqrtA (Kl r) (A : Kl r) * sqrtA (Kl r) (A : Kl r)) +
                  AdjoinRoot.of _ (embOR r yO) * AdjoinRoot.of _ ((A : Kl r)⁻¹ * embOR r yO) * sqrtA (Kl r) (A : Kl r) := by ring
              rw [h2, hsqA, hAA]; ring
    rw [dUnits_eq_F0_sub_of_ratio r h3 A hA _ t_i (-t_i) (-1) (Or.inr rfl) hrel]
    -- Apply `F0_sub_eq_two_mul` with `u = 0` and `w = modRL t_i`!
    have hti_dvd : ∃ w₀, modRL r h3 A t_i = piT r (UAbar r A) ^ (g - 1) * w₀ := by
      dsimp only [t_i, yDivLam]
      have hdvd_or : iA • (lamO r ^ (g - 1) * ((ρ : ℤ_[r]) • (w_g : OR r)) * sOR_pt i) =
          lamO r ^ (g - 1) * (algebraMap ℤ_[r] (OR r) iA * ((ρ : ℤ_[r]) • (w_g : OR r)) * sOR_pt i) := by
        rw [Algebra.smul_def]; ring
      rw [hdvd_or, map_mul (modRL r h3 A), modRL_ofOR, map_mul (modR r h3), map_pow (modR r h3),
        modR_lamO r h3, neg_pow, mul_pow, map_mul (incTruncR r A), map_mul (incTruncR r A),
        map_mul (incTruncR r A), map_pow (incTruncR r A), map_pow (incTruncR r A),
        map_pow (incTruncR r A), map_neg, map_one, incTruncR_piT]
      refine ⟨((-1 : TruncR r (UAbar r A)) ^ (g - 1) * incTruncR r A (psiTrunc r) ^ (g - 1)) *
        incTruncR r A (modR r h3 (algebraMap ℤ_[r] (OR r) iA * ((ρ : ℤ_[r]) • (w_g : OR r)) * sOR_pt i)) *
        modRL r h3 A (OL.s r A), by ring⟩
    have hF0_eq := F0_sub_eq_two_mul r h7 A (u := 0) ⟨0, (mul_zero _).symm⟩ hti_dvd
    simp only [zero_add, zero_sub] at hF0_eq
    rw [map_neg, hF0_eq]
    dsimp only [t_i]
    rw [map_mul (modRL r h3 A), modRL_ofOR, modRL_s, Algebra.smul_def, map_mul (modR r h3),
      show modR r h3 (algebraMap ℤ_[r] (OR r) iA) = algebraMap (ZMod r) _ (PadicInt.toZMod iA) from
        modR_of r h3 iA,
      show PadicInt.toZMod iA = (A : ZMod r)⁻¹ by
        dsimp only [iA]; rw [toZMod_padicInv, map_intCast],
      map_mul (incTruncR r A), incTruncR_of, Algebra.smul_def,
      map_mul (algebraMap (ZMod r) (TruncR r (UAbar r A))),
      map_ofNat (algebraMap (ZMod r) (TruncR r (UAbar r A)))]
    ring
  -- Now determine lowest `piT`-orders of `modR (yDivLam 0)` (`g - 1`) and
  -- `modR (yDivLam i - yDivLam 0)` (`g + i.1` for `1 ≤ i.1`)!
  have hw0_ne : coeffPi r 0 (modR r h3 ((ρ : ℤ_[r]) • (w_g : OR r))) ≠ 0 := by
    have hρ_ne : PadicInt.toZMod (ρ : ℤ_[r]) ≠ 0 := by
      intro h0
      have h1 := congrArg PadicInt.toZMod (Units.mul_inv ρ)
      rw [map_mul, map_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hwg_ne : coeffPi r 0 (modR r h3 (w_g : OR r)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun z => coeffPi r 0 (modR r h3 z)) (Units.mul_inv w_g)
      rw [map_mul, map_one, coeffPi, coeffN_zero_mul (r - 1) (by omega),
        coeffN_one (r - 1) (by omega), ite_eq_left rfl, ← coeffPi, h0, zero_mul] at h1
      exact zero_ne_one h1
    rw [Algebra.smul_def, map_mul (modR r h3),
      show modR r h3 (algebraMap ℤ_[r] (OR r) (ρ : ℤ_[r])) =
        algebraMap (ZMod r) _ (PadicInt.toZMod (ρ : ℤ_[r])) from modR_of r h3 _,
      coeffPi, coeffN_zero_mul (r - 1) (by omega), coeffN_of (r - 1) (by omega), ite_eq_left rfl]
    exact mul_ne_zero hρ_ne hwg_ne
  -- Prefactor `P := modR (lamO^(g - 1) * (ρ • w_g))` has exact lowest `piT`-order `g - 1`!
  let P : TruncR r (ZMod r) := modR r h3 (lamO r ^ (g - 1) * ((ρ : ℤ_[r]) • (w_g : OR r)))
  have hP_ord : (∀ d < g - 1, coeffPi r d P = 0) ∧ coeffPi r (g - 1) P ≠ 0 := by
    have hP_eq : P = (modR r h3 ((ρ : ℤ_[r]) • (w_g : OR r)) * (-1 : TruncR r (ZMod r)) ^ (g - 1) *
        psiTrunc r ^ (g - 1)) * piT r (ZMod r) ^ (g - 1) := by
      dsimp only [P]; rw [map_mul, map_pow, modR_lamO r h3, neg_pow, mul_pow]; ring
    have hpsi0 : ∀ n : ℕ, coeffN (r - 1) 0 (psiTrunc r ^ n) = 1 := fun n => by
      induction n with
      | zero => rw [pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
      | succ t iht =>
        rw [pow_succ, coeffN_zero_mul (r - 1) (by omega), iht, ← coeffPi,
          coeffPi_zero_psiTrunc r h3, mul_one]
    have hm1 : coeffN (r - 1) 0 ((-1 : TruncR r (ZMod r)) ^ (g - 1)) = (-1 : ZMod r) ^ (g - 1) := by
      have : (-1 : TruncR r (ZMod r)) ^ (g - 1) =
          algebraMap (ZMod r) (TruncR r (ZMod r)) ((-1 : ZMod r) ^ (g - 1)) := by
        simp [map_pow, map_neg, map_one]
      rw [this, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
    constructor
    · intro d hd
      rw [hP_eq, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (g - 1) d (by omega), ite_eq_left hd]
    · rw [hP_eq, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (g - 1) (g - 1) (by omega),
        ite_eq_right (lt_irrefl _), Nat.sub_self, coeffN_zero_mul (r - 1) (by omega),
        coeffN_zero_mul (r - 1) (by omega), hm1, hpsi0 (g - 1), mul_one]
      exact mul_ne_zero hw0_ne (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  -- For `i : Fin g`, compute `modR (sOR_pt i)`:
  have hs0_one : modR r h3 (sOR_pt ⟨0, by omega⟩) = 1 := by
    have hparam0 : cuspParamNeg r ⟨0, by omega⟩ = 0 := by simp [cuspParamNeg]
    have hY0 : modR r h3 (cuspYOR r h3 A hA0 0) =
        algebraMap (ZMod r) _ (fermatQuotient r A : ZMod r) := by
      have := (modR_cuspX_and_Y r h3 A hA0 0).2
      have hlog0 : logTrunc r (0 : TruncR r (ZMod r)) = 0 := by
        dsimp only [logTrunc]
        refine sum_eq_zero fun n hn => ?_
        have hn1 := (mem_Icc.1 hn).1
        rw [zero_pow (by omega), smul_zero]
      simp only [mul_zero, map_zero, smul_zero, hlog0, add_zero, zero_pow hr.out.ne_zero,
        zero_mul, sub_zero] at this
      exact this
    have hiq_mod : PadicInt.toZMod iq = (fermatQuotient r A : ZMod r)⁻¹ := by
      dsimp only [iq]; rw [toZMod_padicInv, map_intCast]
    have hsq : modR r h3 (sOR_pt ⟨0, by omega⟩) ^ 2 = 1 := by
      dsimp only [sOR_pt]
      rw [hparam0, ← map_pow]
      have hw := cuspInvSqrtOR_sq_mul r h3 A hA0 hq 0
      have h1 : ((iq • cuspYOR r h3 A hA0 0) * cuspInvSqrtOR r h3 A hA0 hq 0) ^ 2 =
          iq • cuspYOR r h3 A hA0 0 := by
        calc _ = (iq • cuspYOR r h3 A hA0 0) *
              (cuspInvSqrtOR r h3 A hA0 hq 0 ^ 2 * (iq • cuspYOR r h3 A hA0 0)) := by ring
          _ = iq • cuspYOR r h3 A hA0 0 := by rw [hw, mul_one]
      rw [h1, Algebra.smul_def, map_mul (modR r h3),
        show modR r h3 (algebraMap ℤ_[r] (OR r) iq) = algebraMap (ZMod r) _ (PadicInt.toZMod iq) from
          modR_of r h3 iq,
        hiq_mod, hY0, ← map_mul, inv_mul_cancel₀ hq, map_one]
    have hinv0 : coeffPi r 0 (modR r h3 (cuspInvSqrtOR r h3 A hA0 hq 0)) = 1 := by
      obtain ⟨_, ⟨z, hz⟩⟩ := invSqrtOR_spec r h3 (iq • cuspYORRem r h3 A hA0 0)
      have h1 := congrArg (fun w => coeffPi r 0 (modR r h3 w)) hz
      rw [map_add, map_one, map_mul, modR_lamO r h3, map_add, coeffPi,
        coeffN_one (r - 1) (by omega), ite_eq_left rfl,
        show -(piT r (ZMod r) * psiTrunc r) * modR r h3 z =
          -(psiTrunc r * modR r h3 z) * piT r (ZMod r) ^ 1 by ring,
        piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega), add_zero] at h1
      exact h1
    have hs_coeff0 : coeffPi r 0 (modR r h3 (sOR_pt ⟨0, by omega⟩)) = 1 := by
      dsimp only [sOR_pt]
      rw [hparam0, map_mul (modR r h3), coeffPi, coeffN_zero_mul (r - 1) (by omega), Algebra.smul_def,
        map_mul (modR r h3),
        show modR r h3 (algebraMap ℤ_[r] (OR r) iq) = algebraMap (ZMod r) _ (PadicInt.toZMod iq) from
          modR_of r h3 iq,
        hiq_mod, hY0, ← map_mul (algebraMap (ZMod r) (TruncR r (ZMod r))), inv_mul_cancel₀ hq, map_one,
        coeffN_one (r - 1) (by omega), ite_eq_left rfl, one_mul, ← coeffPi, hinv0]
    have hadd_u : IsUnit (modR r h3 (sOR_pt ⟨0, by omega⟩) + 1) := by
      apply isUnit_truncN_of_coeffN_zero_ne (by omega)
      rw [map_add, coeffN_one (r - 1) (by omega), ite_eq_left rfl, ← coeffPi, hs_coeff0,
        show (1 : ZMod r) + 1 = ((2 : ℕ) : ZMod r) by norm_num]
      exact natCast_ne_zero' (by norm_num) (by omega)
    have hdiff : (modR r h3 (sOR_pt ⟨0, by omega⟩) + 1) * (modR r h3 (sOR_pt ⟨0, by omega⟩) - 1) = 0 := by
      linear_combination hsq
    exact sub_eq_zero.mp (hadd_u.mul_right_eq_zero.mp hdiff)
  -- For `1 ≤ i.1`, `modR (sOR_pt i) - 1` has exact lowest `piT`-order `i.1 + 1`!
  have hs_pos_ord : ∀ i : Fin g, 1 ≤ i.1 →
      (∀ d < i.1 + 1, coeffPi r d (modR r h3 (sOR_pt i) - 1) = 0) ∧
      coeffPi r (i.1 + 1) (modR r h3 (sOR_pt i) - 1) ≠ 0 := by
    intro i hi1
    have hparam : cuspParamNeg r i = lamO r ^ i.1 := by
      unfold cuspParamNeg; rw [ite_eq_right (by omega)]
    have hiq_mod : PadicInt.toZMod iq = (fermatQuotient r A : ZMod r)⁻¹ := by
      dsimp only [iq]; rw [toZMod_padicInv, map_intCast]
    have hsq : modR r h3 (sOR_pt i) ^ 2 = modR r h3 (iq • cuspYOR r h3 A hA0 (lamO r ^ i.1)) := by
      dsimp only [sOR_pt]
      rw [hparam, ← map_pow]
      have hw := cuspInvSqrtOR_sq_mul r h3 A hA0 hq (lamO r ^ i.1)
      have h1 : ((iq • cuspYOR r h3 A hA0 (lamO r ^ i.1)) *
            cuspInvSqrtOR r h3 A hA0 hq (lamO r ^ i.1)) ^ 2 =
          iq • cuspYOR r h3 A hA0 (lamO r ^ i.1) := by
        calc _ = (iq • cuspYOR r h3 A hA0 (lamO r ^ i.1)) *
              (cuspInvSqrtOR r h3 A hA0 hq (lamO r ^ i.1) ^ 2 *
                (iq • cuspYOR r h3 A hA0 (lamO r ^ i.1))) := by ring
          _ = iq • cuspYOR r h3 A hA0 (lamO r ^ i.1) := by rw [hw, mul_one]
      rw [h1]
    -- Compute `modR (lamO^(i+1))` order = `i + 1 ≥ 2`!
    set ξ_bar := modR r h3 (lamO r * lamO r ^ i.1)
    have hξ_ord : (∀ d < i.1 + 1, coeffPi r d ξ_bar = 0) ∧ coeffPi r (i.1 + 1) ξ_bar ≠ 0 := by
      have hξ_eq : ξ_bar = ((-1 : TruncR r (ZMod r)) ^ (i.1 + 1) * psiTrunc r ^ (i.1 + 1)) *
          piT r (ZMod r) ^ (i.1 + 1) := by
        dsimp only [ξ_bar]
        rw [← pow_succ', map_pow, modR_lamO r h3, neg_pow, mul_pow]; ring
      have hpsi0 : ∀ n : ℕ, coeffN (r - 1) 0 (psiTrunc r ^ n) = 1 := fun n => by
        induction n with
        | zero => rw [pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
        | succ t iht =>
          rw [pow_succ, coeffN_zero_mul (r - 1) (by omega), iht, ← coeffPi,
            coeffPi_zero_psiTrunc r h3, mul_one]
      have hm1 : coeffN (r - 1) 0 ((-1 : TruncR r (ZMod r)) ^ (i.1 + 1)) = (-1 : ZMod r) ^ (i.1 + 1) := by
        have : (-1 : TruncR r (ZMod r)) ^ (i.1 + 1) =
            algebraMap (ZMod r) (TruncR r (ZMod r)) ((-1 : ZMod r) ^ (i.1 + 1)) := by
          simp [map_pow, map_neg, map_one]
        rw [this, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
      constructor
      · intro d hd
        rw [hξ_eq, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (i.1 + 1) d (by omega), ite_eq_left hd]
      · rw [hξ_eq, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (i.1 + 1) (i.1 + 1) (by omega),
          ite_eq_right (lt_irrefl _), Nat.sub_self, coeffN_zero_mul (r - 1) (by omega),
          hm1, hpsi0 (i.1 + 1), mul_one]
        exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    set η := logTrunc r ((-((A : ZMod r)⁻¹)) • ξ_bar)
    have hη_ord : (∀ d < i.1 + 1, coeffPi r d η = 0) ∧ coeffPi r (i.1 + 1) η ≠ 0 := by
      have hlo := coeffPi_logTrunc_order r h3 (f := (-((A : ZMod r)⁻¹)) • ξ_bar)
        (by omega : 1 ≤ i.1 + 1) (by omega : i.1 + 1 < r - 1)
        (fun j hj => by rw [LinearMap.map_smul, hξ_ord.1 j hj, smul_zero])
      refine ⟨hlo.1, ?_⟩
      rw [hlo.2, LinearMap.map_smul, smul_eq_mul]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hA0)) hξ_ord.2
    have hη1 : coeffPi r 1 η = 0 := hη_ord.1 1 (by omega)
    have hY_mod : modR r h3 (iq • cuspYOR r h3 A hA0 (lamO r ^ i.1)) =
        1 + ((fermatQuotient r A : ZMod r)⁻¹) • η := by
      have hY : modR r h3 (cuspYOR r h3 A hA0 (lamO r ^ i.1)) =
          algebraMap (ZMod r) (TruncR r (ZMod r)) (fermatQuotient r A : ZMod r) + η -
            algebraMap (ZMod r) (TruncR r (ZMod r)) (coeffPi r 1 η ^ r) * piT r (ZMod r) :=
        (modR_cuspX_and_Y r h3 A hA0 (lamO r ^ i.1)).2
      rw [hη1, zero_pow hr.out.ne_zero, map_zero, zero_mul, sub_zero] at hY
      rw [Algebra.smul_def, map_mul (modR r h3),
        show modR r h3 (algebraMap ℤ_[r] (OR r) iq) = algebraMap (ZMod r) _ (PadicInt.toZMod iq) from
          modR_of r h3 iq,
        hiq_mod, hY, mul_add, ← map_mul, inv_mul_cancel₀ hq, map_one, Algebra.smul_def]
    -- Factor `(s - 1) * (s + 1) = s^2 - 1 = q⁻¹ • η` with `s + 1` a unit!
    have hs_coeff0 : coeffPi r 0 (modR r h3 (sOR_pt i)) = 1 := by
      have hinv0 : coeffPi r 0 (modR r h3 (cuspInvSqrtOR r h3 A hA0 hq (lamO r ^ i.1))) = 1 := by
        obtain ⟨_, ⟨z, hz⟩⟩ := invSqrtOR_spec r h3 (iq • cuspYORRem r h3 A hA0 (lamO r ^ i.1))
        have h1 := congrArg (fun w => coeffPi r 0 (modR r h3 w)) hz
        rw [map_add, map_one, map_mul, modR_lamO r h3, map_add, coeffPi,
          coeffN_one (r - 1) (by omega), ite_eq_left rfl,
          show -(piT r (ZMod r) * psiTrunc r) * modR r h3 z =
            -(psiTrunc r * modR r h3 z) * piT r (ZMod r) ^ 1 by ring,
          piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega), add_zero] at h1
        exact h1
      dsimp only [sOR_pt]
      rw [hparam, map_mul, coeffPi, coeffN_zero_mul (r - 1) (by omega), hY_mod, map_add,
        coeffN_one (r - 1) (by omega), ite_eq_left rfl,
        show coeffN (r - 1) 0 (((fermatQuotient r A : ZMod r)⁻¹) • η) = 0 by
          rw [LinearMap.map_smul, ← coeffPi, hη_ord.1 0 (by omega), smul_zero],
        add_zero, one_mul, ← coeffPi, hinv0]
    have hs_add_u : IsUnit (modR r h3 (sOR_pt i) + 1) := by
      apply isUnit_truncN_of_coeffN_zero_ne (by omega)
      rw [map_add, coeffN_one (r - 1) (by omega), ite_eq_left rfl, ← coeffPi, hs_coeff0,
        show (1 : ZMod r) + 1 = ((2 : ℕ) : ZMod r) by norm_num]
      exact natCast_ne_zero' (by norm_num) (by omega)
    obtain ⟨u_add, hu_add⟩ := hs_add_u
    have hfac : modR r h3 (sOR_pt i) - 1 =
        (↑u_add⁻¹ : TruncR r (ZMod r)) * (((fermatQuotient r A : ZMod r)⁻¹) • η) := by
      have hprod : (u_add : TruncR r (ZMod r)) * (modR r h3 (sOR_pt i) - 1) =
          ((fermatQuotient r A : ZMod r)⁻¹) • η := by
        rw [hu_add]; linear_combination hsq + hY_mod
      calc modR r h3 (sOR_pt i) - 1
          = (↑u_add⁻¹ * (u_add : TruncR r (ZMod r))) * (modR r h3 (sOR_pt i) - 1) := by
              rw [Units.inv_mul, one_mul]
        _ = ↑u_add⁻¹ * ((u_add : TruncR r (ZMod r)) * (modR r h3 (sOR_pt i) - 1)) := by ring
        _ = ↑u_add⁻¹ * (((fermatQuotient r A : ZMod r)⁻¹) • η) := by rw [hprod]
    have hu_inv0 : coeffPi r 0 (↑u_add⁻¹ : TruncR r (ZMod r)) ≠ 0 := by
      intro h0
      have h1 := congrArg (coeffPi r 0) (Units.mul_inv u_add)
      rw [coeffPi, coeffN_zero_mul (r - 1) (by omega), coeffN_one (r - 1) (by omega),
        ite_eq_left rfl, show coeffN (r - 1) 0 (↑u_add⁻¹ : TruncR r (ZMod r)) =
          coeffPi r 0 (↑u_add⁻¹ : TruncR r (ZMod r)) from rfl, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hmul := coeffPi_mul_order r h3 (f := (↑u_add⁻¹ : TruncR r (ZMod r)))
      (g := ((fermatQuotient r A : ZMod r)⁻¹) • η) (a := 0) (b := i.1 + 1) (by omega)
      (fun d hd => (Nat.not_lt_zero d hd).elim)
      (fun d hd => by rw [LinearMap.map_smul, hη_ord.1 d hd, smul_zero])
    rw [zero_add, ← hfac] at hmul
    refine ⟨hmul.1, ?_⟩
    rw [hmul.2, LinearMap.map_smul, smul_eq_mul]
    exact mul_ne_zero hu_inv0 (mul_ne_zero (inv_ne_zero hq) hη_ord.2)
  -- Apply `dJLs` to `∑ i, (a i).val • cuspGenNeg i ∈ lamPowSub 1` and rewrite in the basis `e'`:
  -- `e'_0 = e_0`, `e'_i = e_i - e_0` (`i ≥ 1`), with coefficients `b_0 = ∑ a_i`, `b_i = a_i` (`i ≥ 1`)!
  let i0 : Fin g := ⟨0, by omega⟩
  let v : Fin g → TruncR r (UAbar r A) := fun i =>
    if i.1 = 0 then dJLs r h3 A hA (cuspGenNeg r h3 A hA0 hq ρ i0)
    else dJLs r h3 A hA (cuspGenNeg r h3 A hA0 hq ρ i - cuspGenNeg r h3 A hA0 hq ρ i0)
  let ord : Fin g → ℕ := fun i => if i.1 = 0 then g - 1 else g + i.1
  have hord_inj : Function.Injective ord := by
    intro i j hij
    dsimp only [ord] at hij
    split_ifs at hij with hi hj <;> exact Fin.ext (by omega)
  have hord_lt : ∀ i : Fin g, ord i < r - 1 := fun i => by
    dsimp only [ord]; split_ifs <;> omega
  have hv_ord : ∀ i : Fin g,
      (∀ d < ord i, coeffPi r d (v i) = 0) ∧ coeffPi r (ord i) (v i) ≠ 0 := by
    intro i
    have hscale_ne : ((2 : ZMod r) * (A : ZMod r)⁻¹) ≠ 0 :=
      mul_ne_zero (show ((2 : ℕ) : ZMod r) ≠ 0 from natCast_ne_zero' (by norm_num) (by omega))
        (inv_ne_zero hA0)
    have hsc_ord : ∀ (f : TruncR r (ZMod r)) (k : ℕ), k < r - 1 →
        (∀ d < k, coeffPi r d f = 0) → coeffPi r k f ≠ 0 →
        (∀ d < k, coeffPi r d (((2 : ZMod r) * (A : ZMod r)⁻¹) •
            (incTruncR r A f * algebraMap (UAbar r A) _ (sBar r A))) = 0) ∧
        coeffPi r k (((2 : ZMod r) * (A : ZMod r)⁻¹) •
            (incTruncR r A f * algebraMap (UAbar r A) _ (sBar r A))) ≠ 0 := by
      intro f k hk hf0 hfk
      have hterm : ∀ d < r - 1,
          coeffPi r d (((2 : ZMod r) * (A : ZMod r)⁻¹) •
              (incTruncR r A f * algebraMap (UAbar r A) _ (sBar r A))) =
            AdjoinRoot.of _ (((2 : ZMod r) * (A : ZMod r)⁻¹) * coeffPi r d f) * sBar r A := fun d hd => by
        have hsm : ((2 : ZMod r) * (A : ZMod r)⁻¹) •
            (incTruncR r A f * algebraMap (UAbar r A) _ (sBar r A)) =
            (AdjoinRoot.of _ ((2 : ZMod r) * (A : ZMod r)⁻¹) * sBar r A) • incTruncR r A f := by
          rw [Algebra.smul_def, Algebra.smul_def,
            map_mul (algebraMap (UAbar r A) (TruncR r (UAbar r A)))]
          change algebraMap (ZMod r) (TruncR r (UAbar r A)) ((2 : ZMod r) * (A : ZMod r)⁻¹) * _ =
            algebraMap (ZMod r) (TruncR r (UAbar r A)) ((2 : ZMod r) * (A : ZMod r)⁻¹) * _ * _
          ring
        rw [hsm, LinearMap.map_smul, coeffPi_incTruncR r A hd, smul_eq_mul,
          show algebraMap (ZMod r) (UAbar r A) (coeffPi r d f) = AdjoinRoot.of _ (coeffPi r d f) from rfl,
          mul_right_comm, ← map_mul (AdjoinRoot.of _)]
      constructor
      · intro d hd; rw [hterm d (by omega), hf0 d hd, mul_zero, map_zero, zero_mul]
      · intro h0
        rw [hterm k hk] at h0
        have him := congrArg (UAbar.im r A) h0
        rw [UAbar.im, sBar, quadIm_of_mul_root', map_zero] at him
        exact mul_ne_zero hscale_ne hfk him
    by_cases hi0 : i.1 = 0
    · dsimp only [v, ord]
      rw [ite_eq_left hi0, ite_eq_left hi0, hd_neg i0]
      have hy0 : modR r h3 (yDivLam i0) = P := by
        dsimp only [yDivLam, P]; rw [map_mul, hs0_one, mul_one]
      rw [hy0]
      exact hsc_ord P (g - 1) (by omega) hP_ord.1 hP_ord.2
    · dsimp only [v, ord]
      rw [ite_eq_right hi0, ite_eq_right hi0, map_sub, hd_neg i, hd_neg i0, ← smul_sub, ← sub_mul,
        ← map_sub, ← map_sub]
      have hydiff : modR r h3 (yDivLam i - yDivLam i0) = P * (modR r h3 (sOR_pt i) - 1) := by
        dsimp only [yDivLam, P]
        rw [← mul_sub, map_mul, map_sub, hs0_one]
      rw [hydiff]
      have hs_ord := hs_pos_ord i (by omega)
      have hmul := coeffPi_mul_order r h3 (a := g - 1) (b := i.1 + 1) (by omega) hP_ord.1 hs_ord.1
      rw [show (g - 1) + (i.1 + 1) = g + i.1 by omega] at hmul
      exact hsc_ord _ (g + i.1) (by omega) hmul.1 (by rw [hmul.2]; exact mul_ne_zero hP_ord.2 hs_ord.2)
  -- Express `0 = dJLs (∑ a_i • e_i) = ∑ b_i • v_i` with `b i0 = ∑ a_i` and `b i = a_i` (`i ≠ i0`)!
  let b : Fin g → ZMod r := fun i => if i.1 = 0 then ∑ j : Fin g, a j else a i
  have hsum_v : ∑ i : Fin g, (b i).val • v i = 0 := by
    have hd0 : dJLs r h3 A hA (∑ i : Fin g, (a i).val • cuspGenNeg r h3 A hA0 hq ρ i) = 0 :=
      dJLs_eq_zero_of_mem_lamPowSub r h3 A hA hmem
    rw [map_sum] at hd0
    have hsm : ∀ (c : ZMod r) (w : TruncR r (UAbar r A)), c.val • w = c • w := fun c w => by
      rw [← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_zmod_val]
    have hre : ∑ i : Fin g, (b i).val • v i =
        ∑ i : Fin g, (a i).val • dJLs r h3 A hA (cuspGenNeg r h3 A hA0 hq ρ i) := by
      simp_rw [hsm]
      rw [← Finset.add_sum_erase _ _ (mem_univ i0), ← Finset.add_sum_erase _ _ (mem_univ i0)]
      have hb0 : b i0 = a i0 + ∑ j ∈ Finset.univ.erase i0, a j := by
        dsimp only [b]; rw [ite_eq_left rfl, Finset.add_sum_erase _ _ (mem_univ i0)]
      have hv0 : v i0 = dJLs r h3 A hA (cuspGenNeg r h3 A hA0 hq ρ i0) := by
        dsimp only [v]; rw [ite_eq_left rfl]
      rw [hb0, hv0, add_smul, Finset.sum_smul]
      have herase : ∑ j ∈ Finset.univ.erase i0, b j • v j =
          ∑ j ∈ Finset.univ.erase i0,
            (a j • dJLs r h3 A hA (cuspGenNeg r h3 A hA0 hq ρ j) -
             a j • dJLs r h3 A hA (cuspGenNeg r h3 A hA0 hq ρ i0)) := by
        refine sum_congr rfl fun j hj => ?_
        have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        dsimp only [b, v]
        rw [ite_eq_right hj0, ite_eq_right hj0, map_sub, smul_sub]
      rw [herase, Finset.sum_sub_distrib]
      abel
    rw [hre]
    simpa only [map_nsmul] using hd0
  have hb_zero : b = 0 :=
    linIndep_of_distinct_orders r h3 A v ord hord_inj hord_lt
      (fun i => (hv_ord i).1) (fun i => (hv_ord i).2) b hsum_v
  funext i
  change a i = 0
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = i0 := Fin.ext hi0
    subst hi_eq
    have h0 : ∑ j : Fin g, a j = 0 := by
      have := congrFun hb_zero i0
      dsimp only [b, Pi.zero_apply] at this; rwa [ite_eq_left rfl] at this
    have her : ∑ j ∈ Finset.univ.erase i0, a j = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have := congrFun hb_zero j
      dsimp only [b, Pi.zero_apply] at this; rwa [ite_eq_right hj0] at this
    rw [← Finset.add_sum_erase _ _ (mem_univ i0), her, add_zero] at h0
    exact h0
  · have := congrFun hb_zero i
    dsimp only [b, Pi.zero_apply] at this; rwa [ite_eq_right hi0] at this

/-- **Descent value of `cuspPairIdeal` (`δ = +1`):** exact equality in `DescentAlg (Kl r) A`,
proved via base change to `L = DescentAlg (Kl r) A` and `delta_map`. -/
theorem delta_cuspPairIdeal (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    {x₁ y₀ y₁ : Kl r} (hx₁ : x₁ ≠ 0)
    (hx_ne : (-(A : DescentAlg (Kl r) (A : Kl r)) +
        AdjoinRoot.of _ x₁ * sqrtA (Kl r) (A : Kl r)) ≠ 0)
    (hy_ne : (AdjoinRoot.of _ y₀ + AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r)) ≠ 0)
    (hxb_ne : (-(A : DescentAlg (Kl r) (A : Kl r)) -
        AdjoinRoot.of _ x₁ * sqrtA (Kl r) (A : Kl r)) ≠ 0)
    (hyb_ne : (AdjoinRoot.of _ y₀ - AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r)) ≠ 0)
    (hcurve : (AdjoinRoot.of _ y₀ + AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r)) ^ 2 =
      (-(A : DescentAlg (Kl r) (A : Kl r)) +
        AdjoinRoot.of _ x₁ * sqrtA (Kl r) (A : Kl r)) ^ r +
        AdjoinRoot.of _ (A : Kl r)) :
    haveI : IsSmooth (Kl r) r (A : Kl r) :=
      isSmooth_intCast (Kl r) (NeZero.ne r) (ne_zero_of_legendre hA)
    delta (ℓ := r) (A := (A : Kl r)) (cuspPairIdeal r A x₁ y₀ y₁) =
      (sqrtA (Kl r) (A : Kl r) - AdjoinRoot.of _ y₀) ^ 2 -
        AdjoinRoot.of _ ((A : Kl r) * y₁ ^ 2) := by
  have hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
  letI : Fact (Irreducible (X ^ 2 - C (A : Kl r) : (Kl r)[X])) :=
    ⟨irreducible_X_sq_sub_padicCyclo r A hA⟩
  let L := DescentAlg (Kl r) (A : Kl r)
  letI : Field L := AdjoinRoot.instField
  let ι : Kl r →+* L := AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])
  haveI : CharZero L := ⟨fun m n h =>
    Nat.cast_injective (RingHom.injective ι (by rwa [map_natCast, map_natCast]))⟩
  haveI : IsSmooth L r (ι (A : Kl r)) := by
    rw [show ι (A : Kl r) = (A : L) from map_intCast ι A]
    exact isSmooth_intCast L (NeZero.ne r) hA_ne
  let sL : L := sqrtA (Kl r) (A : Kl r)
  have hsL_sq : sL ^ 2 = ι (A : Kl r) := sqrtA_sq (Kl r) (A : Kl r)
  have hsL_ne : sL ≠ 0 := fun h => by
    have h1 := hsL_sq
    rw [h, zero_pow two_ne_zero] at h1
    have h2 : (A : Kl r) = 0 := (RingHom.injective ι) (h1.symm.trans (map_zero ι).symm)
    exact (Int.cast_ne_zero.mpr hA_ne) h2
  let xξ : L := -(A : L) + ι x₁ * sL
  let xb : L := -(A : L) - ι x₁ * sL
  let yξ : L := ι y₀ + ι y₁ * sL
  let yb : L := ι y₀ - ι y₁ * sL
  have hcurve_b : yb ^ 2 = xb ^ r + ι (A : Kl r) := by
    have h1 := congrArg (conjL r A) hcurve
    rw [map_pow (conjL r A), map_add (conjL r A), map_add (conjL r A), map_pow (conjL r A),
      map_add (conjL r A), map_neg (conjL r A), map_intCast (conjL r A), map_mul (conjL r A),
      map_mul (conjL r A), conjL_of, conjL_of, conjL_of, conjL_of, conjL_sqrtA] at h1
    change (ι y₀ + ι y₁ * -sL) ^ 2 = (-(A : L) + ι x₁ * -sL) ^ r + ι (A : Kl r) at h1
    rw [show ι y₀ + ι y₁ * -sL = yb by dsimp only [yb]; ring,
      show -(A : L) + ι x₁ * -sL = xb by dsimp only [xb]; ring] at h1
    exact h1
  -- Show `(cuspPairIdeal r A x₁ y₀ y₁).map (CoordRing.map ι) = pointIdeal xξ yξ * pointIdeal xb yb`!
  let I : Ideal (CoordRing (Kl r) r (A : Kl r)) := cuspPairIdeal r A x₁ y₀ y₁
  let P₁ : Ideal (CoordRing L r (ι (A : Kl r))) := pointIdeal (ℓ := r) (A := ι (A : Kl r)) xξ yξ
  let P₂ : Ideal (CoordRing L r (ι (A : Kl r))) := pointIdeal (ℓ := r) (A := ι (A : Kl r)) xb yb
  have hcop : P₁ ⊔ P₂ = ⊤ := by
    have h1 : AdjoinRoot.of (poly L r (ι (A : Kl r))) (X - C xξ) ∈ P₁ ⊔ P₂ :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
    have h2 : AdjoinRoot.of (poly L r (ι (A : Kl r))) (X - C xb) ∈ P₁ ⊔ P₂ :=
      Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))
    have hdiff : AdjoinRoot.of (poly L r (ι (A : Kl r))) (C (xξ - xb)) ∈ P₁ ⊔ P₂ := by
      have e : AdjoinRoot.of (poly L r (ι (A : Kl r))) (C (xξ - xb)) =
          AdjoinRoot.of (poly L r (ι (A : Kl r))) (X - C xb) -
          AdjoinRoot.of (poly L r (ι (A : Kl r))) (X - C xξ) := by
        rw [← map_sub]; congr 1; rw [C_sub]; ring
      rw [e]; exact Ideal.sub_mem _ h2 h1
    have hxd_ne : xξ - xb ≠ 0 := by
      have : xξ - xb = (2 : L) * ι x₁ * sL := by dsimp only [xξ, xb]; ring
      rw [this]
      have h2ne : (2 : L) ≠ 0 := by
        have h2kl : (2 : Kl r) ≠ 0 := by norm_num
        rw [show (2 : L) = ι 2 from (map_ofNat ι 2).symm]
        exact fun h => h2kl ((RingHom.injective ι) (h.trans (map_zero _).symm))
      have hx₁L : ι x₁ ≠ 0 := fun h => hx₁ ((RingHom.injective ι) (h.trans (map_zero _).symm))
      exact mul_ne_zero (mul_ne_zero h2ne hx₁L) hsL_ne
    exact Ideal.eq_top_of_isUnit_mem _ hdiff ((isUnit_C.mpr (IsUnit.mk0 _ hxd_ne)).map _)
  -- Generators of `I.map (CoordRing.map ι)`:
  let uL : L[X] := (X + C (A : L)) ^ 2 - C (ι (A : Kl r) * ι x₁ ^ 2)
  let vL : L[X] := C (ι y₀) + C (ι y₁ * (ι x₁)⁻¹) * (X + C (A : L))
  have hImap_eq : I.map (CoordRing.map ι) =
      Ideal.span {AdjoinRoot.of (poly L r (ι (A : Kl r))) uL,
                  CoordRing.y L r (ι (A : Kl r)) - AdjoinRoot.of (poly L r (ι (A : Kl r))) vL} := by
    dsimp only [I, cuspPairIdeal]
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      CoordRing.map_of, map_sub, show CoordRing.map ι (CoordRing.y (Kl r) r (A : Kl r)) =
        CoordRing.y L r (ι (A : Kl r)) from CoordRing.map_root ι, CoordRing.map_of]
    congr 1; congr 1
    · congr 1
      dsimp only [uL]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_C, map_mul, map_pow, map_intCast ι A]
    · congr 1; congr 1; congr 1
      dsimp only [vL]
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, map_mul, map_inv₀, map_intCast ι A]
  have huL_fac : uL = (X - C xξ) * (X - C xb) := by
    have h1 : (X - C xξ) * (X - C xb) = (X + C (A : L)) ^ 2 - C (ι x₁ ^ 2 * sL ^ 2) := by
      dsimp only [xξ, xb]; simp only [C_add, C_sub, C_neg, C_mul, C_pow]; ring
    rw [h1, hsL_sq, mul_comm (ι x₁ ^ 2)]
  have hv_eval1 : vL.eval xξ = yξ := by
    have hx₁L : ι x₁ ≠ 0 := fun h => hx₁ ((RingHom.injective ι) (h.trans (map_zero _).symm))
    dsimp only [vL, xξ, yξ]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [add_comm (-(A : L)), add_assoc, neg_add_cancel, add_zero, ← mul_assoc,
      mul_assoc (ι y₁), inv_mul_cancel₀ hx₁L, mul_one]
  have hv_eval2 : vL.eval xb = yb := by
    have hx₁L : ι x₁ ≠ 0 := fun h => hx₁ ((RingHom.injective ι) (h.trans (map_zero _).symm))
    dsimp only [vL, xb, yb]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    have hsub : -(A : L) - ι x₁ * sL + (A : L) = -(ι x₁ * sL) := by ring
    rw [hsub, mul_neg, ← mul_assoc, mul_assoc (ι y₁), inv_mul_cancel₀ hx₁L, mul_one]; ring
  have hImap_le : I.map (CoordRing.map ι) ≤ P₁ ⊓ P₂ := by
    rw [hImap_eq, Ideal.span_le]
    rintro z (rfl | rfl)
    · rw [huL_fac, map_mul]
      exact ⟨Ideal.mul_mem_right _ P₁ (Ideal.subset_span (Set.mem_insert _ _)),
             Ideal.mul_mem_left P₂ _ (Ideal.subset_span (Set.mem_insert _ _))⟩
    · refine ⟨?_, ?_⟩
      · have h1 : AdjoinRoot.of (poly L r (ι (A : Kl r))) (vL - C yξ) ∈ P₁ := by
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show (vL - C yξ).IsRoot xξ by
            simp [IsRoot.def, hv_eval1])
          rw [hq, map_mul]
          exact Ideal.mul_mem_right _ P₁ (Ideal.subset_span (Set.mem_insert _ _))
        have h2 : CoordRing.y L r (ι (A : Kl r)) - AdjoinRoot.of (poly L r (ι (A : Kl r))) (C yξ) ∈ P₁ :=
          Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        have h3 : CoordRing.y L r (ι (A : Kl r)) - AdjoinRoot.of (poly L r (ι (A : Kl r))) vL =
            (CoordRing.y L r (ι (A : Kl r)) - AdjoinRoot.of (poly L r (ι (A : Kl r))) (C yξ)) -
            AdjoinRoot.of (poly L r (ι (A : Kl r))) (vL - C yξ) := by
          rw [map_sub (AdjoinRoot.of (poly L r (ι (A : Kl r))))]; ring
        rw [h3]; exact Ideal.sub_mem _ h2 h1
      · have h1 : AdjoinRoot.of (poly L r (ι (A : Kl r))) (vL - C yb) ∈ P₂ := by
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show (vL - C yb).IsRoot xb by
            simp [IsRoot.def, hv_eval2])
          rw [hq, map_mul]
          exact Ideal.mul_mem_right _ P₂ (Ideal.subset_span (Set.mem_insert _ _))
        have h2 : CoordRing.y L r (ι (A : Kl r)) - AdjoinRoot.of (poly L r (ι (A : Kl r))) (C yb) ∈ P₂ :=
          Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        have h3 : CoordRing.y L r (ι (A : Kl r)) - AdjoinRoot.of (poly L r (ι (A : Kl r))) vL =
            (CoordRing.y L r (ι (A : Kl r)) - AdjoinRoot.of (poly L r (ι (A : Kl r))) (C yb)) -
            AdjoinRoot.of (poly L r (ι (A : Kl r))) (vL - C yb) := by
          rw [map_sub (AdjoinRoot.of (poly L r (ι (A : Kl r))))]; ring
        rw [h3]; exact Ideal.sub_mem _ h2 h1
  have hle_Imap : P₁ ⊓ P₂ ≤ I.map (CoordRing.map ι) := by
    intro h hh
    -- Write `h = of p₀ + of p₁ * y` (using `quad_decomp` on `CoordRing`!)
    have hhd := quad_decomp (c := (X ^ r + C (ι (A : Kl r)) : L[X])) h
    set p₀ := quadRe (X ^ r + C (ι (A : Kl r)) : L[X]) h
    set p₁ := quadIm (X ^ r + C (ι (A : Kl r)) : L[X]) h
    -- Eliminate `y` modulo `y - of vL ∈ I.map ι`: `h ≡ of (p₀ + p₁ * vL) (mod I.map ι)`!
    let p : L[X] := p₀ + p₁ * vL
    have hy_mem : CoordRing.y L r (ι (A : Kl r)) - AdjoinRoot.of (poly L r (ι (A : Kl r))) vL ∈
        I.map (CoordRing.map ι) := by
      rw [hImap_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hdiff : h - AdjoinRoot.of (poly L r (ι (A : Kl r))) p ∈ I.map (CoordRing.map ι) := by
      have heq : h - AdjoinRoot.of (poly L r (ι (A : Kl r))) p =
          AdjoinRoot.of (poly L r (ι (A : Kl r))) p₁ *
            (CoordRing.y L r (ι (A : Kl r)) - AdjoinRoot.of (poly L r (ι (A : Kl r))) vL) := by
        dsimp only [p]
        conv_lhs => rw [hhd]
        rw [map_add (AdjoinRoot.of (poly L r (ι (A : Kl r)))),
          map_mul (AdjoinRoot.of (poly L r (ι (A : Kl r))))]
        change (AdjoinRoot.of (poly L r (ι (A : Kl r))) p₀ +
            AdjoinRoot.of (poly L r (ι (A : Kl r))) p₁ * CoordRing.y L r (ι (A : Kl r))) -
            (AdjoinRoot.of (poly L r (ι (A : Kl r))) p₀ +
              AdjoinRoot.of (poly L r (ι (A : Kl r))) p₁ *
                AdjoinRoot.of (poly L r (ι (A : Kl r))) vL) = _
        ring
      rw [heq]; exact Ideal.mul_mem_left _ _ hy_mem
    have hp_mem : AdjoinRoot.of (poly L r (ι (A : Kl r))) p ∈ P₁ ⊓ P₂ := by
      have hsub := (P₁ ⊓ P₂).sub_mem hh (hImap_le hdiff)
      rwa [sub_sub_cancel] at hsub
    -- Evaluate at `(xξ, yξ)` and `(xb, yb)`: `p.eval xξ = 0` and `p.eval xb = 0`!
    have heval_zero : ∀ (x₀ y₀' : L), y₀' ^ 2 = x₀ ^ r + ι (A : Kl r) →
        AdjoinRoot.of (poly L r (ι (A : Kl r))) p ∈ pointIdeal (ℓ := r) (A := ι (A : Kl r)) x₀ y₀' →
        p.eval x₀ = 0 := by
      intro x₀ y₀' hpt_eq hpmem
      let ev : CoordRing L r (ι (A : Kl r)) →+* L :=
        AdjoinRoot.lift (evalRingHom x₀) y₀' (by
          rw [← eval_map]
          simp [poly, Polynomial.map_sub, Polynomial.map_pow, hpt_eq])
      have hker : pointIdeal (ℓ := r) (A := ι (A : Kl r)) x₀ y₀' ≤ RingHom.ker ev := by
        rw [pointIdeal, Ideal.span_le]
        rintro z (rfl | rfl)
        · simp [ev, RingHom.mem_ker]
        · simp [ev, RingHom.mem_ker]
      have h0 : ev (AdjoinRoot.of (poly L r (ι (A : Kl r))) p) = 0 := hker hpmem
      simpa [ev] using h0
    have hp1 : p.eval xξ = 0 := heval_zero xξ yξ hcurve hp_mem.1
    have hp2 : p.eval xb = 0 := heval_zero xb yb hcurve_b hp_mem.2
    have hdvd1 : X - C xξ ∣ p := Polynomial.dvd_iff_isRoot.mpr hp1
    obtain ⟨q₁, hq₁⟩ := hdvd1
    have hq₁_zero : q₁.eval xb = 0 := by
      have h0 := hp2
      rw [hq₁, eval_mul, eval_sub, eval_X, eval_C] at h0
      have hne : xb - xξ ≠ 0 := by
        have : xb - xξ = -(2 : L) * ι x₁ * sL := by dsimp only [xξ, xb]; ring
        rw [this]
        have h2ne : (2 : L) ≠ 0 := by
          have h2kl : (2 : Kl r) ≠ 0 := by norm_num
          rw [show (2 : L) = ι 2 from (map_ofNat ι 2).symm]
          exact fun h => h2kl ((RingHom.injective ι) (h.trans (map_zero _).symm))
        have hx₁L : ι x₁ ≠ 0 := fun h => hx₁ ((RingHom.injective ι) (h.trans (map_zero _).symm))
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2ne) hx₁L) hsL_ne
      exact (mul_eq_zero.mp h0).resolve_left hne
    obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁_zero
    have hp_uL : p = uL * q₂ := by rw [hq₁, hq₂, huL_fac]; ring
    have hp_in : AdjoinRoot.of (poly L r (ι (A : Kl r))) p ∈ I.map (CoordRing.map ι) := by
      rw [hp_uL, map_mul]
      refine Ideal.mul_mem_right _ _ ?_
      rw [hImap_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
    have hadd := (I.map (CoordRing.map ι)).add_mem hdiff hp_in
    rwa [sub_add_cancel] at hadd
  have hImap_prod : I.map (CoordRing.map ι) = P₁ * P₂ :=
    (le_antisymm hImap_le hle_Imap).trans
      (Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)).symm
  -- Apply `delta_map ι` + `delta_mul` + `delta_pointIdeal`!
  have hdelta_map : DescentAlg.map ι (delta (ℓ := r) (A := (A : Kl r)) I) =
      (sqrtA L (ι (A : Kl r)) - AdjoinRoot.of _ yξ) *
      (sqrtA L (ι (A : Kl r)) - AdjoinRoot.of _ yb) := by
    rw [← delta_map ι (cuspPairIdeal_ne_bot r A x₁ y₀ y₁), hImap_prod,
      delta_mul P₁ P₂,
      delta_pointIdeal xξ yξ hcurve hy_ne, delta_pointIdeal xb yb hcurve_b hyb_ne]
  -- Apply left inverse `π₁ : DescentAlg L (ι A) →+* L` sending `of z ↦ z` and `sqrtA ↦ sL`!
  let π₁ : DescentAlg L (ι (A : Kl r)) →+* L :=
    AdjoinRoot.lift (RingHom.id L) sL (by
      rw [← eval_map]
      simp [Polynomial.map_sub, Polynomial.map_pow, hsL_sq])
  have hπ₁_comp : π₁.comp (DescentAlg.map ι) = RingHom.id L := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun c => ?_) ?_
    · change π₁ (DescentAlg.map ι (AdjoinRoot.of _ c)) = AdjoinRoot.of _ c
      have hof : DescentAlg.map ι (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) c) =
          AdjoinRoot.of _ (ι c) := by simp [DescentAlg.map]
      rw [hof, AdjoinRoot.lift_of]; rfl
    · change π₁ (DescentAlg.map ι (sqrtA (Kl r) (A : Kl r))) = sL
      rw [DescentAlg.map_sqrtA, AdjoinRoot.lift_root]
  have hres := congrArg π₁ hdelta_map
  have hlhs : π₁ (DescentAlg.map ι (delta (ℓ := r) (A := (A : Kl r)) I)) =
      delta (ℓ := r) (A := (A : Kl r)) I := RingHom.congr_fun hπ₁_comp _
  rw [hlhs, map_mul, map_sub, map_sub] at hres
  have hπ₁_root : π₁ (sqrtA L (ι (A : Kl r))) = sL := AdjoinRoot.lift_root _
  have hπ₁_of : ∀ z : L, π₁ (AdjoinRoot.of _ z) = z := fun z => AdjoinRoot.lift_of _
  rw [hπ₁_root, hπ₁_of, hπ₁_of] at hres
  rw [hres]
  dsimp only [yξ, yb, sL, ι]
  calc (sqrtA (Kl r) (A : Kl r) - (AdjoinRoot.of _ y₀ + AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r))) *
        (sqrtA (Kl r) (A : Kl r) - (AdjoinRoot.of _ y₀ - AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r)))
      = (sqrtA (Kl r) (A : Kl r) - AdjoinRoot.of _ y₀) ^ 2 -
          AdjoinRoot.of _ y₁ ^ 2 * sqrtA (Kl r) (A : Kl r) ^ 2 := by ring
    _ = (sqrtA (Kl r) (A : Kl r) - AdjoinRoot.of _ y₀) ^ 2 -
          AdjoinRoot.of _ ((A : Kl r) * y₁ ^ 2) := by
            rw [sqrtA_sq, ← map_pow, ← map_mul, mul_comm (y₁ ^ 2)]

/-- **Case `δ = +1`:** linear independence of `cuspGenPos` modulo `lamO · JLs r A`. -/
theorem cuspGenPos_linIndep (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ' : ℤ_[r]ˣ)
    (hρ' : (ρ' : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r])) :
    let hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
    ∀ a : Fin ((r - 1) / 2) → ZMod r,
      (∑ i : Fin ((r - 1) / 2), (a i).val • cuspGenPos r (by omega) A hA0 hq ρ' i) ∈
        lamPowSub r A (ne_zero_of_legendre hA) 1 →
      a = 0 := by
  intro hA0 a hmem
  have h3 : 3 ≤ r := by omega
  have hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
  let g : ℕ := (r - 1) / 2
  have hg3 : 3 ≤ g := by omega
  have h2g : 2 * g = r - 1 := by obtain ⟨k, hk⟩ := (Fact.out : Odd r); omega
  obtain ⟨w_g, hw_g⟩ := gaussSumOR_eq_lamO_pow_g_mul_unit r h3
  set iq : ℤ_[r] := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  set iA : ℤ_[r] := padicInv r (A : ℤ_[r]) (by rwa [map_intCast])
  -- Define `sOL_pt i := (iq • cuspY t_i) * cuspInvSqrtOL t_i ∈ OL r A`!
  let sOL_pt : Fin g → OL r A := fun i =>
    (iq • cuspY r h3 A hA0 (cuspParamPos r A i)) * cuspInvSqrtOL r h3 A hA0 hq (cuspParamPos r A i)
  -- `y_i = AdjoinRoot.of (ρ' • gaussSumOR) * OL.s * sOL_pt i`.
  -- So `OL.re y_i = A * (ρ' • gaussSumOR) * OL.im (sOL_pt i)` and `OL.im y_i = (ρ' • gaussSumOR) * OL.re (sOL_pt i)`!
  have hy_re_im : ∀ i : Fin g,
      OL.re r A (cuspPtYPos r h3 A hA0 hq ρ' (cuspParamPos r A i)) =
        (A : OR r) * ((ρ' : ℤ_[r]) • gaussSumOR r) * OL.im r A (sOL_pt i) ∧
      OL.im r A (cuspPtYPos r h3 A hA0 hq ρ' (cuspParamPos r A i)) =
        ((ρ' : ℤ_[r]) • gaussSumOR r) * OL.re r A (sOL_pt i) := fun i => by
    let α := (ρ' : ℤ_[r]) • gaussSumOR r
    let reS := OL.re r A (sOL_pt i)
    let imS := OL.im r A (sOL_pt i)
    have hs_dec : sOL_pt i = AdjoinRoot.of _ reS + AdjoinRoot.of _ imS * OL.s r A :=
      quad_decomp (c := (A : OR r)) (sOL_pt i)
    have hprod : cuspPtYPos r h3 A hA0 hq ρ' (cuspParamPos r A i) =
        AdjoinRoot.of _ ((A : OR r) * α * imS) + AdjoinRoot.of _ (α * reS) * OL.s r A := by
      unfold cuspPtYPos
      change (AdjoinRoot.of _ α * OL.s r A) * sOL_pt i = _
      rw [hs_dec]
      have hss : OL.s r A * OL.s r A = AdjoinRoot.of _ (A : OR r) := by
        rw [← sq]; exact quad_root_sq (c := (A : OR r))
      calc AdjoinRoot.of _ α * OL.s r A * (AdjoinRoot.of _ reS + AdjoinRoot.of _ imS * OL.s r A)
          = AdjoinRoot.of _ α * AdjoinRoot.of _ imS * (OL.s r A * OL.s r A) +
              (AdjoinRoot.of _ α * AdjoinRoot.of _ reS) * OL.s r A := by ring
        _ = AdjoinRoot.of _ ((A : OR r) * α * imS) + AdjoinRoot.of _ (α * reS) * OL.s r A := by
              rw [hss, map_mul, map_mul, map_mul]; ring
    rw [hprod]
    constructor
    · change quadRe (A : OR r) _ = _
      rw [map_add, quadRe_of, OL.s, quadRe_of_mul_root', add_zero]
    · change quadIm (A : OR r) _ = _
      rw [map_add, quadIm_of, OL.s, quadIm_of_mul_root', zero_add]
  -- Define `y0DivLam i := lamO^(g - 1) * (A * (ρ' • w_g)) * OL.im (sOL_pt i)`!
  let y0DivLam : Fin g → OR r := fun i =>
    lamO r ^ (g - 1) * ((A : OR r) * ((ρ' : ℤ_[r]) • (w_g : OR r))) * OL.im r A (sOL_pt i)
  have hy0_eq : ∀ i : Fin g,
      OL.re r A (cuspPtYPos r h3 A hA0 hq ρ' (cuspParamPos r A i)) = lamO r * y0DivLam i := fun i => by
    rw [(hy_re_im i).1, hw_g]
    dsimp only [y0DivLam]
    rw [Algebra.smul_def, Algebra.smul_def]
    have hlg : lamO r ^ g = lamO r * lamO r ^ (g - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hlg]; ring
  let y1DivLam : Fin g → OR r := fun i =>
    lamO r ^ (g - 1) * ((ρ' : ℤ_[r]) • (w_g : OR r)) * OL.re r A (sOL_pt i)
  have hy1_eq : ∀ i : Fin g,
      OL.im r A (cuspPtYPos r h3 A hA0 hq ρ' (cuspParamPos r A i)) = lamO r * y1DivLam i := fun i => by
    rw [(hy_re_im i).2, hw_g]
    dsimp only [y1DivLam]
    rw [Algebra.smul_def, Algebra.smul_def]
    have hlg : lamO r ^ g = lamO r * lamO r ^ (g - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hlg]; ring
  -- Evaluate `dJLs (cuspGenPos i) = (4 * A⁻¹) • (incTruncR (modR (y0DivLam i)) * sBar)`!
  have hd_pos : ∀ i : Fin g,
      dJLs r h3 A hA (cuspGenPos r h3 A hA0 hq ρ' i) =
        ((4 : ZMod r) * (A : ZMod r)⁻¹) •
          (incTruncR r A (modR r h3 (y0DivLam i)) * algebraMap (UAbar r A) _ (sBar r A)) := by
    intro i
    let y := cuspPtYPos r h3 A hA0 hq ρ' (cuspParamPos r A i)
    let x₁ : Kl r := embOR r (lamO r ^ (i.1 + 1))
    let y₀ : Kl r := embOR r (OL.re r A y)
    let y₁ : Kl r := embOR r (OL.im r A y)
    have hx₁_ne : x₁ ≠ 0 := by
      dsimp only [x₁]; rw [map_pow]
      exact pow_ne_zero _ (fun h => lamO_ne_zero r h3 (embOR_injective r (h.trans (map_zero _).symm)))
    -- Check curve equation in `DescentAlg (Kl r) A`!
    have hcurve : (AdjoinRoot.of _ y₀ + AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r)) ^ 2 =
        (-(A : DescentAlg (Kl r) (A : Kl r)) +
          AdjoinRoot.of _ x₁ * sqrtA (Kl r) (A : Kl r)) ^ r + AdjoinRoot.of _ (A : Kl r) := by
      have hsq := cuspPtYPos_sq r h3 A hA0 hq ρ' hρ' (cuspParamPos r A i)
      have hemb := congrArg (embOL r A) hsq
      have hy_emb : embOL r A y = AdjoinRoot.of _ y₀ + AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r) := by
        conv_lhs => rw [quad_decomp (c := (A : OR r)) y]
        rw [map_add (embOL r A), map_mul (embOL r A), embOL_of, embOL_of,
          show embOL r A (AdjoinRoot.root _) = sqrtA (Kl r) (A : Kl r) from embOL_s r A]
        rfl
      have hx_emb : embOL r A (-(A : OL r A) + AdjoinRoot.of _ (lamO r) * cuspParamPos r A i) =
          -(A : DescentAlg (Kl r) (A : Kl r)) + AdjoinRoot.of _ x₁ * sqrtA (Kl r) (A : Kl r) := by
        have hmul_x : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) * cuspParamPos r A i =
            AdjoinRoot.of _ (lamO r ^ (i.1 + 1)) * OL.s r A := by
          dsimp only [cuspParamPos]
          rw [← mul_assoc, ← map_mul (AdjoinRoot.of _), ← pow_succ']
        rw [hmul_x, map_add (embOL r A), map_neg (embOL r A), map_intCast (embOL r A),
          map_mul (embOL r A), embOL_of, embOL_s]
      rw [map_pow (embOL r A), map_add (embOL r A), map_pow (embOL r A), map_intCast (embOL r A),
        hy_emb, hx_emb] at hemb
      rw [hemb]
      exact congrArg (_ + ·) (map_intCast (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])) A).symm
    -- Check `xξ, xb, yξ, yb` are all nonzero!
    have hmod_x_ne : ∀ (ε : ℤ), ε = 1 ∨ ε = -1 →
        (-(A : DescentAlg (Kl r) (A : Kl r)) +
          (ε : DescentAlg (Kl r) (A : Kl r)) * (AdjoinRoot.of _ x₁ * sqrtA (Kl r) (A : Kl r))) ≠ 0 := by
      intro ε hε h0
      have hre := congrArg (quadRe (c := (A : Kl r))) h0
      let ofK := AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])
      have hA_l : -(A : DescentAlg (Kl r) (A : Kl r)) = ofK (-(A : Kl r)) := by
        rw [map_neg ofK, map_intCast ofK]
      have hε_l : (ε : DescentAlg (Kl r) (A : Kl r)) * (ofK x₁ * sqrtA (Kl r) (A : Kl r)) =
          ofK ((ε : Kl r) * x₁) * sqrtA (Kl r) (A : Kl r) := by
        rw [map_mul ofK, map_intCast ofK, mul_assoc]
      rw [hA_l, hε_l, map_add, quadRe_of, quadRe_of_mul_root', add_zero, map_zero] at hre
      exact (Int.cast_ne_zero.mpr hA_ne) (neg_eq_zero.mp hre)
    have hx_ne := hmod_x_ne 1 (Or.inl rfl)
    simp only [Int.cast_one, one_mul] at hx_ne
    have hxb_ne := hmod_x_ne (-1) (Or.inr rfl)
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at hxb_ne
    have hy_ne : (AdjoinRoot.of _ y₀ + AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r)) ≠ 0 := by
      intro h0
      have hy0_ol : y = 0 := by
        apply embOL_injective r A
        rw [map_zero]
        conv_lhs => rw [quad_decomp (c := (A : OR r)) y]
        rw [map_add (embOL r A), map_mul (embOL r A), embOL_of, embOL_of,
          show embOL r A (AdjoinRoot.root _) = sqrtA (Kl r) (A : Kl r) from embOL_s r A]
        exact h0
      have hsq := cuspPtYPos_sq r h3 A hA0 hq ρ' hρ' (cuspParamPos r A i)
      rw [show cuspPtYPos r h3 A hA0 hq ρ' (cuspParamPos r A i) = y from rfl, hy0_ol,
        zero_pow two_ne_zero] at hsq
      have hmul := neg_r_A_mul_cuspY r h3 A hA0 (cuspParamPos r A i)
      rw [← hsq] at hmul
      -- `r * A * cuspY = 0` in `OL r A`; apply `embOL` and `quadRe`!
      have hY0 : cuspY r h3 A hA0 (cuspParamPos r A i) = 0 := by
        have he := congrArg (embOL r A) hmul.symm
        rw [map_mul (embOL r A), map_mul (embOL r A), map_neg (embOL r A),
          map_natCast (embOL r A), map_intCast (embOL r A), map_zero (embOL r A)] at he
        have hunit : IsUnit (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (-(r : Kl r) * (A : Kl r))) :=
          (IsUnit.mk0 _ (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hr.out.ne_zero))
            (Int.cast_ne_zero.mpr hA_ne))).map _
        let ofK := AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])
        have he2 : ofK (-(r : Kl r) * (A : Kl r)) *
            embOL r A (cuspY r h3 A hA0 (cuspParamPos r A i)) = 0 := by
          rw [map_mul ofK, map_neg ofK, map_natCast ofK, map_intCast ofK]
          exact he.symm
        exact embOL_injective r A ((hunit.mul_right_eq_zero.mp he2).trans (map_zero _).symm)
      have hmod := congrArg (fun z => coeffPi r 0 (modRL r h3 A z)) hY0
      rw [map_zero, map_zero] at hmod
      have hYm := modRL_cuspY r h3 A hA0 (cuspParamPos r A i)
      dsimp only at hYm
      rw [hYm] at hmod
      have hξ0 : coeffPi r 0 (modRL r h3 A (AdjoinRoot.of _ (lamO r) * cuspParamPos r A i)) = 0 := by
        rw [map_mul (modRL r h3 A), modRL_ofOR, modR_lamO r h3, map_neg (incTruncR r A),
          map_mul (incTruncR r A), incTruncR_piT,
          show -(piT r (UAbar r A) * incTruncR r A (psiTrunc r)) * modRL r h3 A (cuspParamPos r A i) =
            -(incTruncR r A (psiTrunc r) * modRL r h3 A (cuspParamPos r A i)) * piT r (UAbar r A) ^ 1 by ring,
          coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega)]
      have hη0 : coeffPi r 0 (logTrunc r ((-((A : ZMod r)⁻¹)) •
          modRL r h3 A (AdjoinRoot.of _ (lamO r) * cuspParamPos r A i))) = 0 :=
        (coeffPi_logTrunc_order r h3 le_rfl (by omega)
          (fun j hj => by rw [show j = 0 by omega, LinearMap.map_smul_of_tower, hξ0, smul_zero])).1 0 (by omega)
      have hpi0 : coeffPi r 0 (algebraMap (UAbar r A) _
          ((coeffPi r 1 (logTrunc r ((-((A : ZMod r)⁻¹)) •
            modRL r h3 A (AdjoinRoot.of _ (lamO r) * cuspParamPos r A i)))) ^ r) *
          piT r (UAbar r A)) = 0 := by
        rw [show _ * piT r (UAbar r A) = _ * piT r (UAbar r A) ^ 1 by rw [pow_one],
          coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega)]
      rw [map_sub, map_add, hη0, hpi0, add_zero, sub_zero,
        show algebraMap (ZMod r) (TruncR r (UAbar r A)) (fermatQuotient r A : ZMod r) =
          algebraMap (UAbar r A) (TruncR r (UAbar r A))
            (algebraMap (ZMod r) (UAbar r A) (fermatQuotient r A : ZMod r)) from rfl,
        coeffPi, coeffN_of (r - 1) (by omega), ite_eq_left rfl] at hmod
      have hre := congrArg (UAbar.re r A) hmod
      rw [UAbar.re, show algebraMap (ZMod r) (UAbar r A) (fermatQuotient r A : ZMod r) =
        AdjoinRoot.of _ (fermatQuotient r A : ZMod r) from rfl, quadRe_of, map_zero] at hre
      exact hq hre
    have hyb_ne : (AdjoinRoot.of _ y₀ - AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r)) ≠ 0 := by
      intro h0
      apply hy_ne
      have := congrArg (conjL r A) h0
      simp only [map_sub, map_mul, conjL_of, conjL_sqrtA, map_zero, mul_neg, sub_neg_eq_add] at this
      exact this
    -- Check `cuspPairIdeal` is prime to `(x)`: constant term of `(X + A)^2 - A x₁^2` is `A(A - x₁^2) ≠ 0`!
    have hprimeX : cuspPairIdeal r A x₁ y₀ y₁ ⊔ Ideal.span {CoordRing.x (Kl r) r (A : Kl r)} = ⊤ := by
      have hu_mem : AdjoinRoot.of (poly (Kl r) r (A : Kl r))
          ((X + C (A : Kl r)) ^ 2 - C ((A : Kl r) * x₁ ^ 2)) ∈
          cuspPairIdeal r A x₁ y₀ y₁ ⊔ Ideal.span {CoordRing.x (Kl r) r (A : Kl r)} :=
        Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
      have hx_mem : CoordRing.x (Kl r) r (A : Kl r) ∈
          cuspPairIdeal r A x₁ y₀ y₁ ⊔ Ideal.span {CoordRing.x (Kl r) r (A : Kl r)} :=
        Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      have hc_mem : AdjoinRoot.of (poly (Kl r) r (A : Kl r))
          (C ((A : Kl r) ^ 2 - (A : Kl r) * x₁ ^ 2)) ∈
          cuspPairIdeal r A x₁ y₀ y₁ ⊔ Ideal.span {CoordRing.x (Kl r) r (A : Kl r)} := by
        have heq : AdjoinRoot.of (poly (Kl r) r (A : Kl r))
              (C ((A : Kl r) ^ 2 - (A : Kl r) * x₁ ^ 2)) =
            AdjoinRoot.of (poly (Kl r) r (A : Kl r))
              ((X + C (A : Kl r)) ^ 2 - C ((A : Kl r) * x₁ ^ 2)) -
            AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (X + C (2 * (A : Kl r))) *
              CoordRing.x (Kl r) r (A : Kl r) := by
          rw [CoordRing.x, ← map_mul, ← map_sub]
          congr 1; simp only [C_sub, C_pow, C_mul, C_ofNat]; ring
        rw [heq]; exact Ideal.sub_mem _ hu_mem (Ideal.mul_mem_left _ _ hx_mem)
      have hc_ne : (A : Kl r) ^ 2 - (A : Kl r) * x₁ ^ 2 ≠ 0 := by
        intro h0
        have hor : (A : OR r) ^ 2 - (A : OR r) * (lamO r ^ (i.1 + 1)) ^ 2 = 0 := by
          apply embOR_injective r
          rw [map_sub, map_pow, map_mul, map_pow, map_intCast, map_zero]
          exact h0
        have hm := congrArg (fun z => coeffPi r 0 (modR r h3 z)) hor
        rw [map_zero, map_zero] at hm
        have hlam0 : coeffPi r 0 (modR r h3 ((A : OR r) * (lamO r ^ (i.1 + 1)) ^ 2)) = 0 := by
          rw [← pow_mul, map_mul, map_pow, modR_lamO r h3, neg_pow, mul_pow,
            show modR r h3 (A : OR r) *
                ((-1 : TruncR r (ZMod r)) ^ ((i.1 + 1) * 2) *
                  (piT r (ZMod r) ^ ((i.1 + 1) * 2) * psiTrunc r ^ ((i.1 + 1) * 2))) =
              (modR r h3 (A : OR r) * (-1 : TruncR r (ZMod r)) ^ ((i.1 + 1) * 2) *
                psiTrunc r ^ ((i.1 + 1) * 2)) * piT r (ZMod r) ^ ((i.1 + 1) * 2) by ring,
            coeffPi, piT, coeffN_mul_piN_pow_of_lt _ ((i.1 + 1) * 2) 0 (by omega),
            ite_eq_left (by omega)]
        rw [map_sub, map_sub, hlam0, sub_zero, map_pow,
          show modR r h3 (A : OR r) = algebraMap (ZMod r) _ (A : ZMod r) by
            rw [← map_intCast (AdjoinRoot.of (cyclotomic r ℤ_[r])) A, modR_of, map_intCast],
          ← map_pow, coeffPi, coeffN_of (r - 1) (by omega), ite_eq_left rfl] at hm
        exact hA0 (sq_eq_zero_iff.mp hm)
      exact Ideal.eq_top_of_isUnit_mem _ hc_mem ((isUnit_C.mpr (IsUnit.mk0 _ hc_ne)).map _)
    set I_sub : nonZeroDivisors (Ideal (CoordRing (Kl r) r (A : Kl r))) :=
      ⟨cuspPairIdeal r A x₁ y₀ y₁,
        mem_nonZeroDivisors_iff_ne_zero.mpr (cuspPairIdeal_ne_bot r A x₁ y₀ y₁)⟩
    have hgen : cuspGenPos r h3 A hA0 hq ρ' i =
        Compl.of r _ (Additive.ofMul (ClassGroup.mk0 I_sub)) := rfl
    have hdesc : J.descent (Additive.ofMul (ClassGroup.mk0 I_sub) : J (Kl r) r (A : Kl r)) =
        deltaClass (I_sub : Ideal (CoordRing (Kl r) r (A : Kl r))) hprimeX :=
      J.descent_mk0 I_sub hprimeX
    rw [hgen, dJLs_of, hdesc]
    unfold deltaClass
    rw [dTarget_unitClass]
    -- Use `delta_cuspPairIdeal` + `dUnits_eq_F0_sub_of_ratio` with `sgn = 1`!
    let uOR : OR r := iA • (lamO r * y0DivLam i ^ 2 - (A : OR r) * (lamO r * y1DivLam i ^ 2))
    let wOL : OL r A := AdjoinRoot.of _ ((2 : ℤ_[r]) • (iA • y0DivLam i)) * OL.s r A
    let t₁ : OL r A := AdjoinRoot.of _ uOR + wOL
    let t₂ : OL r A := AdjoinRoot.of _ uOR - wOL
    have hdelta_val := delta_cuspPairIdeal r h3 A hA hx₁_ne hx_ne hy_ne hxb_ne hyb_ne hcurve
    have hiA_kl : (iA : ℚ_[r]) = (A : ℚ_[r])⁻¹ := by
      have h1 : (A : ℤ_[r]) * iA = 1 := mul_padicInv r (A : ℤ_[r]) (by rwa [map_intCast])
      have h2 := congrArg ((↑) : ℤ_[r] → ℚ_[r]) h1
      rw [PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_one] at h2
      exact eq_inv_of_mul_eq_one_right h2
    have hdelta_eq : delta (ℓ := r) (A := (A : Kl r)) (cuspPairIdeal r A x₁ y₀ y₁) =
        AdjoinRoot.of _ (A : Kl r) * embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₂) := by
      rw [hdelta_val]
      have hl_u : embOR r (lamO r * uOR) = (A : Kl r)⁻¹ * (y₀ ^ 2 - (A : Kl r) * y₁ ^ 2) := by
        dsimp only [uOR, y₀, y₁]
        rw [hy0_eq i, hy1_eq i, Algebra.smul_def,
          show lamO r * (algebraMap ℤ_[r] (OR r) iA *
              (lamO r * y0DivLam i ^ 2 - (A : OR r) * (lamO r * y1DivLam i ^ 2))) =
            algebraMap ℤ_[r] (OR r) iA *
              ((lamO r * y0DivLam i) ^ 2 - (A : OR r) * (lamO r * y1DivLam i) ^ 2) by ring,
          map_mul (embOR r),
          show embOR r (algebraMap ℤ_[r] (OR r) iA) = algebraMap ℚ_[r] (Kl r) (iA : ℚ_[r]) from
            embOR_of r iA,
          hiA_kl, map_inv₀ (algebraMap ℚ_[r] (Kl r)), map_intCast (algebraMap ℚ_[r] (Kl r)),
          map_sub (embOR r), map_pow (embOR r),
          show embOR r ((A : OR r) * (lamO r * y1DivLam i) ^ 2) =
            (A : Kl r) * embOR r (lamO r * y1DivLam i) ^ 2 by
            rw [map_mul (embOR r), map_intCast (embOR r), map_pow (embOR r)]]
      have hl_w : embOL r A (AdjoinRoot.of _ (lamO r) * wOL) =
          AdjoinRoot.of _ (2 * (A : Kl r)⁻¹ * y₀) * sqrtA (Kl r) (A : Kl r) := by
        dsimp only [wOL, y₀]
        have hprod : lamO r * ((2 : ℤ_[r]) • (iA • y0DivLam i)) =
            algebraMap ℤ_[r] (OR r) 2 * algebraMap ℤ_[r] (OR r) iA * OL.re r A y := by
          rw [hy0_eq i, Algebra.smul_def, Algebra.smul_def]; ring
        rw [← mul_assoc, ← map_mul (AdjoinRoot.of _), hprod, map_mul (embOL r A), embOL_of, embOL_s,
          map_mul (embOR r), map_mul (embOR r),
          show embOR r (algebraMap ℤ_[r] (OR r) 2) = algebraMap ℚ_[r] (Kl r) ((2 : ℤ_[r]) : ℚ_[r]) from
            embOR_of r 2,
          show embOR r (algebraMap ℤ_[r] (OR r) iA) = algebraMap ℚ_[r] (Kl r) (iA : ℚ_[r]) from
            embOR_of r iA,
          hiA_kl, map_inv₀ (algebraMap ℚ_[r] (Kl r)), map_intCast (algebraMap ℚ_[r] (Kl r)),
          show ((2 : ℤ_[r]) : ℚ_[r]) = 2 from map_ofNat (algebraMap ℤ_[r] ℚ_[r]) 2,
          show algebraMap ℚ_[r] (Kl r) 2 = 2 from map_ofNat _ 2]
      dsimp only [t₂]
      rw [mul_sub, map_add (embOL r A), map_sub (embOL r A), map_one (embOL r A),
        ← map_mul (AdjoinRoot.of _), embOL_of, hl_u, hl_w]
      let ofK := AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])
      have hsqA : sqrtA (Kl r) (A : Kl r) ^ 2 = ofK (A : Kl r) := sqrtA_sq _ _
      have hA_cancel : ∀ z : Kl r, ofK (A : Kl r) * ofK ((A : Kl r)⁻¹ * z) = ofK z := fun z => by
        rw [← map_mul ofK, ← mul_assoc, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hA_ne), one_mul]
      have hA_cancel2 : ofK (A : Kl r) * ofK (2 * (A : Kl r)⁻¹ * y₀) = ofK (2 * y₀) := by
        rw [← map_mul ofK, show (A : Kl r) * (2 * (A : Kl r)⁻¹ * y₀) =
          ((A : Kl r) * (A : Kl r)⁻¹) * (2 * y₀) by ring,
          mul_inv_cancel₀ (Int.cast_ne_zero.mpr hA_ne), one_mul]
      calc (sqrtA (Kl r) (A : Kl r) - ofK y₀) ^ 2 - ofK ((A : Kl r) * y₁ ^ 2)
          = sqrtA (Kl r) (A : Kl r) ^ 2 - ofK (2 * y₀) * sqrtA (Kl r) (A : Kl r) +
              (ofK y₀ ^ 2 - ofK ((A : Kl r) * y₁ ^ 2)) := by
                rw [show ofK (2 * y₀) = 2 * ofK y₀ by rw [map_mul ofK, map_ofNat ofK]]; ring
        _ = ofK (A : Kl r) + ofK (y₀ ^ 2 - (A : Kl r) * y₁ ^ 2) -
              ofK (2 * y₀) * sqrtA (Kl r) (A : Kl r) := by
                rw [hsqA, show ofK (y₀ ^ 2 - (A : Kl r) * y₁ ^ 2) =
                  ofK y₀ ^ 2 - ofK ((A : Kl r) * y₁ ^ 2) by rw [map_sub ofK, map_pow ofK]]; ring
        _ = ofK (A : Kl r) *
              (1 + (ofK ((A : Kl r)⁻¹ * (y₀ ^ 2 - (A : Kl r) * y₁ ^ 2)) -
                ofK (2 * (A : Kl r)⁻¹ * y₀) * sqrtA (Kl r) (A : Kl r))) := by
              rw [mul_add, mul_one, mul_sub, hA_cancel, ← mul_assoc, hA_cancel2]; ring
    have hconj_delta : conjL r A (delta (ℓ := r) (A := (A : Kl r)) (cuspPairIdeal r A x₁ y₀ y₁)) =
        AdjoinRoot.of _ (A : Kl r) * embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₁) := by
      rw [hdelta_eq, map_mul, conjL_of, ← embOL_conjOL]
      congr 1; congr 1
      dsimp only [t₁, t₂, wOL]
      rw [map_add, map_one, map_mul, conjOL_of, map_sub, conjOL_of, map_mul, conjOL_of, conjOL_s,
        mul_neg, sub_neg_eq_add]
    have hrel : conjL r A ((isUnit_delta (ℓ := r) (A := (A : Kl r)) hprimeX).unit :
            DescentAlg (Kl r) (A : Kl r)) *
          embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₂) =
        (1 : DescentAlg (Kl r) (A : Kl r)) *
          ((isUnit_delta (ℓ := r) (A := (A : Kl r)) hprimeX).unit : DescentAlg (Kl r) (A : Kl r)) *
          embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₁) := by
      change conjL r A (delta (cuspPairIdeal r A x₁ y₀ y₁)) *
          embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₂) =
        1 * delta (cuspPairIdeal r A x₁ y₀ y₁) * embOL r A (1 + AdjoinRoot.of _ (lamO r) * t₁)
      rw [hconj_delta, hdelta_eq, one_mul]; ring
    rw [dUnits_eq_F0_sub_of_ratio r h3 A hA _ t₁ t₂ 1 (Or.inl rfl) hrel]
    -- Apply `F0_sub_eq_two_mul` with `u = modRL (of uOR)` (`piT^(r-2)`) and `w = modRL wOL` (`piT^(g-1)`)!
    have hu_dvd : ∃ u₀, modRL r h3 A (AdjoinRoot.of _ uOR) = piT r (UAbar r A) ^ (r - 2) * u₀ := by
      have hdvd_or : lamO r ^ (r - 2) ∣ uOR := by
        dsimp only [uOR, y0DivLam, y1DivLam]
        have hpow : lamO r ^ (r - 2) = lamO r * (lamO r ^ (g - 1)) ^ 2 := by
          rw [← pow_mul, ← pow_succ']; congr 1; omega
        rw [hpow, Algebra.smul_def]
        refine ⟨algebraMap ℤ_[r] (OR r) iA *
          ((((A : OR r) * ((ρ' : ℤ_[r]) • (w_g : OR r))) * OL.im r A (sOL_pt i)) ^ 2 -
           (A : OR r) * ((((ρ' : ℤ_[r]) • (w_g : OR r)) * OL.re r A (sOL_pt i)) ^ 2)), by ring⟩
      obtain ⟨c, hc⟩ := hdvd_or
      rw [hc, modRL_ofOR, map_mul, map_pow, modR_lamO r h3, neg_pow, mul_pow,
        map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_one, incTruncR_piT]
      exact ⟨(-1 : TruncR r (UAbar r A)) ^ (r - 2) * incTruncR r A (psiTrunc r) ^ (r - 2) *
        incTruncR r A (modR r h3 c), by ring⟩
    have hw_dvd : ∃ w₀, modRL r h3 A wOL = piT r (UAbar r A) ^ (g - 1) * w₀ := by
      have hdvd_or : lamO r ^ (g - 1) ∣ (2 : ℤ_[r]) • (iA • y0DivLam i) := by
        dsimp only [y0DivLam]
        rw [Algebra.smul_def, Algebra.smul_def]
        exact ⟨algebraMap ℤ_[r] (OR r) 2 * algebraMap ℤ_[r] (OR r) iA *
          (((A : OR r) * ((ρ' : ℤ_[r]) • (w_g : OR r))) * OL.im r A (sOL_pt i)), by ring⟩
      obtain ⟨c, hc⟩ := hdvd_or
      dsimp only [wOL]
      rw [map_mul, modRL_ofOR, hc, map_mul, map_pow, modR_lamO r h3, neg_pow, mul_pow,
        map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_one, incTruncR_piT]
      exact ⟨(-1 : TruncR r (UAbar r A)) ^ (g - 1) * incTruncR r A (psiTrunc r) ^ (g - 1) *
        incTruncR r A (modR r h3 c) * modRL r h3 A (OL.s r A), by ring⟩
    dsimp only [t₁, t₂]
    rw [map_add, map_sub, F0_sub_eq_two_mul r h7 A hu_dvd hw_dvd]
    dsimp only [wOL]
    rw [map_mul (modRL r h3 A), modRL_ofOR, modRL_s, Algebra.smul_def, Algebra.smul_def,
      map_mul (modR r h3), map_mul (modR r h3),
      show modR r h3 (algebraMap ℤ_[r] (OR r) 2) = algebraMap (ZMod r) _ (PadicInt.toZMod (2 : ℤ_[r])) from
        modR_of r h3 2,
      show modR r h3 (algebraMap ℤ_[r] (OR r) iA) = algebraMap (ZMod r) _ (PadicInt.toZMod iA) from
        modR_of r h3 iA,
      show PadicInt.toZMod (2 : ℤ_[r]) = (2 : ZMod r) from map_ofNat PadicInt.toZMod 2,
      show PadicInt.toZMod iA = (A : ZMod r)⁻¹ by dsimp only [iA]; rw [toZMod_padicInv, map_intCast],
      map_mul (incTruncR r A), map_mul (incTruncR r A), incTruncR_of, incTruncR_of,
      Algebra.smul_def, map_mul (algebraMap (ZMod r) (TruncR r (UAbar r A))),
      map_ofNat (algebraMap (ZMod r) (TruncR r (UAbar r A)))]
    have h4 : (2 : TruncR r (UAbar r A)) * algebraMap (ZMod r) _ (2 : ZMod r) =
        algebraMap (ZMod r) _ (4 : ZMod r) := by
      rw [show (4 : ZMod r) = 2 * 2 by norm_num, map_mul, map_ofNat]
    calc 2 * (algebraMap (ZMod r) _ (2 : ZMod r) *
            (algebraMap (ZMod r) _ (A : ZMod r)⁻¹ * incTruncR r A (modR r h3 (y0DivLam i))) *
            algebraMap (UAbar r A) _ (sBar r A))
        = (2 * algebraMap (ZMod r) _ (2 : ZMod r)) * algebraMap (ZMod r) _ (A : ZMod r)⁻¹ *
            (incTruncR r A (modR r h3 (y0DivLam i)) * algebraMap (UAbar r A) _ (sBar r A)) := by ring
      _ = (algebraMap (ZMod r) _ (4 : ZMod r) * algebraMap (ZMod r) _ (A : ZMod r)⁻¹) *
            (incTruncR r A (modR r h3 (y0DivLam i)) * algebraMap (UAbar r A) _ (sBar r A)) := by
              rw [h4]
      _ = (4 : TruncR r (UAbar r A)) * algebraMap (ZMod r) _ (A : ZMod r)⁻¹ *
            (incTruncR r A (modR r h3 (y0DivLam i)) * algebraMap (UAbar r A) _ (sBar r A)) := by
              rw [map_ofNat]
  -- Now prove `modR (OL.im (sOL_pt i))` has exact lowest `piT`-order `i.1 + 1` for EVERY `i : Fin g`!
  have him_ord : ∀ i : Fin g,
      (∀ d < i.1 + 1, coeffPi r d (modR r h3 (OL.im r A (sOL_pt i))) = 0) ∧
      coeffPi r (i.1 + 1) (modR r h3 (OL.im r A (sOL_pt i))) ≠ 0 := by
    intro i
    have hiq_mod : PadicInt.toZMod iq = (fermatQuotient r A : ZMod r)⁻¹ := by
      dsimp only [iq]; rw [toZMod_padicInv, map_intCast]
    set a_i := modR r h3 (OL.re r A (sOL_pt i))
    set b_i := modR r h3 (OL.im r A (sOL_pt i))
    have hS_dec : modRL r h3 A (sOL_pt i) =
        incTruncR r A a_i + incTruncR r A b_i * algebraMap (UAbar r A) _ (sBar r A) := by
      conv_lhs => rw [quad_decomp (c := (A : OR r)) (sOL_pt i)]
      rw [map_add (modRL r h3 A), map_mul (modRL r h3 A), modRL_ofOR, modRL_ofOR,
        show modRL r h3 A (AdjoinRoot.root _) =
          algebraMap (UAbar r A) _ (sBar r A) from modRL_s r h3 A]
      rfl
    have hS_sq : modRL r h3 A (sOL_pt i) ^ 2 = modRL r h3 A (iq • cuspY r h3 A hA0 (cuspParamPos r A i)) := by
      dsimp only [sOL_pt]
      rw [← map_pow]
      have hw := cuspInvSqrtOL_sq_mul r h3 A hA0 hq (cuspParamPos r A i)
      have h1 : ((iq • cuspY r h3 A hA0 (cuspParamPos r A i)) *
            cuspInvSqrtOL r h3 A hA0 hq (cuspParamPos r A i)) ^ 2 =
          iq • cuspY r h3 A hA0 (cuspParamPos r A i) := by
        calc _ = (iq • cuspY r h3 A hA0 (cuspParamPos r A i)) *
              (cuspInvSqrtOL r h3 A hA0 hq (cuspParamPos r A i) ^ 2 *
                (iq • cuspY r h3 A hA0 (cuspParamPos r A i))) := by ring
          _ = iq • cuspY r h3 A hA0 (cuspParamPos r A i) := by rw [hw, mul_one]
      rw [h1]
    -- Compute `modRL (iq • cuspY (lamO^i * s)) = 1 + q⁻¹ • (η - (coeffPi 1 η)^r * piT)`!
    set ξ_bar := modRL r h3 A (AdjoinRoot.of _ (lamO r) * cuspParamPos r A i)
    set η := logTrunc r ((-((A : ZMod r)⁻¹)) • ξ_bar)
    have hY_mod : modRL r h3 A (iq • cuspY r h3 A hA0 (cuspParamPos r A i)) =
        1 + ((fermatQuotient r A : ZMod r)⁻¹) •
          (η - algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A)) := by
      have hY := modRL_cuspY r h3 A hA0 (cuspParamPos r A i)
      dsimp only at hY
      rw [Algebra.smul_def, map_mul,
        show modRL r h3 A (algebraMap ℤ_[r] (OL r A) iq) =
          algebraMap (ZMod r) (TruncR r (UAbar r A)) (fermatQuotient r A : ZMod r)⁻¹ by
          change modRL r h3 A (AdjoinRoot.of _ (AdjoinRoot.of _ iq)) = _
          rw [modRL_ofOR, modR_of, hiq_mod, incTruncR_of],
        hY, show algebraMap (ZMod r) (TruncR r (UAbar r A)) (fermatQuotient r A : ZMod r) + η -
          algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A) =
          algebraMap (ZMod r) (TruncR r (UAbar r A)) (fermatQuotient r A : ZMod r) +
          (η - algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A)) by ring,
        mul_add, ← map_mul, inv_mul_cancel₀ hq, map_one, Algebra.smul_def]
    -- Extract the `sBar`-component of `hS_sq`: `2 * a_i * b_i` has coefficients `q⁻¹ * UAbar.im (coeffPi d (η - ...))`!
    have him_eq : ∀ d < r - 1,
        coeffPi r d ((2 : ZMod r) • (a_i * b_i)) =
          (fermatQuotient r A : ZMod r)⁻¹ *
            UAbar.im r A (coeffPi r d (η - algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A))) := by
      intro d hd
      have hsq_exp : modRL r h3 A (sOL_pt i) ^ 2 =
          incTruncR r A (a_i ^ 2 + (A : ZMod r) • b_i ^ 2) +
          incTruncR r A ((2 : ZMod r) • (a_i * b_i)) * algebraMap (UAbar r A) _ (sBar r A) := by
        rw [hS_dec, add_sq, mul_pow, ← map_pow (algebraMap (UAbar r A) _),
          show sBar r A ^ 2 = algebraMap (ZMod r) (UAbar r A) (A : ZMod r) from quad_root_sq (c := (A : ZMod r)),
          map_add, map_pow, Algebra.smul_def, map_mul, incTruncR_of, map_pow,
          Algebra.smul_def, map_mul, incTruncR_of, map_mul, map_ofNat]
        change incTruncR r A a_i ^ 2 +
            2 * incTruncR r A a_i * (incTruncR r A b_i * algebraMap (UAbar r A) _ (sBar r A)) +
            incTruncR r A b_i ^ 2 * algebraMap (ZMod r) (TruncR r (UAbar r A)) (A : ZMod r) =
          incTruncR r A a_i ^ 2 + algebraMap (ZMod r) _ (A : ZMod r) * incTruncR r A b_i ^ 2 +
            2 * (incTruncR r A a_i * incTruncR r A b_i) * algebraMap (UAbar r A) _ (sBar r A)
        ring
      have hcd := congrArg (fun z => UAbar.im r A (coeffPi r d z)) (hsq_exp.symm.trans (hS_sq.trans hY_mod))
      -- LHS = `coeffPi r d (2 • (a_i * b_i))`!
      have hlhs : UAbar.im r A (coeffPi r d (incTruncR r A (a_i ^ 2 + (A : ZMod r) • b_i ^ 2) +
          incTruncR r A ((2 : ZMod r) • (a_i * b_i)) * algebraMap (UAbar r A) _ (sBar r A))) =
          coeffPi r d ((2 : ZMod r) • (a_i * b_i)) := by
        rw [map_add, map_add, coeffPi_incTruncR r A hd,
          mul_comm (incTruncR r A _), ← Algebra.smul_def, LinearMap.map_smul,
          coeffPi_incTruncR r A hd, smul_eq_mul, mul_comm (sBar r A), UAbar.im, sBar,
          show algebraMap (ZMod r) (UAbar r A) _ = AdjoinRoot.of _ _ from rfl,
          show algebraMap (ZMod r) (UAbar r A) _ = AdjoinRoot.of _ _ from rfl,
          quadIm_of, quadIm_of_mul_root', zero_add]
      -- RHS = `q⁻¹ * UAbar.im (coeffPi r d (η - ...))`!
      have hrhs : UAbar.im r A (coeffPi r d (1 + ((fermatQuotient r A : ZMod r)⁻¹) •
          (η - algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A)))) =
          (fermatQuotient r A : ZMod r)⁻¹ *
            UAbar.im r A (coeffPi r d (η - algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A))) := by
        rw [map_add, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul, smul_eq_mul,
          coeffPi, coeffN_one (r - 1) hd]
        have h1_im : UAbar.im r A (if d = 0 then (1 : UAbar r A) else 0) = 0 := by
          split_ifs
          · rw [show (1 : UAbar r A) = AdjoinRoot.of _ 1 from (map_one _).symm, UAbar.im, quadIm_of]
          · exact map_zero _
        rw [h1_im, zero_add]
      rw [hlhs, hrhs] at hcd
      exact hcd
    -- Check `2 • a_i` is a unit in `TruncR r (ZMod r)` (its `coeffPi 0` is `2 ≠ 0`)!
    have h2a_unit : IsUnit ((2 : ZMod r) • a_i) := by
      have ha0 : coeffPi r 0 a_i = 1 := by
        have hinv0 : coeffPi r 0 (modRL r h3 A (cuspInvSqrtOL r h3 A hA0 hq (cuspParamPos r A i))) = 1 := by
          obtain ⟨_, ⟨z, hz⟩⟩ := invSqrtOL_spec r h3 A (iq • cuspYRem r h3 A hA0 (cuspParamPos r A i))
          have h1 := congrArg (fun w => coeffPi r 0 (modRL r h3 A w)) hz
          rw [map_add, map_one, map_mul, modRL_ofOR, modR_lamO r h3, map_neg, map_mul,
            incTruncR_piT, map_add, coeffPi, coeffN_one (r - 1) (by omega), ite_eq_left rfl,
            show -(piT r (UAbar r A) * incTruncR r A (psiTrunc r)) * modRL r h3 A z =
              -(incTruncR r A (psiTrunc r) * modRL r h3 A z) * piT r (UAbar r A) ^ 1 by ring,
            piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega), add_zero] at h1
          exact h1
        have hξ0 : coeffPi r 0 ξ_bar = 0 := by
          dsimp only [ξ_bar]
          rw [map_mul (modRL r h3 A), modRL_ofOR, modR_lamO r h3, map_neg (incTruncR r A),
            map_mul (incTruncR r A), incTruncR_piT,
            show -(piT r (UAbar r A) * incTruncR r A (psiTrunc r)) * modRL r h3 A (cuspParamPos r A i) =
              -(incTruncR r A (psiTrunc r) * modRL r h3 A (cuspParamPos r A i)) * piT r (UAbar r A) ^ 1 by ring,
            coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega)]
        have hη0 : coeffPi r 0 η = 0 :=
          (coeffPi_logTrunc_order r h3 (f := (-((A : ZMod r)⁻¹)) • ξ_bar) le_rfl (by omega)
            (fun j hj => by rw [show j = 0 by omega, LinearMap.map_smul_of_tower, hξ0, smul_zero])).1
            0 (by omega)
        have hpi0 : coeffPi r 0 (algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A)) = 0 := by
          rw [show _ * piT r (UAbar r A) = _ * piT r (UAbar r A) ^ 1 by rw [pow_one],
            coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega)]
        have hS0 : coeffPi r 0 (modRL r h3 A (sOL_pt i)) = 1 := by
          dsimp only [sOL_pt]
          rw [map_mul (modRL r h3 A), coeffPi, coeffN_zero_mul (r - 1) (by omega), hY_mod, map_add,
            coeffN_one (r - 1) (by omega), ite_eq_left rfl, LinearMap.map_smul_of_tower, map_sub,
            show coeffN (r - 1) 0 η = coeffPi r 0 η from rfl, hη0,
            show coeffN (r - 1) 0 (algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A)) =
              coeffPi r 0 (algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A)) from rfl,
            hpi0, sub_zero, smul_zero, add_zero, one_mul,
            show coeffN (r - 1) 0 (modRL r h3 A (cuspInvSqrtOL r h3 A hA0 hq (cuspParamPos r A i))) =
              coeffPi r 0 (modRL r h3 A (cuspInvSqrtOL r h3 A hA0 hq (cuspParamPos r A i))) from rfl,
            hinv0]
        rw [← UAbar_re_coeffPi_modRL r h3 A (by omega), hS0,
          show (1 : UAbar r A) = AdjoinRoot.of _ 1 from (map_one _).symm, UAbar.re, quadRe_of]
      apply isUnit_truncN_of_coeffN_zero_ne (by omega)
      rw [LinearMap.map_smul, ← coeffPi, ha0, smul_eq_mul, mul_one]
      exact show ((2 : ℕ) : ZMod r) ≠ 0 from natCast_ne_zero' (by norm_num) (by omega)
    -- Compute the order of `ξ_bar = modRL (lamO^(i+1) * s)` and `η - (coeffPi 1 η)^r * piT`!
    have hξ_eq : ξ_bar =
        (incTruncR r A ((-1 : TruncR r (ZMod r)) ^ (i.1 + 1) * psiTrunc r ^ (i.1 + 1)) *
          algebraMap (UAbar r A) _ (sBar r A)) * piT r (UAbar r A) ^ (i.1 + 1) := by
      dsimp only [ξ_bar, cuspParamPos]
      have h1 : incTruncR r A (-(piT r (ZMod r) * psiTrunc r)) ^ (i.1 + 1) =
          incTruncR r A ((-1 : TruncR r (ZMod r)) ^ (i.1 + 1) * psiTrunc r ^ (i.1 + 1)) *
            piT r (UAbar r A) ^ (i.1 + 1) := by
        rw [← map_pow (incTruncR r A), neg_pow, mul_pow,
          show (-1 : TruncR r (ZMod r)) ^ (i.1 + 1) * (piT r (ZMod r) ^ (i.1 + 1) * psiTrunc r ^ (i.1 + 1)) =
            ((-1 : TruncR r (ZMod r)) ^ (i.1 + 1) * psiTrunc r ^ (i.1 + 1)) * piT r (ZMod r) ^ (i.1 + 1) by ring,
          map_mul (incTruncR r A), map_pow (incTruncR r A), incTruncR_piT]
      rw [← mul_assoc, ← map_mul (AdjoinRoot.of _), ← pow_succ', map_mul (modRL r h3 A),
        modRL_ofOR, modRL_s, map_pow (modR r h3), modR_lamO r h3, map_pow (incTruncR r A), h1]
      ring
    have hpsi0 : ∀ n : ℕ, coeffN (r - 1) 0 (psiTrunc r ^ n) = 1 := fun n => by
      induction n with
      | zero => rw [pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
      | succ t iht =>
        rw [pow_succ, coeffN_zero_mul (r - 1) (by omega), iht, ← coeffPi,
          coeffPi_zero_psiTrunc r h3, mul_one]
    have hξ_ord : (∀ d < i.1 + 1, coeffPi r d ξ_bar = 0) ∧
        coeffPi r (i.1 + 1) ξ_bar =
          AdjoinRoot.of _ ((-1 : ZMod r) ^ (i.1 + 1)) * sBar r A := by
      constructor
      · intro d hd
        rw [hξ_eq, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (i.1 + 1) d (by omega), ite_eq_left hd]
      · rw [hξ_eq, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (i.1 + 1) (i.1 + 1) (by omega),
          ite_eq_right (lt_irrefl _), Nat.sub_self, coeffN_zero_mul (r - 1) (by omega),
          coeffN_of (r - 1) (by omega), ite_eq_left rfl, ← coeffPi, coeffPi_incTruncR r A (by omega),
          coeffPi, coeffN_zero_mul (r - 1) (by omega), hpsi0 (i.1 + 1), mul_one]
        have hm1 : coeffN (r - 1) 0 ((-1 : TruncR r (ZMod r)) ^ (i.1 + 1)) = (-1 : ZMod r) ^ (i.1 + 1) := by
          have : (-1 : TruncR r (ZMod r)) ^ (i.1 + 1) =
              algebraMap (ZMod r) (TruncR r (ZMod r)) ((-1 : ZMod r) ^ (i.1 + 1)) := by
            simp [map_pow, map_neg, map_one]
          rw [this, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
        rw [hm1]; rfl
    have hη_ord := coeffPi_logTrunc_order r h3 (f := (-((A : ZMod r)⁻¹)) • ξ_bar)
      (by omega : 1 ≤ i.1 + 1) (by omega : i.1 + 1 < r - 1)
      (fun j hj => by rw [LinearMap.map_smul_of_tower, hξ_ord.1 j hj, smul_zero])
    -- Now check `UAbar.im (coeffPi d (η - (coeffPi 1 η)^r * piT))` has exact lowest order `i.1 + 1`!
    have hZ_ord : (∀ d < i.1 + 1,
          coeffPi r d ((2 : ZMod r) • (a_i * b_i)) = 0) ∧
        coeffPi r (i.1 + 1) ((2 : ZMod r) • (a_i * b_i)) ≠ 0 := by
      by_cases hi0 : i.1 = 0
      · -- `i.1 = 0`: `coeffPi 1 η = A⁻¹ * sBar`, `(coeffPi 1 η)^r = -A⁻¹ * sBar`, difference = `2 A⁻¹ sBar`!
        have h1_η : coeffPi r 1 η = AdjoinRoot.of _ ((A : ZMod r)⁻¹) * sBar r A := by
          have h := hη_ord.2
          have hξ1 := hξ_ord.2
          rw [hi0, zero_add] at h
          rw [hi0, zero_add, pow_one] at hξ1
          rw [h, LinearMap.map_smul_of_tower, hξ1,
            Algebra.smul_def, show algebraMap (ZMod r) (UAbar r A) _ = AdjoinRoot.of _ _ from rfl,
            ← mul_assoc, ← map_mul, neg_mul, mul_neg_one, neg_neg]
        have h1_pow : (coeffPi r 1 η) ^ r = -(AdjoinRoot.of _ ((A : ZMod r)⁻¹) * sBar r A) := by
          rw [UAbar_pow_r r A hA, h1_η, map_mul, conjUAbar_of,
            show conjUAbar r A (sBar r A) = -(sBar r A) from conjUAbar_root r A, mul_neg]
        constructor
        · intro d hd
          have hd0 : d = 0 := by omega
          subst hd0
          rw [him_eq 0 (by omega), map_sub, hη_ord.1 0 (by omega),
            show coeffPi r 0 (algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A)) = 0 by
              rw [show _ * piT r (UAbar r A) = _ * piT r (UAbar r A) ^ 1 by rw [pow_one],
                coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 0 (by omega), ite_eq_left (by omega)],
            sub_zero, map_zero, mul_zero]
        · rw [hi0, zero_add, him_eq 1 (by omega), map_sub,
            show coeffPi r 1 (algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A)) =
              (coeffPi r 1 η) ^ r by
              rw [show _ * piT r (UAbar r A) = _ * piT r (UAbar r A) ^ 1 by rw [pow_one],
                coeffPi, piT, coeffN_mul_piN_pow_of_lt _ 1 1 (by omega), ite_eq_right (lt_irrefl _),
                Nat.sub_self, coeffN_of (r - 1) (by omega), ite_eq_left rfl],
            h1_pow, h1_η, sub_neg_eq_add, map_add, UAbar.im, sBar, quadIm_of_mul_root',
            show (A : ZMod r)⁻¹ + (A : ZMod r)⁻¹ = (2 : ZMod r) * (A : ZMod r)⁻¹ by ring]
          exact mul_ne_zero (inv_ne_zero hq)
            (mul_ne_zero (show ((2 : ℕ) : ZMod r) ≠ 0 from natCast_ne_zero' (by norm_num) (by omega))
              (inv_ne_zero hA0))
      · -- `i.1 ≥ 1`: `i.1 + 1 ≥ 2`, so `coeffPi 1 η = 0`!
        have h1_η : coeffPi r 1 η = 0 := hη_ord.1 1 (by omega)
        constructor
        · intro d hd
          rw [him_eq d (by omega), h1_η, zero_pow hr.out.ne_zero, map_zero, zero_mul, sub_zero,
            hη_ord.1 d hd, map_zero, mul_zero]
        · rw [him_eq (i.1 + 1) (by omega), h1_η, zero_pow hr.out.ne_zero, map_zero, zero_mul,
            sub_zero, hη_ord.2, LinearMap.map_smul_of_tower, hξ_ord.2, Algebra.smul_def,
            show algebraMap (ZMod r) (UAbar r A) _ = AdjoinRoot.of _ _ from rfl,
            ← mul_assoc, ← map_mul, UAbar.im, sBar, quadIm_of_mul_root']
          exact mul_ne_zero (inv_ne_zero hq)
            (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hA0)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    -- Divide `(2 • a_i) * b_i` by the unit `2 • a_i` to read off the exact order of `b_i`!
    obtain ⟨u2a, hu2a⟩ := h2a_unit
    have hb_eq : b_i = (↑u2a⁻¹ : TruncR r (ZMod r)) * ((2 : ZMod r) • (a_i * b_i)) := by
      have hsm : (2 : ZMod r) • (a_i * b_i) = (u2a : TruncR r (ZMod r)) * b_i := by
        rw [hu2a, smul_mul_assoc]
      rw [hsm, ← mul_assoc, Units.inv_mul, one_mul]
    have hu_inv0 : coeffPi r 0 (↑u2a⁻¹ : TruncR r (ZMod r)) ≠ 0 := by
      intro h0
      have h1 := congrArg (coeffPi r 0) (Units.mul_inv u2a)
      rw [coeffPi, coeffN_zero_mul (r - 1) (by omega), coeffN_one (r - 1) (by omega),
        ite_eq_left rfl, show coeffN (r - 1) 0 (↑u2a⁻¹ : TruncR r (ZMod r)) =
          coeffPi r 0 (↑u2a⁻¹ : TruncR r (ZMod r)) from rfl, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hmul := coeffPi_mul_order r h3 (f := (↑u2a⁻¹ : TruncR r (ZMod r)))
      (g := (2 : ZMod r) • (a_i * b_i)) (a := 0) (b := i.1 + 1) (by omega)
      (fun d hd => (Nat.not_lt_zero d hd).elim) hZ_ord.1
    rw [zero_add, ← hb_eq] at hmul
    exact ⟨hmul.1, by rw [hmul.2]; exact mul_ne_zero hu_inv0 hZ_ord.2⟩
  -- Prefactor `P' := modR (lamO^(g - 1) * (A * (ρ' • w_g)))` has exact lowest `piT`-order `g - 1`!
  let P' : TruncR r (ZMod r) :=
    modR r h3 (lamO r ^ (g - 1) * ((A : OR r) * ((ρ' : ℤ_[r]) • (w_g : OR r))))
  have hP'_ord : (∀ d < g - 1, coeffPi r d P' = 0) ∧ coeffPi r (g - 1) P' ≠ 0 := by
    have hρ'_ne : PadicInt.toZMod (ρ' : ℤ_[r]) ≠ 0 := by
      intro h0
      have h1 := congrArg PadicInt.toZMod (Units.mul_inv ρ')
      rw [map_mul, map_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hwg_ne : coeffPi r 0 (modR r h3 (w_g : OR r)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun z => coeffPi r 0 (modR r h3 z)) (Units.mul_inv w_g)
      rw [map_mul, map_one, coeffPi, coeffN_zero_mul (r - 1) (by omega),
        coeffN_one (r - 1) (by omega), ite_eq_left rfl, ← coeffPi, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hA_c0 : coeffPi r 0 (modR r h3 ((A : OR r) * ((ρ' : ℤ_[r]) • (w_g : OR r)))) ≠ 0 := by
      rw [map_mul (modR r h3), Algebra.smul_def, map_mul (modR r h3),
        show modR r h3 (algebraMap ℤ_[r] (OR r) (ρ' : ℤ_[r])) =
          algebraMap (ZMod r) _ (PadicInt.toZMod (ρ' : ℤ_[r])) from modR_of r h3 _,
        show modR r h3 (A : OR r) = algebraMap (ZMod r) _ (A : ZMod r) by
          rw [← map_intCast (AdjoinRoot.of (cyclotomic r ℤ_[r])) A, modR_of, map_intCast],
        coeffPi, coeffN_zero_mul (r - 1) (by omega), coeffN_of (r - 1) (by omega), ite_eq_left rfl,
        coeffN_zero_mul (r - 1) (by omega), coeffN_of (r - 1) (by omega), ite_eq_left rfl]
      exact mul_ne_zero hA0 (mul_ne_zero hρ'_ne hwg_ne)
    have hP'_eq : P' = (modR r h3 ((A : OR r) * ((ρ' : ℤ_[r]) • (w_g : OR r))) *
        (-1 : TruncR r (ZMod r)) ^ (g - 1) * psiTrunc r ^ (g - 1)) * piT r (ZMod r) ^ (g - 1) := by
      dsimp only [P']; rw [map_mul, map_pow, modR_lamO r h3, neg_pow, mul_pow]; ring
    have hpsi0 : ∀ n : ℕ, coeffN (r - 1) 0 (psiTrunc r ^ n) = 1 := fun n => by
      induction n with
      | zero => rw [pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
      | succ t iht =>
        rw [pow_succ, coeffN_zero_mul (r - 1) (by omega), iht, ← coeffPi,
          coeffPi_zero_psiTrunc r h3, mul_one]
    have hm1 : coeffN (r - 1) 0 ((-1 : TruncR r (ZMod r)) ^ (g - 1)) = (-1 : ZMod r) ^ (g - 1) := by
      have : (-1 : TruncR r (ZMod r)) ^ (g - 1) =
          algebraMap (ZMod r) (TruncR r (ZMod r)) ((-1 : ZMod r) ^ (g - 1)) := by
        simp [map_pow, map_neg, map_one]
      rw [this, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
    constructor
    · intro d hd
      rw [hP'_eq, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (g - 1) d (by omega), ite_eq_left hd]
    · rw [hP'_eq, coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (g - 1) (g - 1) (by omega),
        ite_eq_right (lt_irrefl _), Nat.sub_self, coeffN_zero_mul (r - 1) (by omega),
        coeffN_zero_mul (r - 1) (by omega), hm1, hpsi0 (g - 1), mul_one]
      exact mul_ne_zero hA_c0 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  -- Apply `linIndep_of_distinct_orders` to `dJLs (cuspGenPos i)` with `ord i = g + i.1`!
  let v : Fin g → TruncR r (UAbar r A) := fun i => dJLs r h3 A hA (cuspGenPos r h3 A hA0 hq ρ' i)
  let ord : Fin g → ℕ := fun i => g + i.1
  have hord_inj : Function.Injective ord := fun i j hij => Fin.ext (by dsimp only [ord] at hij; omega)
  have hord_lt : ∀ i : Fin g, ord i < r - 1 := fun i => by dsimp only [ord]; omega
  have hv_ord : ∀ i : Fin g,
      (∀ d < ord i, coeffPi r d (v i) = 0) ∧ coeffPi r (ord i) (v i) ≠ 0 := by
    intro i
    dsimp only [v, ord]
    rw [hd_pos i]
    have hmul := coeffPi_mul_order r h3 (a := g - 1) (b := i.1 + 1) (by omega)
      hP'_ord.1 (him_ord i).1
    rw [show (g - 1) + (i.1 + 1) = g + i.1 by omega,
      show P' * modR r h3 (OL.im r A (sOL_pt i)) = modR r h3 (y0DivLam i) by
        dsimp only [P', y0DivLam]; rw [← map_mul (modR r h3)]] at hmul
    have hscale_ne : ((4 : ZMod r) * (A : ZMod r)⁻¹) ≠ 0 :=
      mul_ne_zero (show ((4 : ℕ) : ZMod r) ≠ 0 from natCast_ne_zero' (by norm_num) (by omega))
        (inv_ne_zero hA0)
    have hterm : ∀ d < r - 1,
        coeffPi r d (((4 : ZMod r) * (A : ZMod r)⁻¹) •
            (incTruncR r A (modR r h3 (y0DivLam i)) * algebraMap (UAbar r A) _ (sBar r A))) =
          AdjoinRoot.of _ (((4 : ZMod r) * (A : ZMod r)⁻¹) * coeffPi r d (modR r h3 (y0DivLam i))) *
            sBar r A := fun d hd => by
      have hsm : ((4 : ZMod r) * (A : ZMod r)⁻¹) •
          (incTruncR r A (modR r h3 (y0DivLam i)) * algebraMap (UAbar r A) _ (sBar r A)) =
          (AdjoinRoot.of _ ((4 : ZMod r) * (A : ZMod r)⁻¹) * sBar r A) •
            incTruncR r A (modR r h3 (y0DivLam i)) := by
        rw [Algebra.smul_def, Algebra.smul_def,
          map_mul (algebraMap (UAbar r A) (TruncR r (UAbar r A)))]
        change algebraMap (ZMod r) (TruncR r (UAbar r A)) ((4 : ZMod r) * (A : ZMod r)⁻¹) * _ =
          algebraMap (ZMod r) (TruncR r (UAbar r A)) ((4 : ZMod r) * (A : ZMod r)⁻¹) * _ * _
        ring
      rw [hsm, LinearMap.map_smul, coeffPi_incTruncR r A hd, smul_eq_mul,
        show algebraMap (ZMod r) (UAbar r A) (coeffPi r d (modR r h3 (y0DivLam i))) =
          AdjoinRoot.of _ (coeffPi r d (modR r h3 (y0DivLam i))) from rfl,
        mul_right_comm, ← map_mul (AdjoinRoot.of _)]
    constructor
    · intro d hd; rw [hterm d (by omega), hmul.1 d hd, mul_zero, map_zero, zero_mul]
    · intro h0
      rw [hterm (g + i.1) (by omega)] at h0
      have him := congrArg (UAbar.im r A) h0
      rw [UAbar.im, sBar, quadIm_of_mul_root', map_zero] at him
      exact mul_ne_zero hscale_ne (by rw [hmul.2]; exact mul_ne_zero hP'_ord.2 (him_ord i).2) him
  have hsum_v : ∑ i : Fin g, (a i).val • v i = 0 := by
    have hd0 := dJLs_eq_zero_of_mem_lamPowSub r h3 A hA hmem
    rw [map_sum] at hd0
    simpa only [map_nsmul] using hd0
  exact linIndep_of_distinct_orders r h3 A v ord hord_inj hord_lt
    (fun i => (hv_ord i).1) (fun i => (hv_ord i).2) a hsum_v

end K3C

/-! ## 3. Exact algebraic residue identity and weighted valuation bound for `k4` -/

section K4A

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- Odd double factorial `1 * 3 * ... * (2k - 1)`. -/
def oddDoubleFact (k : ℕ) : ℕ :=
  ∏ j ∈ range k, (2 * j + 1)

theorem oddDoubleFact_zero : oddDoubleFact 0 = 1 := rfl

theorem oddDoubleFact_succ (k : ℕ) :
    oddDoubleFact (k + 1) = oddDoubleFact k * (2 * k + 1) := by
  simp [oddDoubleFact, prod_range_succ]

/-- Denominator factor `(2j + 1) r - 2m` in `ℤ_[r]` (a unit when `1 ≤ m ≤ (r - 1)/2`). -/
noncomputable def denFactorZ (m j : ℕ) : ℤ_[r] :=
  ((2 * j + 1 : ℕ) : ℤ_[r]) * (r : ℤ_[r]) - ((2 * m : ℕ) : ℤ_[r])

theorem toZMod_denFactorZ (m j : ℕ) :
    PadicInt.toZMod (denFactorZ r m j) = -((2 * m : ℕ) : ZMod r) := by
  unfold denFactorZ
  rw [map_sub, map_mul, map_natCast, map_natCast, ZMod.natCast_self, mul_zero, zero_sub, map_natCast]

theorem isUnit_denFactorZ {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (j : ℕ) :
    IsUnit (denFactorZ r m j) := by
  have hm1 := (mem_Icc.1 hm).1
  have hm2 := (mem_Icc.1 hm).2
  have hodd : 2 * ((r - 1) / 2) = r - 1 := by obtain ⟨k, hk⟩ := (Fact.out : Odd r); omega
  rw [padic_isUnit_iff_toZMod, toZMod_denFactorZ]
  exact neg_ne_zero.mpr (natCast_ne_zero' (by omega) (by omega))

/-- Rising factorial `(1/2)_k` in `ℚ_[r]`. -/
noncomputable def pochHalfQ (k : ℕ) : ℚ_[r] :=
  ∏ j ∈ range k, ((j : ℚ_[r]) + (2 : ℚ_[r])⁻¹)

theorem pochHalfQ_zero : pochHalfQ r 0 = 1 := rfl

theorem pochHalfQ_succ (k : ℕ) :
    pochHalfQ r (k + 1) = pochHalfQ r k * ((k : ℚ_[r]) + (2 : ℚ_[r])⁻¹) := by
  simp [pochHalfQ, prod_range_succ]

theorem two_pow_mul_pochHalfQ (k : ℕ) :
    (2 : ℚ_[r]) ^ k * pochHalfQ r k = (oddDoubleFact k : ℚ_[r]) := by
  induction k with
  | zero => simp [pochHalfQ, oddDoubleFact]
  | succ k ih =>
    rw [pow_succ, pochHalfQ_succ, oddDoubleFact_succ, Nat.cast_mul, ← ih]
    have h2 : (2 : ℚ_[r]) * ((k : ℚ_[r]) + (2 : ℚ_[r])⁻¹) = ((2 * k + 1 : ℕ) : ℚ_[r]) := by
      push_cast; field_simp
    calc (2 : ℚ_[r]) ^ k * 2 * (pochHalfQ r k * ((k : ℚ_[r]) + (2 : ℚ_[r])⁻¹))
        = ((2 : ℚ_[r]) ^ k * pochHalfQ r k) * (2 * ((k : ℚ_[r]) + (2 : ℚ_[r])⁻¹)) := by ring
      _ = _ := by rw [h2]

theorem coe_pochHalfPadic (k : ℕ) :
    ((pochHalfPadic r k : ℤ_[r]) : ℚ_[r]) = pochHalfQ r k := by
  have h2z : ((invTwoPadic r : ℤ_[r]) : ℚ_[r]) = (2 : ℚ_[r])⁻¹ := by
    have h1 : (2 : ℤ_[r]) * invTwoPadic r = 1 := two_mul_invTwoPadic r
    have h2 := congrArg PadicInt.Coe.ringHom h1
    rw [map_mul, map_ofNat, map_one] at h2
    exact eq_inv_of_mul_eq_one_right h2
  unfold pochHalfPadic pochHalfQ
  change PadicInt.Coe.ringHom (∏ i ∈ Icc 1 k, ((i : ℤ_[r]) - invTwoPadic r)) = _
  rw [map_prod PadicInt.Coe.ringHom]
  have hIcc : Icc 1 k = (range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x
    simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [hIcc, prod_map]
  refine prod_congr rfl fun j _ => ?_
  change PadicInt.Coe.ringHom (((j + 1 : ℕ) : ℤ_[r]) - invTwoPadic r) = (j : ℚ_[r]) + (2 : ℚ_[r])⁻¹
  rw [map_sub, map_natCast, PadicInt.Coe.ringHom_apply, h2z]
  push_cast; ring

private theorem isUnit_finset_prod {R ι : Type*} [CommMonoid R] {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Denominator product `∏_{j=0}^{k-1} (j + 1/2 - m/r)` in `ℚ_[r]`. -/
noncomputable def denProdQ (m k : ℕ) : ℚ_[r] :=
  ∏ j ∈ range k, ((j : ℚ_[r]) + (2 : ℚ_[r])⁻¹ - (m : ℚ_[r]) * (r : ℚ_[r])⁻¹)

theorem denProdQ_zero (m : ℕ) : denProdQ r m 0 = 1 := rfl

theorem denProdQ_succ (m k : ℕ) :
    denProdQ r m (k + 1) =
      denProdQ r m k * ((k : ℚ_[r]) + (2 : ℚ_[r])⁻¹ - (m : ℚ_[r]) * (r : ℚ_[r])⁻¹) := by
  simp [denProdQ, prod_range_succ]

theorem two_r_pow_mul_denProdQ (m k : ℕ) :
    (2 * (r : ℚ_[r])) ^ k * denProdQ r m k =
      ((∏ j ∈ range k, denFactorZ r m j : ℤ_[r]) : ℚ_[r]) := by
  have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  induction k with
  | zero => simp [denProdQ]
  | succ k ih =>
    rw [pow_succ, denProdQ_succ, prod_range_succ, PadicInt.coe_mul, ← ih]
    have hfac : (2 * (r : ℚ_[r])) * ((k : ℚ_[r]) + (2 : ℚ_[r])⁻¹ - (m : ℚ_[r]) * (r : ℚ_[r])⁻¹) =
        (denFactorZ r m k : ℚ_[r]) := by
      unfold denFactorZ
      rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_natCast,
        PadicInt.coe_natCast]
      push_cast; field_simp
    calc (2 * (r : ℚ_[r])) ^ k * (2 * (r : ℚ_[r])) *
            (denProdQ r m k * ((k : ℚ_[r]) + (2 : ℚ_[r])⁻¹ - (m : ℚ_[r]) * (r : ℚ_[r])⁻¹))
        = ((2 * (r : ℚ_[r])) ^ k * denProdQ r m k) *
            ((2 * (r : ℚ_[r])) * ((k : ℚ_[r]) + (2 : ℚ_[r])⁻¹ - (m : ℚ_[r]) * (r : ℚ_[r])⁻¹)) := by ring
      _ = _ := by rw [hfac]

theorem denProdQ_ne_zero {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (k : ℕ) :
    denProdQ r m k ≠ 0 := by
  intro h0
  have h := two_r_pow_mul_denProdQ r m k
  rw [h0, mul_zero] at h
  have hu : IsUnit (∏ j ∈ range k, denFactorZ r m j) :=
    isUnit_finset_prod fun j _ => isUnit_denFactorZ r hm j
  have hne : ((∏ j ∈ range k, denFactorZ r m j : ℤ_[r]) : ℚ_[r]) ≠ 0 := by
    intro hz
    exact hu.ne_zero (PadicInt.coe_inj.mp (hz.trans (PadicInt.coe_zero).symm))
  exact hne h.symm

/-- Rational coefficient `c_{m,k} = -(1/r) (1/2)_k / ∏_{j=0}^k (j + 1/2 - m/r)` in `ℚ_[r]`. -/
noncomputable def cCoeffQ (m k : ℕ) : ℚ_[r] :=
  -((r : ℚ_[r])⁻¹) * pochHalfQ r k * (denProdQ r m (k + 1))⁻¹

/-- Remainder constant `κ_{m,N} = A^N (1/2)_N / ∏_{j=0}^{N-1} (j + 1/2 - m/r)` in `ℚ_[r]`. -/
noncomputable def kappaQ (A : ℤ) (m N : ℕ) : ℚ_[r] :=
  (A : ℚ_[r]) ^ N * pochHalfQ r N * (denProdQ r m N)⁻¹

/-- `c_{m,k}` lies in `r^k ℤ_[r]`. -/
theorem exists_cCoeffZ {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (k : ℕ) :
    ∃ c : ℤ_[r], (c : ℚ_[r]) = cCoeffQ r m k ∧ (r : ℤ_[r]) ^ k ∣ c := by
  have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  set uZ : ℤ_[r] := ∏ j ∈ range (k + 1), denFactorZ r m j
  have huZ : IsUnit uZ := isUnit_finset_prod fun j _ => isUnit_denFactorZ r hm j
  obtain ⟨u, hu⟩ := huZ
  refine ⟨-(2 : ℤ_[r]) * (r : ℤ_[r]) ^ k * (oddDoubleFact k : ℤ_[r]) * (↑u⁻¹ : ℤ_[r]), ?_,
    ⟨-(2 : ℤ_[r]) * (oddDoubleFact k : ℤ_[r]) * (↑u⁻¹ : ℤ_[r]), by ring⟩⟩
  have huQ : (uZ : ℚ_[r]) ≠ 0 := by
    intro h0; exact u.ne_zero (hu.trans (PadicInt.coe_inj.mp (h0.trans (PadicInt.coe_zero).symm)))
  have hu_inv : ((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) * (uZ : ℚ_[r]) = 1 := by
    rw [← PadicInt.coe_mul, ← hu, Units.inv_mul, PadicInt.coe_one]
  apply mul_right_cancel₀ huQ
  have hden := two_r_pow_mul_denProdQ r m (k + 1)
  have hpoch := two_pow_mul_pochHalfQ r k
  have hdne := denProdQ_ne_zero r hm (k + 1)
  have h2coe : ((2 : ℤ_[r]) : ℚ_[r]) = 2 := map_ofNat PadicInt.Coe.ringHom 2
  calc ((-(2 : ℤ_[r]) * (r : ℤ_[r]) ^ k * (oddDoubleFact k : ℤ_[r]) * (↑u⁻¹ : ℤ_[r]) : ℤ_[r]) : ℚ_[r]) *
        (uZ : ℚ_[r])
      = (-(2 : ℚ_[r]) * (r : ℚ_[r]) ^ k * (oddDoubleFact k : ℚ_[r])) *
          (((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) * (uZ : ℚ_[r])) := by
            rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_neg,
              h2coe, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_natCast]
            ring
    _ = -(2 : ℚ_[r]) * (r : ℚ_[r]) ^ k * ((2 : ℚ_[r]) ^ k * pochHalfQ r k) := by
            rw [hu_inv, mul_one, ← hpoch]
    _ = -((r : ℚ_[r])⁻¹) * pochHalfQ r k * ((2 * (r : ℚ_[r])) ^ (k + 1)) := by
            rw [pow_succ, mul_pow]; field_simp
    _ = -((r : ℚ_[r])⁻¹) * pochHalfQ r k * (denProdQ r m (k + 1))⁻¹ *
          ((2 * (r : ℚ_[r])) ^ (k + 1) * denProdQ r m (k + 1)) := by
            field_simp [hdne]
    _ = cCoeffQ r m k * (uZ : ℚ_[r]) := by rw [hden]; rfl

/-- Rescaled coefficient `c_{m,k} * (-r⁻¹)^k` lies in `ℤ_[r]`, equals `(1/2)_k / m^(k+1) (mod r)`
for `k ≤ g`, and is divisible by `r` for `k ≥ g + 1`. -/
theorem exists_cCoeffScaledZ {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (k : ℕ) :
    ∃ cs : ℤ_[r],
      (cs : ℚ_[r]) = cCoeffQ r m k * (-(r : ℚ_[r])⁻¹) ^ k ∧
      (k ≤ (r - 1) / 2 → (r : ℤ_[r]) ∣ cs - pochHalfPadic r k * padicInvNat r m ^ (k + 1)) ∧
      ((r - 1) / 2 + 1 ≤ k → (r : ℤ_[r]) ∣ cs) := by
  have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  have hm1 := (mem_Icc.1 hm).1
  have hm2 := (mem_Icc.1 hm).2
  have hodd : 2 * ((r - 1) / 2) = r - 1 := by obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
  have hm_ne : (m : ZMod r) ≠ 0 := natCast_ne_zero' hm1 (by omega)
  have h2_ne : (2 : ZMod r) ≠ 0 := show ((2 : ℕ) : ZMod r) ≠ 0 from natCast_ne_zero' (by norm_num) (by omega)
  have h2coe : ((2 : ℤ_[r]) : ℚ_[r]) = 2 := map_ofNat PadicInt.Coe.ringHom 2
  set uZ : ℤ_[r] := ∏ j ∈ range (k + 1), denFactorZ r m j
  have huZ : IsUnit uZ := isUnit_finset_prod fun j _ => isUnit_denFactorZ r hm j
  obtain ⟨u, hu⟩ := huZ
  set cs : ℤ_[r] := -(2 : ℤ_[r]) * (-1 : ℤ_[r]) ^ k * (oddDoubleFact k : ℤ_[r]) * (↑u⁻¹ : ℤ_[r])
  have hcs_eq : (cs : ℚ_[r]) = cCoeffQ r m k * (-(r : ℚ_[r])⁻¹) ^ k := by
    have huQ : (uZ : ℚ_[r]) ≠ 0 := by
      intro h0; exact u.ne_zero (hu.trans (PadicInt.coe_inj.mp (h0.trans (PadicInt.coe_zero).symm)))
    have hu_inv : ((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) * (uZ : ℚ_[r]) = 1 := by
      rw [← PadicInt.coe_mul, ← hu, Units.inv_mul, PadicInt.coe_one]
    apply mul_right_cancel₀ huQ
    have hden := two_r_pow_mul_denProdQ r m (k + 1)
    have hpoch := two_pow_mul_pochHalfQ r k
    have hdne := denProdQ_ne_zero r hm (k + 1)
    calc (cs : ℚ_[r]) * (uZ : ℚ_[r])
        = (-(2 : ℚ_[r]) * (-1 : ℚ_[r]) ^ k * (oddDoubleFact k : ℚ_[r])) *
            (((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) * (uZ : ℚ_[r])) := by
              dsimp only [cs]
              rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_neg,
                h2coe, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one, PadicInt.coe_natCast]
              ring
      _ = -(2 : ℚ_[r]) * (-1 : ℚ_[r]) ^ k * ((2 : ℚ_[r]) ^ k * pochHalfQ r k) := by
              rw [hu_inv, mul_one, ← hpoch]
      _ = (-((r : ℚ_[r])⁻¹) * pochHalfQ r k * (-(r : ℚ_[r])⁻¹) ^ k) *
            ((2 * (r : ℚ_[r])) ^ (k + 1)) := by
              rw [pow_succ, mul_pow, show -(r : ℚ_[r])⁻¹ = (-1) * (r : ℚ_[r])⁻¹ by ring, mul_pow,
                inv_pow]
              field_simp [hr0, pow_ne_zero k hr0]
      _ = cCoeffQ r m k * (-(r : ℚ_[r])⁻¹) ^ k * ((2 * (r : ℚ_[r])) ^ (k + 1) * denProdQ r m (k + 1)) := by
              unfold cCoeffQ; field_simp [hdne]
      _ = cCoeffQ r m k * (-(r : ℚ_[r])⁻¹) ^ k * (uZ : ℚ_[r]) := by rw [hden]
  have hu_mod : PadicInt.toZMod uZ = (-(2 * (m : ZMod r))) ^ (k + 1) := by
    dsimp only [uZ]
    rw [map_prod]
    calc ∏ j ∈ range (k + 1), PadicInt.toZMod (denFactorZ r m j)
        = ∏ j ∈ range (k + 1), (-(2 * (m : ZMod r))) := prod_congr rfl fun j _ => by
            rw [toZMod_denFactorZ, Nat.cast_mul, Nat.cast_ofNat]
      _ = (-(2 * (m : ZMod r))) ^ (k + 1) := by rw [prod_const, card_range]
  have hu_inv_mod : PadicInt.toZMod (↑u⁻¹ : ℤ_[r]) = ((-(2 * (m : ZMod r))) ^ (k + 1))⁻¹ := by
    have h1 := congrArg PadicInt.toZMod (Units.inv_mul u)
    rw [map_mul, map_one, hu, hu_mod] at h1
    exact eq_inv_of_mul_eq_one_left h1
  refine ⟨cs, hcs_eq, ?_, ?_⟩
  · intro _
    rw [padic_dvd_iff_toZMod, map_sub, sub_eq_zero]
    have hodd_mod : ((oddDoubleFact k : ℕ) : ZMod r) = (2 : ZMod r) ^ k * PadicInt.toZMod (pochHalfPadic r k) := by
      have h1 : (2 : ℤ_[r]) ^ k * pochHalfPadic r k = (oddDoubleFact k : ℤ_[r]) := by
        apply PadicInt.coe_inj.mp
        rw [PadicInt.coe_mul, PadicInt.coe_pow, h2coe,
          coe_pochHalfPadic, two_pow_mul_pochHalfQ, PadicInt.coe_natCast]
      have h2 := congrArg PadicInt.toZMod h1
      rw [map_mul, map_pow, map_ofNat PadicInt.toZMod 2, map_natCast] at h2
      exact h2.symm
    have hpadm : PadicInt.toZMod (padicInvNat r m) = (m : ZMod r)⁻¹ := by
      unfold padicInvNat
      have hm_ne' : PadicInt.toZMod (m : ℤ_[r]) ≠ 0 := by rw [map_natCast]; exact hm_ne
      rw [dite_eq_left hm_ne', toZMod_padicInv, map_natCast]
    dsimp only [cs]
    rw [map_mul, map_mul, map_mul, map_neg, map_ofNat PadicInt.toZMod 2, map_pow, map_neg, map_one,
      map_natCast, hodd_mod, hu_inv_mod, map_mul, map_pow, hpadm]
    have hm_pow : (m : ZMod r) ^ (k + 1) ≠ 0 := pow_ne_zero _ hm_ne
    have h2_pow : (2 : ZMod r) ^ (k + 1) ≠ 0 := pow_ne_zero _ h2_ne
    rw [show -(2 * (m : ZMod r)) = (-1) * (2 * (m : ZMod r)) by ring, mul_pow, mul_pow,
      pow_succ (2 : ZMod r) k, inv_pow]
    have hneg_pow : (-1 : ZMod r) ^ (k + 1) = (-1 : ZMod r) ^ k * (-1) := pow_succ _ k
    have hneg_ne : (-1 : ZMod r) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    rw [hneg_pow]
    field_simp [h2_ne, hm_ne, hneg_ne, hm_pow, h2_pow]
  · intro hk
    rw [padic_dvd_iff_toZMod]
    have hdvd_odd : r ∣ oddDoubleFact k := by
      unfold oddDoubleFact
      have hmem : (r - 1) / 2 ∈ range k := mem_range.mpr (by omega)
      have hfac : 2 * ((r - 1) / 2) + 1 = r := by omega
      rw [← hfac]
      exact Finset.dvd_prod_of_mem _ hmem
    dsimp only [cs]
    rw [map_mul, map_mul, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_odd,
      mul_zero, zero_mul]

/-- `κ_{m,N}` lies in `r^N * oddDoubleFact N * ℤ_[r]`. -/
theorem exists_kappaZ (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (N : ℕ) :
    ∃ κ : ℤ_[r], (κ : ℚ_[r]) = kappaQ r A m N ∧
      (r : ℤ_[r]) ^ N * (oddDoubleFact N : ℤ_[r]) ∣ κ := by
  have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  set uZ : ℤ_[r] := ∏ j ∈ range N, denFactorZ r m j
  have huZ : IsUnit uZ := isUnit_finset_prod fun j _ => isUnit_denFactorZ r hm j
  obtain ⟨u, hu⟩ := huZ
  refine ⟨(A : ℤ_[r]) ^ N * (r : ℤ_[r]) ^ N * (oddDoubleFact N : ℤ_[r]) * (↑u⁻¹ : ℤ_[r]), ?_,
    ⟨(A : ℤ_[r]) ^ N * (↑u⁻¹ : ℤ_[r]), by ring⟩⟩
  have huQ : (uZ : ℚ_[r]) ≠ 0 := by
    intro h0; exact u.ne_zero (hu.trans (PadicInt.coe_inj.mp (h0.trans (PadicInt.coe_zero).symm)))
  have hu_inv : ((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) * (uZ : ℚ_[r]) = 1 := by
    rw [← PadicInt.coe_mul, ← hu, Units.inv_mul, PadicInt.coe_one]
  apply mul_right_cancel₀ huQ
  have hden := two_r_pow_mul_denProdQ r m N
  have hpoch := two_pow_mul_pochHalfQ r N
  have hdne := denProdQ_ne_zero r hm N
  calc (((A : ℤ_[r]) ^ N * (r : ℤ_[r]) ^ N * (oddDoubleFact N : ℤ_[r]) * (↑u⁻¹ : ℤ_[r]) : ℤ_[r]) : ℚ_[r]) *
        (uZ : ℚ_[r])
      = ((A : ℚ_[r]) ^ N * (r : ℚ_[r]) ^ N * (oddDoubleFact N : ℚ_[r])) *
          (((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) * (uZ : ℚ_[r])) := by
            rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow,
              PadicInt.coe_intCast, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_natCast]
            ring
    _ = (A : ℚ_[r]) ^ N * (r : ℚ_[r]) ^ N * ((2 : ℚ_[r]) ^ N * pochHalfQ r N) := by
            rw [hu_inv, mul_one, ← hpoch]
    _ = (A : ℚ_[r]) ^ N * pochHalfQ r N * ((2 * (r : ℚ_[r])) ^ N) := by rw [mul_pow]; ring
    _ = (A : ℚ_[r]) ^ N * pochHalfQ r N * (denProdQ r m N)⁻¹ *
          ((2 * (r : ℚ_[r])) ^ N * denProdQ r m N) := by field_simp [hdne]
    _ = kappaQ r A m N * (uZ : ℚ_[r]) := by rw [hden]; rfl

/-- Divisibility of `oddDoubleFact M / (2s + 1)` by `r ^ B` for `M ≥ (B + 2) * r`. -/
theorem pow_r_dvd_oddDoubleFact_erase (B M s : ℕ) (hs : s < M) (hM : (B + 2) * r ≤ M) :
    r ^ B ∣ ∏ j ∈ (range M).erase s, (2 * j + 1) := by
  have hodd : 2 * ((r - 1) / 2) = r - 1 := by obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
  let f : ℕ ↪ ℕ := ⟨fun k => (r - 1) / 2 + k * r, fun a b h => by
    have h1 : a * r = b * r := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right hr.out.pos h1⟩
  let S : Finset ℕ := (range (B + 1)).map f
  have hS_sub : S ⊆ range M := by
    intro j hj
    rcases mem_map.mp hj with ⟨k, hk, rfl⟩
    rw [mem_range] at hk ⊢
    change (r - 1) / 2 + k * r < M
    have hkr : k * r + r ≤ (B + 1) * r := by
      rw [show k * r + r = (k + 1) * r by ring]
      exact Nat.mul_le_mul_right r (by omega)
    have hB2 : (B + 1) * r + r = (B + 2) * r := by ring
    have hr1 : 1 ≤ r := hr.out.one_le
    have hdiv : (r - 1) / 2 < r := by omega
    omega
  have hS_card : S.card = B + 1 := by rw [card_map, card_range]
  let S' : Finset ℕ := S.erase s
  have hS'_sub : S' ⊆ (range M).erase s := Finset.erase_subset_erase s hS_sub
  have hS'_card : B ≤ S'.card := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := s)
    change S.card - 1 ≤ S'.card at h1
    omega
  have hdvd_each : ∀ j ∈ S', r ∣ (2 * j + 1) := by
    intro j hj
    rcases mem_map.mp (Finset.mem_of_mem_erase hj) with ⟨k, _, rfl⟩
    change r ∣ 2 * ((r - 1) / 2 + k * r) + 1
    have h1 : 2 * ((r - 1) / 2) + 1 = r := by have := hr.out.one_le; omega
    exact ⟨2 * k + 1, by
      calc 2 * ((r - 1) / 2 + k * r) + 1
          = (2 * ((r - 1) / 2) + 1) + 2 * k * r := by ring
        _ = r + 2 * k * r := by rw [h1]
        _ = r * (2 * k + 1) := by ring⟩
  have hdvd1 : ∏ _j ∈ S', r ∣ ∏ j ∈ S', (2 * j + 1) :=
    Finset.prod_dvd_prod_of_dvd _ _ hdvd_each
  rw [prod_const] at hdvd1
  exact (pow_dvd_pow r hS'_card).trans (hdvd1.trans (Finset.prod_dvd_prod_of_subset S' _ _ hS'_sub))

/-- Recurrence identities for `cCoeffQ` and `kappaQ`. -/
theorem cCoeffQ_zero_mul {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) :
    cCoeffQ r m 0 * (2 * (m : ℚ_[r]) - (r : ℚ_[r])) = 2 := by
  have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  have hdne := denProdQ_ne_zero r hm 1
  unfold cCoeffQ
  rw [pochHalfQ_zero, mul_one]
  change denProdQ r m (0 + 1) ≠ 0 at hdne
  rw [denProdQ_succ r m 0, denProdQ_zero, one_mul] at hdne ⊢
  simp only [Nat.cast_zero, zero_add] at hdne ⊢
  have hden : (r : ℚ_[r]) - 2 * (m : ℚ_[r]) ≠ 0 := by
    intro h0; apply hdne
    have h1 : (2 : ℚ_[r])⁻¹ - (m : ℚ_[r]) * (r : ℚ_[r])⁻¹ = ((r : ℚ_[r]) - 2 * (m : ℚ_[r])) * (2 * (r : ℚ_[r]))⁻¹ := by
      field_simp [hr0]
    rw [h1, h0, zero_mul]
  have h1 : (2 : ℚ_[r])⁻¹ - (m : ℚ_[r]) * (r : ℚ_[r])⁻¹ = ((r : ℚ_[r]) - 2 * (m : ℚ_[r])) * (2 * (r : ℚ_[r]))⁻¹ := by
    field_simp [hr0]
  rw [h1]
  field_simp [hr0, hden]
  ring

theorem cCoeffQ_succ_mul {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (k : ℕ) :
    cCoeffQ r m (k + 1) * (2 * (m : ℚ_[r]) - ((2 * (k + 1) + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) +
      cCoeffQ r m k * (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) = 0 := by
  have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  have hd1 := denProdQ_ne_zero r hm (k + 1)
  have hd2 := denProdQ_ne_zero r hm (k + 2)
  have hfac : ((k + 1 : ℕ) : ℚ_[r]) + (2 : ℚ_[r])⁻¹ - (m : ℚ_[r]) * (r : ℚ_[r])⁻¹ ≠ 0 := by
    intro h0; apply hd2; rw [denProdQ_succ, h0, mul_zero]
  set D : ℚ_[r] := ((2 * (k + 1) + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r]) - 2 * (m : ℚ_[r])
  have hrew : ((k + 1 : ℕ) : ℚ_[r]) + (2 : ℚ_[r])⁻¹ - (m : ℚ_[r]) * (r : ℚ_[r])⁻¹ =
      D * (2 * (r : ℚ_[r]))⁻¹ := by
    dsimp only [D]; push_cast; field_simp [hr0]
  have hden : D ≠ 0 := by
    intro h0; apply hfac; rw [hrew, h0, zero_mul]
  have hnegD : 2 * (m : ℚ_[r]) - ((2 * (k + 1) + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r]) = -D := by
    dsimp only [D]; ring
  unfold cCoeffQ
  rw [pochHalfQ_succ, denProdQ_succ r m (k + 1), hrew, hnegD, mul_inv]
  push_cast
  field_simp [hr0, hd1, hden]
  ring

theorem cCoeffQ_last_mul (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) {M : ℕ} (hM : 1 ≤ M) :
    cCoeffQ r m (M - 1) * (((2 * (M - 1) + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ M =
      -(2 : ℚ_[r]) * kappaQ r A m M := by
  have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  have hd := denProdQ_ne_zero r hm M
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold cCoeffQ kappaQ
  rw [pochHalfQ_succ]
  push_cast
  field_simp [hr0, hd]

end K4A

/-! ### 3B. Polynomial trace `polyTrace` and equality with `Algebra.trace` -/

section K4B

private theorem mul_modByMonic_eq_zero {K : Type*} [CommRing K] {F : K[X]} (hF : F.Monic) (q : K[X]) :
    (F * q) %ₘ F = 0 := by
  rw [modByMonic_eq_zero_iff_dvd hF]
  exact dvd_mul_right F q

/-- Algebraic trace of `G mod F` via the remainder of `G * F'`. -/
noncomputable def polyTrace {K : Type*} [Field K] (F G : K[X]) : K :=
  ((G * F.derivative) %ₘ F).coeff (F.natDegree - 1)

theorem polyTrace_add {K : Type*} [Field K] (F G₁ G₂ : K[X]) :
    polyTrace F (G₁ + G₂) = polyTrace F G₁ + polyTrace F G₂ := by
  unfold polyTrace
  rw [add_mul, add_modByMonic, coeff_add]

theorem polyTrace_zero {K : Type*} [Field K] (F : K[X]) :
    polyTrace F 0 = 0 := by
  unfold polyTrace; simp

theorem polyTrace_neg {K : Type*} [Field K] (F G : K[X]) :
    polyTrace F (-G) = -polyTrace F G := by
  unfold polyTrace; rw [neg_mul, neg_modByMonic, coeff_neg]

theorem polyTrace_C_mul {K : Type*} [Field K] (F G : K[X]) (c : K) :
    polyTrace F (C c * G) = c * polyTrace F G := by
  unfold polyTrace
  rw [mul_assoc, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, coeff_C_mul]

theorem polyTrace_sum {K ι : Type*} [Field K] (s : Finset ι) (F : K[X]) (G : ι → K[X]) :
    polyTrace F (∑ i ∈ s, G i) = ∑ i ∈ s, polyTrace F (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyTrace_zero]
  | insert a s ha ih => rw [sum_insert ha, polyTrace_add, ih, sum_insert ha]

theorem polyTrace_modByMonic {K : Type*} [Field K] {F : K[X]} (hF : F.Monic) (G : K[X]) :
    polyTrace F (G %ₘ F) = polyTrace F G := by
  unfold polyTrace
  have hdiv := modByMonic_add_div G F
  have hsub : (G * F.derivative - (G %ₘ F) * F.derivative) %ₘ F = 0 := by
    rw [show G * F.derivative - (G %ₘ F) * F.derivative = F * ((G /ₘ F) * F.derivative) by
      linear_combination F.derivative * hdiv.symm, mul_modByMonic_eq_zero hF]
  rw [sub_modByMonic, sub_eq_zero] at hsub
  rw [hsub]

theorem polyTrace_congr {K : Type*} [Field K] {F G₁ G₂ : K[X]} (hF : F.Monic)
    (hdvd : F ∣ G₁ - G₂) : polyTrace F G₁ = polyTrace F G₂ := by
  have h1 : G₁ %ₘ F = G₂ %ₘ F := by
    obtain ⟨q, hq⟩ := hdvd
    have h0 : (G₁ - G₂) %ₘ F = 0 := by rw [hq, mul_modByMonic_eq_zero hF]
    rw [sub_modByMonic, sub_eq_zero] at h0
    exact h0
  rw [← polyTrace_modByMonic hF G₁, h1, polyTrace_modByMonic hF G₂]

theorem polyTrace_one {K : Type*} [Field K] (G : K[X]) :
    polyTrace (1 : K[X]) G = 0 := by
  unfold polyTrace; simp

theorem polyTrace_X_sub_C {K : Type*} [Field K] (α : K) (G : K[X]) :
    polyTrace (X - C α) G = G.eval α := by
  unfold polyTrace
  rw [derivative_X_sub_C, mul_one, natDegree_X_sub_C, Nat.sub_self, modByMonic_X_sub_C_eq_C_eval,
    coeff_C_zero]

theorem polyTrace_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) {F : K[X]} (hF : F.Monic)
    (G : K[X]) : φ (polyTrace F G) = polyTrace (F.map φ) (G.map φ) := by
  unfold polyTrace
  rw [← coeff_map, Polynomial.map_modByMonic _ hF, Polynomial.map_mul, derivative_map,
    hF.natDegree_map φ]

/-- Key helper: for monic `H` and `R` with `deg R < d` (`d ≥ 1`), the top coefficient
`coeff (d + H.natDegree - 1) (R * H)` equals `R.coeff (d - 1)`. -/
theorem coeff_mul_monic_top {K : Type*} [CommRing K] {H R : K[X]} (hH : H.Monic) {d : ℕ}
    (hd : 1 ≤ d) (hR : R = 0 ∨ R.natDegree < d) :
    (R * H).coeff (d + H.natDegree - 1) = R.coeff (d - 1) := by
  rw [coeff_mul]
  have hmem : (d - 1, H.natDegree) ∈ antidiagonal (d + H.natDegree - 1) := by
    rw [mem_antidiagonal]; omega
  rw [Finset.sum_eq_single (d - 1, H.natDegree)]
  · rw [hH.coeff_natDegree, mul_one]
  · intro ij hij hne
    rw [mem_antidiagonal] at hij
    by_cases h1 : d ≤ ij.1
    · rcases hR with rfl | hlt
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · have h2 : H.natDegree < ij.2 := by
        by_contra hle
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [coeff_eq_zero_of_natDegree_lt h2, mul_zero]
  · intro h; exact absurd hmem h

/-- Additivity of `polyTrace` on products of ANY two monic polynomials (no coprimality needed!). -/
theorem polyTrace_mul {K : Type*} [Field K] {F₁ F₂ : K[X]} (h₁ : F₁.Monic) (h₂ : F₂.Monic)
    (G : K[X]) : polyTrace (F₁ * F₂) G = polyTrace F₁ G + polyTrace F₂ G := by
  by_cases hd₁ : F₁.natDegree = 0
  · have hF₁ : F₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero h₁ hd₁
    subst hF₁; rw [one_mul, polyTrace_one, zero_add]
  by_cases hd₂ : F₂.natDegree = 0
  · have hF₂ : F₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero h₂ hd₂
    subst hF₂; rw [mul_one, polyTrace_one, add_zero]
  set R₁ := (G * F₁.derivative) %ₘ F₁
  set R₂ := (G * F₂.derivative) %ₘ F₂
  have hR₁_lt : R₁ = 0 ∨ R₁.natDegree < F₁.natDegree := by
    by_cases h0 : R₁ = 0
    · exact Or.inl h0
    · exact Or.inr (natDegree_modByMonic_lt _ h₁ (by intro h; rw [h, natDegree_one] at hd₁; exact hd₁ rfl))
  have hR₂_lt : R₂ = 0 ∨ R₂.natDegree < F₂.natDegree := by
    by_cases h0 : R₂ = 0
    · exact Or.inl h0
    · exact Or.inr (natDegree_modByMonic_lt _ h₂ (by intro h; rw [h, natDegree_one] at hd₂; exact hd₂ rfl))
  have hrem_eq : (G * (F₁ * F₂).derivative) %ₘ (F₁ * F₂) = R₁ * F₂ + F₁ * R₂ := by
    have hdeg_lt : (R₁ * F₂ + F₁ * R₂).degree < (F₁ * F₂).degree := by
      have h1 : (R₁ * F₂).degree < (F₁ * F₂).degree := by
        rcases hR₁_lt with h0 | hlt
        · rw [h0, zero_mul, degree_zero, degree_eq_natDegree (h₁.mul h₂).ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_mul]
          rw [degree_eq_natDegree h₁.ne_zero, degree_eq_natDegree h₂.ne_zero]
          by_cases hR₁0 : R₁ = 0
          · rw [hR₁0, degree_zero]; exact WithBot.bot_lt_coe _
          · rw [degree_eq_natDegree hR₁0]; exact_mod_cast (by omega : R₁.natDegree + F₂.natDegree < F₁.natDegree + F₂.natDegree)
      have h2 : (F₁ * R₂).degree < (F₁ * F₂).degree := by
        rcases hR₂_lt with h0 | hlt
        · rw [h0, mul_zero, degree_zero, degree_eq_natDegree (h₁.mul h₂).ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_mul, degree_eq_natDegree h₁.ne_zero, degree_eq_natDegree h₂.ne_zero]
          by_cases hR₂0 : R₂ = 0
          · rw [hR₂0, degree_zero]; exact WithBot.bot_lt_coe _
          · rw [degree_eq_natDegree hR₂0]; exact_mod_cast (by omega : F₁.natDegree + R₂.natDegree < F₁.natDegree + F₂.natDegree)
      exact lt_of_le_of_lt (degree_add_le _ _) (max_lt h1 h2)
    have hdvd : F₁ * F₂ ∣ G * (F₁ * F₂).derivative - (R₁ * F₂ + F₁ * R₂) := by
      have hdiv₁ := modByMonic_add_div (G * F₁.derivative) F₁
      have hdiv₂ := modByMonic_add_div (G * F₂.derivative) F₂
      refine ⟨(G * F₁.derivative) /ₘ F₁ + (G * F₂.derivative) /ₘ F₂, ?_⟩
      rw [derivative_mul]
      linear_combination F₂ * (hdiv₁.symm) + F₁ * (hdiv₂.symm)
    obtain ⟨q, hq⟩ := hdvd
    have h0 : (G * (F₁ * F₂).derivative - (R₁ * F₂ + F₁ * R₂)) %ₘ (F₁ * F₂) = 0 := by
      rw [hq, mul_modByMonic_eq_zero (h₁.mul h₂)]
    rw [sub_modByMonic, modByMonic_eq_self_iff (h₁.mul h₂) |>.mpr hdeg_lt, sub_eq_zero] at h0
    exact h0
  unfold polyTrace
  rw [hrem_eq, h₁.natDegree_mul h₂, coeff_add,
    coeff_mul_monic_top h₂ (by omega) hR₁_lt,
    mul_comm F₁ R₂, add_comm F₁.natDegree F₂.natDegree,
    coeff_mul_monic_top h₁ (by omega) hR₂_lt]

private theorem powerBasis'_reindex_repr_mk {K : Type*} [Field K] {F : K[X]} (hF : F.Monic)
    (P : K[X]) (i : Fin F.natDegree) :
    ((AdjoinRoot.powerBasis' hF).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hF))).repr
      (AdjoinRoot.mk F P) i = (P %ₘ F).coeff i.1 := by
  let b := (AdjoinRoot.powerBasis' hF).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hF))
  have hdiv := (Polynomial.modByMonic_add_div P F).symm
  have hmk : AdjoinRoot.mk F P = AdjoinRoot.mk F (P %ₘ F) := by
    conv_lhs => rw [hdiv]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  change b.repr (AdjoinRoot.mk F P) i = (P %ₘ F).coeff i.1
  rw [hmk]
  set rem := P %ₘ F
  have hlt : rem.natDegree < F.natDegree ∨ rem = 0 := by
    by_cases h0 : rem = 0
    · exact Or.inr h0
    · left
      have hF1 : F ≠ 1 := by
        intro h1; have := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        rw [h1, natDegree_one] at this; omega
      exact natDegree_modByMonic_lt _ hF hF1
  have hsum : AdjoinRoot.mk F rem = ∑ k : Fin F.natDegree, rem.coeff k.1 • b k := by
    rcases hlt with hdeg | hr0
    · conv_lhs => rw [rem.as_sum_range' F.natDegree hdeg]
      rw [map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      have hbk : b k = AdjoinRoot.root F ^ k.1 := by
        have h1 : b k = (AdjoinRoot.powerBasis' hF).basis ((finCongr (AdjoinRoot.powerBasis'_dim hF)).symm k) :=
          Module.Basis.reindex_apply _ _ k
        rw [h1, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen hF]; rfl
      rw [hbk, Algebra.smul_def]; rfl
    · simp [hr0]
  rw [hsum, map_sum]
  have hsum_apply : ∀ (s : Finset (Fin F.natDegree)) (f : Fin F.natDegree → (Fin F.natDegree →₀ K)),
      (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  rw [hsum_apply, Finset.sum_eq_single i]
  · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro k _ hne
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
  · intro h; exact absurd (mem_univ i) h

/-- Additivity of `Algebra.trace` on `AdjoinRoot (F₁ * F₂)` for monic `F₁, F₂` over a field `K`. -/
theorem trace_adjoinRoot_mul {K : Type*} [Field K] {F₁ F₂ : K[X]} (h₁ : F₁.Monic) (h₂ : F₂.Monic)
    (G : K[X]) :
    Algebra.trace K (AdjoinRoot (F₁ * F₂)) (AdjoinRoot.mk (F₁ * F₂) G) =
      Algebra.trace K (AdjoinRoot F₁) (AdjoinRoot.mk F₁ G) +
      Algebra.trace K (AdjoinRoot F₂) (AdjoinRoot.mk F₂ G) := by
  classical
  have h₁₂ : (F₁ * F₂).Monic := h₁.mul h₂
  set d₁ := F₁.natDegree
  set d₂ := F₂.natDegree
  have hd : (F₁ * F₂).natDegree = d₁ + d₂ := h₁.natDegree_mul h₂
  let toFun : AdjoinRoot (F₁ * F₂) →ₗ[K] (Fin d₁ ⊕ Fin d₂ → K) :=
    { toFun := fun z =>
        let r12 := AdjoinRoot.modByMonicHom h₁₂ z
        Sum.elim (fun i => (r12 %ₘ F₁).coeff i.1) (fun j => (r12 /ₘ F₁).coeff j.1)
      map_add' := fun x y => by
        ext s; cases s with
        | inl i => simp [map_add, add_modByMonic]
        | inr j => simp [map_add, add_divByMonic]
      map_smul' := fun c x => by
        ext s; cases s with
        | inl i => simp [map_smul, smul_modByMonic]
        | inr j => simp [map_smul, smul_divByMonic] }
  let invFun : (Fin d₁ ⊕ Fin d₂ → K) →ₗ[K] AdjoinRoot (F₁ * F₂) :=
    { toFun := fun v =>
        AdjoinRoot.mk (F₁ * F₂)
          (∑ i : Fin d₁, C (v (Sum.inl i)) * X ^ i.1 +
           F₁ * ∑ j : Fin d₂, C (v (Sum.inr j)) * X ^ j.1)
      map_add' := fun u v => by
        rw [← map_add]
        congr 1
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]
        ring
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
          mul_left_comm F₁, ← mul_add, AdjoinRoot.mk_C, RingHom.id_apply, Algebra.smul_def,
          AdjoinRoot.algebraMap_eq] }
  have hpoly_deg_lt : ∀ (n : ℕ) (f : Fin n → K),
      (∑ i : Fin n, C (f i) * X ^ i.1).degree < (n : WithBot ℕ) := by
    intro n f
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ => by
      by_cases hc : f i = 0
      · rw [hc, map_zero, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_C_mul_X_pow i.1 hc]; exact WithBot.coe_lt_coe.mpr i.2
  have hpoly_coeff : ∀ (n : ℕ) (f : Fin n → K) (k : Fin n),
      (∑ i : Fin n, C (f i) * X ^ i.1).coeff k.1 = f k := by
    intro n f k
    have hcsum : (∑ i : Fin n, C (f i) * X ^ i.1).coeff k.1 =
        ∑ i : Fin n, (C (f i) * X ^ i.1).coeff k.1 :=
      map_sum (Polynomial.lcoeff K k.1) _ _
    rw [hcsum, Finset.sum_eq_single k]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro i _ hne
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (fun h => hne (Fin.ext h.symm)), mul_zero]
    · intro h; exact absurd (mem_univ k) h
  have hleft : ∀ x, invFun (toFun x) = x := by
    intro x
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
    set r12 := P %ₘ (F₁ * F₂)
    have hr12 : AdjoinRoot.modByMonicHom h₁₂ (AdjoinRoot.mk (F₁ * F₂) P) = r12 :=
      AdjoinRoot.modByMonicHom_mk h₁₂ P
    have hsum1 : ∑ i : Fin d₁, C ((r12 %ₘ F₁).coeff i.1) * X ^ i.1 = r12 %ₘ F₁ := by
      ext k
      by_cases hk : k < d₁
      · exact hpoly_coeff d₁ (fun i => (r12 %ₘ F₁).coeff i.1) ⟨k, hk⟩
      · have hdeg1 : (r12 %ₘ F₁).degree < (d₁ : WithBot ℕ) := by
          rw [← degree_eq_natDegree h₁.ne_zero]; exact degree_modByMonic_lt r12 h₁
        have hk' : d₁ ≤ k := by omega
        have hd1k : (d₁ : WithBot ℕ) ≤ (k : WithBot ℕ) := WithBot.coe_le_coe.mpr hk'
        have hlhs : (∑ i : Fin d₁, C ((r12 %ₘ F₁).coeff i.1) * X ^ i.1).coeff k = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hpoly_deg_lt d₁ _) hd1k)
        have hrhs : (r12 %ₘ F₁).coeff k = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg1 hd1k)
        rw [hlhs, hrhs]
    have hsum2 : ∑ j : Fin d₂, C ((r12 /ₘ F₁).coeff j.1) * X ^ j.1 = r12 /ₘ F₁ := by
      have hdeg2 : (r12 /ₘ F₁).degree < (d₂ : WithBot ℕ) := by
        by_cases hq0 : r12 /ₘ F₁ = 0
        · rw [hq0, degree_zero]; exact WithBot.bot_lt_coe _
        · have hdeg12 : r12.degree < ((d₁ + d₂ : ℕ) : WithBot ℕ) := by
            rw [← hd, ← degree_eq_natDegree h₁₂.ne_zero]; exact degree_modByMonic_lt P h₁₂
          have hdiv := modByMonic_add_div r12 F₁
          have hdeg_rem : (r12 %ₘ F₁).degree < (d₁ : WithBot ℕ) := by
            rw [← degree_eq_natDegree h₁.ne_zero]; exact degree_modByMonic_lt r12 h₁
          have hdeg_mul : (F₁ * (r12 /ₘ F₁)).degree < ((d₁ + d₂ : ℕ) : WithBot ℕ) := by
            rw [show F₁ * (r12 /ₘ F₁) = r12 - r12 %ₘ F₁ by linear_combination hdiv]
            exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdeg12 (lt_of_lt_of_le hdeg_rem (WithBot.coe_le_coe.mpr (Nat.le_add_right d₁ d₂))))
          rw [degree_mul, degree_eq_natDegree h₁.ne_zero, degree_eq_natDegree hq0] at hdeg_mul
          rw [degree_eq_natDegree hq0]
          have hlt : d₁ + (r12 /ₘ F₁).natDegree < d₁ + d₂ := by exact_mod_cast hdeg_mul
          have hlt' : (r12 /ₘ F₁).natDegree < d₂ := by omega
          exact WithBot.coe_lt_coe.mpr hlt'
      ext k
      by_cases hk : k < d₂
      · exact hpoly_coeff d₂ (fun j => (r12 /ₘ F₁).coeff j.1) ⟨k, hk⟩
      · have hk' : d₂ ≤ k := by omega
        have hd2k : (d₂ : WithBot ℕ) ≤ (k : WithBot ℕ) := WithBot.coe_le_coe.mpr hk'
        have hlhs : (∑ j : Fin d₂, C ((r12 /ₘ F₁).coeff j.1) * X ^ j.1).coeff k = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hpoly_deg_lt d₂ _) hd2k)
        have hrhs : (r12 /ₘ F₁).coeff k = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg2 hd2k)
        rw [hlhs, hrhs]
    change AdjoinRoot.mk (F₁ * F₂)
      (∑ i : Fin d₁, C ((AdjoinRoot.modByMonicHom h₁₂ (AdjoinRoot.mk (F₁ * F₂) P) %ₘ F₁).coeff i.1) * X ^ i.1 +
       F₁ * ∑ j : Fin d₂, C ((AdjoinRoot.modByMonicHom h₁₂ (AdjoinRoot.mk (F₁ * F₂) P) /ₘ F₁).coeff j.1) * X ^ j.1) =
      AdjoinRoot.mk (F₁ * F₂) P
    rw [hr12, hsum1, hsum2, modByMonic_add_div]
    have hdivP := (modByMonic_add_div P (F₁ * F₂)).symm
    conv_rhs => rw [hdivP]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hright : ∀ v, toFun (invFun v) = v := by
    intro v
    set P₁ := ∑ i : Fin d₁, C (v (Sum.inl i)) * X ^ i.1
    set P₂ := ∑ j : Fin d₂, C (v (Sum.inr j)) * X ^ j.1
    have hdeg1 : P₁.degree < F₁.degree := by
      rw [degree_eq_natDegree h₁.ne_zero]; exact hpoly_deg_lt d₁ _
    have hdeg2 : P₂.degree < F₂.degree := by
      rw [degree_eq_natDegree h₂.ne_zero]; exact hpoly_deg_lt d₂ _
    have hdeg12 : (P₁ + F₁ * P₂).degree < (F₁ * F₂).degree := by
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_lt_of_le hdeg1 (by
          rw [degree_mul, degree_eq_natDegree h₁.ne_zero, degree_eq_natDegree h₂.ne_zero]
          exact_mod_cast Nat.le_add_right d₁ d₂)
      · by_cases hP₂0 : P₂ = 0
        · rw [hP₂0, mul_zero, degree_zero, degree_eq_natDegree h₁₂.ne_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_mul, degree_eq_natDegree h₁.ne_zero, degree_eq_natDegree h₂.ne_zero,
            degree_eq_natDegree hP₂0]
          have hlt2 : P₂.natDegree < d₂ := by
            rw [degree_eq_natDegree hP₂0, degree_eq_natDegree h₂.ne_zero] at hdeg2
            exact_mod_cast hdeg2
          exact_mod_cast (by omega : d₁ + P₂.natDegree < d₁ + d₂)
    have hmod12 : AdjoinRoot.modByMonicHom h₁₂ (invFun v) = P₁ + F₁ * P₂ := by
      change (P₁ + F₁ * P₂) %ₘ (F₁ * F₂) = P₁ + F₁ * P₂
      exact (modByMonic_eq_self_iff h₁₂).mpr hdeg12
    have hmod1 : (P₁ + F₁ * P₂) %ₘ F₁ = P₁ := by
      rw [add_modByMonic, mul_modByMonic_eq_zero h₁, add_zero, (modByMonic_eq_self_iff h₁).mpr hdeg1]
    have hdiv1 : (P₁ + F₁ * P₂) /ₘ F₁ = P₂ := by
      rw [add_divByMonic, divByMonic_eq_zero_iff h₁ |>.mpr hdeg1, zero_add,
        mul_divByMonic_cancel_left P₂ h₁]
    ext s
    cases s with
    | inl i =>
      change ((AdjoinRoot.modByMonicHom h₁₂ (invFun v)) %ₘ F₁).coeff i.1 = v (Sum.inl i)
      rw [hmod12, hmod1]; exact hpoly_coeff d₁ _ i
    | inr j =>
      change ((AdjoinRoot.modByMonicHom h₁₂ (invFun v)) /ₘ F₁).coeff j.1 = v (Sum.inr j)
      rw [hmod12, hdiv1]; exact hpoly_coeff d₂ _ j
  let equiv : AdjoinRoot (F₁ * F₂) ≃ₗ[K] (Fin d₁ ⊕ Fin d₂ → K) :=
    LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)
  let b : Module.Basis (Fin d₁ ⊕ Fin d₂) K (AdjoinRoot (F₁ * F₂)) :=
    Module.Basis.ofEquivFun equiv
  let b₁ := (AdjoinRoot.powerBasis' h₁).basis
  let b₂ := (AdjoinRoot.powerBasis' h₂).basis
  have hdim1 : (AdjoinRoot.powerBasis' h₁).dim = d₁ := AdjoinRoot.powerBasis'_dim h₁
  have hdim2 : (AdjoinRoot.powerBasis' h₂).dim = d₂ := AdjoinRoot.powerBasis'_dim h₂
  let b₁' : Module.Basis (Fin d₁) K (AdjoinRoot F₁) := b₁.reindex (finCongr hdim1)
  let b₂' : Module.Basis (Fin d₂) K (AdjoinRoot F₂) := b₂.reindex (finCongr hdim2)
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b₁',
    Algebra.trace_eq_matrix_trace b₂']
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Algebra.leftMulMatrix_eq_repr_mul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    have hbi : b (Sum.inl i) = AdjoinRoot.mk (F₁ * F₂) (X ^ i.1) := by
      apply equiv.injective
      ext s
      have hrep : equiv (b (Sum.inl i)) s = Finsupp.single (Sum.inl i) (1 : K) s := by
        simpa [b] using congrArg (fun f : (Fin d₁ ⊕ Fin d₂) →₀ K => f s) (b.repr_self (Sum.inl i))
      rw [hrep]
      have hdeg_xi : (X ^ i.1 : K[X]).degree < (F₁ * F₂).degree := by
        rw [degree_X_pow, degree_eq_natDegree h₁₂.ne_zero, hd]
        exact_mod_cast (by have := i.2; omega : i.1 < d₁ + d₂)
      have hdeg_xi1 : (X ^ i.1 : K[X]).degree < F₁.degree := by
        rw [degree_X_pow, degree_eq_natDegree h₁.ne_zero]
        exact_mod_cast i.2
      change _ = (toFun (AdjoinRoot.mk (F₁ * F₂) (X ^ i.1))) s
      dsimp only [toFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff h₁₂).mpr hdeg_xi]
      cases s with
      | inl k =>
        simp only [Sum.elim_inl, (modByMonic_eq_self_iff h₁).mpr hdeg_xi1, coeff_X_pow,
          Finsupp.single_apply]
        by_cases hki : i = k
        · subst hki; simp
        · have hk1 : k.1 ≠ i.1 := fun h => hki (Fin.ext h.symm)
          have h2 : ¬Sum.inl i = (Sum.inl k : Fin d₁ ⊕ Fin d₂) := fun h => hki (Sum.inl.inj h)
          simp [hk1, h2]
      | inr j =>
        simp only [Sum.elim_inr, (divByMonic_eq_zero_iff h₁).mpr hdeg_xi1, coeff_zero,
          Finsupp.single_apply, Sum.inl_ne_inr, ↓reduceIte]
    have hbi1 : b₁' i = AdjoinRoot.mk F₁ (X ^ i.1) := by
      have h1 : b₁' i = b₁ ((finCongr hdim1).symm i) := Module.Basis.reindex_apply _ _ i
      rw [h1, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen h₁, map_pow, AdjoinRoot.mk_X]; rfl
    rw [hbi, hbi1, ← map_mul, ← map_mul]
    have hlhs : b.repr (AdjoinRoot.mk (F₁ * F₂) (G * X ^ i.1)) (Sum.inl i) =
        (((G * X ^ i.1) %ₘ (F₁ * F₂)) %ₘ F₁).coeff i.1 := by
      rw [Module.Basis.ofEquivFun_repr_apply]
      change (toFun (AdjoinRoot.mk (F₁ * F₂) (G * X ^ i.1))) (Sum.inl i) = _
      dsimp only [toFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [AdjoinRoot.modByMonicHom_mk]; rfl
    have hmod_eq : ((G * X ^ i.1) %ₘ (F₁ * F₂)) %ₘ F₁ = (G * X ^ i.1) %ₘ F₁ := by
      have hdiv := modByMonic_add_div (G * X ^ i.1) (F₁ * F₂)
      have hsub : (G * X ^ i.1 - (G * X ^ i.1) %ₘ (F₁ * F₂)) %ₘ F₁ = 0 := by
        rw [show G * X ^ i.1 - (G * X ^ i.1) %ₘ (F₁ * F₂) = F₁ * (F₂ * ((G * X ^ i.1) /ₘ (F₁ * F₂))) by
          linear_combination hdiv.symm, mul_modByMonic_eq_zero h₁]
      rw [sub_modByMonic, sub_eq_zero] at hsub
      exact hsub.symm
    have hrhs : b₁'.repr (AdjoinRoot.mk F₁ (G * X ^ i.1)) i = ((G * X ^ i.1) %ₘ F₁).coeff i.1 :=
      powerBasis'_reindex_repr_mk h₁ (G * X ^ i.1) i
    rw [hlhs, hmod_eq, hrhs]
  · refine sum_congr rfl fun j _ => ?_
    have hbj : b (Sum.inr j) = AdjoinRoot.mk (F₁ * F₂) (F₁ * X ^ j.1) := by
      apply equiv.injective
      ext s
      have hrep : equiv (b (Sum.inr j)) s = Finsupp.single (Sum.inr j) (1 : K) s := by
        simpa [b] using congrArg (fun f : (Fin d₁ ⊕ Fin d₂) →₀ K => f s) (b.repr_self (Sum.inr j))
      rw [hrep]
      have hdeg_fx : (F₁ * X ^ j.1 : K[X]).degree < (F₁ * F₂).degree := by
        rw [degree_mul, degree_X_pow, degree_eq_natDegree h₁.ne_zero, degree_eq_natDegree h₁₂.ne_zero, hd]
        exact_mod_cast (by have := j.2; omega : d₁ + j.1 < d₁ + d₂)
      change _ = (toFun (AdjoinRoot.mk (F₁ * F₂) (F₁ * X ^ j.1))) s
      dsimp only [toFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff h₁₂).mpr hdeg_fx]
      cases s with
      | inl i =>
        simp only [Sum.elim_inl, mul_modByMonic_eq_zero h₁, coeff_zero,
          Finsupp.single_apply, Sum.inr_ne_inl, ↓reduceIte]
      | inr k =>
        simp only [Sum.elim_inr, mul_divByMonic_cancel_left _ h₁, coeff_X_pow,
          Finsupp.single_apply]
        by_cases hkj : j = k
        · subst hkj; simp
        · have hk1 : k.1 ≠ j.1 := fun h => hkj (Fin.ext h.symm)
          have h2 : ¬Sum.inr j = (Sum.inr k : Fin d₁ ⊕ Fin d₂) := fun h => hkj (Sum.inr.inj h)
          simp [hk1, h2]
    have hbj2 : b₂' j = AdjoinRoot.mk F₂ (X ^ j.1) := by
      have h1 : b₂' j = b₂ ((finCongr hdim2).symm j) := Module.Basis.reindex_apply _ _ j
      rw [h1, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen h₂, map_pow, AdjoinRoot.mk_X]; rfl
    have hmul : AdjoinRoot.mk (F₁ * F₂) G * b (Sum.inr j) =
        AdjoinRoot.mk (F₁ * F₂) (F₁ * ((G * X ^ j.1) %ₘ F₂)) := by
      rw [hbj, ← map_mul]
      have hdiv := modByMonic_add_div (G * X ^ j.1) F₂
      rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
      refine ⟨(G * X ^ j.1) /ₘ F₂, ?_⟩
      linear_combination F₁ * hdiv.symm
    rw [hmul, hbj2, ← map_mul]
    have hdeg_lt : (F₁ * ((G * X ^ j.1) %ₘ F₂)).degree < (F₁ * F₂).degree := by
      by_cases hr0 : (G * X ^ j.1) %ₘ F₂ = 0
      · rw [hr0, mul_zero, degree_zero, degree_eq_natDegree h₁₂.ne_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_mul, degree_mul, degree_eq_natDegree h₁.ne_zero, degree_eq_natDegree h₂.ne_zero,
          degree_eq_natDegree hr0]
        have hlt2 : ((G * X ^ j.1) %ₘ F₂).degree < F₂.degree := degree_modByMonic_lt _ h₂
        rw [degree_eq_natDegree hr0, degree_eq_natDegree h₂.ne_zero] at hlt2
        have hlt2' : ((G * X ^ j.1) %ₘ F₂).natDegree < d₂ := by exact_mod_cast hlt2
        exact_mod_cast (by omega : d₁ + ((G * X ^ j.1) %ₘ F₂).natDegree < d₁ + d₂)
    have hlhs : b.repr (AdjoinRoot.mk (F₁ * F₂) (F₁ * ((G * X ^ j.1) %ₘ F₂))) (Sum.inr j) =
        ((G * X ^ j.1) %ₘ F₂).coeff j.1 := by
      rw [Module.Basis.ofEquivFun_repr_apply]
      change (toFun (AdjoinRoot.mk (F₁ * F₂) (F₁ * ((G * X ^ j.1) %ₘ F₂)))) (Sum.inr j) = _
      dsimp only [toFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [AdjoinRoot.modByMonicHom_mk]
      change ((F₁ * ((G * X ^ j.1) %ₘ F₂)) %ₘ (F₁ * F₂) /ₘ F₁).coeff j.1 = _
      rw [(modByMonic_eq_self_iff h₁₂).mpr hdeg_lt, mul_divByMonic_cancel_left _ h₁]
    have hrhs : b₂'.repr (AdjoinRoot.mk F₂ (G * X ^ j.1)) j = ((G * X ^ j.1) %ₘ F₂).coeff j.1 :=
      powerBasis'_reindex_repr_mk h₂ (G * X ^ j.1) j
    rw [hlhs, hrhs]

/-- Base-change of `Algebra.trace` on `AdjoinRoot F` along a field hom `φ : K →+* L`. -/
theorem map_trace_adjoinRoot_field {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {F : K[X]} (hF : F.Monic) (G : K[X]) :
    φ (Algebra.trace K (AdjoinRoot F) (AdjoinRoot.mk F G)) =
      Algebra.trace L (AdjoinRoot (F.map φ)) (AdjoinRoot.mk (F.map φ) (G.map φ)) := by
  classical
  have hF' : (F.map φ).Monic := hF.map φ
  have hdeg : (F.map φ).natDegree = F.natDegree := hF.natDegree_map φ
  let bK := (AdjoinRoot.powerBasis' hF).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hF))
  let bL0 := (AdjoinRoot.powerBasis' hF').basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hF'))
  let bL : Module.Basis (Fin F.natDegree) L (AdjoinRoot (F.map φ)) := bL0.reindex (finCongr hdeg)
  rw [Algebra.trace_eq_matrix_trace bK, Algebra.trace_eq_matrix_trace bL]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, Algebra.leftMulMatrix_eq_repr_mul]
  refine sum_congr rfl fun i _ => ?_
  have hbKi : bK i = AdjoinRoot.mk F (X ^ i.1) := by
    have h1 : bK i = (AdjoinRoot.powerBasis' hF).basis ((finCongr (AdjoinRoot.powerBasis'_dim hF)).symm i) :=
      Module.Basis.reindex_apply _ _ i
    rw [h1, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen hF, map_pow, AdjoinRoot.mk_X]; rfl
  have hbLi : bL i = AdjoinRoot.mk (F.map φ) (X ^ i.1) := by
    have h1 : bL i = bL0 ((finCongr hdeg).symm i) := Module.Basis.reindex_apply _ _ i
    have h2 : bL0 ((finCongr hdeg).symm i) =
        (AdjoinRoot.powerBasis' hF').basis ((finCongr (AdjoinRoot.powerBasis'_dim hF')).symm ((finCongr hdeg).symm i)) :=
      Module.Basis.reindex_apply _ _ _
    rw [h1, h2, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen hF', map_pow, AdjoinRoot.mk_X]; rfl
  rw [hbKi, hbLi, ← map_mul, ← map_mul]
  have hlhs : bK.repr (AdjoinRoot.mk F (G * X ^ i.1)) i = ((G * X ^ i.1) %ₘ F).coeff i.1 :=
    powerBasis'_reindex_repr_mk hF (G * X ^ i.1) i
  have hrhs : bL.repr (AdjoinRoot.mk (F.map φ) (G.map φ * X ^ i.1)) i =
      ((G.map φ * X ^ i.1) %ₘ (F.map φ)).coeff i.1 := by
    have hre : bL.repr (AdjoinRoot.mk (F.map φ) (G.map φ * X ^ i.1)) i =
        bL0.repr (AdjoinRoot.mk (F.map φ) (G.map φ * X ^ i.1)) ((finCongr hdeg).symm i) :=
      Module.Basis.repr_reindex_apply (e := finCongr hdeg) bL0 _ i
    rw [hre, powerBasis'_reindex_repr_mk hF' (G.map φ * X ^ i.1) ((finCongr hdeg).symm i)]
    rfl
  rw [hlhs, hrhs, ← coeff_map, Polynomial.map_modByMonic _ hF, Polynomial.map_mul,
    Polynomial.map_pow, map_X]

/-- For EVERY monic polynomial `F` over a field `K` and EVERY `G : K[X]`,
`Algebra.trace K (AdjoinRoot F) (AdjoinRoot.mk F G) = polyTrace F G`! -/
theorem trace_adjoinRoot_eq_polyTrace {K : Type*} [Field K] {F : K[X]} (hF : F.Monic) (G : K[X]) :
    Algebra.trace K (AdjoinRoot F) (AdjoinRoot.mk F G) = polyTrace F G := by
  let L := F.SplittingField
  let φ : K →+* L := algebraMap K L
  apply RingHom.injective φ
  rw [map_trace_adjoinRoot_field φ hF G, polyTrace_map φ hF G]
  have hsplits : (F.map φ).Splits := Polynomial.SplittingField.splits F
  have hHm : (F.map φ).Monic := hF.map φ
  suffices hsuff : ∀ (H : L[X]), H.Splits → H.Monic →
      Algebra.trace L (AdjoinRoot H) (AdjoinRoot.mk H (G.map φ)) = polyTrace H (G.map φ) from
    hsuff (F.map φ) hsplits hHm
  intro H hH_splits hH_m
  induction hn : H.natDegree generalizing H with
  | zero =>
    have hH1 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hH_m hn
    subst hH1
    rw [polyTrace_one]
    have hdim0 : (AdjoinRoot.powerBasis' (monic_one : (1 : L[X]).Monic)).dim = 0 := by
      rw [AdjoinRoot.powerBasis'_dim, natDegree_one]
    let b0 := (AdjoinRoot.powerBasis' (monic_one : (1 : L[X]).Monic)).basis.reindex (finCongr hdim0)
    rw [Algebra.trace_eq_matrix_trace b0]
    simp [Matrix.trace]
  | succ d ih =>
    have hdeg_pos : 0 < H.degree := by rw [degree_eq_natDegree hH_m.ne_zero, hn]; exact_mod_cast Nat.succ_pos d
    obtain ⟨α, hα⟩ := hH_splits.exists_eval_eq_zero (ne_of_gt hdeg_pos)
    obtain ⟨H₁, hH_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hα
    have hH₁m : H₁.Monic := (monic_X_sub_C α).of_mul_monic_left (hH_eq ▸ hH_m)
    have hH₁_deg : H₁.natDegree = d := by
      have := congrArg natDegree hH_eq
      rw [hn, (monic_X_sub_C α).natDegree_mul hH₁m, natDegree_X_sub_C] at this
      omega
    have hH₁_splits : H₁.Splits :=
      hH_splits.of_dvd hH_m.ne_zero ⟨X - C α, by rw [hH_eq, mul_comm]⟩
    rw [hH_eq, trace_adjoinRoot_mul (monic_X_sub_C α) hH₁m (G.map φ),
      polyTrace_mul (monic_X_sub_C α) hH₁m (G.map φ), ih H₁ hH₁_splits hH₁m hH₁_deg, polyTrace_X_sub_C]
    congr 1
    have hmon := monic_X_sub_C α
    let b0 := (AdjoinRoot.powerBasis' hmon).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hmon))
    let b : Module.Basis (Fin 1) L (AdjoinRoot (X - C α)) :=
      b0.reindex (finCongr (natDegree_X_sub_C α))
    rw [Algebra.trace_eq_matrix_trace b]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Algebra.leftMulMatrix_eq_repr_mul]
    have hb0 : b 0 = 1 := by
      have h1 : b 0 = b0 ((finCongr (natDegree_X_sub_C α)).symm 0) := Module.Basis.reindex_apply _ _ 0
      have h2 : b0 ((finCongr (natDegree_X_sub_C α)).symm 0) =
          (AdjoinRoot.powerBasis' hmon).basis
            ((finCongr (AdjoinRoot.powerBasis'_dim hmon)).symm ((finCongr (natDegree_X_sub_C α)).symm 0)) :=
        Module.Basis.reindex_apply _ _ _
      rw [h1, h2, PowerBasis.basis_eq_pow]; simp
    rw [hb0, mul_one]
    have hre : b.repr (AdjoinRoot.mk (X - C α) (G.map φ)) 0 =
        b0.repr (AdjoinRoot.mk (X - C α) (G.map φ)) ((finCongr (natDegree_X_sub_C α)).symm 0) :=
      Module.Basis.repr_reindex_apply (e := finCongr (natDegree_X_sub_C α)) b0 _ 0
    rw [hre, powerBasis'_reindex_repr_mk hmon (G.map φ)]
    change ((G.map φ) %ₘ (X - C α)).coeff 0 = (G.map φ).eval α
    rw [modByMonic_X_sub_C_eq_C_eval, coeff_C_zero]

end K4B

/-! ### 3C. Exact algebraic residue identity in `ℚ_[r][X]` -/

section K4C

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- Partial-fraction sum of top coefficients vanishes when `deg R + 2 ≤ deg F + deg H`. -/
theorem partial_fraction_coeff_sum_zero {K : Type*} [Field K] {F H R H_inv F_inv : K[X]}
    (hF : F.Monic) (hH : H.Monic) (hF1 : 1 ≤ F.natDegree) (hH1 : 1 ≤ H.natDegree)
    (hHinv : F ∣ H * H_inv - 1) (hFinv : H ∣ F * F_inv - 1)
    (hRdeg : R = 0 ∨ R.natDegree + 2 ≤ F.natDegree + H.natDegree) :
    ((R * H_inv) %ₘ F).coeff (F.natDegree - 1) + ((R * F_inv) %ₘ H).coeff (H.natDegree - 1) = 0 := by
  set A := (R * H_inv) %ₘ F
  set B := (R * F_inv) %ₘ H
  have hA_lt : A = 0 ∨ A.natDegree < F.natDegree := by
    by_cases h0 : A = 0
    · exact Or.inl h0
    · exact Or.inr (natDegree_modByMonic_lt _ hF (by intro h; rw [h, natDegree_one] at hF1; omega))
  have hB_lt : B = 0 ∨ B.natDegree < H.natDegree := by
    by_cases h0 : B = 0
    · exact Or.inl h0
    · exact Or.inr (natDegree_modByMonic_lt _ hH (by intro h; rw [h, natDegree_one] at hH1; omega))
  have hcop : IsCoprime F H := by
    obtain ⟨q, hq⟩ := hHinv
    exact ⟨-q, H_inv, by linear_combination hq⟩
  have hdvdF : F ∣ A * H + B * F - R := by
    have hdivA := modByMonic_add_div (R * H_inv) F
    obtain ⟨qH, hqH⟩ := hHinv
    refine ⟨B - H * ((R * H_inv) /ₘ F) + R * qH, ?_⟩
    linear_combination H * hdivA + R * hqH
  have hdvdH : H ∣ A * H + B * F - R := by
    have hdivB := modByMonic_add_div (R * F_inv) H
    obtain ⟨qF, hqF⟩ := hFinv
    refine ⟨A - F * ((R * F_inv) /ₘ H) + R * qF, ?_⟩
    linear_combination F * hdivB + R * hqF
  have hdvdFH : F * H ∣ A * H + B * F - R := hcop.mul_dvd hdvdF hdvdH
  have hdeg_diff : (A * H + B * F - R).degree < (F * H).degree := by
    have hFH_ne : F * H ≠ 0 := (hF.mul hH).ne_zero
    have hFH_deg : (F * H).degree = (F.natDegree + H.natDegree : ℕ) := by
      rw [degree_eq_natDegree hFH_ne, hF.natDegree_mul hH]
    rw [hFH_deg]
    have hAH : (A * H).degree < (F.natDegree + H.natDegree : ℕ) := by
      rcases hA_lt with h0 | hlt
      · rw [h0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
      · by_cases hA0 : A = 0
        · rw [hA0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_eq_natDegree hA0, degree_eq_natDegree hH.ne_zero]
          exact_mod_cast (by omega : A.natDegree + H.natDegree < F.natDegree + H.natDegree)
    have hBF : (B * F).degree < (F.natDegree + H.natDegree : ℕ) := by
      rcases hB_lt with h0 | hlt
      · rw [h0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
      · by_cases hB0 : B = 0
        · rw [hB0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_eq_natDegree hB0, degree_eq_natDegree hF.ne_zero]
          exact_mod_cast (by omega : B.natDegree + F.natDegree < F.natDegree + H.natDegree)
    have hRlt : R.degree < (F.natDegree + H.natDegree : ℕ) := by
      rcases hRdeg with rfl | hle
      · rw [degree_zero]; exact WithBot.bot_lt_coe _
      · by_cases hR0 : R = 0
        · rw [hR0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree hR0]; exact_mod_cast (by omega : R.natDegree < F.natDegree + H.natDegree)
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt hAH hBF)) hRlt)
  have hEq : A * H + B * F = R := by
    by_contra hne
    have hsub_ne : A * H + B * F - R ≠ 0 := sub_ne_zero.mpr hne
    have hle := degree_le_of_dvd hdvdFH hsub_ne
    exact not_lt_of_ge hle hdeg_diff
  have htop : (A * H + B * F).coeff (F.natDegree + H.natDegree - 1) = 0 := by
    rw [hEq]
    rcases hRdeg with rfl | hle
    · simp
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_add, coeff_mul_monic_top hH hF1 hA_lt,
    add_comm F.natDegree H.natDegree, coeff_mul_monic_top hF hH1 hB_lt] at htop
  exact htop

private theorem ring_helper_Gpoly_term {R : Type*} [CommRing R]
    (u u' rp rp' α c2s cs rp2s rp2s1 us us1 : R)
    (hmul : α * c2s = 2) (hUsub : u * us1 = us) (h2s : 2 * cs + 1 = c2s)
    (hpow_rp : rp2s1 = rp2s * rp) :
    2 * u * (α * (c2s * rp2s * rp' * us + rp2s1 * (cs * us1 * u'))) + u' * (α * rp2s1 * us) =
      2 * (2 * u * rp' + u' * rp) * (rp2s * us) := by
  calc 2 * u * (α * (c2s * rp2s * rp' * us + rp2s1 * (cs * us1 * u'))) + u' * (α * rp2s1 * us)
      = 2 * (α * c2s) * u * rp' * (rp2s * us) + α * (2 * cs) * u' * rp2s1 * (u * us1) +
          α * u' * rp2s1 * us := by ring
    _ = 2 * (α * c2s) * u * rp' * (rp2s * us) + (α * (2 * cs + 1)) * u' * rp2s1 * us := by
          rw [hUsub]; ring
    _ = 2 * 2 * u * rp' * (rp2s * us) + 2 * u' * (rp2s * rp) * us := by
          rw [h2s, hmul, hpow_rp]
    _ = 2 * (2 * u * rp' + u' * rp) * (rp2s * us) := by ring

/-- Exact telescoping differential identity for `numF = ∑_{k=0}^{M-1} c_{m,k} A^k X^m U^{M-1-k}`. -/
theorem telescoping_numF (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) {M : ℕ} (hM : 1 ≤ M) :
    let U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
    let numF : ℚ_[r][X] := ∑ k ∈ range M, C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * U ^ (M - 1 - k)
    2 * U * numF.derivative - C ((2 * M - 1 : ℕ) : ℚ_[r]) * U.derivative * numF =
      2 * X ^ (m - 1) * U ^ M - C (2 * kappaQ r A m M) * X ^ (m - 1) := by
  intro U numF
  have hm1 := (mem_Icc.1 hm).1
  have hU_der : U.derivative = C (r : ℚ_[r]) * X ^ (r - 1) := by
    dsimp only [U]; simp [derivative_X_pow, map_natCast]
  have hXU' : X * U.derivative = C (r : ℚ_[r]) * (U - C (A : ℚ_[r])) := by
    rw [hU_der, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hr.out.one_le]
    dsimp only [U]; ring
  have hterm : ∀ k ∈ range M,
      2 * U * (C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * U ^ (M - 1 - k)).derivative -
        C ((2 * M - 1 : ℕ) : ℚ_[r]) * U.derivative *
          (C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * U ^ (M - 1 - k)) =
      C (cCoeffQ r m k * (2 * (m : ℚ_[r]) - ((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ k) *
          X ^ (m - 1) * U ^ (M - k) +
        C (cCoeffQ r m k * (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ (k + 1)) *
          X ^ (m - 1) * U ^ (M - 1 - k) := by
    intro k hk
    have hk_lt : k < M := mem_range.mp hk
    set c : ℚ_[r] := cCoeffQ r m k * (A : ℚ_[r]) ^ k
    have hXm : (X : ℚ_[r][X]) ^ m = X ^ (m - 1) * X := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
    have hUMk : U ^ (M - k) = U * U ^ (M - 1 - k) := by
      rw [← pow_succ', show M - 1 - k + 1 = M - k by omega]
    have hder : 2 * U * (C c * X ^ m * U ^ (M - 1 - k)).derivative =
        C c * (2 * C (m : ℚ_[r]) * X ^ (m - 1) * U * U ^ (M - 1 - k) +
          2 * C ((M - 1 - k : ℕ) : ℚ_[r]) * X ^ m * U.derivative * U ^ (M - 1 - k)) := by
      rw [mul_assoc (C c), derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_mul, derivative_X_pow, derivative_pow]
      by_cases h0 : M - 1 - k = 0
      · rw [h0]; simp; ring
      · have hUsub : U * U ^ (M - 1 - k - 1) = U ^ (M - 1 - k) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        generalize (C c : ℚ_[r][X]) = gC
        generalize (C (m : ℚ_[r]) : ℚ_[r][X]) = gM
        generalize (C ((M - 1 - k : ℕ) : ℚ_[r]) : ℚ_[r][X]) = gK
        generalize ((X : ℚ_[r][X]) ^ (m - 1)) = gXm1
        generalize ((X : ℚ_[r][X]) ^ m) = gXm
        generalize U.derivative = gU'
        generalize U ^ (M - 1 - k - 1) = gUs1 at hUsub ⊢
        generalize U ^ (M - 1 - k) = gUs at hUsub ⊢
        calc 2 * U * (gC * (gM * gXm1 * gUs + gXm * (gK * gUs1 * gU')))
            = gC * (2 * gM * gXm1 * U * gUs + 2 * gK * gXm * gU' * (U * gUs1)) := by ring
          _ = _ := by rw [hUsub]
    rw [hder]
    have h2M : (2 * ((M - 1 - k : ℕ) : ℚ_[r]) - ((2 * M - 1 : ℕ) : ℚ_[r])) =
        -(((2 * k + 1 : ℕ) : ℚ_[r])) := by
      have h2 : 2 * (M - 1 - k) + (2 * k + 1) = 2 * M - 1 := by omega
      have h2Q : ((2 * (M - 1 - k) + (2 * k + 1) : ℕ) : ℚ_[r]) = ((2 * M - 1 : ℕ) : ℚ_[r]) := by
        exact_mod_cast h2
      push_cast at h2Q ⊢
      linear_combination h2Q
    have hC1 : C (cCoeffQ r m k * (2 * (m : ℚ_[r]) - ((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ k) =
        C c * (2 * C (m : ℚ_[r]) - C (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r]))) := by
      dsimp only [c]; simp only [map_mul, map_sub, map_ofNat]; ring
    have hC2 : C (cCoeffQ r m k * (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ (k + 1)) =
        C c * (C (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * C (A : ℚ_[r])) := by
      dsimp only [c]; rw [pow_succ]; simp only [map_mul]; ring
    rw [hC1, hC2, hUMk]
    have hC2M : 2 * C ((M - 1 - k : ℕ) : ℚ_[r]) - C ((2 * M - 1 : ℕ) : ℚ_[r]) =
        -C (((2 * k + 1 : ℕ) : ℚ_[r])) := by
      rw [← map_ofNat C 2, ← map_mul, ← map_sub, h2M, map_neg]
    have hCkr : C (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) =
        C (((2 * k + 1 : ℕ) : ℚ_[r])) * C (r : ℚ_[r]) := map_mul C _ _
    rw [hCkr]
    generalize (C c : ℚ_[r][X]) = gC
    generalize (C (m : ℚ_[r]) : ℚ_[r][X]) = gM
    generalize (C ((M - 1 - k : ℕ) : ℚ_[r]) : ℚ_[r][X]) = gK at hC2M ⊢
    generalize (C ((2 * M - 1 : ℕ) : ℚ_[r]) : ℚ_[r][X]) = g2M at hC2M ⊢
    generalize (C (((2 * k + 1 : ℕ) : ℚ_[r])) : ℚ_[r][X]) = g2k at hC2M ⊢
    generalize (C (r : ℚ_[r]) : ℚ_[r][X]) = gR at hXU' ⊢
    generalize (C (A : ℚ_[r]) : ℚ_[r][X]) = gA at hXU' ⊢
    generalize ((X : ℚ_[r][X]) ^ (m - 1)) = gXm1 at hXm ⊢
    generalize ((X : ℚ_[r][X]) ^ m) = gXm at hXm ⊢
    generalize U.derivative = gU' at hXU' ⊢
    generalize U ^ (M - 1 - k) = gUs
    calc gC * (2 * gM * gXm1 * U * gUs + 2 * gK * gXm * gU' * gUs) - g2M * gU' * (gC * gXm * gUs)
        = gC * (2 * gM * gXm1 * U * gUs + (2 * gK - g2M) * (gXm1 * (X * gU')) * gUs) := by
            rw [hXm]; ring
      _ = gC * (2 * gM * gXm1 * U * gUs + (-g2k) * (gXm1 * (gR * (U - gA))) * gUs) := by
            rw [hC2M, hXU']
      _ = gC * (2 * gM - g2k * gR) * gXm1 * (U * gUs) + gC * (g2k * gR * gA) * gXm1 * gUs := by ring
  -- Sum `hterm` over `k ∈ range M` and telescope!
  have hsum : 2 * U * numF.derivative - C ((2 * M - 1 : ℕ) : ℚ_[r]) * U.derivative * numF =
      ∑ k ∈ range M,
        (C (cCoeffQ r m k * (2 * (m : ℚ_[r]) - ((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ k) *
            X ^ (m - 1) * U ^ (M - k) +
         C (cCoeffQ r m k * (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ (k + 1)) *
            X ^ (m - 1) * U ^ (M - 1 - k)) := by
    dsimp only [numF]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun k hk => hterm k hk
  rw [hsum, Finset.sum_add_distrib]
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, pow_zero]
  set S₁ : ℚ_[r][X] := ∑ j ∈ range M',
    C (cCoeffQ r m (j + 1) * (2 * (m : ℚ_[r]) - ((2 * (j + 1) + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) *
        (A : ℚ_[r]) ^ (j + 1)) * X ^ (m - 1) * U ^ (M' + 1 - (j + 1))
  set S₂ : ℚ_[r][X] := ∑ j ∈ range M',
    C (cCoeffQ r m j * (((2 * j + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ (j + 1)) *
        X ^ (m - 1) * U ^ (M' - j)
  have hcancel : S₁ + S₂ = 0 := by
    dsimp only [S₁, S₂]
    rw [← Finset.sum_add_distrib]
    refine sum_eq_zero fun j _ => ?_
    rw [show M' + 1 - (j + 1) = M' - j by omega, ← add_mul, ← add_mul, ← map_add,
      show cCoeffQ r m (j + 1) * (2 * (m : ℚ_[r]) - ((2 * (j + 1) + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) *
            (A : ℚ_[r]) ^ (j + 1) +
          cCoeffQ r m j * (((2 * j + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ (j + 1) =
        (cCoeffQ r m (j + 1) * (2 * (m : ℚ_[r]) - ((2 * (j + 1) + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) +
          cCoeffQ r m j * (((2 * j + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r]))) * (A : ℚ_[r]) ^ (j + 1) by ring,
      cCoeffQ_succ_mul r hm j, zero_mul, map_zero, zero_mul, zero_mul]
  have hfirst : cCoeffQ r m 0 * (2 * (m : ℚ_[r]) - ((2 * 0 + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) = 2 := by
    simpa only [mul_zero, zero_add, Nat.cast_one, one_mul] using cCoeffQ_zero_mul r hm
  have hlast : cCoeffQ r m M' * (((2 * M' + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * (A : ℚ_[r]) ^ (M' + 1) =
      -(2 * kappaQ r A m (M' + 1)) := by
    have := cCoeffQ_last_mul r A hm (show 1 ≤ M' + 1 by omega)
    simpa only [Nat.add_sub_cancel, neg_mul] using this
  rw [hfirst, hlast, map_ofNat, map_neg]
  linear_combination hcancel

/-- Exact congruence for `G_poly` modulo `U^M`. -/
theorem Gpoly_deriv_mod (A : ℤ) {p q inv_p : ℚ_[r][X]} {M : ℕ} (hM : 1 ≤ M)
    (hinv_p : (X ^ r + C (A : ℚ_[r])) ^ M ∣ p * inv_p - 1) :
    let U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
    let N : ℚ_[r][X] := p ^ 2 - q ^ 2 * U
    let Rp : ℚ_[r][X] := q * inv_p
    let Gpoly : ℚ_[r][X] := ∑ s ∈ range M, C ((2 : ℚ_[r]) * ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹) * Rp ^ (2 * s + 1) * U ^ s
    let bracket : ℚ_[r][X] := 2 * (q.derivative * p - q * p.derivative) * U + q * p * U.derivative
    U ^ M ∣ N * (2 * U * Gpoly.derivative + U.derivative * Gpoly) - 2 * bracket := by
  intro U N Rp Gpoly bracket
  have hterm : ∀ s ∈ range M,
      2 * U * (C ((2 : ℚ_[r]) * ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹) * Rp ^ (2 * s + 1) * U ^ s).derivative +
        U.derivative * (C ((2 : ℚ_[r]) * ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹) * Rp ^ (2 * s + 1) * U ^ s) =
      2 * (2 * U * Rp.derivative + U.derivative * Rp) * (Rp ^ 2 * U) ^ s := by
    intro s _
    set α : ℚ_[r][X] := C ((2 : ℚ_[r]) * ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹)
    have hs_ne : ((2 * s + 1 : ℕ) : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul_inv : α * C ((2 * s + 1 : ℕ) : ℚ_[r]) = 2 := by
      dsimp only [α]; rw [← map_mul, mul_assoc, inv_mul_cancel₀ hs_ne, mul_one, map_ofNat]
    have hpow_Rp : Rp ^ (2 * s + 1) = Rp ^ (2 * s) * Rp := pow_succ Rp (2 * s)
    have hpow_sq : (Rp ^ 2 * U) ^ s = Rp ^ (2 * s) * U ^ s := by rw [mul_pow, ← pow_mul]
    rw [mul_assoc α, derivative_mul, show α.derivative = 0 from derivative_C, zero_mul, zero_add,
      derivative_mul, derivative_pow, derivative_pow, hpow_sq]
    by_cases hs0 : s = 0
    · subst hs0
      have hα2 : α = 2 := by
        dsimp only [α]
        rw [show ((2 * 0 + 1 : ℕ) : ℚ_[r]) = 1 by simp, inv_one, mul_one, map_ofNat]
      simp [hα2]; ring
    · have hUsub : U * U ^ (s - 1) = U ^ s := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2s : 2 * C (s : ℚ_[r]) + 1 = C ((2 * s + 1 : ℕ) : ℚ_[r]) := by
        rw [show ((2 * s + 1 : ℕ) : ℚ_[r]) = 2 * (s : ℚ_[r]) + 1 by push_cast; ring,
          map_add, map_mul, map_ofNat, map_one]
      have hsub1 : 2 * s + 1 - 1 = 2 * s := Nat.add_sub_cancel (2 * s) 1
      rw [hsub1, ← mul_assoc α (Rp ^ (2 * s + 1)) (U ^ s)]
      exact ring_helper_Gpoly_term U U.derivative Rp Rp.derivative α
        (C ((2 * s + 1 : ℕ) : ℚ_[r])) (C (s : ℚ_[r])) (Rp ^ (2 * s)) (Rp ^ (2 * s + 1))
        (U ^ s) (U ^ (s - 1)) hmul_inv hUsub h2s hpow_Rp
  have hGder : 2 * U * Gpoly.derivative + U.derivative * Gpoly =
      2 * (2 * U * Rp.derivative + U.derivative * Rp) * ∑ s ∈ range M, (Rp ^ 2 * U) ^ s := by
    dsimp only [Gpoly]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact sum_congr rfl fun s hs => hterm s hs
  -- Check `U^M ∣ p^2 * (2 U Rp' + U' Rp) - bracket`!
  have hRp_der : U ^ M ∣ p ^ 2 * (2 * U * Rp.derivative + U.derivative * Rp) - bracket := by
    obtain ⟨w, hw⟩ := hinv_p
    have hpinv : p * inv_p = 1 + U ^ M * w := by linear_combination hw
    have hder_pinv : p.derivative * inv_p + p * inv_p.derivative =
        C (M : ℚ_[r]) * U ^ (M - 1) * U.derivative * w + U ^ M * w.derivative := by
      have h := congrArg Polynomial.derivative hpinv
      rw [derivative_mul, derivative_add, derivative_one, zero_add, derivative_mul, derivative_pow] at h
      exact h
    have hU_der_pinv : U ^ M ∣ U * (p.derivative * inv_p + p * inv_p.derivative) := by
      rw [hder_pinv]
      refine ⟨C (M : ℚ_[r]) * U.derivative * w + U * w.derivative, ?_⟩
      have hUM : U * U ^ (M - 1) = U ^ M := by rw [← pow_succ', Nat.sub_add_cancel hM]
      calc U * (C (M : ℚ_[r]) * U ^ (M - 1) * U.derivative * w + U ^ M * w.derivative)
          = (U * U ^ (M - 1)) * (C (M : ℚ_[r]) * U.derivative * w) + U ^ M * (U * w.derivative) := by ring
        _ = U ^ M * (C (M : ℚ_[r]) * U.derivative * w + U * w.derivative) := by rw [hUM]; ring
    obtain ⟨z, hz⟩ := hU_der_pinv
    refine ⟨2 * q * p * z + (2 * q.derivative * p * U - 2 * q * p.derivative * U + q * p * U.derivative) * w, ?_⟩
    dsimp only [Rp, bracket]
    rw [derivative_mul]
    linear_combination 2 * q * p * hz +
      (2 * q.derivative * p * U - 2 * q * p.derivative * U + q * p * U.derivative) * hw
  -- Check `U^M ∣ N * inv_p^2 * ∑ (Rp^2 U)^s - 1`!
  have hgeom : U ^ M ∣ N * (inv_p ^ 2 * ∑ s ∈ range M, (Rp ^ 2 * U) ^ s) - 1 := by
    obtain ⟨w, hw⟩ := hinv_p
    have hpinv : p * inv_p = 1 + U ^ M * w := by linear_combination hw
    have hNinv : N * inv_p ^ 2 = (1 - Rp ^ 2 * U) + U ^ M * (w * (2 + U ^ M * w)) := by
      calc N * inv_p ^ 2 = (p * inv_p) ^ 2 - Rp ^ 2 * U := by dsimp only [N, Rp]; ring
        _ = (1 + U ^ M * w) ^ 2 - Rp ^ 2 * U := by rw [hpinv]
        _ = (1 - Rp ^ 2 * U) + U ^ M * (w * (2 + U ^ M * w)) := by ring
    have hteles : (1 - Rp ^ 2 * U) * ∑ s ∈ range M, (Rp ^ 2 * U) ^ s = 1 - (Rp ^ 2 * U) ^ M := by
      have := geom_sum_mul_neg (Rp ^ 2 * U) M
      linear_combination this
    refine ⟨w * (2 + U ^ M * w) * ∑ s ∈ range M, (Rp ^ 2 * U) ^ s - Rp ^ (2 * M), ?_⟩
    have hpowM : (Rp ^ 2 * U) ^ M = U ^ M * Rp ^ (2 * M) := by rw [mul_pow, ← pow_mul, mul_comm]
    calc N * (inv_p ^ 2 * ∑ s ∈ range M, (Rp ^ 2 * U) ^ s) - 1
        = (N * inv_p ^ 2) * ∑ s ∈ range M, (Rp ^ 2 * U) ^ s - 1 := by ring
      _ = ((1 - Rp ^ 2 * U) * ∑ s ∈ range M, (Rp ^ 2 * U) ^ s - 1) +
            U ^ M * (w * (2 + U ^ M * w) * ∑ s ∈ range M, (Rp ^ 2 * U) ^ s) := by rw [hNinv]; ring
      _ = -(Rp ^ 2 * U) ^ M + U ^ M * (w * (2 + U ^ M * w) * ∑ s ∈ range M, (Rp ^ 2 * U) ^ s) := by
            rw [hteles]; ring
      _ = _ := by rw [hpowM]; ring
  -- Combine `hGder`, `hRp_der`, `hgeom`!
  obtain ⟨w, hw⟩ := hinv_p
  obtain ⟨a, ha⟩ := hRp_der
  obtain ⟨b, hb⟩ := hgeom
  rw [hGder]
  have hp2inv2 : U ^ M ∣ p ^ 2 * inv_p ^ 2 - 1 := ⟨w * (p * inv_p + 1), by linear_combination (p * inv_p + 1) * hw⟩
  obtain ⟨c, hc⟩ := hp2inv2
  set E := 2 * U * Rp.derivative + U.derivative * Rp
  set S := ∑ s ∈ range M, (Rp ^ 2 * U) ^ s
  refine ⟨2 * (p ^ 2 * E) * b + 2 * a - 2 * (N * E * S) * c, ?_⟩
  linear_combination 2 * (p ^ 2 * E) * hb + 2 * ha - 2 * (N * E * S) * hc

/-- **Exact algebraic residue identity in `ℚ_[r][X]`** (ZERO power series, ZERO curves!). -/
theorem residue_identity_exact (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    {M : ℕ} (hM : 1 ≤ M) {p q : ℚ_[r][X]}
    (hcop_pU : IsCoprime p (X ^ r + C (A : ℚ_[r])))
    (hcop_pq : IsCoprime p q)
    {inv_pU inv_pN inv_UN : ℚ_[r][X]}
    (hinv_pU : (X ^ r + C (A : ℚ_[r])) ^ M ∣ p * inv_pU - 1)
    (hinv_pN : (p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r]))) ∣ p * inv_pN - 1)
    (hinv_UN : (p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r]))) ∣ (X ^ r + C (A : ℚ_[r])) * inv_UN - 1) :
    let U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
    let N : ℚ_[r][X] := p ^ 2 - q ^ 2 * U
    let S_N : ℚ_[r][X] := ∑ k ∈ range M,
      C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * (-q * inv_pN) * inv_UN ^ k
    polyTrace (monicPart N) S_N +
      2 * kappaQ r A m M * ∑ s ∈ range M,
        ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹ *
          ((X ^ (m - 1) * (q * inv_pU) ^ (2 * s + 1)) %ₘ (U ^ (M - s))).coeff (r * (M - s) - 1) = 0 := by
  intro U N S_N
  have hm1 := (mem_Icc.1 hm).1
  have hm2 := (mem_Icc.1 hm).2
  have hodd : 2 * ((r - 1) / 2) = r - 1 := by obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
  have hU_m : U.Monic := monic_X_pow_add_C (A : ℚ_[r]) hr.out.ne_zero
  have hU_deg : U.natDegree = r := natDegree_X_pow_add_C
  have hUM_m : (U ^ M).Monic := hU_m.pow M
  have hUM_deg : (U ^ M).natDegree = r * M := by rw [hU_m.natDegree_pow, hU_deg, mul_comm]
  -- `2 * deg p ≠ 2 * deg q + r` gives `N ≠ 0` and exact `N.natDegree = max (2*deg p) (2*deg q + r)`!
  -- Handle `q = 0` cleanly first (both sides vanish trivially!).
  by_cases hq0 : q = 0
  · subst hq0
    have hS0 : S_N = 0 := sum_eq_zero fun k _ => by simp
    have hR0 : ∀ s ∈ range M,
        ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹ *
          ((X ^ (m - 1) * (0 * inv_pU) ^ (2 * s + 1)) %ₘ (U ^ (M - s))).coeff (r * (M - s) - 1) = 0 := by
      intro s _; rw [zero_mul, zero_pow (by omega), mul_zero, zero_modByMonic, coeff_zero, mul_zero]
    rw [hS0, polyTrace_zero, sum_eq_zero hR0, mul_zero, add_zero]
  -- Now `q ≠ 0`, so `2 * deg p ≠ 2 * deg q + r` gives `N ≠ 0` and `p.natDegree + q.natDegree + m + 1 ≤ N.natDegree`!
  have hN_deg_ne : p = 0 ∨ (p ^ 2).natDegree ≠ (q ^ 2 * U).natDegree := by
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    right
    rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hq0) hU_m.ne_zero, natDegree_pow, hU_deg]
    obtain ⟨t, ht⟩ := (Fact.out : Odd r)
    omega
  have hN_ne : N ≠ 0 := by
    intro h0
    have heq : p ^ 2 = q ^ 2 * U := sub_eq_zero.mp h0
    rcases hN_deg_ne with rfl | hne
    · rw [zero_pow two_ne_zero] at heq
      have hq20 : q ^ 2 = 0 := (mul_eq_zero.mp heq.symm).resolve_right hU_m.ne_zero
      exact hq0 (eq_zero_of_pow_eq_zero hq20)
    · exact hne (congrArg natDegree heq)
  have hN_deg_lb : p.natDegree + q.natDegree + m + 1 ≤ N.natDegree := by
    rcases hN_deg_ne with rfl | hne
    · have hN_eq : N = -(q ^ 2 * U) := by dsimp only [N]; simp
      rw [hN_eq, natDegree_neg, natDegree_mul (pow_ne_zero 2 hq0) hU_m.ne_zero, natDegree_pow,
        hU_deg, natDegree_zero, zero_add]
      omega
    · have hmax : N.natDegree = max (p ^ 2).natDegree (q ^ 2 * U).natDegree := by
        dsimp only [N]
        rw [sub_eq_add_neg]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [natDegree_add_eq_right_of_natDegree_lt (by rwa [natDegree_neg]), natDegree_neg,
            max_eq_right (le_of_lt hlt)]
        · rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg]),
            max_eq_left (le_of_lt hgt)]
      rw [hmax, natDegree_pow, natDegree_mul (pow_ne_zero 2 hq0) hU_m.ne_zero, natDegree_pow, hU_deg]
      omega
  set F : ℚ_[r][X] := monicPart N
  set lcN : ℚ_[r] := N.leadingCoeff
  have hlcN : lcN ≠ 0 := leadingCoeff_ne_zero.mpr hN_ne
  have hF_eq : F = C lcN⁻¹ * N := rfl
  have hN_eq_F : N = C lcN * F := by rw [hF_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlcN, C_1, one_mul]
  have hF_m : F.Monic := monicPart_monic hN_ne
  have hF_deg : F.natDegree = N.natDegree := by
    rw [hF_eq, natDegree_C_mul (inv_ne_zero hlcN)]
  -- Define `numF`, `bracket`, `num_om`, and apply `partial_fraction_coeff_sum_zero`!
  set numF : ℚ_[r][X] := ∑ k ∈ range M, C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * U ^ (M - 1 - k)
  set bracket : ℚ_[r][X] := 2 * (q.derivative * p - q * p.derivative) * U + q * p * U.derivative
  set num_om : ℚ_[r][X] := C lcN⁻¹ * (numF * bracket)
  -- Degree bound: `num_om = 0 ∨ num_om.natDegree + 2 ≤ F.natDegree + (U ^ M).natDegree`!
  have hnum_deg : num_om = 0 ∨ num_om.natDegree + 2 ≤ F.natDegree + (U ^ M).natDegree := by
    by_cases h0 : num_om = 0
    · exact Or.inl h0
    right
    have hnumF_deg : numF.natDegree ≤ m + r * (M - 1) := by
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
      dsimp only [Function.comp_apply]
      have hk_lt := mem_range.mp hk
      have h1 : (C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * (X : ℚ_[r][X]) ^ m * U ^ (M - 1 - k)).natDegree ≤
          (C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * (X : ℚ_[r][X]) ^ m).natDegree +
            (U ^ (M - 1 - k)).natDegree := natDegree_mul_le
      have h2 : (C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * (X : ℚ_[r][X]) ^ m).natDegree ≤ m :=
        (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
      have h3 : (U ^ (M - 1 - k)).natDegree = r * (M - 1 - k) := by rw [hU_m.natDegree_pow, hU_deg, mul_comm]
      have h4 : r * (M - 1 - k) ≤ r * (M - 1) := Nat.mul_le_mul_left r (by omega)
      omega
    have hbr_deg : bracket.natDegree ≤ p.natDegree + q.natDegree + r - 1 := by
      have hd1 : (2 * (q.derivative * p - q * p.derivative) * U).natDegree ≤ p.natDegree + q.natDegree + r - 1 := by
        have hqp' : (q.derivative * p * U).natDegree ≤ p.natDegree + q.natDegree + r - 1 := by
          by_cases hqd : q.derivative = 0
          · rw [hqd, zero_mul, zero_mul, natDegree_zero]; omega
          · have hq1 : 1 ≤ q.natDegree := by
              by_contra hlt
              have hq0' : q.natDegree = 0 := by omega
              rw [eq_C_of_natDegree_eq_zero hq0', derivative_C] at hqd
              exact hqd rfl
            have h1 := natDegree_mul_le (p := q.derivative * p) (q := U)
            have h2 := natDegree_mul_le (p := q.derivative) (q := p)
            have h3 := natDegree_derivative_le q
            rw [hU_deg] at h1; omega
        have hpq' : (q * p.derivative * U).natDegree ≤ p.natDegree + q.natDegree + r - 1 := by
          by_cases hpd : p.derivative = 0
          · rw [hpd, mul_zero, zero_mul, natDegree_zero]; omega
          · have hp1 : 1 ≤ p.natDegree := by
              by_contra hlt
              have hp0' : p.natDegree = 0 := by omega
              rw [eq_C_of_natDegree_eq_zero hp0', derivative_C] at hpd
              exact hpd rfl
            have h1 := natDegree_mul_le (p := q * p.derivative) (q := U)
            have h2 := natDegree_mul_le (p := q) (q := p.derivative)
            have h3 := natDegree_derivative_le p
            rw [hU_deg] at h1; omega
        have hrew : 2 * (q.derivative * p - q * p.derivative) * U =
            C (2 : ℚ_[r]) * (q.derivative * p * U - q * p.derivative * U) := by
          rw [map_ofNat]; ring
        rw [hrew]
        exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hqp' hpq'))
      have hd2 : (q * p * U.derivative).natDegree ≤ p.natDegree + q.natDegree + r - 1 := by
        refine (natDegree_mul_le).trans ?_
        have hqp : (q * p).natDegree ≤ p.natDegree + q.natDegree := by
          rw [add_comm]; exact natDegree_mul_le
        have hU' : U.derivative.natDegree ≤ r - 1 := by
          have := natDegree_derivative_le U; rw [hU_deg] at this; exact this
        omega
      exact (natDegree_add_le _ _).trans (max_le hd1 hd2)
    have hom : num_om.natDegree ≤ numF.natDegree + bracket.natDegree :=
      (natDegree_C_mul_le _ _).trans natDegree_mul_le
    rw [hF_deg, hUM_deg]
    have hrM : r * (M - 1) + r = r * M := by
      have : r * (M - 1) + r * 1 = r * (M - 1 + 1) := (Nat.mul_add r (M - 1) 1).symm
      rw [mul_one, Nat.sub_add_cancel hM] at this; exact this
    omega
  -- Build `H_inv` (inverse of `U^M` mod `F`) and `F_inv` (inverse of `F` mod `U^M`)!
  have hcop_NU : IsCoprime N U := by
    have hcop_p2U : IsCoprime (p ^ 2) U := hcop_pU.pow_left
    obtain ⟨a', b', hab'⟩ := hcop_p2U
    exact ⟨a', b' + a' * q ^ 2, by dsimp only [N]; linear_combination hab'⟩
  have hcop_FUM : IsCoprime F (U ^ M) := by
    have h1 : IsCoprime N (U ^ M) := hcop_NU.pow_right
    obtain ⟨a, b, hab⟩ := h1
    exact ⟨C lcN * a, b, by rw [mul_assoc, mul_comm a, ← mul_assoc, ← hN_eq_F]; linear_combination hab⟩
  obtain ⟨F_inv, H_inv, hbez⟩ := hcop_FUM
  have hHinv : F ∣ U ^ M * H_inv - 1 := ⟨-F_inv, by linear_combination hbez⟩
  have hFinv : U ^ M ∣ F * F_inv - 1 := ⟨-H_inv, by linear_combination hbez⟩
  -- Apply `partial_fraction_coeff_sum_zero`!
  have hpf := partial_fraction_coeff_sum_zero hF_m hUM_m (by rw [hF_deg]; omega)
    (by rw [hUM_deg]; have := hr.out.pos; nlinarith) hHinv hFinv hnum_deg
  -- Identify Term 1: `((num_om * H_inv) %ₘ F).coeff (F.natDegree - 1) = polyTrace F S_N`!
  have hterm1 : ((num_om * H_inv) %ₘ F).coeff (F.natDegree - 1) = polyTrace F S_N := by
    have hF_dvd_N : F ∣ N := ⟨C lcN, by rw [hN_eq_F, mul_comm]⟩
    have hdvd_p : F ∣ p * inv_pN - 1 := hF_dvd_N.trans hinv_pN
    have hdvd_U : F ∣ U * inv_UN - 1 := hF_dvd_N.trans hinv_UN
    have hdvd_pow : ∀ n : ℕ, F ∣ (U * inv_UN) ^ n - 1 := fun n => by
      obtain ⟨w, hw⟩ := hdvd_U
      have h1 : (U * inv_UN) ^ n - 1 = (∑ j ∈ range n, (U * inv_UN) ^ j) * (U * inv_UN - 1) :=
        (geom_sum_mul (U * inv_UN) n).symm
      rw [h1, hw]
      exact ⟨w * ∑ j ∈ range n, (U * inv_UN) ^ j, by ring⟩
    have hdvd_UM : F ∣ U ^ M * inv_UN ^ M - 1 := by
      rw [← mul_pow]; exact hdvd_pow M
    have hHinv_eq : F ∣ H_inv - inv_UN ^ M := by
      obtain ⟨w1, hw1⟩ := hHinv
      obtain ⟨w2, hw2⟩ := hdvd_UM
      refine ⟨inv_UN ^ M * w1 - H_inv * w2, ?_⟩
      linear_combination inv_UN ^ M * hw1 - H_inv * hw2
    have hbr_id : p * bracket + q * U * N.derivative = (2 * q.derivative * U + q * U.derivative) * N := by
      dsimp only [bracket, N]
      rw [derivative_sub, derivative_pow, derivative_mul, derivative_pow]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]
      ring
    have hbr_mod : F ∣ bracket * inv_UN - (-q * inv_pN) * N.derivative := by
      obtain ⟨wp, hwp⟩ := hdvd_p
      obtain ⟨wU, hwU⟩ := hdvd_U
      refine ⟨(2 * q.derivative * U + q * U.derivative) * C lcN * inv_pN * inv_UN -
          bracket * inv_UN * wp - q * N.derivative * inv_pN * wU, ?_⟩
      linear_combination (inv_pN * inv_UN) * hbr_id +
        (2 * q.derivative * U + q * U.derivative) * inv_pN * inv_UN * hN_eq_F -
        bracket * inv_UN * hwp - q * N.derivative * inv_pN * hwU
    have hnumF_mod : F ∣ numF * inv_UN ^ (M - 1) -
        ∑ k ∈ range M, C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * inv_UN ^ k := by
      dsimp only [numF]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun k hk => ?_
      have hk_lt := mem_range.mp hk
      have hpow : inv_UN ^ (M - 1) = inv_UN ^ (M - 1 - k) * inv_UN ^ k := by
        rw [← pow_add, show M - 1 - k + k = M - 1 by omega]
      obtain ⟨wk, hwk⟩ := hdvd_pow (M - 1 - k)
      rw [mul_pow] at hwk
      set ck := C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * inv_UN ^ k
      refine ⟨ck * wk, ?_⟩
      calc C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * U ^ (M - 1 - k) * inv_UN ^ (M - 1) - ck
          = ck * (U ^ (M - 1 - k) * inv_UN ^ (M - 1 - k) - 1) := by dsimp only [ck]; rw [hpow]; ring
        _ = F * (ck * wk) := by rw [hwk]; ring
    -- Combine: `F ∣ num_om * H_inv - S_N * F.derivative`!
    have hF_der : F.derivative = C lcN⁻¹ * N.derivative := by rw [hF_eq, derivative_C_mul]
    have hS_N_fac : S_N = (∑ k ∈ range M, C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * inv_UN ^ k) *
        (-q * inv_pN) := by
      dsimp only [S_N]
      rw [Finset.sum_mul]
      refine sum_congr rfl fun k _ => by ring
    have hdiff : F ∣ num_om * H_inv - S_N * F.derivative := by
      obtain ⟨w1, hw1⟩ := hHinv_eq
      obtain ⟨w2, hw2⟩ := hbr_mod
      obtain ⟨w3, hw3⟩ := hnumF_mod
      have hUM_split : inv_UN ^ M = inv_UN ^ (M - 1) * inv_UN := by
        rw [← pow_succ, Nat.sub_add_cancel hM]
      refine ⟨num_om * w1 + C lcN⁻¹ * numF * inv_UN ^ (M - 1) * w2 +
          C lcN⁻¹ * (-q * inv_pN) * N.derivative * w3, ?_⟩
      dsimp only [num_om]
      rw [hF_der, hS_N_fac]
      linear_combination (C lcN⁻¹ * (numF * bracket)) * hw1 +
        (C lcN⁻¹ * numF * bracket) * hUM_split +
        (C lcN⁻¹ * numF * inv_UN ^ (M - 1)) * hw2 +
        (C lcN⁻¹ * (-q * inv_pN) * N.derivative) * hw3
    have hrem : (num_om * H_inv) %ₘ F = (S_N * F.derivative) %ₘ F := by
      obtain ⟨w, hw⟩ := hdiff
      have h0 : (num_om * H_inv - S_N * F.derivative) %ₘ F = 0 := by rw [hw, mul_modByMonic_eq_zero hF_m]
      rw [sub_modByMonic, sub_eq_zero] at h0
      exact h0
    unfold polyTrace
    rw [hrem]
  -- Identify Term 2: `((num_om * F_inv) %ₘ (U ^ M)).coeff (r * M - 1) = 2 * kappaQ * ∑ ...`!
  have hterm2 : ((num_om * F_inv) %ₘ (U ^ M)).coeff ((U ^ M).natDegree - 1) =
      2 * kappaQ r A m M * ∑ s ∈ range M,
        ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹ *
          ((X ^ (m - 1) * (q * inv_pU) ^ (2 * s + 1)) %ₘ (U ^ (M - s))).coeff (r * (M - s) - 1) := by
    set Rp : ℚ_[r][X] := q * inv_pU
    set Gpoly : ℚ_[r][X] := ∑ s ∈ range M, C ((2 : ℚ_[r]) * ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹) * Rp ^ (2 * s + 1) * U ^ s
    set Wpoly : ℚ_[r][X] := numF * Gpoly
    -- From `telescoping_numF` and `Gpoly_deriv_mod`:
    -- `U ^ M ∣ num_om * F_inv - (Wpoly.derivative * U - C (M - 1) * Wpoly * U.derivative + C (kappaQ) * X^(m-1) * Gpoly)`!
    have htel := telescoping_numF r A hm hM
    have hGd := Gpoly_deriv_mod r A (q := q) hM hinv_pU
    have hW_id : 2 * (Wpoly.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Wpoly * U.derivative) =
        (2 * U * numF.derivative - C ((2 * M - 1 : ℕ) : ℚ_[r]) * U.derivative * numF) * Gpoly +
          numF * (2 * U * Gpoly.derivative + U.derivative * Gpoly) := by
      dsimp only [Wpoly]
      rw [derivative_mul]
      have hM_cast : (2 * ((M - 1 : ℕ) : ℚ_[r])) = ((2 * M - 1 : ℕ) : ℚ_[r]) - 1 := by
        have h1 : 2 * (M - 1) + 1 = 2 * M - 1 := by omega
        have h1Q : ((2 * (M - 1) + 1 : ℕ) : ℚ_[r]) = ((2 * M - 1 : ℕ) : ℚ_[r]) := by exact_mod_cast h1
        push_cast at h1Q; linear_combination h1Q
      have hC : C (2 * ((M - 1 : ℕ) : ℚ_[r])) = C ((2 * M - 1 : ℕ) : ℚ_[r]) - 1 := by
        rw [hM_cast, map_sub, map_one]
      rw [map_mul, map_ofNat] at hC
      linear_combination -(numF * Gpoly * U.derivative) * hC
    have hNF_inv : U ^ M ∣ N * (C lcN⁻¹ * F_inv) - 1 := by
      obtain ⟨w, hw⟩ := hFinv
      refine ⟨w, ?_⟩
      calc N * (C lcN⁻¹ * F_inv) - 1 = (C lcN⁻¹ * N) * F_inv - 1 := by ring
        _ = F * F_inv - 1 := by rw [← hF_eq]
        _ = U ^ M * w := hw
    -- Now check `U ^ M ∣ num_om * F_inv - (Wpoly' * U - C (M-1) * Wpoly * U' + C kappaQ * X^(m-1) * Gpoly)`!
    have hcong : U ^ M ∣ num_om * F_inv -
        (Wpoly.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Wpoly * U.derivative +
          C (kappaQ r A m M) * X ^ (m - 1) * Gpoly) := by
      obtain ⟨wG, hwG⟩ := hGd
      obtain ⟨wF, hwF⟩ := hNF_inv
      set T := Wpoly.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Wpoly * U.derivative +
        C (kappaQ r A m M) * X ^ (m - 1) * Gpoly
      -- First prove `U ^ M ∣ 2 * (N * T - numF * bracket)`!
      have hNT : U ^ M ∣ 2 * (N * T - numF * bracket) := by
        refine ⟨2 * N * X ^ (m - 1) * Gpoly + numF * wG, ?_⟩
        dsimp only [T]
        have h2k : C (2 * kappaQ r A m M) = 2 * C (kappaQ r A m M) := by rw [map_mul, map_ofNat]
        linear_combination N * hW_id + (N * Gpoly) * htel + numF * hwG - (N * X ^ (m - 1) * Gpoly) * h2k
      obtain ⟨wT, hwT⟩ := hNT
      refine ⟨C (2 : ℚ_[r])⁻¹ * (C lcN⁻¹ * F_inv * (-wT)) + T * wF, ?_⟩
      have h2inv : (C (2 : ℚ_[r])⁻¹ : ℚ_[r][X]) * 2 = 1 := by
        rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
      have hnum_eq : num_om * F_inv = (numF * bracket) * (C lcN⁻¹ * F_inv) := by dsimp only [num_om]; ring
      rw [hnum_eq]
      linear_combination -(C (2 : ℚ_[r])⁻¹ * (C lcN⁻¹ * F_inv)) * hwT + T * hwF -
        ((numF * bracket - N * T) * (C lcN⁻¹ * F_inv)) * h2inv
    -- Reduce `Wpoly` mod `U ^ (M - 1)` to kill `Wpoly' * U - C (M-1) * Wpoly * U'`!
    set Rw := Wpoly %ₘ (U ^ (M - 1))
    set Qw := Wpoly /ₘ (U ^ (M - 1))
    have hW_div : Rw + U ^ (M - 1) * Qw = Wpoly := modByMonic_add_div Wpoly (U ^ (M - 1))
    have hdW_split : Wpoly.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Wpoly * U.derivative =
        U ^ M * Qw.derivative + (Rw.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative) := by
      have hW' : Wpoly.derivative = Rw.derivative +
          C ((M - 1 : ℕ) : ℚ_[r]) * U ^ (M - 2) * U.derivative * Qw + U ^ (M - 1) * Qw.derivative := by
        rw [← hW_div, derivative_add, derivative_mul, derivative_pow]
        by_cases hM1 : M = 1
        · subst hM1; simp
        · rw [show M - 1 - 1 = M - 2 by omega]; ring
      have hUM1 : U ^ (M - 1) * U = U ^ M := by rw [← pow_succ, Nat.sub_add_cancel hM]
      by_cases hM1 : M = 1
      · subst hM1; simp [← hW_div]; ring
      · have hUM2 : U ^ (M - 2) * U = U ^ (M - 1) := by rw [← pow_succ, show M - 2 + 1 = M - 1 by omega]
        calc Wpoly.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Wpoly * U.derivative
            = (Rw.derivative + C ((M - 1 : ℕ) : ℚ_[r]) * U ^ (M - 2) * U.derivative * Qw +
                U ^ (M - 1) * Qw.derivative) * U -
              C ((M - 1 : ℕ) : ℚ_[r]) * (Rw + U ^ (M - 1) * Qw) * U.derivative := by rw [hW', ← hW_div]
          _ = (U ^ (M - 1) * U) * Qw.derivative +
                C ((M - 1 : ℕ) : ℚ_[r]) * (U ^ (M - 2) * U - U ^ (M - 1)) * U.derivative * Qw +
                (Rw.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative) := by ring
          _ = _ := by rw [hUM1, hUM2, sub_self, mul_zero, zero_mul, zero_mul, add_zero]
    have hdRw_deg : (Rw.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative).degree <
        ((r * M - 1 : ℕ) : WithBot ℕ) := by
      have hM_deg : (U ^ (M - 1)).natDegree = r * (M - 1) := by rw [hU_m.natDegree_pow, hU_deg, mul_comm]
      by_cases hRw0 : Rw = 0
      · rw [hRw0]; simp
      have hRw_lt : Rw.natDegree < r * (M - 1) := by
        have hlt := degree_modByMonic_lt Wpoly (hU_m.pow (M - 1))
        rw [degree_eq_natDegree hRw0, degree_eq_natDegree (hU_m.pow (M - 1)).ne_zero, hM_deg] at hlt
        exact_mod_cast hlt
      have hRM : r * (M - 1) + r = r * M := by
        have : r * (M - 1) + r * 1 = r * (M - 1 + 1) := (Nat.mul_add r (M - 1) 1).symm
        rw [mul_one, Nat.sub_add_cancel hM] at this; exact this
      have h1 : (Rw.derivative * U).degree < ((r * M - 1 : ℕ) : WithBot ℕ) := by
        by_cases hd0 : Rw.derivative = 0
        · rw [hd0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
        rw [degree_mul, degree_eq_natDegree hd0, degree_eq_natDegree hU_m.ne_zero, hU_deg]
        have hlt1 : Rw.derivative.natDegree ≤ Rw.natDegree - 1 := natDegree_derivative_le Rw
        have hRw_pos : 1 ≤ Rw.natDegree := by
          by_contra h0
          have h0' : Rw.natDegree = 0 := by omega
          rw [eq_C_of_natDegree_eq_zero h0', derivative_C] at hd0
          exact hd0 rfl
        exact_mod_cast (by omega : Rw.derivative.natDegree + r < r * M - 1)
      have h2 : (C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative).degree < ((r * M - 1 : ℕ) : WithBot ℕ) := by
        by_cases h0 : C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative = 0
        · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
        rw [degree_eq_natDegree h0]
        have hle1 : (C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative).natDegree ≤
            Rw.natDegree + U.derivative.natDegree :=
          (natDegree_mul_le).trans (Nat.add_le_add_right (natDegree_C_mul_le _ _) _)
        have hU' : U.derivative.natDegree ≤ r - 1 := by
          have := natDegree_derivative_le U; rw [hU_deg] at this; exact this
        exact_mod_cast (by omega : (C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative).natDegree < r * M - 1)
      exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt h1 h2)
    have hrem_eq : (num_om * F_inv) %ₘ (U ^ M) =
        (Rw.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative) +
          (C (kappaQ r A m M) * X ^ (m - 1) * Gpoly) %ₘ (U ^ M) := by
      have hdvd2 : U ^ M ∣ num_om * F_inv -
          ((Rw.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative) +
            C (kappaQ r A m M) * X ^ (m - 1) * Gpoly) := by
        obtain ⟨w, hw⟩ := hcong
        refine ⟨w + Qw.derivative, ?_⟩
        linear_combination hw + hdW_split
      obtain ⟨w, hw⟩ := hdvd2
      have h0 : (num_om * F_inv -
          ((Rw.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative) +
            C (kappaQ r A m M) * X ^ (m - 1) * Gpoly)) %ₘ (U ^ M) = 0 := by
        rw [hw, mul_modByMonic_eq_zero hUM_m]
      rw [sub_modByMonic, add_modByMonic, sub_eq_zero] at h0
      have hself : (Rw.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative) %ₘ (U ^ M) =
          Rw.derivative * U - C ((M - 1 : ℕ) : ℚ_[r]) * Rw * U.derivative := by
        rw [modByMonic_eq_self_iff hUM_m, degree_eq_natDegree hUM_m.ne_zero, hUM_deg]
        exact lt_of_lt_of_le hdRw_deg (WithBot.coe_le_coe.mpr (Nat.sub_le (r * M) 1))
      rw [hself] at h0
      exact h0
    rw [hrem_eq, hUM_deg, coeff_add, coeff_eq_zero_of_degree_lt hdRw_deg, zero_add]
    -- Expand `Gpoly` sum and pull out `U ^ s` from `%ₘ (U ^ M)`!
    have hmod_sum : ∀ (s : Finset ℕ) (f : ℕ → ℚ_[r][X]),
        (∑ i ∈ s, f i) %ₘ (U ^ M) = ∑ i ∈ s, (f i %ₘ (U ^ M)) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [sum_insert ha, add_modByMonic, ih, sum_insert ha]
    dsimp only [Gpoly]
    rw [Finset.mul_sum, hmod_sum,
      show (∑ i ∈ range M, (C (kappaQ r A m M) * X ^ (m - 1) *
          (C (2 * ((2 * i + 1 : ℕ) : ℚ_[r])⁻¹) * Rp ^ (2 * i + 1) * U ^ i)) %ₘ (U ^ M)).coeff (r * M - 1) =
        ∑ i ∈ range M, ((C (kappaQ r A m M) * X ^ (m - 1) *
          (C (2 * ((2 * i + 1 : ℕ) : ℚ_[r])⁻¹) * Rp ^ (2 * i + 1) * U ^ i)) %ₘ (U ^ M)).coeff (r * M - 1) from
        map_sum (Polynomial.lcoeff ℚ_[r] (r * M - 1)) _ _,
      Finset.mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hs_lt := mem_range.mp hs
    have hsplit_UM : U ^ M = U ^ (M - s) * U ^ s := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hterm_eq : C (kappaQ r A m M) * X ^ (m - 1) *
        (C ((2 : ℚ_[r]) * ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹) * Rp ^ (2 * s + 1) * U ^ s) =
        C (2 * kappaQ r A m M * ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹) *
          (X ^ (m - 1) * Rp ^ (2 * s + 1)) * U ^ s := by
      simp only [map_mul, map_ofNat]; ring
    rw [hterm_eq, mul_assoc (C _), ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, coeff_C_mul,
      ← mul_assoc]
    congr 1
    -- Show `((P * U^s) %ₘ (U^(M-s) * U^s)).coeff (r * M - 1) = (P %ₘ U^(M-s)).coeff (r * (M - s) - 1)`!
    set P := X ^ (m - 1) * Rp ^ (2 * s + 1)
    have hMs_m : (U ^ (M - s)).Monic := hU_m.pow (M - s)
    have hs_m : (U ^ s).Monic := hU_m.pow s
    have hrem_mul : (P * U ^ s) %ₘ (U ^ M) = (P %ₘ (U ^ (M - s))) * U ^ s := by
      have hdiv := modByMonic_add_div P (U ^ (M - s))
      have hdvd : U ^ M ∣ P * U ^ s - (P %ₘ (U ^ (M - s))) * U ^ s := by
        refine ⟨P /ₘ (U ^ (M - s)), ?_⟩
        rw [hsplit_UM]; linear_combination U ^ s * hdiv.symm
      obtain ⟨w, hw⟩ := hdvd
      have h0 : (P * U ^ s - (P %ₘ (U ^ (M - s))) * U ^ s) %ₘ (U ^ M) = 0 := by
        rw [hw, mul_modByMonic_eq_zero hUM_m]
      rw [sub_modByMonic, sub_eq_zero] at h0
      have hlt : ((P %ₘ (U ^ (M - s))) * U ^ s).degree < (U ^ M).degree := by
        by_cases h0' : P %ₘ (U ^ (M - s)) = 0
        · rw [h0', zero_mul, degree_zero, degree_eq_natDegree hUM_m.ne_zero]; exact WithBot.bot_lt_coe _
        have hlt1 := degree_modByMonic_lt P hMs_m
        rw [degree_eq_natDegree h0', degree_eq_natDegree hMs_m.ne_zero, hU_m.natDegree_pow, hU_deg] at hlt1
        have hlt1' : (P %ₘ (U ^ (M - s))).natDegree < (M - s) * r := by exact_mod_cast hlt1
        rw [degree_mul, degree_eq_natDegree h0', degree_eq_natDegree hs_m.ne_zero,
          hU_m.natDegree_pow, hU_deg, degree_eq_natDegree hUM_m.ne_zero, hUM_deg]
        have hMsr : (M - s) * r + s * r = r * M := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), mul_comm]
        exact_mod_cast (by omega : (P %ₘ (U ^ (M - s))).natDegree + s * r < r * M)
      rw [(modByMonic_eq_self_iff hUM_m).mpr hlt] at h0
      exact h0
    rw [hrem_mul]
    have hR_lt : P %ₘ (U ^ (M - s)) = 0 ∨ (P %ₘ (U ^ (M - s))).natDegree < r * (M - s) := by
      by_cases h0' : P %ₘ (U ^ (M - s)) = 0
      · exact Or.inl h0'
      have hlt1 := degree_modByMonic_lt P hMs_m
      rw [degree_eq_natDegree h0', degree_eq_natDegree hMs_m.ne_zero, hU_m.natDegree_pow, hU_deg] at hlt1
      exact Or.inr (by rw [mul_comm]; exact_mod_cast hlt1)
    have hidx : r * M - 1 = r * (M - s) + (U ^ s).natDegree - 1 := by
      rw [hU_m.natDegree_pow, hU_deg, show r * (M - s) + s * r = r * M by
        rw [mul_comm s r, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]]
    rw [hidx]
    have hMs1 : 1 ≤ M - s := by omega
    exact coeff_mul_monic_top hs_m (by have := hr.out.pos; nlinarith) hR_lt
  rw [← hterm1, ← hterm2]
  exact hpf

end K4C

/-! ### 3D. Weighted `wt`-valuation bound in `ℚ_[r][X]` -/

section K4D

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- Shift polynomial `f(X)` to `f(X - A)` (so `X` stands for `t = X + A`). -/
noncomputable def shiftA (A : ℤ) (f : ℚ_[r][X]) : ℚ_[r][X] :=
  f.comp (X - C (A : ℚ_[r]))

theorem shiftA_add (A : ℤ) (f g : ℚ_[r][X]) :
    shiftA r A (f + g) = shiftA r A f + shiftA r A g := by
  unfold shiftA; exact add_comp

theorem shiftA_sub (A : ℤ) (f g : ℚ_[r][X]) :
    shiftA r A (f - g) = shiftA r A f - shiftA r A g := by
  unfold shiftA; exact sub_comp

theorem shiftA_neg (A : ℤ) (f : ℚ_[r][X]) :
    shiftA r A (-f) = -shiftA r A f := by
  unfold shiftA; exact neg_comp

theorem shiftA_mul (A : ℤ) (f g : ℚ_[r][X]) :
    shiftA r A (f * g) = shiftA r A f * shiftA r A g := by
  unfold shiftA; rw [Polynomial.mul_comp]

theorem shiftA_pow (A : ℤ) (f : ℚ_[r][X]) (n : ℕ) :
    shiftA r A (f ^ n) = (shiftA r A f) ^ n := by
  unfold shiftA; rw [Polynomial.pow_comp]

theorem shiftA_C (A : ℤ) (c : ℚ_[r]) :
    shiftA r A (C c) = C c := by
  unfold shiftA; rw [Polynomial.C_comp]

theorem shiftA_X_add_A (A : ℤ) :
    shiftA r A (X + C (A : ℚ_[r])) = X := by
  unfold shiftA; simp [add_comp]

theorem shiftA_natDegree (A : ℤ) (f : ℚ_[r][X]) :
    (shiftA r A f).natDegree = f.natDegree := by
  unfold shiftA
  rw [natDegree_comp, natDegree_X_sub_C, mul_one]

theorem shiftA_monic (A : ℤ) {f : ℚ_[r][X]} (hf : f.Monic) :
    (shiftA r A f).Monic := by
  unfold shiftA
  exact hf.comp (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; norm_num)

theorem shiftA_modByMonic (A : ℤ) (f : ℚ_[r][X]) {g : ℚ_[r][X]} (hg : g.Monic) :
    shiftA r A (f %ₘ g) = (shiftA r A f) %ₘ (shiftA r A g) := by
  have hdiv := modByMonic_add_div f g
  have hcomp := congrArg (shiftA r A) hdiv
  rw [shiftA_add, shiftA_mul] at hcomp
  have hg' := shiftA_monic r A hg
  have hdvd : shiftA r A g ∣ shiftA r A f - shiftA r A (f %ₘ g) :=
    ⟨shiftA r A (f /ₘ g), by linear_combination hcomp.symm⟩
  obtain ⟨w, hw⟩ := hdvd
  have h0 : (shiftA r A f - shiftA r A (f %ₘ g)) %ₘ (shiftA r A g) = 0 := by
    rw [hw, mul_modByMonic_eq_zero hg']
  rw [sub_modByMonic, sub_eq_zero] at h0
  have hlt : (shiftA r A (f %ₘ g)).degree < (shiftA r A g).degree := by
    by_cases h0' : f %ₘ g = 0
    · rw [h0', show shiftA r A 0 = 0 by simp [shiftA], degree_zero, degree_eq_natDegree hg'.ne_zero]
      exact WithBot.bot_lt_coe _
    have hlt1 := degree_modByMonic_lt f hg
    rw [degree_eq_natDegree h0', degree_eq_natDegree hg.ne_zero] at hlt1
    have h0'' : shiftA r A (f %ₘ g) ≠ 0 := by
      intro hz
      have hback : (shiftA r A (f %ₘ g)).comp (X + C (A : ℚ_[r])) = f %ₘ g := by
        unfold shiftA; rw [comp_assoc]; simp [sub_comp, comp_X]
      rw [hz, zero_comp] at hback; exact h0' hback.symm
    rw [degree_eq_natDegree h0'', degree_eq_natDegree hg'.ne_zero, shiftA_natDegree, shiftA_natDegree]
    exact hlt1
  rw [(modByMonic_eq_self_iff hg').mpr hlt] at h0
  exact h0.symm

/-- Shifting by `X - A` preserves the coefficient of degree `D - 1` for any polynomial of degree `< D`. -/
theorem coeff_top_shiftA (A : ℤ) {f : ℚ_[r][X]} {D : ℕ} (hD : 1 ≤ D)
    (hf : f = 0 ∨ f.natDegree < D) :
    (shiftA r A f).coeff (D - 1) = f.coeff (D - 1) := by
  rcases hf with rfl | hlt
  · simp [shiftA]
  by_cases h0 : f = 0
  · subst h0; simp [shiftA]
  by_cases hlt' : f.natDegree < D - 1
  · have h1 : (shiftA r A f).coeff (D - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [shiftA_natDegree]; omega)
    have h2 : f.coeff (D - 1) = 0 := coeff_eq_zero_of_natDegree_lt hlt'
    rw [h1, h2]
  · have hdeg : f.natDegree = D - 1 := by omega
    rw [← hdeg]
    conv_rhs => rw [coeff_natDegree]
    rw [← shiftA_natDegree r A f, coeff_natDegree]
    unfold shiftA
    rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; norm_num),
      (monic_X_sub_C (A : ℚ_[r])).leadingCoeff, one_pow, mul_one]

private theorem padicInt_val_nonneg (c : ℤ_[r]) : 0 ≤ Padic.valuation (c : ℚ_[r]) := by
  by_cases hc : (c : ℚ_[r]) = 0
  · simp [hc]
  · have hle : ‖(c : ℚ_[r])‖ ≤ 1 := c.2
    rw [Padic.norm_eq_zpow_neg_valuation hc, ← zpow_zero (r : ℝ)] at hle
    have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr.out.one_lt
    have hneg : -Padic.valuation (c : ℚ_[r]) ≤ 0 := (zpow_right_strictMono₀ hr1).le_iff_le.mp hle
    omega

private theorem padic_val_neg (x : ℚ_[r]) : Padic.valuation (-x) = Padic.valuation x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have h1 : ((r : ℝ) ^ (-Padic.valuation (-x))) = (r : ℝ) ^ (-Padic.valuation x) := by
      rw [← Padic.norm_eq_zpow_neg_valuation hnx, ← Padic.norm_eq_zpow_neg_valuation hx, norm_neg]
    have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr.out.one_lt
    have h2 : -Padic.valuation (-x) = -Padic.valuation x :=
      (zpow_right_strictMono₀ hr1).injective h1
    omega

/-- Valuation bound for `Padic.valuation` on sums. -/
theorem padic_valuation_add_ge {x y : ℚ_[r]} {k : ℤ}
    (hx : x ≠ 0 → k ≤ Padic.valuation x) (hy : y ≠ 0 → k ≤ Padic.valuation y)
    (hxy : x + y ≠ 0) : k ≤ Padic.valuation (x + y) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_add] at hxy ⊢; exact hy hxy
  by_cases hy0 : y = 0
  · subst hy0; rw [add_zero] at hxy ⊢; exact hx hxy
  have hnorm : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y
  rw [Padic.norm_eq_zpow_neg_valuation hxy, Padic.norm_eq_zpow_neg_valuation hx0,
    Padic.norm_eq_zpow_neg_valuation hy0] at hnorm
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr.out.one_lt
  have hle : (r : ℝ) ^ (-Padic.valuation (x + y)) ≤ (r : ℝ) ^ (-k) := by
    refine hnorm.trans (max_le ?_ ?_)
    · exact (zpow_right_strictMono₀ hr1).monotone (by have := hx hx0; omega)
    · exact (zpow_right_strictMono₀ hr1).monotone (by have := hy hy0; omega)
  have hneg : -Padic.valuation (x + y) ≤ -k := (zpow_right_strictMono₀ hr1).le_iff_le.mp hle
  omega

theorem padic_valuation_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℚ_[r]) {k : ℤ}
    (hf : ∀ i ∈ s, f i ≠ 0 → k ≤ Padic.valuation (f i)) (hsum : ∑ i ∈ s, f i ≠ 0) :
    k ≤ Padic.valuation (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hsum
  | insert a s ha ih =>
    rw [sum_insert ha] at hsum ⊢
    exact padic_valuation_add_ge r (hf a (mem_insert_self a s))
      (fun h => ih (fun i hi => hf i (mem_insert_of_mem hi)) h) hsum

/-- Weighted `t`-adic valuation predicate: `wt(r^a t^b) = r * a + b ≥ k` for `t = X + A`. -/
def WtGe (A : ℤ) (k : ℤ) (f : ℚ_[r][X]) : Prop :=
  ∀ n : ℕ, (shiftA r A f).coeff n ≠ 0 →
    k ≤ (r : ℤ) * Padic.valuation ((shiftA r A f).coeff n) + (n : ℤ)

theorem wtGe_zero (A : ℤ) (k : ℤ) : WtGe r A k 0 := by
  intro n hn; simp [shiftA] at hn

theorem wtGe_mono {A : ℤ} {k₁ k₂ : ℤ} {f : ℚ_[r][X]} (hk : k₁ ≤ k₂) (hf : WtGe r A k₂ f) :
    WtGe r A k₁ f := fun n hn => le_trans hk (hf n hn)

theorem wtGe_add {A : ℤ} {k : ℤ} {f g : ℚ_[r][X]} (hf : WtGe r A k f) (hg : WtGe r A k g) :
    WtGe r A k (f + g) := by
  intro n hn
  rw [shiftA_add, coeff_add] at hn ⊢
  have hval : ∀ c : ℚ_[r],
      (k ≤ (r : ℤ) * Padic.valuation c + (n : ℤ)) ↔
        (((k - (n : ℤ) + (r : ℤ) - 1) / (r : ℤ)) ≤ Padic.valuation c) := by
    intro c
    have hr_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr.out.pos
    constructor
    · intro h
      have h1 : k - (n : ℤ) + (r : ℤ) - 1 < (Padic.valuation c + 1) * (r : ℤ) := by nlinarith
      have h2 := Int.ediv_lt_of_lt_mul hr_pos h1
      omega
    · intro h
      have h1 := Int.mul_ediv_add_emod (k - (n : ℤ) + (r : ℤ) - 1) (r : ℤ)
      have hmod := Int.emod_lt_of_pos (k - (n : ℤ) + (r : ℤ) - 1) hr_pos
      nlinarith
  rw [hval]
  exact padic_valuation_add_ge r (fun h => (hval _).mp (hf n h))
    (fun h => (hval _).mp (hg n h)) hn

theorem wtGe_neg {A : ℤ} {k : ℤ} {f : ℚ_[r][X]} (hf : WtGe r A k f) :
    WtGe r A k (-f) := by
  intro n hn
  rw [shiftA_neg, coeff_neg] at hn ⊢
  rw [padic_val_neg]
  exact hf n (neg_ne_zero.mp hn)

theorem wtGe_sub {A : ℤ} {k : ℤ} {f g : ℚ_[r][X]} (hf : WtGe r A k f) (hg : WtGe r A k g) :
    WtGe r A k (f - g) := by
  rw [sub_eq_add_neg]; exact wtGe_add r hf (wtGe_neg r hg)

theorem wtGe_sum {ι : Type*} (s : Finset ι) {A : ℤ} {k : ℤ} (f : ι → ℚ_[r][X])
    (hf : ∀ i ∈ s, WtGe r A k (f i)) : WtGe r A k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wtGe_zero r A k
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact wtGe_add r (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem wtGe_mul {A : ℤ} {k₁ k₂ : ℤ} {f g : ℚ_[r][X]}
    (hf : WtGe r A k₁ f) (hg : WtGe r A k₂ g) : WtGe r A (k₁ + k₂) (f * g) := by
  intro n hn
  rw [shiftA_mul, coeff_mul] at hn ⊢
  have hr_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr.out.pos
  set B : ℤ := (k₁ + k₂ - (n : ℤ) + (r : ℤ) - 1) / (r : ℤ)
  have hB_iff : ∀ c : ℚ_[r], (k₁ + k₂ ≤ (r : ℤ) * Padic.valuation c + (n : ℤ)) ↔ B ≤ Padic.valuation c := by
    intro c
    constructor
    · intro h
      have h1 : k₁ + k₂ - (n : ℤ) + (r : ℤ) - 1 < (Padic.valuation c + 1) * (r : ℤ) := by nlinarith
      have h2 := Int.ediv_lt_of_lt_mul hr_pos h1
      omega
    · intro h
      have h1 := Int.mul_ediv_add_emod (k₁ + k₂ - (n : ℤ) + (r : ℤ) - 1) (r : ℤ)
      have hmod := Int.emod_lt_of_pos (k₁ + k₂ - (n : ℤ) + (r : ℤ) - 1) hr_pos
      nlinarith
  rw [hB_iff]
  refine padic_valuation_sum_ge r _ _ (fun ij hij hne => ?_) hn
  rw [mem_antidiagonal] at hij
  have h1 : (shiftA r A f).coeff ij.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : (shiftA r A g).coeff ij.2 ≠ 0 := right_ne_zero_of_mul hne
  rw [← hB_iff, Padic.valuation_mul h1 h2]
  have hf1 := hf ij.1 h1
  have hg2 := hg ij.2 h2
  have hnij : (ij.1 : ℤ) + (ij.2 : ℤ) = (n : ℤ) := by exact_mod_cast hij
  linarith

theorem wtGe_one (A : ℤ) : WtGe r A 0 1 := by
  intro n hn
  have h1 : shiftA r A (1 : ℚ_[r][X]) = 1 := by rw [← C_1, shiftA_C, C_1]
  rw [h1, coeff_one] at hn ⊢
  split_ifs at hn ⊢ with h
  · subst h; simp
  · exact absurd rfl hn

theorem wtGe_pow {A : ℤ} {k : ℤ} {f : ℚ_[r][X]} (hf : WtGe r A k f) (n : ℕ) :
    WtGe r A ((n : ℤ) * k) (f ^ n) := by
  induction n with
  | zero => simpa using wtGe_one r A
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact wtGe_mul r ih hf

theorem wtGe_C_of_val {A : ℤ} {c : ℚ_[r]} {v : ℤ} (hc : c ≠ 0 → v ≤ Padic.valuation c) :
    WtGe r A ((r : ℤ) * v) (C c) := by
  intro n hn
  rw [shiftA_C, coeff_C] at hn ⊢
  split_ifs at hn ⊢ with h
  · subst h; simp only [Nat.cast_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (hc hn) (by exact_mod_cast Nat.zero_le r)
  · exact absurd rfl hn

theorem wtGe_C_padicInt (A : ℤ) (c : ℤ_[r]) : WtGe r A 0 (C (c : ℚ_[r])) := by
  simpa using wtGe_C_of_val r (A := A) (c := (c : ℚ_[r])) (v := 0) (fun _ => padicInt_val_nonneg r c)

theorem wtGe_X_add_A (A : ℤ) : WtGe r A 1 (X + C (A : ℚ_[r])) := by
  intro n hn
  rw [shiftA_X_add_A, coeff_X] at hn ⊢
  split_ifs at hn ⊢ with h
  · subst h; simp
  · exact absurd rfl hn

theorem wtGe_of_padicInt (A : ℤ) (f : ℤ_[r][X]) : WtGe r A 0 (f.map PadicInt.Coe.ringHom) := by
  have hshift : shiftA r A (f.map PadicInt.Coe.ringHom) =
      (f.comp (X - C (A : ℤ_[r]))).map PadicInt.Coe.ringHom := by
    unfold shiftA
    rw [Polynomial.map_comp, Polynomial.map_sub, map_X, Polynomial.map_C, PadicInt.Coe.ringHom_apply,
      PadicInt.coe_intCast]
  intro n hn
  rw [hshift, coeff_map, PadicInt.Coe.ringHom_apply] at hn ⊢
  have hv : 0 ≤ Padic.valuation (((f.comp (X - C (A : ℤ_[r]))).coeff n : ℤ_[r]) : ℚ_[r]) :=
    padicInt_val_nonneg r _
  have hr0 : (0 : ℤ) ≤ r := by exact_mod_cast Nat.zero_le r
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
  nlinarith

/-- `WtGe r A r (X^r + C A)`. -/
theorem wtGe_U (A : ℤ) : WtGe r A (r : ℤ) (X ^ r + C (A : ℚ_[r])) := by
  have hshift : shiftA r A (X ^ r + C (A : ℚ_[r])) = (X - C (A : ℚ_[r])) ^ r + C (A : ℚ_[r]) := by
    unfold shiftA; simp [add_comp, pow_comp]
  intro n hn
  rw [hshift] at hn ⊢
  by_cases hn_ge : r ≤ n
  · have h1 : (X - C (A : ℚ_[r])) ^ r + C (A : ℚ_[r]) =
        ((X - C (A : ℤ_[r])) ^ r + C (A : ℤ_[r])).map PadicInt.Coe.ringHom := by
      simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub]
    rw [h1, coeff_map, PadicInt.Coe.ringHom_apply] at hn ⊢
    have hv : 0 ≤ Padic.valuation ((((X - C (A : ℤ_[r])) ^ r + C (A : ℤ_[r])).coeff n : ℤ_[r]) : ℚ_[r]) :=
      padicInt_val_nonneg r _
    have hr0 : (0 : ℤ) ≤ r := by exact_mod_cast Nat.zero_le r
    have hnr : (r : ℤ) ≤ n := by exact_mod_cast hn_ge
    nlinarith
  · -- `n < r`: show the coefficient in `ℤ_[r]` is divisible by `r`!
    have hmod : (((X - C (A : ℤ_[r])) ^ r + C (A : ℤ_[r])).map PadicInt.toZMod) = X ^ r := by
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C,
        map_intCast, sub_eq_add_neg, add_pow_char, neg_pow,
        (Fact.out : Odd r).neg_one_pow, neg_one_mul, ← map_pow C, ZMod.pow_card]
      ring
    have hz0 : PadicInt.toZMod (((X - C (A : ℤ_[r])) ^ r + C (A : ℤ_[r])).coeff n) = 0 := by
      rw [← coeff_map (p := (X - C (A : ℤ_[r])) ^ r + C (A : ℤ_[r])) (f := PadicInt.toZMod),
        hmod, coeff_X_pow, ite_eq_right (by omega)]
    obtain ⟨c, hc⟩ := (padic_dvd_iff_toZMod _).mpr hz0
    have h1 : (X - C (A : ℚ_[r])) ^ r + C (A : ℚ_[r]) =
        ((X - C (A : ℤ_[r])) ^ r + C (A : ℤ_[r])).map PadicInt.Coe.ringHom := by
      simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub]
    rw [h1, coeff_map, PadicInt.Coe.ringHom_apply, hc, PadicInt.coe_mul, PadicInt.coe_natCast] at hn ⊢
    have hc_ne : (c : ℚ_[r]) ≠ 0 := right_ne_zero_of_mul hn
    have hr_ne : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
    rw [Padic.valuation_mul hr_ne hc_ne, Padic.valuation_p]
    have hv : 0 ≤ Padic.valuation (c : ℚ_[r]) := padicInt_val_nonneg r c
    have hr0 : (0 : ℤ) ≤ r := by exact_mod_cast Nat.zero_le r
    have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
    nlinarith

/-- Reduction modulo `U ^ M` preserves `WtGe r A k`! -/
theorem wtGe_modByMonic_U_pow (A : ℤ) (M : ℕ) {k : ℤ} {f : ℚ_[r][X]}
    (hf : WtGe r A k f) : WtGe r A k (f %ₘ ((X ^ r + C (A : ℚ_[r])) ^ M)) := by
  set U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
  have hU_m : U.Monic := monic_X_pow_add_C (A : ℚ_[r]) hr.out.ne_zero
  have hUM_m : (U ^ M).Monic := hU_m.pow M
  have hUM_deg : (U ^ M).natDegree = r * M := by rw [hU_m.natDegree_pow, natDegree_X_pow_add_C, mul_comm]
  have hUM_wt : WtGe r A ((r : ℤ) * M) (U ^ M) := by
    have := wtGe_pow r (wtGe_U r A) M
    rwa [mul_comm] at this
  -- Strong induction on `(shiftA r A f).natDegree`!
  induction hd : (shiftA r A f).natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    by_cases hlt : d < r * M
    · have hlt_deg : f.degree < (U ^ M).degree := by
        by_cases hf0 : f = 0
        · rw [hf0, degree_zero, degree_eq_natDegree hUM_m.ne_zero]; exact WithBot.bot_lt_coe _
        rw [degree_eq_natDegree hf0, degree_eq_natDegree hUM_m.ne_zero, hUM_deg, ← shiftA_natDegree r A f, hd]
        exact_mod_cast hlt
      rw [(modByMonic_eq_self_iff hUM_m).mpr hlt_deg]
      exact hf
    · -- `r * M ≤ d`: subtract `C c * (X + A)^(d - r*M) * U^M` to strictly lower `natDegree`!
      by_cases hM0 : M = 0
      · subst hM0; simpa using wtGe_zero r A k
      have hM1 : 1 ≤ M := by omega
      have hd_ge : r * M ≤ d := by omega
      have hsf_ne : shiftA r A f ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hd
        have := hr.out.pos; nlinarith
      set c : ℚ_[r] := (shiftA r A f).coeff d
      have hc_ne' : c ≠ 0 := by
        dsimp only [c]; rw [← hd, ← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hsf_ne
      set step : ℚ_[r][X] := C c * (X + C (A : ℚ_[r])) ^ (d - r * M) * U ^ M
      set f₁ : ℚ_[r][X] := f - step
      have hstep_wt : WtGe r A k step := by
        have hc_wt := wtGe_C_of_val r (A := A) (c := c) (v := Padic.valuation c) (fun _ => le_rfl)
        have ht_wt := wtGe_pow r (wtGe_X_add_A r A) (d - r * M)
        have hmul_wt := wtGe_mul r (wtGe_mul r hc_wt ht_wt) hUM_wt
        refine wtGe_mono r ?_ hmul_wt
        have hfc := hf d hc_ne'
        have hd_cast : ((d - r * M : ℕ) : ℤ) + (r : ℤ) * (M : ℤ) = (d : ℤ) := by
          have : (d - r * M) + r * M = d := Nat.sub_add_cancel hd_ge
          exact_mod_cast this
        linarith
      have hf₁_wt : WtGe r A k f₁ := wtGe_sub r hf hstep_wt
      have hmod_eq : f₁ %ₘ (U ^ M) = f %ₘ (U ^ M) := by
        dsimp only [f₁, step]
        rw [sub_modByMonic, mul_comm (C c * _), mul_modByMonic_eq_zero hUM_m, sub_zero]
      have hdeg_lt : (shiftA r A f₁).natDegree < d := by
        have hs_step : shiftA r A step = C c * X ^ (d - r * M) * shiftA r A (U ^ M) := by
          dsimp only [step]
          rw [shiftA_mul, shiftA_mul, shiftA_C, shiftA_pow, shiftA_X_add_A]
        have hs_deg : (shiftA r A step).natDegree = d := by
          rw [hs_step, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc_ne') (pow_ne_zero _ X_ne_zero))
            (shiftA_monic r A hUM_m).ne_zero, natDegree_C_mul_X_pow (d - r * M) c hc_ne',
            shiftA_natDegree, hUM_deg]
          omega
        have hs_lc : (shiftA r A step).leadingCoeff = c := by
          rw [hs_step, leadingCoeff_mul, leadingCoeff_C_mul_X_pow, (shiftA_monic r A hUM_m).leadingCoeff, mul_one]
        have hs_f₁ : shiftA r A f₁ = shiftA r A f - shiftA r A step := shiftA_sub r A f step
        by_cases hf₁0 : shiftA r A f₁ = 0
        · rw [hf₁0, natDegree_zero]; have := hr.out.pos; nlinarith
        have hle : (shiftA r A f₁).natDegree ≤ d := by
          rw [hs_f₁]; exact (natDegree_sub_le _ _).trans (max_le (le_of_eq hd) (le_of_eq hs_deg))
        have hne_d : (shiftA r A f₁).coeff d = 0 := by
          rw [hs_f₁, coeff_sub, show (shiftA r A step).coeff d = c by rw [← hs_deg, coeff_natDegree, hs_lc], sub_self]
        by_contra hge
        have heq_d : (shiftA r A f₁).natDegree = d := by omega
        exact leadingCoeff_ne_zero.mpr hf₁0 (by rw [leadingCoeff, heq_d]; exact hne_d)
      rw [← hmod_eq]
      exact ih (shiftA r A f₁).natDegree hdeg_lt hf₁_wt rfl

/-- Existence of `(X + A)⁻¹ mod U^M` with `WtGe (-1)` when `r ∤ A` and `q_r(A) ≠ 0 (mod r)`. -/
theorem exists_inv_X_add_A_wtGe (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (M : ℕ) :
    ∃ t_inv : ℚ_[r][X],
      (X ^ r + C (A : ℚ_[r])) ^ M ∣ (X + C (A : ℚ_[r])) * t_inv - 1 ∧
      WtGe r A (-1) t_inv := by
  set U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
  set t : ℚ_[r][X] := X + C (A : ℚ_[r])
  have hA_ndvd : ¬(r : ℤ) ∣ A := fun h => hA0 ((ZMod.intCast_zmod_eq_zero_iff_dvd A r).mpr h)
  have hc_eq : ((-A) ^ r + A : ℤ) = -(r : ℤ) * A * fermatQuotient r A := cusp_const_eq hA_ndvd
  set cZ : ℤ_[r] := ((-(A : ℤ) * fermatQuotient r A : ℤ) : ℤ_[r])
  have hcZ_unit : IsUnit cZ := by
    rw [padic_isUnit_iff_toZMod]
    dsimp only [cZ]
    rw [map_intCast]
    push_cast
    exact mul_ne_zero (neg_ne_zero.mpr hA0) hq
  obtain ⟨u, hu⟩ := hcZ_unit
  set c_val : ℚ_[r] := (r : ℚ_[r]) * (cZ : ℚ_[r])
  have hc_ne : c_val ≠ 0 := by
    apply mul_ne_zero (Nat.cast_ne_zero.mpr hr.out.ne_zero)
    intro h0; exact u.ne_zero (hu.trans (PadicInt.coe_inj.mp (h0.trans (PadicInt.coe_zero).symm)))
  have hU_ev : ((X ^ r + C (A : ℤ_[r])) : ℤ_[r][X]).eval (-(A : ℤ_[r])) = (r : ℤ_[r]) * cZ := by
    simp only [eval_add, eval_pow, eval_X, eval_C]
    have h1 : ((-(A : ℤ_[r])) ^ r + (A : ℤ_[r])) = (((-A) ^ r + A : ℤ) : ℤ_[r]) := by push_cast; rfl
    rw [h1, hc_eq]; dsimp only [cZ]; push_cast; ring
  have hdiv_t : ∃ QZ : ℤ_[r][X], (X ^ r + C (A : ℤ_[r])) = (X + C (A : ℤ_[r])) * QZ + C ((r : ℤ_[r]) * cZ) := by
    have hroot : (X ^ r + C (A : ℤ_[r]) - C ((r : ℤ_[r]) * cZ)).IsRoot (-(A : ℤ_[r])) := by
      rw [IsRoot.def, eval_sub, eval_C, hU_ev, sub_self]
    obtain ⟨QZ, hQZ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨QZ, ?_⟩
    rw [show X - C (-(A : ℤ_[r])) = X + C (A : ℤ_[r]) by simp [sub_neg_eq_add]] at hQZ
    linear_combination hQZ
  obtain ⟨QZ, hQZ⟩ := hdiv_t
  set Q : ℚ_[r][X] := QZ.map PadicInt.Coe.ringHom
  have hU_split : U = t * Q + C c_val := by
    have hm := congrArg (Polynomial.map PadicInt.Coe.ringHom) hQZ
    simpa [U, t, Q, c_val, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      PadicInt.coe_intCast, PadicInt.coe_natCast] using hm
  have hQ_wt : WtGe r A ((r : ℤ) - 1) Q := by
    have hc_wt : WtGe r A (r : ℤ) (C c_val) := by
      have h1 := wtGe_C_of_val r (A := A) (c := c_val) (v := 1) (fun _ => by
        dsimp only [c_val]
        have hcZ_ne : (cZ : ℚ_[r]) ≠ 0 := right_ne_zero_of_mul hc_ne
        rw [Padic.valuation_mul (Nat.cast_ne_zero.mpr hr.out.ne_zero) hcZ_ne, Padic.valuation_p]
        have := padicInt_val_nonneg r cZ; omega)
      rwa [mul_one] at h1
    have htQ_wt : WtGe r A (r : ℤ) (t * Q) := by
      rw [show t * Q = U - C c_val by linear_combination -hU_split]
      exact wtGe_sub r (wtGe_U r A) hc_wt
    intro n hn
    have hcoeff : (shiftA r A (t * Q)).coeff (n + 1) = (shiftA r A Q).coeff n := by
      rw [shiftA_mul, shiftA_X_add_A, coeff_X_mul]
    have h1 := htQ_wt (n + 1) (by rwa [hcoeff])
    rw [hcoeff, Nat.cast_succ] at h1
    omega
  set t_inv1 : ℚ_[r][X] := C (-c_val⁻¹) * Q
  have ht1_dvd : U ∣ t * t_inv1 - 1 := by
    refine ⟨C (-c_val⁻¹), ?_⟩
    dsimp only [t_inv1]
    have hcc : C (-c_val⁻¹) * C c_val = -1 := by rw [← map_mul, neg_mul, inv_mul_cancel₀ hc_ne, map_neg, map_one]
    linear_combination C (-c_val⁻¹) * hU_split.symm - hcc
  have ht1_wt : WtGe r A (-1) t_inv1 := by
    have hval_inv : Padic.valuation (-c_val⁻¹) = -1 := by
      rw [padic_val_neg, Padic.valuation_inv]
      dsimp only [c_val]
      have hcZ_ne : (cZ : ℚ_[r]) ≠ 0 := right_ne_zero_of_mul hc_ne
      rw [Padic.valuation_mul (Nat.cast_ne_zero.mpr hr.out.ne_zero) hcZ_ne, Padic.valuation_p]
      have hv0 : Padic.valuation (cZ : ℚ_[r]) = 0 := by
        have h1 : (cZ : ℚ_[r]) * ((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) = 1 := by
          rw [← PadicInt.coe_mul, ← hu, Units.mul_inv, PadicInt.coe_one]
        have hu_inv_ne : ((↑u⁻¹ : ℤ_[r]) : ℚ_[r]) ≠ 0 := right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero)
        have hsum := Padic.valuation_mul hcZ_ne hu_inv_ne
        rw [h1, Padic.valuation_one] at hsum
        have hge1 := padicInt_val_nonneg r cZ
        have hge2 := padicInt_val_nonneg r (↑u⁻¹ : ℤ_[r])
        omega
      omega
    have hc_wt := wtGe_C_of_val r (A := A) (c := -c_val⁻¹) (v := -1) (fun _ => le_of_eq hval_inv.symm)
    have hmul := wtGe_mul r hc_wt hQ_wt
    exact wtGe_mono r (by omega) hmul
  set Δ : ℚ_[r][X] := 1 - t * t_inv1
  have hΔ_dvd : U ∣ Δ := by
    obtain ⟨w, hw⟩ := ht1_dvd; exact ⟨-w, by dsimp only [Δ]; linear_combination -hw⟩
  have hΔ_wt : WtGe r A 0 Δ :=
    wtGe_sub r (wtGe_one r A) (wtGe_mono r (by omega) (wtGe_mul r (wtGe_X_add_A r A) ht1_wt))
  refine ⟨t_inv1 * ∑ j ∈ range M, Δ ^ j, ?_, ?_⟩
  · have hgeom : (1 - Δ) * ∑ j ∈ range M, Δ ^ j = 1 - Δ ^ M := by
      have := geom_sum_mul_neg Δ M; linear_combination this
    have h1Δ : 1 - Δ = t * t_inv1 := by dsimp only [Δ]; ring
    obtain ⟨w, hw⟩ := hΔ_dvd
    refine ⟨-(w ^ M), ?_⟩
    calc t * (t_inv1 * ∑ j ∈ range M, Δ ^ j) - 1
        = (1 - Δ) * ∑ j ∈ range M, Δ ^ j - 1 := by rw [h1Δ]; ring
      _ = -(Δ ^ M) := by rw [hgeom]; ring
      _ = U ^ M * -(w ^ M) := by rw [hw, mul_pow]; ring
  · have hsum_wt : WtGe r A 0 (∑ j ∈ range M, Δ ^ j) :=
      wtGe_sum r _ _ fun j _ => by simpa using wtGe_pow r hΔ_wt j
    simpa using wtGe_mul r ht1_wt hsum_wt

/-- Every polynomial satisfies `WtGe r A k₀ f` for some integer `k₀`. -/
theorem exists_wtGe (A : ℤ) (f : ℚ_[r][X]) : ∃ k₀ : ℤ, WtGe r A k₀ f := by
  let S : Finset ℕ := range ((shiftA r A f).natDegree + 1)
  refine ⟨∑ n ∈ S, min 0 ((r : ℤ) * Padic.valuation ((shiftA r A f).coeff n) + (n : ℤ)), ?_⟩
  intro n hn
  have hmem : n ∈ S := mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hn))
  have hle_sum : ∑ i ∈ S, min 0 ((r : ℤ) * Padic.valuation ((shiftA r A f).coeff i) + (i : ℤ)) ≤
      min 0 ((r : ℤ) * Padic.valuation ((shiftA r A f).coeff n) + (n : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have hnonpos : ∑ i ∈ S.erase n, min 0 ((r : ℤ) * Padic.valuation ((shiftA r A f).coeff i) + (i : ℤ)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => min_le_left _ _
    linarith
  exact le_trans hle_sum (min_le_right _ _)

/-- **Inversion of `p` mod `U^M` with `WtGe (-e)`** whenever `p ∈ ℤ_[r][X]` is coprime to `U`
and has `p̄(t - A) = c_e t^e + t^{e+1}(...)` with `c_e ≠ 0` in `ZMod r` and `e < r`! -/
theorem exists_inv_p_wtGe (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (M : ℕ)
    (pZ : ℤ_[r][X]) (e : ℕ) (he : e < r)
    (hcop_pU : IsCoprime (pZ.map PadicInt.Coe.ringHom) (X ^ r + C (A : ℚ_[r])))
    (hp_low : ∀ j < e, PadicInt.toZMod ((pZ.comp (X - C (A : ℤ_[r]))).coeff j) = 0)
    (hp_e : PadicInt.toZMod ((pZ.comp (X - C (A : ℤ_[r]))).coeff e) ≠ 0) :
    ∃ inv_p : ℚ_[r][X],
      (X ^ r + C (A : ℚ_[r])) ^ M ∣ pZ.map PadicInt.Coe.ringHom * inv_p - 1 ∧
      WtGe r A (-(e : ℤ)) inv_p := by
  set U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
  set t : ℚ_[r][X] := X + C (A : ℚ_[r])
  set p : ℚ_[r][X] := pZ.map PadicInt.Coe.ringHom
  set pS : ℤ_[r][X] := pZ.comp (X - C (A : ℤ_[r]))
  have hshift_p : shiftA r A p = pS.map PadicInt.Coe.ringHom := by
    unfold shiftA p pS
    rw [Polynomial.map_comp, Polynomial.map_sub, map_X, Polynomial.map_C, PadicInt.Coe.ringHom_apply,
      PadicInt.coe_intCast]
  set ceZ : ℤ_[r] := pS.coeff e
  have hce_u : IsUnit ceZ := (padic_isUnit_iff_toZMod ceZ).mpr hp_e
  obtain ⟨u, hu⟩ := hce_u
  set ce_inv : ℚ_[r] := ((↑u⁻¹ : ℤ_[r]) : ℚ_[r])
  have hce_mul : (ceZ : ℚ_[r]) * ce_inv = 1 := by
    dsimp only [ce_inv]; rw [← PadicInt.coe_mul, ← hu, Units.mul_inv, PadicInt.coe_one]
  obtain ⟨t_inv, ht_inv_dvd, ht_inv_wt⟩ := exists_inv_X_add_A_wtGe r A hA0 hq M
  set p_rem : ℚ_[r][X] := p - C (ceZ : ℚ_[r]) * t ^ e
  have hp_rem_wt : WtGe r A ((e : ℤ) + 1) p_rem := by
    intro n hn
    have hshift_rem : shiftA r A p_rem = shiftA r A p - C (ceZ : ℚ_[r]) * X ^ e := by
      dsimp only [p_rem]; rw [shiftA_sub, shiftA_mul, shiftA_C, shiftA_pow, shiftA_X_add_A]
    rw [hshift_rem, coeff_sub, hshift_p, coeff_map, PadicInt.Coe.ringHom_apply, coeff_C_mul_X_pow] at hn ⊢
    by_cases hne : n = e
    · subst hne; simp [ceZ] at hn
    · rw [ite_eq_right hne, sub_zero] at hn ⊢
      by_cases hlt : n < e
      · obtain ⟨c, hc⟩ := (padic_dvd_iff_toZMod _).mpr (hp_low n hlt)
        rw [hc, PadicInt.coe_mul, PadicInt.coe_natCast] at hn ⊢
        have hc_ne : (c : ℚ_[r]) ≠ 0 := right_ne_zero_of_mul hn
        rw [Padic.valuation_mul (Nat.cast_ne_zero.mpr hr.out.ne_zero) hc_ne, Padic.valuation_p]
        have hv : 0 ≤ Padic.valuation (c : ℚ_[r]) := padicInt_val_nonneg r c
        have hr0 : (0 : ℤ) ≤ r := by exact_mod_cast Nat.zero_le r
        have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
        have her : (e : ℤ) + 1 ≤ r := by exact_mod_cast he
        nlinarith
      · have hgt : e + 1 ≤ n := by omega
        have hv : 0 ≤ Padic.valuation ((pS.coeff n : ℤ_[r]) : ℚ_[r]) := padicInt_val_nonneg r _
        have hr0 : (0 : ℤ) ≤ r := by exact_mod_cast Nat.zero_le r
        have hng : (e : ℤ) + 1 ≤ n := by exact_mod_cast hgt
        nlinarith
  set w0 : ℚ_[r][X] := C ce_inv * t_inv ^ e
  have hw0_wt : WtGe r A (-(e : ℤ)) w0 := by
    have h1 := wtGe_C_padicInt r A (↑u⁻¹ : ℤ_[r])
    have h2 := wtGe_pow r ht_inv_wt e
    simpa [w0, ce_inv] using wtGe_mul r h1 h2
  set Δ_mod : ℚ_[r][X] := (-w0 * p_rem) %ₘ (U ^ M)
  have hΔ_mod_wt : WtGe r A 1 Δ_mod := by
    apply wtGe_modByMonic_U_pow
    have h1 := wtGe_mul r (wtGe_neg r hw0_wt) hp_rem_wt
    exact wtGe_mono r (by omega) h1
  have hΔ_eq : U ^ M ∣ (1 - w0 * p) - Δ_mod := by
    have ht_pow : U ^ M ∣ t ^ e * t_inv ^ e - 1 := by
      obtain ⟨w, hw⟩ := ht_inv_dvd
      rw [← mul_pow, show (t * t_inv) ^ e - 1 = (∑ j ∈ range e, (t * t_inv) ^ j) * (t * t_inv - 1) from
        (geom_sum_mul _ _).symm, hw]
      exact ⟨w * ∑ j ∈ range e, (t * t_inv) ^ j, by ring⟩
    have h1 : U ^ M ∣ (1 - w0 * p) - (-w0 * p_rem) := by
      obtain ⟨w, hw⟩ := ht_pow
      refine ⟨-w, ?_⟩
      dsimp only [w0, p_rem]
      have hC : C ce_inv * C (ceZ : ℚ_[r]) = 1 := by rw [← map_mul, mul_comm, hce_mul, map_one]
      linear_combination -hw - (t ^ e * t_inv ^ e) * hC
    have h2 : U ^ M ∣ (-w0 * p_rem) - Δ_mod := by
      have hdiv := modByMonic_add_div (-w0 * p_rem) (U ^ M)
      exact ⟨(-w0 * p_rem) /ₘ (U ^ M), by dsimp only [Δ_mod]; linear_combination hdiv.symm⟩
    have h3 := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at h3
  obtain ⟨inv_p0, b0, hbez0⟩ := hcop_pU.pow_right (n := M)
  have hinv0 : U ^ M ∣ p * inv_p0 - 1 := ⟨-b0, by linear_combination hbez0⟩
  obtain ⟨k₀, hk₀⟩ := exists_wtGe r A inv_p0
  set K : ℕ := Int.toNat (max 0 (-(e : ℤ) - k₀))
  have hK : -(e : ℤ) ≤ (K : ℤ) + k₀ := by
    dsimp only [K]; omega
  set inv_p : ℚ_[r][X] := (w0 * ∑ j ∈ range K, Δ_mod ^ j + Δ_mod ^ K * inv_p0) %ₘ (U ^ M)
  refine ⟨inv_p, ?_, ?_⟩
  · obtain ⟨w1, hw1⟩ := hΔ_eq
    obtain ⟨w2, hw2⟩ := hinv0
    have h1m : U ^ M ∣ (1 - Δ_mod) * inv_p0 - w0 :=
      ⟨inv_p0 * w1 + w0 * w2, by linear_combination inv_p0 * hw1 + w0 * hw2⟩
    obtain ⟨w3, hw3⟩ := h1m
    have hgeom : (1 - Δ_mod) * ∑ j ∈ range K, Δ_mod ^ j = 1 - Δ_mod ^ K := by
      have := geom_sum_mul_neg Δ_mod K; linear_combination this
    have hdvd_eq : U ^ M ∣ (w0 * ∑ j ∈ range K, Δ_mod ^ j + Δ_mod ^ K * inv_p0) - inv_p0 :=
      ⟨-(∑ j ∈ range K, Δ_mod ^ j) * w3, by linear_combination -(∑ j ∈ range K, Δ_mod ^ j) * hw3 + inv_p0 * hgeom⟩
    have hdvd_mod : U ^ M ∣ (w0 * ∑ j ∈ range K, Δ_mod ^ j + Δ_mod ^ K * inv_p0) - inv_p := by
      have hdiv := modByMonic_add_div (w0 * ∑ j ∈ range K, Δ_mod ^ j + Δ_mod ^ K * inv_p0) (U ^ M)
      exact ⟨_ /ₘ (U ^ M), by dsimp only [inv_p]; linear_combination hdiv.symm⟩
    have hdiff : U ^ M ∣ inv_p - inv_p0 := by
      have h3 := dvd_sub hdvd_eq hdvd_mod
      rwa [show (w0 * ∑ j ∈ range K, Δ_mod ^ j + Δ_mod ^ K * inv_p0) - inv_p0 -
        ((w0 * ∑ j ∈ range K, Δ_mod ^ j + Δ_mod ^ K * inv_p0) - inv_p) = inv_p - inv_p0 by ring] at h3
    obtain ⟨w4, hw4⟩ := hdiff
    exact ⟨p * w4 + w2, by linear_combination p * hw4 + hw2⟩
  · apply wtGe_modByMonic_U_pow
    refine wtGe_add r ?_ ?_
    · have hsum_wt : WtGe r A 0 (∑ j ∈ range K, Δ_mod ^ j) :=
        wtGe_sum r _ _ fun j _ => wtGe_mono r (by omega) (wtGe_pow r hΔ_mod_wt j)
      simpa using wtGe_mul r hw0_wt hsum_wt
    · have hpow_wt : WtGe r A (K : ℤ) (Δ_mod ^ K) := by
        simpa using wtGe_pow r hΔ_mod_wt K
      exact wtGe_mono r hK (wtGe_mul r hpow_wt hk₀)

/-- **Unified `wt`-valuation bound and residue decay theorem!**
Given integral `pZ, qZ ∈ ℤ_[r][X]` with `pZ^2 - qZ^2 (X^r + A) = u₀ * h₀`, where `u₀, h₀ ∈ ℤ_[r][X]`,
`IsUnit (h₀.eval (-A))`, `u₀.map toZMod = (X + A)^(2 * e)` with `e < r` and `e ≤ r - 1`
(covering ALL three cases: `e = 0` tube, `e = g` for `δ = -1`, `e = 2g = r - 1` for `δ = +1`!),
and `p, q` coprime and `p` coprime to `U`:
for every `B : ℕ` and every `M ≥ (B + 2) * r`, the trace `polyTrace (monicPart N) S_N` lies in
`r^B ℤ_[r]`! -/
theorem residue_trace_dvd_pow_r (h7 : 7 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0)
    {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (pZ qZ u₀ h₀ : ℤ_[r][X]) (e : ℕ) (he : e < r)
    (hnormZ : pZ ^ 2 - qZ ^ 2 * (X ^ r + C (A : ℤ_[r])) = u₀ * h₀)
    (hu₀_mod : u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (2 * e))
    (hh₀_u : IsUnit (h₀.eval (-(A : ℤ_[r]))))
    (hcop_pU : IsCoprime (pZ.map PadicInt.Coe.ringHom) (X ^ r + C (A : ℚ_[r])))
    (hcop_pq : IsCoprime (pZ.map PadicInt.Coe.ringHom) (qZ.map PadicInt.Coe.ringHom))
    (B M : ℕ) (hM : (B + 2) * r ≤ M)
    {inv_pN inv_UN : ℚ_[r][X]}
    (hinv_pN : (pZ.map PadicInt.Coe.ringHom ^ 2 -
        qZ.map PadicInt.Coe.ringHom ^ 2 * (X ^ r + C (A : ℚ_[r]))) ∣
        pZ.map PadicInt.Coe.ringHom * inv_pN - 1)
    (hinv_UN : (pZ.map PadicInt.Coe.ringHom ^ 2 -
        qZ.map PadicInt.Coe.ringHom ^ 2 * (X ^ r + C (A : ℚ_[r]))) ∣
        (X ^ r + C (A : ℚ_[r])) * inv_UN - 1) :
    let p : ℚ_[r][X] := pZ.map PadicInt.Coe.ringHom
    let q : ℚ_[r][X] := qZ.map PadicInt.Coe.ringHom
    let U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
    let N : ℚ_[r][X] := p ^ 2 - q ^ 2 * U
    let S_N : ℚ_[r][X] := ∑ k ∈ range M,
      C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * (-q * inv_pN) * inv_UN ^ k
    ∃ z : ℤ_[r], (z : ℚ_[r]) = polyTrace (monicPart N) S_N ∧ (r : ℤ_[r]) ^ B ∣ z := by
  intro p q U N S_N
  set g : ℕ := (r - 1) / 2
  have h2g : 2 * g = r - 1 := by obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
  have hM1 : 1 ≤ M := by have := hr.out.pos; nlinarith
  -- Step 1: Work in `ZMod r[X]` shifted by `t = X + A` to find `v_t(p̄) = e` and `v_t(q̄) ≥ max 0 (e - g)`!
  set pS : ℤ_[r][X] := pZ.comp (X - C (A : ℤ_[r]))
  set qS : ℤ_[r][X] := qZ.comp (X - C (A : ℤ_[r]))
  set hS : ℤ_[r][X] := h₀.comp (X - C (A : ℤ_[r]))
  set pBar : (ZMod r)[X] := pS.map PadicInt.toZMod
  set qBar : (ZMod r)[X] := qS.map PadicInt.toZMod
  set hBar : (ZMod r)[X] := hS.map PadicInt.toZMod
  have hmod_eq : pBar ^ 2 - qBar ^ 2 * X ^ r = X ^ (2 * e) * hBar := by
    have hcomp := congrArg (fun f : ℤ_[r][X] => (f.comp (X - C (A : ℤ_[r]))).map PadicInt.toZMod) hnormZ
    have hU_mod : ((X ^ r + C (A : ℤ_[r])).comp (X - C (A : ℤ_[r]))).map PadicInt.toZMod = X ^ r := by
      rw [add_comp, pow_comp, X_comp, C_comp, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_sub, map_X, Polynomial.map_C, map_intCast, sub_eq_add_neg, add_pow_char,
        neg_pow, (Fact.out : Odd r).neg_one_pow, neg_one_mul, ← map_pow C, ZMod.pow_card]
      ring
    have hu_mod' : (u₀.comp (X - C (A : ℤ_[r]))).map PadicInt.toZMod = X ^ (2 * e) := by
      rw [Polynomial.map_comp, hu₀_mod, pow_comp, add_comp, X_comp, C_comp,
        Polynomial.map_sub, map_X, Polynomial.map_C, map_intCast]
      simp
    simp only [sub_comp, pow_comp, mul_comp, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, hU_mod, hu_mod'] at hcomp
    exact hcomp
  have hhBar0 : hBar.coeff 0 ≠ 0 := by
    have h1 : hBar.coeff 0 = PadicInt.toZMod (h₀.eval (-(A : ℤ_[r]))) := by
      dsimp only [hBar, hS]
      rw [coeff_map, coeff_zero_eq_eval_zero, eval_comp, eval_sub, eval_X, eval_C, zero_sub]
    rw [h1]
    exact (padic_isUnit_iff_toZMod _).mp hh₀_u
  -- By parity of `2 * j` vs `2 * j + r`:
  -- First, for all `j < e`: `pBar.coeff j = 0`, AND for all `2 * j + r < 2 * e`: `qBar.coeff j = 0`!
  have hpq_low : (∀ j < e, pBar.coeff j = 0) ∧ (∀ j, 2 * j + r < 2 * e → qBar.coeff j = 0) := by
    -- Strong induction on `n` for `n < 2 * e`:
    have hInd : ∀ n < 2 * e,
        (∀ j, 2 * j ≤ n → pBar.coeff j = 0) ∧ (∀ j, 2 * j + r ≤ n → qBar.coeff j = 0) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have hprev_p : ∀ j, 2 * j < n → pBar.coeff j = 0 := fun j hj =>
          (ih (2 * j) hj (by omega)).1 j le_rfl
        have hprev_q : ∀ j, 2 * j + r < n → qBar.coeff j = 0 := fun j hj =>
          (ih (2 * j + r) hj (by omega)).2 j le_rfl
        have hrhs0 : (X ^ (2 * e) * hBar).coeff n = 0 := by
          rw [coeff_X_pow_mul', ite_eq_right (by omega)]
        have hcoeff_n := congrArg (fun f : (ZMod r)[X] => f.coeff n) hmod_eq
        rw [coeff_sub, hrhs0] at hcoeff_n
        constructor
        · intro j hj
          by_cases hlt : 2 * j < n
          · exact hprev_p j hlt
          · have h2j : n = 2 * j := by omega
            subst h2j
            -- `coeff (2j) (pBar^2) = (pBar.coeff j)^2`, and `coeff (2j) (qBar^2 * X^r) = 0` (since `2j - r` is odd)!
            have hp2 : (pBar ^ 2).coeff (2 * j) = (pBar.coeff j) ^ 2 := by
              rw [sq, coeff_mul, Finset.sum_eq_single (j, j)]
              · ring
              · intro ab hab hne
                rw [mem_antidiagonal] at hab
                by_cases ha : ab.1 < j
                · rw [hprev_p ab.1 (by omega), zero_mul]
                · have hb : ab.2 < j := by
                    by_contra hge
                    exact hne (Prod.ext (by omega) (by omega))
                  rw [hprev_p ab.2 (by omega), mul_zero]
              · intro h; exact absurd (mem_antidiagonal.mpr (by omega)) h
            have hq2 : (qBar ^ 2 * X ^ r).coeff (2 * j) = 0 := by
              rw [mul_comm, coeff_X_pow_mul']
              split_ifs with hge
              · rw [sq, coeff_mul]
                refine sum_eq_zero fun ab hab => ?_
                rw [mem_antidiagonal] at hab
                have hmin : 2 * ab.1 + r < 2 * j ∨ 2 * ab.2 + r < 2 * j := by
                  obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
                rcases hmin with h1 | h2
                · rw [hprev_q ab.1 h1, zero_mul]
                · rw [hprev_q ab.2 h2, mul_zero]
              · rfl
            rw [hp2, hq2, sub_zero] at hcoeff_n
            exact eq_zero_of_pow_eq_zero hcoeff_n
        · intro j hj
          by_cases hlt : 2 * j + r < n
          · exact hprev_q j hlt
          · have h2jr : n = 2 * j + r := by omega
            subst h2jr
            have hp2 : (pBar ^ 2).coeff (2 * j + r) = 0 := by
              rw [sq, coeff_mul]
              refine sum_eq_zero fun ab hab => ?_
              rw [mem_antidiagonal] at hab
              have hmin : 2 * ab.1 < 2 * j + r ∨ 2 * ab.2 < 2 * j + r := by
                obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
              rcases hmin with h1 | h2
              · rw [hprev_p ab.1 h1, zero_mul]
              · rw [hprev_p ab.2 h2, mul_zero]
            have hq2 : (qBar ^ 2 * X ^ r).coeff (2 * j + r) = (qBar.coeff j) ^ 2 := by
              rw [mul_comm, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel, sq, coeff_mul,
                Finset.sum_eq_single (j, j)]
              · ring
              · intro ab hab hne
                rw [mem_antidiagonal] at hab
                by_cases ha : ab.1 < j
                · rw [hprev_q ab.1 (by omega), zero_mul]
                · have hb : ab.2 < j := by
                    by_contra hge
                    exact hne (Prod.ext (by omega) (by omega))
                  rw [hprev_q ab.2 (by omega), mul_zero]
              · intro h; exact absurd (mem_antidiagonal.mpr (by omega)) h
            rw [hp2, hq2, zero_sub, neg_eq_zero] at hcoeff_n
            exact eq_zero_of_pow_eq_zero hcoeff_n
    constructor
    · intro j hj
      exact (hInd (2 * j) (by omega)).1 j le_rfl
    · intro j hj
      exact (hInd (2 * j + r) hj).2 j le_rfl
  -- Also `pBar.coeff e ≠ 0` (comparing `coeff (2 * e)` of `hmod_eq`)!
  have hp_e : pBar.coeff e ≠ 0 := by
    have hcoeff := congrArg (fun f : (ZMod r)[X] => f.coeff (2 * e)) hmod_eq
    rw [coeff_sub, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at hcoeff
    have hp2 : (pBar ^ 2).coeff (2 * e) = (pBar.coeff e) ^ 2 := by
      rw [sq, coeff_mul, Finset.sum_eq_single (e, e)]
      · ring
      · intro ab hab hne
        rw [mem_antidiagonal] at hab
        by_cases ha : ab.1 < e
        · rw [hpq_low.1 ab.1 ha, zero_mul]
        · have hb : ab.2 < e := by
            by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          rw [hpq_low.1 ab.2 hb, mul_zero]
      · intro h; exact absurd (mem_antidiagonal.mpr (by omega)) h
    have hq2 : (qBar ^ 2 * X ^ r).coeff (2 * e) = 0 := by
      rw [mul_comm, coeff_X_pow_mul']
      split_ifs with hge
      · rw [sq, coeff_mul]
        refine sum_eq_zero fun ab hab => ?_
        rw [mem_antidiagonal] at hab
        have hmin : 2 * ab.1 + r < 2 * e ∨ 2 * ab.2 + r < 2 * e := by
          obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
        rcases hmin with h1 | h2
        · rw [hpq_low.2 ab.1 h1, zero_mul]
        · rw [hpq_low.2 ab.2 h2, mul_zero]
      · rfl
    rw [hp2, hq2, sub_zero] at hcoeff
    intro h0; rw [h0, zero_pow two_ne_zero] at hcoeff
    exact hhBar0 hcoeff.symm
  -- Step 2: Obtain `inv_pU` with `U^M ∣ p * inv_pU - 1` and `WtGe (-e) inv_pU`, and show `WtGe (-g) (q * inv_pU)`!
  obtain ⟨inv_pU, hinv_pU, hinv_wt⟩ := exists_inv_p_wtGe r A hA0 hq M pZ e he hcop_pU
    (fun j hj => by have h1 := hpq_low.1 j hj; dsimp only [pBar, pS] at h1; rwa [coeff_map] at h1)
    (by have h1 := hp_e; dsimp only [pBar, pS] at h1; rwa [coeff_map] at h1)
  have hq_wt : WtGe r A ((e : ℤ) - (g : ℤ)) q := by
    by_cases heg : e ≤ g
    · exact wtGe_mono r (by omega) (wtGe_of_padicInt r A qZ)
    · -- `e > g`: show `WtGe (e - g) q` since `qBar.coeff j = 0` for all `j < e - g`!
      have hshift_q : shiftA r A q = qS.map PadicInt.Coe.ringHom := by
        unfold shiftA q qS
        rw [Polynomial.map_comp, Polynomial.map_sub, map_X, Polynomial.map_C,
          PadicInt.Coe.ringHom_apply, PadicInt.coe_intCast]
      intro n hn
      rw [hshift_q, coeff_map, PadicInt.Coe.ringHom_apply] at hn ⊢
      by_cases hlt : n < e - g
      · have hq0 : PadicInt.toZMod (qS.coeff n) = 0 := by
          have := hpq_low.2 n (by omega)
          dsimp only [qBar] at this; rwa [coeff_map] at this
        obtain ⟨c, hc⟩ := (padic_dvd_iff_toZMod _).mpr hq0
        rw [hc, PadicInt.coe_mul, PadicInt.coe_natCast] at hn ⊢
        have hc_ne : (c : ℚ_[r]) ≠ 0 := right_ne_zero_of_mul hn
        rw [Padic.valuation_mul (Nat.cast_ne_zero.mpr hr.out.ne_zero) hc_ne, Padic.valuation_p]
        have hv : 0 ≤ Padic.valuation (c : ℚ_[r]) := padicInt_val_nonneg r c
        have hr0 : (0 : ℤ) ≤ r := by exact_mod_cast Nat.zero_le r
        have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
        nlinarith
      · have hv : 0 ≤ Padic.valuation ((qS.coeff n : ℤ_[r]) : ℚ_[r]) := padicInt_val_nonneg r _
        have hr0 : (0 : ℤ) ≤ r := by exact_mod_cast Nat.zero_le r
        have hnge : (e : ℤ) - (g : ℤ) ≤ n := by omega
        nlinarith
  have hRp_wt : WtGe r A (-(g : ℤ)) (q * inv_pU) := by
    have := wtGe_mul r hq_wt hinv_wt
    exact wtGe_mono r (by omega) this
  -- Step 3: Apply `residue_identity_exact` and show each term of the RHS lies in `r^B ℤ_[r]`!
  have hres := residue_identity_exact r A hm hM1 hcop_pU hcop_pq hinv_pU hinv_pN hinv_UN
  obtain ⟨κZ, hκQ, hκ_dvd⟩ := exists_kappaZ r A hm M
  obtain ⟨κ_rem, hκ_fac⟩ := hκ_dvd
  -- For each `s ∈ range M`, show `2 * kappaQ * (2s+1)⁻¹ * coeff_{r(M-s)-1}(...) ∈ r^B ℤ_[r]`!
  have hterm_z : ∀ s ∈ range M, ∃ zs : ℤ_[r],
      (zs : ℚ_[r]) = 2 * kappaQ r A m M * (((2 * s + 1 : ℕ) : ℚ_[r])⁻¹ *
        ((X ^ (m - 1) * (q * inv_pU) ^ (2 * s + 1)) %ₘ (U ^ (M - s))).coeff (r * (M - s) - 1)) ∧
      (r : ℤ_[r]) ^ B ∣ zs := by
    intro s hs
    have hs_lt := mem_range.mp hs
    have hMs1 : 1 ≤ M - s := by omega
    set rem_s := (X ^ (m - 1) * (q * inv_pU) ^ (2 * s + 1)) %ₘ (U ^ (M - s))
    set coeff_s : ℚ_[r] := rem_s.coeff (r * (M - s) - 1)
    have hrem_wt : WtGe r A (-(((2 * s + 1 : ℕ) : ℤ) * (g : ℤ))) rem_s := by
      apply wtGe_modByMonic_U_pow
      have hxm : WtGe r A 0 (X ^ (m - 1) : ℚ_[r][X]) := by
        simpa [Polynomial.map_pow, map_X] using wtGe_of_padicInt r A (X ^ (m - 1) : ℤ_[r][X])
      have hpow := wtGe_pow r hRp_wt (2 * s + 1)
      have := wtGe_mul r hxm hpow
      exact wtGe_mono r (by linarith) this
    have hcoeff_int : ∃ cz : ℤ_[r], (cz : ℚ_[r]) = (r : ℚ_[r]) ^ M * coeff_s := by
      by_cases hc0 : coeff_s = 0
      · exact ⟨0, by rw [hc0, mul_zero, PadicInt.coe_zero]⟩
      have hUMs_m : (U ^ (M - s)).Monic := (monic_X_pow_add_C (A : ℚ_[r]) hr.out.ne_zero).pow (M - s)
      have hrem_deg : rem_s = 0 ∨ rem_s.natDegree < r * (M - s) := by
        by_cases h0 : rem_s = 0
        · exact Or.inl h0
        have hlt := degree_modByMonic_lt (X ^ (m - 1) * (q * inv_pU) ^ (2 * s + 1)) hUMs_m
        rw [degree_eq_natDegree h0, degree_eq_natDegree hUMs_m.ne_zero,
          (monic_X_pow_add_C (A : ℚ_[r]) hr.out.ne_zero).natDegree_pow, natDegree_X_pow_add_C] at hlt
        exact Or.inr (by rw [mul_comm]; exact_mod_cast hlt)
      have hrMs_pos : 1 ≤ r * (M - s) := by have := hr.out.pos; nlinarith
      have hsh_eq : (shiftA r A rem_s).coeff (r * (M - s) - 1) = coeff_s :=
        coeff_top_shiftA r A hrMs_pos hrem_deg
      have hwt := hrem_wt (r * (M - s) - 1) (by rwa [hsh_eq])
      rw [hsh_eq] at hwt
      have hv_ge : -(M : ℤ) ≤ Padic.valuation coeff_s := by
        have h1 : (r : ℤ) * ((M : ℤ) + Padic.valuation coeff_s) ≥ (s : ℤ) + 1 - (g : ℤ) := by
          have hrMs : ((r * (M - s) - 1 : ℕ) : ℤ) = (r : ℤ) * ((M : ℤ) - (s : ℤ)) - 1 := by
            have hsub : ((M - s : ℕ) : ℤ) = (M : ℤ) - (s : ℤ) := Nat.cast_sub (by omega)
            rw [Nat.cast_sub hrMs_pos, Nat.cast_mul, hsub, Nat.cast_one]
          rw [hrMs] at hwt
          have h2gZ : 2 * (g : ℤ) = (r : ℤ) - 1 := by have hr1 : 1 ≤ r := hr.out.one_le; omega
          push_cast at hwt
          nlinarith
        have hr_pos : (0 : ℤ) < r := by exact_mod_cast hr.out.pos
        have hgt_neg : -(r : ℤ) < (r : ℤ) * ((M : ℤ) + Padic.valuation coeff_s) := by omega
        have hnonneg : 0 ≤ (M : ℤ) + Padic.valuation coeff_s := by
          by_contra hlt'
          push Not at hlt'
          have hle1 : (M : ℤ) + Padic.valuation coeff_s ≤ -1 := by omega
          nlinarith
        omega
      have hnorm_le : ‖(r : ℚ_[r]) ^ M * coeff_s‖ ≤ 1 := by
        rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hc0]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.out.pos
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.out.one_le
        calc ((r : ℝ)⁻¹) ^ M * (r : ℝ) ^ (-Padic.valuation coeff_s)
            = (r : ℝ) ^ (-(M : ℤ)) * (r : ℝ) ^ (-Padic.valuation coeff_s) := by
                rw [inv_pow, ← zpow_natCast (r : ℝ) M, ← zpow_neg]
          _ = (r : ℝ) ^ (-((M : ℤ) + Padic.valuation coeff_s)) := by
                rw [← zpow_add₀ (ne_of_gt hr_pos)]; congr 1; omega
          _ ≤ 1 := zpow_le_one_of_nonpos₀ hr1 (by omega)
      exact ⟨⟨(r : ℚ_[r]) ^ M * coeff_s, hnorm_le⟩, rfl⟩
    obtain ⟨cz, hcz⟩ := hcoeff_int
    have hodd_split : oddDoubleFact M = (2 * s + 1) * ∏ j ∈ (range M).erase s, (2 * j + 1) := by
      unfold oddDoubleFact
      exact (Finset.mul_prod_erase (range M) (fun j => 2 * j + 1) hs).symm
    obtain ⟨qB, hqB⟩ := pow_r_dvd_oddDoubleFact_erase r B M s hs_lt hM
    refine ⟨2 * κ_rem * ((∏ j ∈ (range M).erase s, (2 * j + 1) : ℕ) : ℤ_[r]) * cz, ?_, ?_⟩
    · have hs_ne : ((2 * s + 1 : ℕ) : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2coe : ((2 : ℤ_[r]) : ℚ_[r]) = 2 := map_ofNat PadicInt.Coe.ringHom 2
      rw [← hκQ, hκ_fac, hodd_split,
        PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul, h2coe, PadicInt.coe_natCast, hcz,
        PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
        PadicInt.coe_natCast, Nat.cast_mul]
      field_simp [hs_ne]
    · rw [hqB, Nat.cast_mul, Nat.cast_pow]
      exact ⟨2 * κ_rem * (qB : ℤ_[r]) * cz, by ring⟩
  choose zs hzsQ hzs_dvd using hterm_z
  refine ⟨-(∑ s ∈ (range M).attach, zs s.1 s.2), ?_, ?_⟩
  · have hsum_rhs : ((∑ s ∈ (range M).attach, zs s.1 s.2 : ℤ_[r]) : ℚ_[r]) =
        2 * kappaQ r A m M * ∑ s ∈ range M,
          ((2 * s + 1 : ℕ) : ℚ_[r])⁻¹ *
            ((X ^ (m - 1) * (q * inv_pU) ^ (2 * s + 1)) %ₘ (U ^ (M - s))).coeff (r * (M - s) - 1) := by
      change PadicInt.Coe.ringHom (∑ s ∈ (range M).attach, zs s.1 s.2) = _
      rw [map_sum, Finset.mul_sum]
      calc ∑ s ∈ (range M).attach, (zs s.1 s.2 : ℚ_[r])
          = ∑ s ∈ (range M).attach, 2 * kappaQ r A m M * (((2 * s.1 + 1 : ℕ) : ℚ_[r])⁻¹ *
              ((X ^ (m - 1) * (q * inv_pU) ^ (2 * s.1 + 1)) %ₘ (U ^ (M - s.1))).coeff (r * (M - s.1) - 1)) :=
              sum_congr rfl fun s _ => hzsQ s.1 s.2
        _ = ∑ s ∈ range M, 2 * kappaQ r A m M * (((2 * s + 1 : ℕ) : ℚ_[r])⁻¹ *
              ((X ^ (m - 1) * (q * inv_pU) ^ (2 * s + 1)) %ₘ (U ^ (M - s))).coeff (r * (M - s) - 1)) :=
              Finset.sum_attach (range M) (fun s => 2 * kappaQ r A m M * (((2 * s + 1 : ℕ) : ℚ_[r])⁻¹ *
                ((X ^ (m - 1) * (q * inv_pU) ^ (2 * s + 1)) %ₘ (U ^ (M - s))).coeff (r * (M - s) - 1)))
    rw [PadicInt.coe_neg, hsum_rhs]
    linear_combination -hres
  · exact dvd_neg.mpr (Finset.dvd_sum fun s _ => hzs_dvd s.1 s.2)

end K4D

/-! ## 4. Tube logarithm `H_tube` via `S_N` and agreement with `D.L` (`K4E`) -/

section K4E

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- In any finite free `ℤ_[r]`-algebra `B`, every element `1 + r * z` is a unit. -/
theorem isUnit_one_add_r_mul_of_free_finite {B : Type*} [CommRing B] [Algebra ℤ_[r] B]
    [Module.Free ℤ_[r] B] [Module.Finite ℤ_[r] B] (z : B) :
    IsUnit (1 + (r : B) * z) := by
  classical
  let b := Module.Free.chooseBasis ℤ_[r] B
  let u : ℕ → B := fun n => ∑ k ∈ range n, (-(r : B) * z) ^ k
  have hu : ∀ n : ℕ, (r : B) ^ n ∣ u (n + 1) - u n := fun n => by
    dsimp only [u]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    refine ⟨((-1 : B) * z) ^ n, ?_⟩
    rw [show -(r : B) * z = (r : B) * ((-1 : B) * z) by ring, mul_pow]
  obtain ⟨L, hL⟩ := InvPow.basis_lim b u hu
  have hmul : (1 + (r : B) * z) * L = 1 := by
    apply sub_eq_zero.mp
    apply InvPow.basis_haus b
    intro n
    obtain ⟨c, hc⟩ := hL n
    have hgeom : (1 + (r : B) * z) * u n = 1 - (-(r : B) * z) ^ n := by
      have h1 : (1 - (-(r : B) * z)) * u n = 1 - (-(r : B) * z) ^ n := by
        have := geom_sum_mul_neg (-(r : B) * z) n
        dsimp only [u]; linear_combination this
      convert h1 using 2; ring
    have hpow : (r : B) ^ n ∣ (-(r : B) * z) ^ n := by
      refine ⟨((-1 : B) * z) ^ n, ?_⟩
      rw [show -(r : B) * z = (r : B) * ((-1 : B) * z) by ring, mul_pow]
    obtain ⟨d, hd⟩ := hpow
    refine ⟨-(1 + (r : B) * z) * c - d, ?_⟩
    linear_combination -(1 + (r : B) * z) * hc + hgeom - hd
  exact isUnit_iff_exists_inv.mpr ⟨L, hmul⟩

/-- On any tube ideal `I` of `OInt r A`, the image of `y` in `OInt r A ⧸ I` is a unit. -/
theorem isUnit_mk_y_of_isTubeIdeal (A : ℤ) {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I) :
    IsUnit (Ideal.Quotient.mk I (OInt.y r A)) := by
  haveI : Module.Free ℤ_[r] (OInt r A ⧸ I) := hI.1
  haveI : Module.Finite ℤ_[r] (OInt r A ⧸ I) := hI.2.1
  set B := OInt r A ⧸ I
  set xB : B := Ideal.Quotient.mk I (OInt.x r A)
  set yB : B := Ideal.Quotient.mk I (OInt.y r A)
  set tB : B := Ideal.Quotient.mk I (OInt.x r A + (A : OInt r A))
  have htB_u : IsUnit tB := hI.2.2
  have hxB_eq : xB = tB + (-(A : B)) := by
    dsimp only [xB, tB]; rw [map_add (Ideal.Quotient.mk I), map_intCast (Ideal.Quotient.mk I)]; ring
  have hy_sq : yB ^ 2 = xB ^ r + (A : B) := by
    have h0 : OInt.y r A ^ 2 = OInt.x r A ^ r + (A : OInt r A) := by
      rw [OInt.y_sq, map_add (AdjoinRoot.of _), map_pow (AdjoinRoot.of _)]
      rfl
    have h := congrArg (Ideal.Quotient.mk I) h0
    rw [map_pow (Ideal.Quotient.mk I), map_add (Ideal.Quotient.mk I),
      map_pow (Ideal.Quotient.mk I), map_intCast (Ideal.Quotient.mk I)] at h
    exact h
  have hbin := LogCI.add_pow_prime_sub hr.out tB (-(A : B))
  have hflt := LogCI.intCast_pow_sub_dvd (r := r) (B := B) (Fact.out : Odd r) A
  have hodd : Odd r := Fact.out
  have hnegA : (-(A : B)) ^ r = -((A : B) ^ r) := hodd.neg_pow _
  have hdvd_y2 : (r : B) ∣ yB ^ 2 - tB ^ r := by
    obtain ⟨c1, hc1⟩ := hbin
    obtain ⟨c2, hc2⟩ := hflt
    refine ⟨c1 - c2, ?_⟩
    rw [hy_sq, hxB_eq]
    linear_combination hc1 + hnegA - hc2
  obtain ⟨w, hw⟩ := hdvd_y2
  obtain ⟨u_t, hu_t⟩ := htB_u.pow r
  have hu_mul : (↑u_t⁻¹ : B) * tB ^ r = 1 := by rw [← hu_t, Units.inv_mul]
  have hy2_eq : yB ^ 2 = tB ^ r * (1 + (r : B) * ((↑u_t⁻¹ : B) * w)) := by
    calc yB ^ 2 = tB ^ r + (r : B) * w := by linear_combination hw
      _ = tB ^ r + (tB ^ r * (↑u_t⁻¹ : B)) * ((r : B) * w) := by rw [mul_comm (tB ^ r), hu_mul, one_mul]
      _ = tB ^ r * (1 + (r : B) * ((↑u_t⁻¹ : B) * w)) := by ring
  have hy2_u : IsUnit (yB ^ 2) := by
    rw [hy2_eq]
    exact (htB_u.pow r).mul (isUnit_one_add_r_mul_of_free_finite r _)
  obtain ⟨u_inv, hu_inv⟩ := hy2_u.exists_right_inv
  exact isUnit_iff_exists_inv.mpr ⟨yB * u_inv, by linear_combination hu_inv⟩

/-- Integral coefficient `c_{m,k} ∈ ℤ_[r]` chosen from `exists_cCoeffZ`. -/
noncomputable def cCoeffZ {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (k : ℕ) : ℤ_[r] :=
  (exists_cCoeffZ r hm k).choose

theorem coe_cCoeffZ {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (k : ℕ) :
    (cCoeffZ r hm k : ℚ_[r]) = cCoeffQ r m k :=
  (exists_cCoeffZ r hm k).choose_spec.1

theorem pow_r_dvd_cCoeffZ {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (k : ℕ) :
    (r : ℤ_[r]) ^ k ∣ cCoeffZ r hm k :=
  (exists_cCoeffZ r hm k).choose_spec.2

/-- Partial sum `S_N(x, y) = ∑_{k=0}^{N-1} c_{m,k} A^k x^m y^{-(2k+1)}` in `OInt r A ⧸ I`. -/
noncomputable def sNOInt (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) (N : ℕ) : OInt r A ⧸ I :=
  let y_inv : OInt r A ⧸ I := ↑(isUnit_mk_y_of_isTubeIdeal r A hI).unit⁻¹
  ∑ k ∈ range N,
    cCoeffZ r hm k •
      (((A : OInt r A ⧸ I) ^ k) * (Ideal.Quotient.mk I (OInt.x r A)) ^ m * y_inv ^ (2 * k + 1))

/-- Trace of `S_N` over `OInt r A ⧸ I`. -/
noncomputable def tubeTrSN (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) (N : ℕ) : ℤ_[r] :=
  Algebra.trace ℤ_[r] (OInt r A ⧸ I) (sNOInt r A hm I hI N)

theorem pow_r_dvd_tubeTrSN_step (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) (N : ℕ) :
    (r : ℤ_[r]) ^ N ∣ tubeTrSN r A hm I hI (N + 1) - tubeTrSN r A hm I hI N := by
  unfold tubeTrSN sNOInt
  rw [Finset.sum_range_succ, map_add, add_sub_cancel_left, LinearMap.map_smul, smul_eq_mul]
  exact dvd_mul_of_dvd_left (pow_r_dvd_cCoeffZ r hm N) _

/-- `r`-adic limit `H_tube(I, m) = lim_{N → ∞} Tr_{OInt / I}(S_N)` in `ℤ_[r]`. -/
noncomputable def tubeTrS (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) : ℤ_[r] :=
  (InvPow.padic_lim (tubeTrSN r A hm I hI) (pow_r_dvd_tubeTrSN_step r A hm I hI)).choose

theorem tubeTrS_spec (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) (N : ℕ) :
    (r : ℤ_[r]) ^ N ∣ tubeTrSN r A hm I hI N - tubeTrS r A hm I hI :=
  (InvPow.padic_lim (tubeTrSN r A hm I hI) (pow_r_dvd_tubeTrSN_step r A hm I hI)).choose_spec N

theorem tubeTrS_eq_of_forall_dvd (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) (L : ℤ_[r])
    (hL : ∀ N : ℕ, (r : ℤ_[r]) ^ N ∣ tubeTrSN r A hm I hI N - L) :
    tubeTrS r A hm I hI = L := by
  apply sub_eq_zero.mp
  apply InvPow.padic_haus
  intro N
  have h1 := tubeTrS_spec r A hm I hI N
  have h2 := hL N
  have hsub : tubeTrS r A hm I hI - L =
      (tubeTrSN r A hm I hI N - L) - (tubeTrSN r A hm I hI N - tubeTrS r A hm I hI) := by ring
  rw [hsub]
  exact dvd_sub h2 h1

/-- Induced ring hom `OInt r A ⧸ I →+* CoordRing ℚ_[r] r A ⧸ Ideal.map (iotaO r A) I`. -/
noncomputable def quotIotaO (A : ℤ) (I : Ideal (OInt r A)) :
    (OInt r A ⧸ I) →+* (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.map (iotaO r A) I) :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk (Ideal.map (iotaO r A) I)).comp (iotaO r A))
    fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem (iotaO r A) hx

@[simp] theorem quotIotaO_mk (A : ℤ) (I : Ideal (OInt r A)) (x : OInt r A) :
    quotIotaO r A I (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk (Ideal.map (iotaO r A) I) (iotaO r A x) := rfl

theorem quotIotaO_smul (A : ℤ) (I : Ideal (OInt r A)) (c : ℤ_[r]) (z : OInt r A ⧸ I) :
    quotIotaO r A I (c • z) = (c : ℚ_[r]) • quotIotaO r A I z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h1 : c • Ideal.Quotient.mk I x = Ideal.Quotient.mk I (algebraMap ℤ_[r] (OInt r A) c * x) := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[r] (OInt r A) (OInt r A ⧸ I),
      Ideal.Quotient.algebraMap_eq, ← map_mul]
  rw [h1, quotIotaO_mk, quotIotaO_mk, map_mul (iotaO r A), iotaO_algebraMap, map_mul,
    Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r]))
      (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.map (iotaO r A) I),
    Ideal.Quotient.algebraMap_eq]
  rfl

/-- Base-change of `Algebra.trace` from `OInt r A ⧸ I` (finite free over `ℤ_[r]`) to
`CoordRing ℚ_[r] r A ⧸ Ideal.map (iotaO r A) I` over `ℚ_[r]`. -/
theorem trace_oInt_quot_eq_trace_coordRing_quot (A : ℤ) (I : Ideal (OInt r A))
    [Module.Free ℤ_[r] (OInt r A ⧸ I)] [Module.Finite ℤ_[r] (OInt r A ⧸ I)]
    (z : OInt r A ⧸ I) :
    ((Algebra.trace ℤ_[r] (OInt r A ⧸ I) z : ℤ_[r]) : ℚ_[r]) =
      Algebra.trace ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.map (iotaO r A) I)
        (quotIotaO r A I z) := by
  classical
  let b := Module.Free.chooseBasis ℤ_[r] (OInt r A ⧸ I)
  let ι := Module.Free.ChooseBasisIndex ℤ_[r] (OInt r A ⧸ I)
  let QK := CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.map (iotaO r A) I
  let v : ι → QK := fun i => quotIotaO r A I (b i)
  -- `v` is linearly independent over `ℚ_[r]`:
  have hli : LinearIndependent ℚ_[r] v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    obtain ⟨k, g, hg⟩ := LogCM3.exists_pow_mul_family_padicInt r Finset.univ f
    have hrk_ne : (r : ℚ_[r]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hr.out.ne_zero)
    have hsum0 : quotIotaO r A I (∑ i : ι, g i • b i) = 0 := by
      rw [map_sum]
      calc ∑ i : ι, quotIotaO r A I (g i • b i)
          = ∑ i : ι, (g i : ℚ_[r]) • v i := sum_congr rfl fun i _ => quotIotaO_smul r A I _ _
        _ = ∑ i : ι, ((r : ℚ_[r]) ^ k * f i) • v i := sum_congr rfl fun i _ => by rw [hg i (mem_univ i)]
        _ = (r : ℚ_[r]) ^ k • ∑ i : ι, f i • v i := by rw [Finset.smul_sum]; refine sum_congr rfl fun i _ => mul_smul _ _ _
        _ = 0 := by rw [hf, smul_zero]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (∑ i : ι, g i • b i)
    rw [← ha, quotIotaO_mk, Ideal.Quotient.eq_zero_iff_mem] at hsum0
    obtain ⟨n, b₀, hb₀, hnb₀⟩ := LogCM2.exists_pow_mul_mem_of_mem_map r A I hsum0
    have hmk0 : ((r : ℤ_[r]) ^ n) • (∑ i : ι, g i • b i) = 0 := by
      rw [← ha, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[r] (OInt r A) (OInt r A ⧸ I),
        Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, map_pow, map_natCast]
      have heq : (r : OInt r A) ^ n * a = b₀ := iotaO_injective r A (by
        rw [map_mul (iotaO r A), map_pow (iotaO r A), map_natCast (iotaO r A)]; exact hnb₀)
      rwa [heq]
    rw [Finset.smul_sum] at hmk0
    have hcoeff0 : ∀ i : ι, (r : ℤ_[r]) ^ n * g i = 0 := by
      have hliZ := Fintype.linearIndependent_iff.mp b.linearIndependent
      apply hliZ (fun i => (r : ℤ_[r]) ^ n * g i)
      convert hmk0 using 1
      refine sum_congr rfl fun i _ => mul_smul _ _ _
    intro i
    have hgi0 : g i = 0 :=
      (mul_eq_zero.mp (hcoeff0 i)).resolve_left (pow_ne_zero n (Nat.cast_ne_zero.mpr hr.out.ne_zero))
    have hfi := hg i (mem_univ i)
    rw [hgi0, PadicInt.coe_zero] at hfi
    exact (mul_eq_zero.mp hfi.symm).resolve_left hrk_ne
  -- `v` spans `QK` over `ℚ_[r]`:
  have hsp : ⊤ ≤ Submodule.span ℚ_[r] (Set.range v) := by
    intro q _
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨N, c, hc⟩ := LogCM2.exists_pow_mul_eq_iotaO r A w
    have hrN_ne : (r : ℚ_[r]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hr.out.ne_zero)
    have hmk_eq : Ideal.Quotient.mk (Ideal.map (iotaO r A) I) w =
        (((r : ℚ_[r]) ^ N)⁻¹) • quotIotaO r A I (Ideal.Quotient.mk I c) := by
      rw [quotIotaO_mk, ← hc, map_mul, map_pow, map_natCast]
      have hsc : ((r : QK) ^ N) = ((r : ℚ_[r]) ^ N) • (1 : QK) := by
        rw [Algebra.smul_def, mul_one, map_pow, map_natCast]
      rw [hsc, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hrN_ne, one_smul]
    rw [hmk_eq]
    refine Submodule.smul_mem _ _ ?_
    rw [← b.sum_repr (Ideal.Quotient.mk I c), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [quotIotaO_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK : Module.Basis ι ℚ_[r] QK := Module.Basis.mk hli hsp
  have hbK_apply : ∀ i : ι, bK i = quotIotaO r A I (b i) := fun i => Module.Basis.mk_apply hli hsp i
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace bK]
  simp only [Matrix.trace, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  change PadicInt.Coe.ringHom (∑ i : ι, b.repr (z * b i) i) = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hmul_eq : quotIotaO r A I z * bK i = ∑ j : ι, (b.repr (z * b i) j : ℚ_[r]) • bK j := by
    rw [hbK_apply, ← map_mul (quotIotaO r A I)]
    conv_lhs => rw [← b.sum_repr (z * b i)]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [quotIotaO_smul, hbK_apply]
  rw [hmul_eq, map_sum]
  have hsum_apply : ∀ (s : Finset ι) (f : ι → (ι →₀ ℚ_[r])), (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  rw [hsum_apply, Finset.sum_eq_single i]
  · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rfl
  · intro j _ hne
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
  · intro h; exact absurd (mem_univ i) h

/-- Trace additivity on the product of two tube ideals for ANY element `b : OInt r A ⧸ (I₁ * I₂)`. -/
theorem trace_mul_oInt_tube (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    (I₁ I₂ : Ideal (OInt r A)) (h₁ : IsTubeIdeal r A I₁) (h₂ : IsTubeIdeal r A I₂)
    (b : OInt r A ⧸ (I₁ * I₂)) :
    Algebra.trace ℤ_[r] (OInt r A ⧸ (I₁ * I₂)) b =
      Algebra.trace ℤ_[r] (OInt r A ⧸ I₁) (Ideal.Quotient.factorₐ ℤ_[r] Ideal.mul_le_left b) +
      Algebra.trace ℤ_[r] (OInt r A ⧸ I₂) (Ideal.Quotient.factorₐ ℤ_[r] Ideal.mul_le_right b) := by
  have h₁₂ : IsTubeIdeal r A (I₁ * I₂) := (LOGj_mul_proved h7 A hA 0 I₁ I₂ h₁ h₂).1
  haveI : Module.Free ℤ_[r] (OInt r A ⧸ I₁) := h₁.1
  haveI : Module.Finite ℤ_[r] (OInt r A ⧸ I₁) := h₁.2.1
  haveI : Module.Free ℤ_[r] (OInt r A ⧸ I₂) := h₂.1
  haveI : Module.Finite ℤ_[r] (OInt r A ⧸ I₂) := h₂.2.1
  haveI : Module.Free ℤ_[r] (OInt r A ⧸ (I₁ * I₂)) := h₁₂.1
  haveI : Module.Finite ℤ_[r] (OInt r A ⧸ (I₁ * I₂)) := h₁₂.2.1
  obtain ⟨g₂, hg₂_mem, hg₂_ndvd, K, hK⟩ := hasTubeGen_of_isTubeIdeal A I₂ h₂
  set u₀ : OInt r A := OInt.x r A + (A : OInt r A)
  have hu₁₂ : IsUnit (Ideal.Quotient.mk (I₁ * I₂) u₀) := h₁₂.2.2
  let mk₁₂ := Ideal.Quotient.mk (I₁ * I₂)
  let N : Submodule ℤ_[r] (OInt r A ⧸ (I₁ * I₂)) :=
    (Ideal.span {mk₁₂ g₂}).restrictScalars ℤ_[r]
  let N' : Submodule ℤ_[r] (OInt r A ⧸ (I₁ * I₂)) :=
    (Ideal.map mk₁₂ I₂).restrictScalars ℤ_[r]
  have hjac : Ideal.span {(r : ℤ_[r])} ≤ Ring.jacobson ℤ_[r] := by
    rw [Ideal.span_singleton_le_iff_mem, Ring.mem_jacobson_iff]
    intro y
    rw [padic_isUnit_iff_toZMod, map_add, map_mul, map_natCast,
      CharP.cast_eq_zero (ZMod r) r, zero_mul, zero_add, map_one]
    exact one_ne_zero
  obtain ⟨vu, hvu⟩ := (hu₁₂.pow K).exists_left_inv
  have hN'_le : N' ≤ N ⊔ Ideal.span {(r : ℤ_[r])} • N' := by
    intro x hx
    change x ∈ Ideal.map mk₁₂ I₂ at hx
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective mk₁₂ Ideal.Quotient.mk_surjective hx
    obtain ⟨q, w, hw, hqz⟩ := hK z hz
    have h1 : mk₁₂ u₀ ^ K * mk₁₂ z = mk₁₂ q * mk₁₂ g₂ + (r : ℤ_[r]) • mk₁₂ w := by
      rw [Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℤ_[r] (OInt r A) (OInt r A ⧸ (I₁ * I₂)),
        Ideal.Quotient.algebraMap_eq, map_natCast (algebraMap ℤ_[r] (OInt r A)) r,
        ← map_pow mk₁₂, ← map_mul mk₁₂, ← map_mul mk₁₂, ← map_mul mk₁₂, ← map_add mk₁₂, hqz]
    have h2 : mk₁₂ z = (vu * mk₁₂ q) * mk₁₂ g₂ + (r : ℤ_[r]) • (vu * mk₁₂ w) := by
      calc mk₁₂ z = (vu * mk₁₂ u₀ ^ K) * mk₁₂ z := by rw [hvu, one_mul]
        _ = vu * (mk₁₂ u₀ ^ K * mk₁₂ z) := by ring
        _ = vu * (mk₁₂ q * mk₁₂ g₂ + (r : ℤ_[r]) • mk₁₂ w) := by rw [h1]
        _ = (vu * mk₁₂ q) * mk₁₂ g₂ + (r : ℤ_[r]) • (vu * mk₁₂ w) := by
            rw [mul_add, mul_smul_comm, mul_assoc]
    rw [h2]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (r : ℤ_[r])) ?_
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem mk₁₂ hw)
  have hN'_fg : N'.FG := IsNoetherian.noetherian N'
  have hN_eq : Ideal.map mk₁₂ I₂ = Ideal.span {mk₁₂ g₂} := by
    have hle : N' ≤ N := Submodule.le_of_le_smul_of_le_jacobson hN'_fg hjac hN'_le
    exact le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hg₂_mem))
  have hmul_step : ∀ m ∈ I₁ * I₂, ∃ b₁ ∈ I₁, ∃ m' ∈ I₁ * I₂,
      u₀ ^ K * m = b₁ * g₂ + (r : OInt r A) * m' := by
    intro m hm
    refine Submodule.mul_induction_on hm ?_ ?_
    · intro x hx y hy
      obtain ⟨q, w, hw, hqy⟩ := hK y hy
      exact ⟨x * q, Ideal.mul_mem_right q I₁ hx, x * w, Ideal.mul_mem_mul hx hw,
        by linear_combination x * hqy⟩
    · rintro x y ⟨bx, hbx, mx, hmx, hx⟩ ⟨by_, hby, my, hmy, hy⟩
      exact ⟨bx + by_, Ideal.add_mem I₁ hbx hby, mx + my, Ideal.add_mem (I₁ * I₂) hmx hmy,
        by linear_combination hx + hy⟩
  have hmul_iter : ∀ (n : ℕ), ∀ m ∈ I₁ * I₂, ∃ bn ∈ I₁, ∃ mn ∈ I₁ * I₂,
      u₀ ^ (n * K) * m = bn * g₂ + (r : OInt r A) ^ n * mn := by
    intro n
    induction n with
    | zero => intro m hm; exact ⟨0, Ideal.zero_mem I₁, m, hm, by simp⟩
    | succ n ih =>
      intro m hm
      obtain ⟨bn, hbn, mn, hmn, hnm⟩ := ih m hm
      obtain ⟨b', hb', m', hm', hm'eq⟩ := hmul_step mn hmn
      refine ⟨u₀ ^ K * bn + (r : OInt r A) ^ n * b',
        Ideal.add_mem I₁ (Ideal.mul_mem_left I₁ _ hbn) (Ideal.mul_mem_left I₁ _ hb'),
        m', hm', ?_⟩
      have hpow : u₀ ^ ((n + 1) * K) * m = u₀ ^ K * (u₀ ^ (n * K) * m) := by
        rw [Nat.add_mul, one_mul, pow_add]; ring
      rw [hpow, hnm]; linear_combination (r : OInt r A) ^ n * hm'eq
  have hinj_g₂ : ∀ a : OInt r A, a * g₂ ∈ I₁ * I₂ → a ∈ I₁ := by
    have hpow_prime : ∀ (n : ℕ) (x : OInt r A), (r : OInt r A) ^ n ∣ x * g₂ → (r : OInt r A) ^ n ∣ x := by
      intro n
      induction n with
      | zero => intro _ _; simp
      | succ n ih =>
        intro x hx
        have h1 : (r : OInt r A) ∣ x * g₂ := (dvd_pow_self (r : OInt r A) (Nat.succ_ne_zero n)).trans hx
        have hx1 : (r : OInt r A) ∣ x := ((prime_natCast_oInt r A).dvd_or_dvd h1).resolve_right hg₂_ndvd
        obtain ⟨x', rfl⟩ := hx1
        rw [pow_succ' (r : OInt r A) n] at hx ⊢
        have hx' : (r : OInt r A) ^ n ∣ x' * g₂ := by
          obtain ⟨q, hq⟩ := hx
          refine ⟨q, ?_⟩
          exact LogCM2.mul_left_cancel_natCast r A (by linear_combination hq)
        exact mul_dvd_mul_left (r : OInt r A) (ih x' hx')
    intro a hag
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine eq_zero_of_forall_pow_smul r (Ideal.Quotient.mk I₁ a) fun n => ?_
    obtain ⟨bn, hbn, mn, -, hnm⟩ := hmul_iter n (a * g₂) hag
    have hdvd : (r : OInt r A) ^ n ∣ u₀ ^ (n * K) * a - bn :=
      hpow_prime n _ ⟨mn, by linear_combination hnm⟩
    obtain ⟨d, hd⟩ := hdvd
    obtain ⟨v₁, hv₁⟩ := (h₁.2.2.pow (n * K)).exists_left_inv
    refine ⟨v₁ * Ideal.Quotient.mk I₁ d, ?_⟩
    have hbn0 : Ideal.Quotient.mk I₁ bn = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hbn
    have hd' := congrArg (Ideal.Quotient.mk I₁) hd
    rw [map_sub (Ideal.Quotient.mk I₁), hbn0, sub_zero, map_mul (Ideal.Quotient.mk I₁),
      map_pow (Ideal.Quotient.mk I₁), map_mul (Ideal.Quotient.mk I₁),
      map_pow (Ideal.Quotient.mk I₁), map_natCast (Ideal.Quotient.mk I₁)] at hd'
    calc Ideal.Quotient.mk I₁ a
        = (v₁ * Ideal.Quotient.mk I₁ u₀ ^ (n * K)) * Ideal.Quotient.mk I₁ a := by rw [hv₁, one_mul]
      _ = v₁ * (Ideal.Quotient.mk I₁ u₀ ^ (n * K) * Ideal.Quotient.mk I₁ a) := by ring
      _ = ((r : ℤ_[r]) ^ n) • (v₁ * Ideal.Quotient.mk I₁ d) := by
          rw [hd', Algebra.smul_def,
            IsScalarTower.algebraMap_apply ℤ_[r] (OInt r A) (OInt r A ⧸ I₁),
            Ideal.Quotient.algebraMap_eq, map_pow (algebraMap ℤ_[r] (OInt r A)),
            map_natCast (algebraMap ℤ_[r] (OInt r A)), map_pow (Ideal.Quotient.mk I₁),
            map_natCast (Ideal.Quotient.mk I₁)]
          ring
  let ι₀ : OInt r A →ₗ[ℤ_[r]] OInt r A ⧸ (I₁ * I₂) :=
    { toFun := fun a => mk₁₂ (a * g₂)
      map_add' := fun a b => by rw [add_mul, map_add mk₁₂]
      map_smul' := fun c a => by
        change mk₁₂ ((c • a) * g₂) = c • mk₁₂ (a * g₂)
        rw [Algebra.smul_def, Algebra.smul_def,
          IsScalarTower.algebraMap_apply ℤ_[r] (OInt r A) (OInt r A ⧸ (I₁ * I₂)),
          Ideal.Quotient.algebraMap_eq, ← map_mul mk₁₂, mul_assoc] }
  have hker_ι₀ : I₁.restrictScalars ℤ_[r] ≤ LinearMap.ker ι₀ := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul ha hg₂_mem)
  let ι : (OInt r A ⧸ I₁) →ₗ[ℤ_[r]] (OInt r A ⧸ (I₁ * I₂)) :=
    Submodule.liftQ (I₁.restrictScalars ℤ_[r]) ι₀ hker_ι₀
  let π₁ₐ : OInt r A ⧸ (I₁ * I₂) →ₐ[ℤ_[r]] OInt r A ⧸ I₁ :=
    Ideal.Quotient.factorₐ ℤ_[r] Ideal.mul_le_left
  let π₂ₐ : OInt r A ⧸ (I₁ * I₂) →ₐ[ℤ_[r]] OInt r A ⧸ I₂ :=
    Ideal.Quotient.factorₐ ℤ_[r] Ideal.mul_le_right
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hinj_g₂ a (Ideal.Quotient.eq_zero_iff_mem.mp hq))
  have hπ₂_surj : Function.Surjective π₂ₐ.toLinearMap := fun q => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨mk₁₂ a, rfl⟩
  have hex : Function.Exact ι π₂ₐ.toLinearMap := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · intro hx
      have ha₂ : a ∈ I₂ := Ideal.Quotient.eq_zero_iff_mem.mp hx
      have hmem : mk₁₂ a ∈ Ideal.span {mk₁₂ g₂} := by rw [← hN_eq]; exact Ideal.mem_map_of_mem mk₁₂ ha₂
      obtain ⟨qB, hqB⟩ := Ideal.mem_span_singleton'.mp hmem
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective qB
      exact ⟨Ideal.Quotient.mk I₁ c, hqB⟩
    · rintro ⟨q, hq⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [← hq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left I₂ c hg₂_mem)
  have hN_comm : Algebra.lmul ℤ_[r] _ b ∘ₗ ι = ι ∘ₗ Algebra.lmul ℤ_[r] _ (π₁ₐ b) :=
    LinearMap.ext fun q => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
      change mk₁₂ b₀ * mk₁₂ (a * g₂) = mk₁₂ (b₀ * a * g₂)
      rw [← map_mul mk₁₂, mul_assoc]
  have hQ_comm : π₂ₐ.toLinearMap ∘ₗ Algebra.lmul ℤ_[r] _ b =
      Algebra.lmul ℤ_[r] _ (π₂ₐ b) ∘ₗ π₂ₐ.toLinearMap :=
    LinearMap.ext fun q => map_mul π₂ₐ b q
  exact trace_eq_add_of_exact hι_inj hπ₂_surj hex hN_comm hQ_comm

/-- Additivity of `tubeTrS` on products of tube ideals. -/
theorem tubeTrS_mul (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (I₁ I₂ : Ideal (OInt r A)) (h₁ : IsTubeIdeal r A I₁) (h₂ : IsTubeIdeal r A I₂)
    (h₁₂ : IsTubeIdeal r A (I₁ * I₂)) :
    tubeTrS r A hm (I₁ * I₂) h₁₂ = tubeTrS r A hm I₁ h₁ + tubeTrS r A hm I₂ h₂ := by
  let π₁ₐ : OInt r A ⧸ (I₁ * I₂) →ₐ[ℤ_[r]] OInt r A ⧸ I₁ :=
    Ideal.Quotient.factorₐ ℤ_[r] Ideal.mul_le_left
  let π₂ₐ : OInt r A ⧸ (I₁ * I₂) →ₐ[ℤ_[r]] OInt r A ⧸ I₂ :=
    Ideal.Quotient.factorₐ ℤ_[r] Ideal.mul_le_right
  have hmap_sN : ∀ N,
      π₁ₐ (sNOInt r A hm (I₁ * I₂) h₁₂ N) = sNOInt r A hm I₁ h₁ N ∧
      π₂ₐ (sNOInt r A hm (I₁ * I₂) h₁₂ N) = sNOInt r A hm I₂ h₂ N := by
    intro N
    have hy1 : π₁ₐ (↑(isUnit_mk_y_of_isTubeIdeal r A h₁₂).unit⁻¹) =
        ↑(isUnit_mk_y_of_isTubeIdeal r A h₁).unit⁻¹ := by
      have hmul : Ideal.Quotient.mk I₁ (OInt.y r A) *
          π₁ₐ (↑(isUnit_mk_y_of_isTubeIdeal r A h₁₂).unit⁻¹) = 1 := by
        have h1 : π₁ₐ (Ideal.Quotient.mk (I₁ * I₂) (OInt.y r A)) = Ideal.Quotient.mk I₁ (OInt.y r A) := rfl
        rw [← h1, ← map_mul π₁ₐ, IsUnit.mul_val_inv, map_one]
      have hmul' := congrArg (fun z => (↑(isUnit_mk_y_of_isTubeIdeal r A h₁).unit⁻¹ : OInt r A ⧸ I₁) * z) hmul
      rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul, mul_one] at hmul'
    have hy2 : π₂ₐ (↑(isUnit_mk_y_of_isTubeIdeal r A h₁₂).unit⁻¹) =
        ↑(isUnit_mk_y_of_isTubeIdeal r A h₂).unit⁻¹ := by
      have hmul : Ideal.Quotient.mk I₂ (OInt.y r A) *
          π₂ₐ (↑(isUnit_mk_y_of_isTubeIdeal r A h₁₂).unit⁻¹) = 1 := by
        have h1 : π₂ₐ (Ideal.Quotient.mk (I₁ * I₂) (OInt.y r A)) = Ideal.Quotient.mk I₂ (OInt.y r A) := rfl
        rw [← h1, ← map_mul π₂ₐ, IsUnit.mul_val_inv, map_one]
      have hmul' := congrArg (fun z => (↑(isUnit_mk_y_of_isTubeIdeal r A h₂).unit⁻¹ : OInt r A ⧸ I₂) * z) hmul
      rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul, mul_one] at hmul'
    constructor
    · unfold sNOInt
      rw [map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [map_smul, map_mul π₁ₐ, map_mul π₁ₐ, map_pow π₁ₐ, map_pow π₁ₐ, map_pow π₁ₐ,
        map_intCast π₁ₐ, hy1]
      rfl
    · unfold sNOInt
      rw [map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [map_smul, map_mul π₂ₐ, map_mul π₂ₐ, map_pow π₂ₐ, map_pow π₂ₐ, map_pow π₂ₐ,
        map_intCast π₂ₐ, hy2]
      rfl
  refine tubeTrS_eq_of_forall_dvd r A hm (I₁ * I₂) h₁₂ _ fun N => ?_
  have htrN : tubeTrSN r A hm (I₁ * I₂) h₁₂ N =
      tubeTrSN r A hm I₁ h₁ N + tubeTrSN r A hm I₂ h₂ N := by
    unfold tubeTrSN
    rw [trace_mul_oInt_tube r h7 A hA I₁ I₂ h₁ h₂, (hmap_sN N).1, (hmap_sN N).2]
  rw [htrN, show tubeTrSN r A hm I₁ h₁ N + tubeTrSN r A hm I₂ h₂ N -
      (tubeTrS r A hm I₁ h₁ + tubeTrS r A hm I₂ h₂) =
      (tubeTrSN r A hm I₁ h₁ N - tubeTrS r A hm I₁ h₁) +
      (tubeTrSN r A hm I₂ h₂ N - tubeTrS r A hm I₂ h₂) by ring]
  exact dvd_add (tubeTrS_spec r A hm I₁ h₁ N) (tubeTrS_spec r A hm I₂ h₂ N)

/-- Every nonzero polynomial `f : ℚ_[r][X]` can be written as `C c * fZ.map Coe` where `c ≠ 0`
and `fZ ∈ ℤ_[r][X]` is primitive (`fZ.map PadicInt.toZMod ≠ 0`). -/
theorem exists_prim_scale_padicInt {f : ℚ_[r][X]} (hf : f ≠ 0) :
    ∃ (c : ℚ_[r]) (fZ : ℤ_[r][X]), c ≠ 0 ∧ fZ.map PadicInt.toZMod ≠ 0 ∧
      f = C c * fZ.map PadicInt.Coe.ringHom := by
  obtain ⟨k, f₀, hf₀⟩ := exists_pow_mul_poly_padicInt r f
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hf₀
    have hrk : (r : ℚ_[r]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hr.out.ne_zero)
    exact hf ((mul_eq_zero.mp hf₀.symm).resolve_left (C_ne_zero.mpr hrk))
  -- Factor out the maximum power `r^v` dividing `f₀` in `ℤ_[r][X]` (by strong induction on min valuation of nonzero coeffs).
  have hex_prim : ∀ (g : ℤ_[r][X]), g ≠ 0 →
      ∃ (v : ℕ) (gZ : ℤ_[r][X]), gZ.map PadicInt.toZMod ≠ 0 ∧ g = C ((r : ℤ_[r]) ^ v) * gZ := by
    intro g hg
    -- Take any `j` with `g.coeff j ≠ 0` and induct on `(g.coeff j).valuation`!
    obtain ⟨j, hj⟩ : ∃ j, g.coeff j ≠ 0 := by
      by_contra h; push Not at h
      exact hg (AddMonoidAlgebra.ext (Finsupp.ext fun n => by exact (h n).trans (coeff_zero n).symm))
    induction hv : (g.coeff j).valuation using Nat.strong_induction_on generalizing g with
    | _ d ih =>
      by_cases hbar : g.map PadicInt.toZMod = 0
      · have hdvd_all : ∀ n, (r : ℤ_[r]) ∣ g.coeff n := fun n => by
          rw [padic_dvd_iff_toZMod, ← coeff_map, hbar, coeff_zero]
        choose qn hqn using hdvd_all
        let g' : ℤ_[r][X] := ∑ n ∈ range (g.natDegree + 1), monomial n (qn n)
        have hg_eq : g = C (r : ℤ_[r]) * g' := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
          rw [coeff_C_mul]
          dsimp only [g']
          rw [show (∑ i ∈ range (g.natDegree + 1), monomial i (qn i)).coeff n =
              ∑ i ∈ range (g.natDegree + 1), (monomial i (qn i)).coeff n from
            map_sum (Polynomial.lcoeff ℤ_[r] n) _ _]
          by_cases hn : n ≤ g.natDegree
          · rw [Finset.sum_eq_single n]
            · rw [coeff_monomial_same]; exact hqn n
            · intro i _ hne; simp [coeff_monomial, hne]
            · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hn)) h
          · have hgn0 : g.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
            rw [Finset.sum_eq_zero fun i hi => by
              simp [coeff_monomial, show i ≠ n by have := mem_range.mp hi; omega], mul_zero, hgn0]
        have hg'_j : g'.coeff j ≠ 0 := by
          intro h0; apply hj; rw [hg_eq, coeff_C_mul, h0, mul_zero]
        have hg'_ne : g' ≠ 0 := fun h0 => hg'_j (by rw [h0, coeff_zero])
        have hval_lt : (g'.coeff j).valuation < d := by
          have h1 := congrArg (fun p : ℤ_[r][X] => p.coeff j) hg_eq
          rw [coeff_C_mul] at h1
          have h2 := congrArg PadicInt.valuation h1
          rw [LogCM3.valuation_mul_padicInt r (Nat.cast_ne_zero.mpr hr.out.ne_zero) hg'_j,
            LogCM3.valuation_natCast_r] at h2
          omega
        obtain ⟨v, gZ, hgZ_prim, hg'_eq⟩ := ih (g'.coeff j).valuation hval_lt g' hg'_ne hg'_j rfl
        refine ⟨v + 1, gZ, hgZ_prim, ?_⟩
        rw [hg_eq, hg'_eq, pow_succ', C_mul, mul_assoc]
      · exact ⟨0, g, hbar, by simp⟩
  obtain ⟨v, fZ, hfZ_prim, hf₀_eq⟩ := hex_prim f₀ hf₀_ne
  have hrk : (r : ℚ_[r]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hr.out.ne_zero)
  refine ⟨((r : ℚ_[r]) ^ k)⁻¹ * (r : ℚ_[r]) ^ v, fZ,
    mul_ne_zero (inv_ne_zero hrk) (pow_ne_zero v (Nat.cast_ne_zero.mpr hr.out.ne_zero)), hfZ_prim, ?_⟩
  have h1 := congrArg (fun P => C (((r : ℚ_[r]) ^ k)⁻¹) * P) hf₀
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hrk, C_1, one_mul, hf₀_eq, Polynomial.map_mul,
    Polynomial.map_C, PadicInt.Coe.ringHom_apply, PadicInt.coe_pow, PadicInt.coe_natCast,
    ← mul_assoc, ← C_mul] at h1
  exact h1.symm

/-- Gauss's lemma for `ℤ_[r][X]`: if `gZ ∈ ℤ_[r][X]` is primitive and `fZ.map Coe = gZ.map Coe * h`,
then `h` lies in `ℤ_[r][X]` (i.e. `h = hZ.map Coe` with `fZ = gZ * hZ`). -/
theorem gauss_dvd_padicInt {fZ gZ : ℤ_[r][X]} {h : ℚ_[r][X]}
    (hg_prim : gZ.map PadicInt.toZMod ≠ 0)
    (heq : fZ.map PadicInt.Coe.ringHom = gZ.map PadicInt.Coe.ringHom * h) :
    ∃ hZ : ℤ_[r][X], h = hZ.map PadicInt.Coe.ringHom ∧ fZ = gZ * hZ := by
  by_cases hh0 : h = 0
  · subst hh0
    refine ⟨0, by simp, ?_⟩
    apply Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective
    simpa using heq
  obtain ⟨c, hZ0, hc_ne, hhZ_prim, hh_eq⟩ := exists_prim_scale_padicInt r hh0
  -- Show `‖c‖ ≤ 1`, so `c ∈ ℤ_[r]`!
  have hc_le : ‖c‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hinv_lt : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    let ci : ℤ_[r] := ⟨c⁻¹, le_of_lt hinv_lt⟩
    have hci_mod : PadicInt.toZMod ci = 0 := by
      rw [← padic_dvd_iff_toZMod]
      have hci_ne : ci ≠ 0 := fun h0 => inv_ne_zero hc_ne (congrArg Subtype.val h0)
      have hv_pos : 1 ≤ ci.valuation := by
        by_contra h0
        have hv0 : ci.valuation = 0 := by omega
        have hspec := PadicInt.unitCoeff_spec hci_ne
        rw [hv0, pow_zero, mul_one] at hspec
        have hnorm1 : ‖(ci : ℚ_[r])‖ = 1 := by
          have hu : IsUnit ci := hspec ▸ (PadicInt.unitCoeff hci_ne).isUnit
          exact PadicInt.isUnit_iff.mp hu
        linarith [show (ci : ℚ_[r]) = c⁻¹ from rfl]
      have hspec := PadicInt.unitCoeff_spec hci_ne
      rw [hspec, show ci.valuation = (ci.valuation - 1) + 1 by omega, pow_succ']
      exact ⟨(PadicInt.unitCoeff hci_ne : ℤ_[r]) * (r : ℤ_[r]) ^ (ci.valuation - 1), by ring⟩
    have hprod_Z : C ci * fZ = gZ * hZ0 := by
      apply Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective
      rw [Polynomial.map_mul, Polynomial.map_C, PadicInt.Coe.ringHom_apply,
        show (ci : ℚ_[r]) = c⁻¹ from rfl, heq, hh_eq, Polynomial.map_mul]
      calc C c⁻¹ * (gZ.map PadicInt.Coe.ringHom * (C c * hZ0.map PadicInt.Coe.ringHom))
          = (C c⁻¹ * C c) * (gZ.map PadicInt.Coe.ringHom * hZ0.map PadicInt.Coe.ringHom) := by ring
        _ = gZ.map PadicInt.Coe.ringHom * hZ0.map PadicInt.Coe.ringHom := by
              rw [← C_mul, inv_mul_cancel₀ hc_ne, C_1, one_mul]
    have hmod := congrArg (Polynomial.map PadicInt.toZMod) hprod_Z
    rw [Polynomial.map_mul, Polynomial.map_C, hci_mod, C_0, zero_mul, Polynomial.map_mul] at hmod
    exact (mul_ne_zero hg_prim hhZ_prim) hmod.symm
  let cZ : ℤ_[r] := ⟨c, hc_le⟩
  refine ⟨C cZ * hZ0, ?_, ?_⟩
  · rw [hh_eq, Polynomial.map_mul, Polynomial.map_C]; rfl
  · apply Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, heq, hh_eq]
    rfl

/-- Primitive integral gcd factorization for `(pZ, qZ)` in `ℤ_[r][X]` when `pZ ≠ 0`. -/
theorem exists_prim_gcd_padicInt {pZ qZ : ℤ_[r][X]} (hpZ : pZ ≠ 0) :
    ∃ dZ p₁Z q₁Z : ℤ_[r][X],
      pZ = dZ * p₁Z ∧ qZ = dZ * q₁Z ∧
      dZ.map PadicInt.toZMod ≠ 0 ∧
      IsCoprime (p₁Z.map PadicInt.Coe.ringHom) (q₁Z.map PadicInt.Coe.ringHom) := by
  classical
  set p := pZ.map PadicInt.Coe.ringHom
  set q := qZ.map PadicInt.Coe.ringHom
  have hp_ne : p ≠ 0 := fun h0 => hpZ (Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective (by simpa using h0))
  set d := EuclideanDomain.gcd p q with hd_def
  have hd_ne : d ≠ 0 := fun h0 => hp_ne (by
    have h1 : d ∣ p := EuclideanDomain.gcd_dvd_left p q
    rw [h0, zero_dvd_iff] at h1; exact h1)
  obtain ⟨c, dZ, hc_ne, hdZ_prim, hd_eq⟩ := exists_prim_scale_padicInt r hd_ne
  obtain ⟨p₁, hp₁⟩ : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hp_fac : p = dZ.map PadicInt.Coe.ringHom * (C c * p₁) := by rw [hp₁, hd_eq]; ring
  have hq_fac : q = dZ.map PadicInt.Coe.ringHom * (C c * q₁) := by rw [hq₁, hd_eq]; ring
  obtain ⟨p₁Z, hp₁Z_map, hpZ_eq⟩ := gauss_dvd_padicInt r hdZ_prim hp_fac
  obtain ⟨q₁Z, hq₁Z_map, hqZ_eq⟩ := gauss_dvd_padicInt r hdZ_prim hq_fac
  refine ⟨dZ, p₁Z, q₁Z, hpZ_eq, hqZ_eq, hdZ_prim, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
  have hmul : d * (C c⁻¹ * (EuclideanDomain.gcdA p q * (C c * p₁) +
      EuclideanDomain.gcdB p q * (C c * q₁)) - 1) = 0 := by
    have hcc : C c⁻¹ * C c = (1 : ℚ_[r][X]) := by rw [← C_mul, inv_mul_cancel₀ hc_ne, C_1]
    calc d * (C c⁻¹ * (EuclideanDomain.gcdA p q * (C c * p₁) +
              EuclideanDomain.gcdB p q * (C c * q₁)) - 1)
        = (C c⁻¹ * C c) * (EuclideanDomain.gcdA p q * (d * p₁) +
            EuclideanDomain.gcdB p q * (d * q₁)) - d := by ring
      _ = (EuclideanDomain.gcdA p q * p + EuclideanDomain.gcdB p q * q) - d := by
            rw [hcc, one_mul, ← hp₁, ← hq₁]
      _ = 0 := by rw [mul_comm (EuclideanDomain.gcdA p q), mul_comm (EuclideanDomain.gcdB p q), ← hbez, sub_self]
  have h1 : C c⁻¹ * (EuclideanDomain.gcdA p q * (C c * p₁) +
      EuclideanDomain.gcdB p q * (C c * q₁)) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd_ne)
  refine ⟨C c⁻¹ * EuclideanDomain.gcdA p q, C c⁻¹ * EuclideanDomain.gcdB p q, ?_⟩
  rw [← hp₁Z_map, ← hq₁Z_map]
  linear_combination h1

/-- `U = X^r + A` is irreducible over `ℚ_[r]` when `r ∤ A` and `q_r(A) ≠ 0 (mod r)` (Eisenstein at `X + A`). -/
theorem irreducible_U_padic (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) :
    Irreducible (X ^ r + C (A : ℚ_[r]) : ℚ_[r][X]) := by
  set U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
  set UZ : ℤ_[r][X] := X ^ r + C (A : ℤ_[r])
  have hU_m : U.Monic := monic_X_pow_add_C (A : ℚ_[r]) hr.out.ne_zero
  have hU_deg : U.natDegree = r := natDegree_X_pow_add_C
  have hU_map : UZ.map PadicInt.Coe.ringHom = U := by
    simp [UZ, U, Polynomial.map_add, Polynomial.map_pow]
  have hnotu : ¬IsUnit U := by
    intro hu; have h0 := natDegree_eq_zero_of_isUnit hu; rw [hU_deg] at h0; exact hr.out.ne_zero h0
  refine ⟨hnotu, fun f g hfg => ?_⟩
  have hf_ne : f ≠ 0 := fun h0 => hU_m.ne_zero (by rw [hfg, h0, zero_mul])
  have hg_ne : g ≠ 0 := fun h0 => hU_m.ne_zero (by rw [hfg, h0, mul_zero])
  by_contra hboth
  push Not at hboth
  have hf1 : 1 ≤ f.natDegree := by
    by_contra hlt; apply hboth.1
    rw [eq_C_of_natDegree_eq_zero (p := f) (by omega)]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hf_ne (by rw [eq_C_of_natDegree_eq_zero (p := f) (by omega), h0, C_0])))
  have hg1 : 1 ≤ g.natDegree := by
    by_contra hlt; apply hboth.2
    rw [eq_C_of_natDegree_eq_zero (p := g) (by omega)]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hg_ne (by rw [eq_C_of_natDegree_eq_zero (p := g) (by omega), h0, C_0])))
  obtain ⟨cf, fZ, hcf, hfZ_prim, hf_eq⟩ := exists_prim_scale_padicInt r hf_ne
  have hUZ_fac : UZ.map PadicInt.Coe.ringHom = fZ.map PadicInt.Coe.ringHom * (C cf * g) := by
    rw [hU_map, hfg, hf_eq]; ring
  obtain ⟨gZ, hgZ_map, hUZ_eq⟩ := gauss_dvd_padicInt r hfZ_prim hUZ_fac
  have hdeg_fZ : fZ.natDegree = f.natDegree := by
    rw [hf_eq, natDegree_C_mul hcf, natDegree_map_eq_of_injective Subtype.coe_injective]
  have hdeg_gZ : gZ.natDegree = g.natDegree := by
    have h1 := congrArg natDegree hgZ_map
    rw [natDegree_C_mul hcf, natDegree_map_eq_of_injective Subtype.coe_injective] at h1
    exact h1.symm
  have hdeg_sum : f.natDegree + g.natDegree = r := calc
    f.natDegree + g.natDegree = (f * g).natDegree := (natDegree_mul hf_ne hg_ne).symm
    _ = U.natDegree := by rw [← hfg]
    _ = r := hU_deg
  -- Shift by `X - A` and reduce mod `r`: `f̄ * ḡ = X^r` in `(ZMod r)[X]`, with `deg f̄, deg ḡ < r`!
  set fS := (fZ.comp (X - C (A : ℤ_[r]))).map PadicInt.toZMod
  set gS := (gZ.comp (X - C (A : ℤ_[r]))).map PadicInt.toZMod
  have hfg_mod : fS * gS = X ^ r := by
    have h1 := congrArg (fun P : ℤ_[r][X] => (P.comp (X - C (A : ℤ_[r]))).map PadicInt.toZMod) hUZ_eq
    have hU_mod : ((UZ.comp (X - C (A : ℤ_[r]))).map PadicInt.toZMod) = X ^ r := by
      dsimp only [UZ]
      rw [add_comp, pow_comp, X_comp, C_comp, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_sub, map_X, Polynomial.map_C, map_intCast, sub_eq_add_neg, add_pow_char,
        neg_pow, (Fact.out : Odd r).neg_one_pow, neg_one_mul, ← map_pow C, ZMod.pow_card]
      ring
    rw [hU_mod, mul_comp, Polynomial.map_mul] at h1
    exact h1.symm
  have hfS_ne : fS ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfg_mod; exact pow_ne_zero r X_ne_zero hfg_mod.symm
  have hgS_ne : gS ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfg_mod; exact pow_ne_zero r X_ne_zero hfg_mod.symm
  have hdeg_fS_le : fS.natDegree ≤ f.natDegree := by
    rw [← hdeg_fZ]
    refine natDegree_map_le.trans ?_
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  have hdeg_gS_le : gS.natDegree ≤ g.natDegree := by
    rw [← hdeg_gZ]
    refine natDegree_map_le.trans ?_
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  have hdeg_fS_pos : 1 ≤ fS.natDegree := by
    have hsum := congrArg natDegree hfg_mod
    rw [natDegree_mul hfS_ne hgS_ne, natDegree_X_pow] at hsum
    omega
  have hdeg_gS_pos : 1 ≤ gS.natDegree := by
    have hsum := congrArg natDegree hfg_mod
    rw [natDegree_mul hfS_ne hgS_ne, natDegree_X_pow] at hsum
    omega
  -- If `fS.eval 0 ≠ 0`, then `IsCoprime fS X`, so `IsCoprime fS (X^r)`, so `fS ∣ 1`, contradicting `1 ≤ deg fS`!
  have hfS0 : fS.eval 0 = 0 := by
    by_contra hne
    have hcop : IsCoprime fS (X : (ZMod r)[X]) := by
      have hdiv := Polynomial.dvd_iff_isRoot (p := fS - C (fS.eval 0)) (a := 0)
      have hroot : (fS - C (fS.eval 0)).IsRoot 0 := by simp [IsRoot.def]
      obtain ⟨q, hq⟩ := hdiv.mpr hroot
      rw [C_0, sub_zero] at hq
      refine ⟨C (fS.eval 0)⁻¹, -(C (fS.eval 0)⁻¹ * q), ?_⟩
      have hcc : C (fS.eval 0)⁻¹ * C (fS.eval 0) = (1 : (ZMod r)[X]) := by
        rw [← C_mul, inv_mul_cancel₀ hne, C_1]
      linear_combination C (fS.eval 0)⁻¹ * hq + hcc
    have hcop_r : IsCoprime fS (X ^ r : (ZMod r)[X]) := hcop.pow_right
    have hdvd1 : fS ∣ 1 := by
      rw [← hfg_mod] at hcop_r
      obtain ⟨a, b, hab⟩ := hcop_r
      exact ⟨a + b * gS, by linear_combination hab.symm⟩
    have h0 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1)
    omega
  have hgS0 : gS.eval 0 = 0 := by
    by_contra hne
    have hcop : IsCoprime gS (X : (ZMod r)[X]) := by
      have hroot : (gS - C (gS.eval 0)).IsRoot 0 := by simp [IsRoot.def]
      obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot (p := gS - C (gS.eval 0)) (a := 0)).mpr hroot
      rw [C_0, sub_zero] at hq
      refine ⟨C (gS.eval 0)⁻¹, -(C (gS.eval 0)⁻¹ * q), ?_⟩
      have hcc : C (gS.eval 0)⁻¹ * C (gS.eval 0) = (1 : (ZMod r)[X]) := by
        rw [← C_mul, inv_mul_cancel₀ hne, C_1]
      linear_combination C (gS.eval 0)⁻¹ * hq + hcc
    have hcop_r : IsCoprime gS (X ^ r : (ZMod r)[X]) := hcop.pow_right
    have hdvd1 : gS ∣ 1 := by
      rw [← hfg_mod] at hcop_r
      obtain ⟨a, b, hab⟩ := hcop_r
      exact ⟨a + b * fS, by linear_combination hab.symm⟩
    have h0 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1)
    omega
  have hf_dvd_r : (r : ℤ_[r]) ∣ fZ.eval (-(A : ℤ_[r])) := by
    rw [padic_dvd_iff_toZMod]
    have h1 : fS.eval 0 = PadicInt.toZMod (fZ.eval (-(A : ℤ_[r]))) := calc
      fS.eval 0 = eval₂ PadicInt.toZMod (PadicInt.toZMod 0) (fZ.comp (X - C (A : ℤ_[r]))) := by
          dsimp only [fS]; rw [eval_map, map_zero]
      _ = PadicInt.toZMod ((fZ.comp (X - C (A : ℤ_[r]))).eval 0) :=
          eval₂_at_apply PadicInt.toZMod 0
      _ = PadicInt.toZMod (fZ.eval (-(A : ℤ_[r]))) := by
          rw [eval_comp, eval_sub, eval_X, eval_C, zero_sub]
    rw [← h1, hfS0]
  have hg_dvd_r : (r : ℤ_[r]) ∣ gZ.eval (-(A : ℤ_[r])) := by
    rw [padic_dvd_iff_toZMod]
    have h1 : gS.eval 0 = PadicInt.toZMod (gZ.eval (-(A : ℤ_[r]))) := calc
      gS.eval 0 = eval₂ PadicInt.toZMod (PadicInt.toZMod 0) (gZ.comp (X - C (A : ℤ_[r]))) := by
          dsimp only [gS]; rw [eval_map, map_zero]
      _ = PadicInt.toZMod ((gZ.comp (X - C (A : ℤ_[r]))).eval 0) :=
          eval₂_at_apply PadicInt.toZMod 0
      _ = PadicInt.toZMod (gZ.eval (-(A : ℤ_[r]))) := by
          rw [eval_comp, eval_sub, eval_X, eval_C, zero_sub]
    rw [← h1, hgS0]
  have hU_dvd_r2 : (r : ℤ_[r]) ^ 2 ∣ UZ.eval (-(A : ℤ_[r])) := by
    rw [hUZ_eq, eval_mul, sq]
    exact mul_dvd_mul hf_dvd_r hg_dvd_r
  have hA_ndvd : ¬(r : ℤ) ∣ A := fun h => hA0 ((ZMod.intCast_zmod_eq_zero_iff_dvd A r).mpr h)
  have hc_eq : ((-A) ^ r + A : ℤ) = -(r : ℤ) * A * fermatQuotient r A := cusp_const_eq hA_ndvd
  have hU_ev : UZ.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) * ((-(A : ℤ) * fermatQuotient r A : ℤ) : ℤ_[r]) := by
    dsimp only [UZ]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    have h1 : (-(A : ℤ_[r])) ^ r + (A : ℤ_[r]) = (((-A) ^ r + A : ℤ) : ℤ_[r]) := by push_cast; rfl
    rw [h1, hc_eq]; push_cast; ring
  rw [hU_ev, sq] at hU_dvd_r2
  obtain ⟨w, hw⟩ := hU_dvd_r2
  have h1 : ((-(A : ℤ) * fermatQuotient r A : ℤ) : ℤ_[r]) = (r : ℤ_[r]) * w :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.out.ne_zero) (by linear_combination hw)
  have h2 := congrArg PadicInt.toZMod h1
  rw [map_intCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at h2
  push_cast at h2
  exact (mul_ne_zero (neg_ne_zero.mpr hA0) hq) h2

/-- Existence of algebra isomorphism `CoordRing ℚ_[r] r A ⧸ Ideal.span {p(x) + q(x) y} ≃ₐ[ℚ_[r]] AdjoinRoot (monicPart N)`
mapping `mk (of g) ↦ AdjoinRoot.mk (monicPart N) g`, when `IsCoprime p q`, `q ≠ 0`, and `N = p^2 - q^2 (X^r + A)`. -/
theorem exists_coordRingQuotSpanEquiv (A : ℤ) {p q : ℚ_[r][X]}
    (hcop : IsCoprime p q) (hq0 : q ≠ 0) :
    ∃ e : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸
        Ideal.span {AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p +
          AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) q * CoordRing.y ℚ_[r] r (A : ℚ_[r])}) ≃ₐ[ℚ_[r]]
      AdjoinRoot (monicPart (p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r])))),
      ∀ g : ℚ_[r][X], e (Ideal.Quotient.mk _ (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g)) =
        AdjoinRoot.mk (monicPart (p ^ 2 - q ^ 2 * (X ^ r + C (A : ℚ_[r])))) g := by
  let U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
  let N : ℚ_[r][X] := p ^ 2 - q ^ 2 * U
  let Φ : CoordRing ℚ_[r] r (A : ℚ_[r]) :=
    AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p +
      AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) q * CoordRing.y ℚ_[r] r (A : ℚ_[r])
  have hU_m : U.Monic := monic_X_pow_add_C (A : ℚ_[r]) hr.out.ne_zero
  have hU_deg : U.natDegree = r := natDegree_X_pow_add_C
  have hN_ne : N ≠ 0 := by
    intro h0
    have heq : p ^ 2 = q ^ 2 * U := sub_eq_zero.mp h0
    by_cases hp0 : p = 0
    · rw [hp0, zero_pow two_ne_zero] at heq
      exact hq0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq.symm).resolve_right hU_m.ne_zero))
    · have hdeg := congrArg natDegree heq
      rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hq0) hU_m.ne_zero, natDegree_pow, hU_deg] at hdeg
      obtain ⟨t, ht⟩ := (Fact.out : Odd r)
      omega
  let F := monicPart N
  have hlcN : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hN_ne
  have hN_eq : N = C N.leadingCoeff * F := (leadingCoeff_mul_monicPart N).symm
  -- `IsCoprime q F`: from `a * p + b * q = 1`, `a^2 * N + q * (a^2 * q * U + b * (2 - b * q)) = 1`!
  have hcop_qF : IsCoprime q F := by
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨b * (2 - b * q) + a ^ 2 * q * U, a ^ 2 * C N.leadingCoeff, ?_⟩
    dsimp only [N] at hN_eq
    linear_combination (1 - b * q + a * p) * hab - a ^ 2 * hN_eq
  let inv_q := hcop_qF.choose
  let b_q := hcop_qF.choose_spec.choose
  have hbez_q : inv_q * q + b_q * F = 1 := hcop_qF.choose_spec.choose_spec
  have hqinv : AdjoinRoot.mk F q * AdjoinRoot.mk F inv_q = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk F), ← map_sub, AdjoinRoot.mk_eq_zero]
    exact ⟨-b_q, by linear_combination hbez_q⟩
  have hN_mk : AdjoinRoot.mk F N = 0 := by
    rw [hN_eq, map_mul, AdjoinRoot.mk_self, mul_zero]
  have hy_sq_mk : (AdjoinRoot.mk F (-p * inv_q)) ^ 2 = AdjoinRoot.mk F U := by
    have hp2 : AdjoinRoot.mk F p ^ 2 = AdjoinRoot.mk F q ^ 2 * AdjoinRoot.mk F U := by
      have := hN_mk; dsimp only [N] at this
      rw [map_sub, map_pow, map_mul, map_pow, sub_eq_zero] at this; exact this
    calc (AdjoinRoot.mk F (-p * inv_q)) ^ 2
        = AdjoinRoot.mk F p ^ 2 * AdjoinRoot.mk F inv_q ^ 2 := by rw [map_mul, map_neg]; ring
      _ = (AdjoinRoot.mk F q ^ 2 * AdjoinRoot.mk F U) * AdjoinRoot.mk F inv_q ^ 2 := by rw [hp2]
      _ = (AdjoinRoot.mk F q * AdjoinRoot.mk F inv_q) ^ 2 * AdjoinRoot.mk F U := by ring
      _ = AdjoinRoot.mk F U := by rw [hqinv, one_pow, one_mul]
  -- Forward `ℚ_[r]`-algebra hom `CoordRing ℚ_[r] r A →ₐ[ℚ_[r]] AdjoinRoot F`:
  let toRaw : CoordRing ℚ_[r] r (A : ℚ_[r]) →+* AdjoinRoot F :=
    AdjoinRoot.lift (AdjoinRoot.mk F) (AdjoinRoot.mk F (-p * inv_q)) (by
      rw [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hy_sq_mk, sub_self])
  have htoRaw_of (g : ℚ_[r][X]) : toRaw (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g) = AdjoinRoot.mk F g :=
    AdjoinRoot.lift_of _
  have htoRaw_y : toRaw (CoordRing.y ℚ_[r] r (A : ℚ_[r])) = AdjoinRoot.mk F (-p * inv_q) :=
    AdjoinRoot.lift_root _
  have htoRaw_Φ : toRaw Φ = 0 := by
    dsimp only [Φ]
    rw [map_add, map_mul, htoRaw_of, htoRaw_of, htoRaw_y, map_mul, map_neg]
    calc AdjoinRoot.mk F p + AdjoinRoot.mk F q * (-AdjoinRoot.mk F p * AdjoinRoot.mk F inv_q)
        = AdjoinRoot.mk F p * (1 - AdjoinRoot.mk F q * AdjoinRoot.mk F inv_q) := by ring
      _ = 0 := by rw [hqinv, sub_self, mul_zero]
  let toRawₐ : CoordRing ℚ_[r] r (A : ℚ_[r]) →ₐ[ℚ_[r]] AdjoinRoot F :=
    { toRaw with
      commutes' := fun c => by
        change toRaw (AdjoinRoot.of _ (C c)) = AdjoinRoot.of F c
        rw [htoRaw_of, AdjoinRoot.mk_C] }
  let toFun : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {Φ}) →ₐ[ℚ_[r]] AdjoinRoot F :=
    Ideal.Quotient.liftₐ (Ideal.span {Φ}) toRawₐ (fun z hz => by
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
      change toRaw (Φ * w) = 0
      rw [map_mul, htoRaw_Φ, zero_mul])
  -- Backward `ℚ_[r]`-algebra hom `AdjoinRoot F →ₐ[ℚ_[r]] CoordRing ⧸ Ideal.span {Φ}`:
  let mkΦ := Ideal.Quotient.mkₐ ℚ_[r] (Ideal.span {Φ})
  have hbase_F : aeval (mkΦ (CoordRing.x ℚ_[r] r (A : ℚ_[r]))) F = 0 := by
    have haev : ∀ g : ℚ_[r][X], aeval (mkΦ (CoordRing.x ℚ_[r] r (A : ℚ_[r]))) g =
        mkΦ (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g) := fun g => by
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow,
          map_mul, map_pow]
        rfl
    rw [haev]
    have hN_in : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) N ∈ Ideal.span {Φ} := by
      have hmul := rep_mul_conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) p q
      have hconj : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p -
          AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) q * AdjoinRoot.root _ = conj Φ :=
        (conj_rep (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) p q).symm
      rw [Ideal.mem_span_singleton]
      exact ⟨conj Φ, by rw [← hconj, hmul]⟩
    have hF_in : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) F ∈ Ideal.span {Φ} := by
      change AdjoinRoot.of _ (C N.leadingCoeff⁻¹ * N) ∈ Ideal.span {Φ}
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ hN_in
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hF_in
  let invFun : AdjoinRoot F →ₐ[ℚ_[r]] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {Φ}) :=
    AdjoinRoot.liftAlgHom F (Algebra.ofId ℚ_[r] _) (mkΦ (CoordRing.x ℚ_[r] r (A : ℚ_[r]))) hbase_F
  have hinv_mk : ∀ g : ℚ_[r][X], invFun (AdjoinRoot.mk F g) =
      mkΦ (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g) := fun g => by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
      have hroot : invFun (AdjoinRoot.root F) = mkΦ (CoordRing.x ℚ_[r] r (A : ℚ_[r])) :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      have hc_eq : invFun (AdjoinRoot.of F c) = mkΦ (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (C c)) :=
        invFun.commutes c
      rw [hroot, hc_eq]
  refine ⟨AlgEquiv.ofAlgHom toFun invFun ?_ ?_, fun g => htoRaw_of g⟩
  · apply AdjoinRoot.algHom_ext
    change toFun (invFun (AdjoinRoot.root F)) = AdjoinRoot.root F
    rw [← AdjoinRoot.mk_X, hinv_mk]
    change toRaw (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) X) = AdjoinRoot.mk F X
    exact htoRaw_of X
  · have hy_eq : invFun (AdjoinRoot.mk F (-p * inv_q)) = mkΦ (CoordRing.y ℚ_[r] r (A : ℚ_[r])) := by
      rw [hinv_mk]
      have hq_inv_Φ : mkΦ (AdjoinRoot.of _ inv_q) * mkΦ (AdjoinRoot.of _ q) = 1 := by
        have h1 := congrArg (fun g => mkΦ (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g)) hbez_q
        have hF0 : mkΦ (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) F) = 0 := by
          rw [← hinv_mk, AdjoinRoot.mk_self, map_zero]
        rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_one, map_one, hF0, mul_zero,
          add_zero] at h1
        exact h1
      have hΦ0 : mkΦ (AdjoinRoot.of _ p) + mkΦ (AdjoinRoot.of _ q) * mkΦ (CoordRing.y ℚ_[r] r (A : ℚ_[r])) = 0 := by
        rw [← map_mul, ← map_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Φ)
      rw [map_mul, map_neg, map_mul, map_neg]
      calc -mkΦ (AdjoinRoot.of _ p) * mkΦ (AdjoinRoot.of _ inv_q)
          = (mkΦ (AdjoinRoot.of _ q) * mkΦ (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) *
              mkΦ (AdjoinRoot.of _ inv_q) := by
                rw [show -mkΦ (AdjoinRoot.of _ p) = mkΦ (AdjoinRoot.of _ q) * mkΦ (CoordRing.y ℚ_[r] r (A : ℚ_[r])) by
                  linear_combination -hΦ0]
        _ = (mkΦ (AdjoinRoot.of _ inv_q) * mkΦ (AdjoinRoot.of _ q)) *
              mkΦ (CoordRing.y ℚ_[r] r (A : ℚ_[r])) := by ring
        _ = mkΦ (CoordRing.y ℚ_[r] r (A : ℚ_[r])) := by rw [hq_inv_Φ, one_mul]
    apply AlgHom.ext; intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f₁, f₂, rfl⟩ := exists_rep w
    change invFun (toRaw (AdjoinRoot.of _ f₁ + AdjoinRoot.of _ f₂ * CoordRing.y ℚ_[r] r (A : ℚ_[r]))) =
      mkΦ (AdjoinRoot.of _ f₁ + AdjoinRoot.of _ f₂ * CoordRing.y ℚ_[r] r (A : ℚ_[r]))
    rw [map_add, map_mul, htoRaw_of, htoRaw_of, htoRaw_y, map_add, map_mul, hinv_mk, hinv_mk,
      hy_eq, map_add, map_mul]

/-- **Abel's theorem for `tubeTrS`:** on any principal tube ideal `I = Ideal.span {φ}`,
`tubeTrS r A hm (Ideal.span {φ}) hI = 0`! -/
theorem tubeTrS_span_singleton_zero (h7 : 7 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (φ : OInt r A) (hI : IsTubeIdeal r A (Ideal.span {φ})) :
    tubeTrS r A hm (Ideal.span {φ}) hI = 0 := by
  haveI : Module.Free ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) := hI.1
  haveI : Module.Finite ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) := hI.2.1
  -- Write `φ = pZ(x) + qZ(x) * y` and check `IsUnit (pZ.eval (-A))` via `cuspHom`!
  obtain ⟨pZ, qZ, hφ_eq⟩ := OInt.exists_rep r A φ
  have hpZ_unit : IsUnit (pZ.eval (-(A : ℤ_[r]))) := by
    rw [padic_isUnit_iff_toZMod]
    intro h0
    have hcusp_φ : cuspHom r A φ = 0 := by
      rw [hφ_eq, map_add (cuspHom r A), map_mul (cuspHom r A)]
      have hy0 : cuspHom r A (OInt.y r A) = 0 := AdjoinRoot.lift_root _
      have hp0 : cuspHom r A (AdjoinRoot.of _ pZ) = PadicInt.toZMod (pZ.eval (-(A : ℤ_[r]))) := by
        unfold cuspHom
        rw [AdjoinRoot.lift_of]
        simp only [RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom, eval_map]
        calc eval₂ PadicInt.toZMod (-(A : ZMod r)) pZ
            = eval₂ PadicInt.toZMod (PadicInt.toZMod (-(A : ℤ_[r]))) pZ := by
                rw [map_neg, map_intCast]
          _ = PadicInt.toZMod (pZ.eval (-(A : ℤ_[r]))) := eval₂_at_apply PadicInt.toZMod _
      rw [hy0, mul_zero, add_zero, hp0, h0]
    have hu := hI.2.2.map (Ideal.Quotient.lift (Ideal.span {φ}) (cuspHom r A) fun z hz => by
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [map_mul, hcusp_φ, zero_mul])
    rw [Ideal.Quotient.lift_mk, cuspHom_x_add] at hu
    exact not_isUnit_zero hu
  have hpZ_ne : pZ ≠ 0 := fun h0 => hpZ_unit.ne_zero (by rw [h0, eval_zero])
  -- Factor `pZ = dZ * p₁Z`, `qZ = dZ * q₁Z` with `dZ` primitive and `IsCoprime p₁ q₁`!
  obtain ⟨dZ, p₁Z, q₁Z, hpZ_fac, hqZ_fac, hdZ_prim, hcop_p₁q₁⟩ :=
    exists_prim_gcd_padicInt r (qZ := qZ) hpZ_ne
  set d := dZ.map PadicInt.Coe.ringHom
  set p₁ := p₁Z.map PadicInt.Coe.ringHom
  set q₁ := q₁Z.map PadicInt.Coe.ringHom
  set U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
  set N₁ : ℚ_[r][X] := p₁ ^ 2 - q₁ ^ 2 * U
  have hp₁Z_unit : IsUnit (p₁Z.eval (-(A : ℤ_[r]))) := by
    rw [hpZ_fac, eval_mul] at hpZ_unit; exact isUnit_of_mul_isUnit_right hpZ_unit
  have hdZ_unit : IsUnit (dZ.eval (-(A : ℤ_[r]))) := by
    rw [hpZ_fac, eval_mul] at hpZ_unit; exact isUnit_of_mul_isUnit_left hpZ_unit
  have hp₁_ne : p₁ ≠ 0 := fun h0 => hp₁Z_unit.ne_zero (by
    have h1 : p₁Z = 0 := Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective (by simpa [p₁] using h0)
    rw [h1, eval_zero])
  have hd_ne : d ≠ 0 := fun h0 => hdZ_unit.ne_zero (by
    have h1 : dZ = 0 := Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective (by simpa [d] using h0)
    rw [h1, eval_zero])
  -- `IsCoprime p₁ U`: since `U` is irreducible and `U ∤ p₁` (else `r ∣ p₁Z(-A)`!)
  have hcop_p₁U : IsCoprime p₁ U := by
    have hU_irr := irreducible_U_padic r A hA0 hq
    by_cases hdvd : U ∣ p₁
    · exfalso
      obtain ⟨w, hw⟩ := hdvd
      have hUZ_prim : (X ^ r + C (A : ℤ_[r]) : ℤ_[r][X]).map PadicInt.toZMod ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : (ZMod r)[X] => f.coeff r) h0
        rw [coeff_map, coeff_add, coeff_X_pow, ite_eq_left rfl, coeff_C, ite_eq_right hr.out.ne_zero,
          add_zero, map_one, coeff_zero] at hc
        exact one_ne_zero hc
      have hmap_U : (X ^ r + C (A : ℤ_[r]) : ℤ_[r][X]).map PadicInt.Coe.ringHom = U := by
        simp [U, Polynomial.map_add, Polynomial.map_pow]
      obtain ⟨wZ, -, hp₁_dvdZ⟩ := gauss_dvd_padicInt r hUZ_prim (hmap_U.symm ▸ hw)
      have hU_ev_r : (r : ℤ_[r]) ∣ (X ^ r + C (A : ℤ_[r]) : ℤ_[r][X]).eval (-(A : ℤ_[r])) := by
        rw [padic_dvd_iff_toZMod]; simp [eval_add, eval_pow, eval_X, map_intCast,
          (Fact.out : Odd r).neg_pow, ZMod.pow_card]
      have hp₁_r : (r : ℤ_[r]) ∣ p₁Z.eval (-(A : ℤ_[r])) := by
        rw [hp₁_dvdZ, eval_mul]; exact dvd_mul_of_dvd_left hU_ev_r _
      exact (padic_isUnit_iff_toZMod _).mp hp₁Z_unit ((padic_dvd_iff_toZMod _).mp hp₁_r)
    · exact (hU_irr.coprime_iff_not_dvd.mpr hdvd).symm
  -- It suffices to prove `∀ B : ℕ, (r : ℤ_[r]) ^ B ∣ tubeTrS r A hm (Ideal.span {φ}) hI`!
  apply InvPow.padic_haus
  intro B
  set M : ℕ := (B + 2) * r
  have hBM : B ≤ M := by dsimp only [M]; have := hr.out.pos; nlinarith
  have htr_diff := tubeTrS_spec r A hm (Ideal.span {φ}) hI M
  -- Suffices to show `(r : ℤ_[r]) ^ B ∣ tubeTrSN r A hm (Ideal.span {φ}) hI M`!
  suffices hB_M : (r : ℤ_[r]) ^ B ∣ tubeTrSN r A hm (Ideal.span {φ}) hI M by
    have h1 : (r : ℤ_[r]) ^ B ∣ tubeTrSN r A hm (Ideal.span {φ}) hI M - tubeTrS r A hm (Ideal.span {φ}) hI :=
      (pow_dvd_pow (r : ℤ_[r]) hBM).trans htr_diff
    have h2 : tubeTrS r A hm (Ideal.span {φ}) hI =
        tubeTrSN r A hm (Ideal.span {φ}) hI M -
          (tubeTrSN r A hm (Ideal.span {φ}) hI M - tubeTrS r A hm (Ideal.span {φ}) hI) := by ring
    rw [h2]; exact dvd_sub hB_M h1
  -- Compute `(tubeTrSN ... M : ℚ_[r])` in `CoordRing ℚ_[r] r A ⧸ Ideal.span {iotaO φ}`!
  have hmap_span : Ideal.map (iotaO r A) (Ideal.span {φ}) = Ideal.span {iotaO r A φ} := by
    rw [Ideal.map_span, Set.image_singleton]
  have htr_base := trace_oInt_quot_eq_trace_coordRing_quot r A (Ideal.span {φ}) (sNOInt r A hm (Ideal.span {φ}) hI M)
  -- Factor `iotaO φ = ofK d * φ₁_K`!
  set dK : CoordRing ℚ_[r] r (A : ℚ_[r]) := AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) d
  set φ₁K : CoordRing ℚ_[r] r (A : ℚ_[r]) :=
    AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p₁ +
      AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) q₁ * CoordRing.y ℚ_[r] r (A : ℚ_[r])
  have hφ_K : iotaO r A φ = dK * φ₁K := by
    rw [hφ_eq, LogCM2.iotaO_rep, hpZ_fac, hqZ_fac, Polynomial.map_mul, Polynomial.map_mul,
      map_mul (AdjoinRoot.of _), map_mul (AdjoinRoot.of _)]
    dsimp only [dK, φ₁K, d, p₁, q₁]
    change AdjoinRoot.of _ d * AdjoinRoot.of _ p₁ +
        AdjoinRoot.of _ d * AdjoinRoot.of _ q₁ * CoordRing.y ℚ_[r] r (A : ℚ_[r]) = _
    ring
  have hdK_ne : dK ≠ 0 := fun h0 => hd_ne
    (GenFermat.OddHyperelliptic.of_injective (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) (by simpa [dK] using h0))
  have hφ₁K_ne : φ₁K ≠ 0 := fun h0 =>
    hp₁_ne (GenFermat.OddHyperelliptic.rep_eq_zero (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) h0).1
  have hA_ne : A ≠ 0 := ne_zero_of_zmod_ne_zero r hA0
  haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) hA_ne
  -- Compute trace on `CoordRing ⧸ Ideal.span {dK * φ₁K}` = trace on `CoordRing ⧸ Ideal.span {dK}` + trace on `CoordRing ⧸ Ideal.span {φ₁K}`!
  set Iφ := Ideal.map (iotaO r A) (Ideal.span {φ})
  have hIφ_eq : Iφ = Ideal.span {dK * φ₁K} := by rw [hmap_span, hφ_K]
  let zK : CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Iφ := quotIotaO r A (Ideal.span {φ}) (sNOInt r A hm (Ideal.span {φ}) hI M)
  have hfin_Iφ : Module.Finite ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Iφ) := by
    classical
    -- Finite-dimensional over `ℚ_[r]` since `OInt / (φ)` is finite free over `ℤ_[r]`!
    let b := Module.Free.chooseBasis ℤ_[r] (OInt r A ⧸ Ideal.span {φ})
    refine Module.Finite.of_fg_top ?_
    refine ⟨Finset.univ.image (fun i => quotIotaO r A (Ideal.span {φ}) (b i)), ?_⟩
    rw [eq_top_iff]
    intro q _
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨N, c, hc⟩ := LogCM2.exists_pow_mul_eq_iotaO r A w
    have hrN : (r : ℚ_[r]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hr.out.ne_zero)
    have hmk_eq : Ideal.Quotient.mk Iφ w = (((r : ℚ_[r]) ^ N)⁻¹) • quotIotaO r A (Ideal.span {φ}) (Ideal.Quotient.mk _ c) := by
      rw [quotIotaO_mk, ← hc, map_mul, map_pow, map_natCast]
      have hsc : ((r : CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Iφ) ^ N) = ((r : ℚ_[r]) ^ N) • 1 := by
        rw [Algebra.smul_def, mul_one, map_pow, map_natCast]
      rw [hsc, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hrN, one_smul]
    rw [hmk_eq]
    refine Submodule.smul_mem _ _ ?_
    rw [← b.sum_repr (Ideal.Quotient.mk _ c), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [quotIotaO_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (mem_univ i))))
  -- Exact sequence `0 → R/(dK) --(* φ₁K)--> R/Iφ --(π)--> R/(φ₁K) → 0`!
  have hle_φ₁ : Iφ ≤ Ideal.span {φ₁K} := by
    rw [hIφ_eq, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mul_mem_left _ dK (Ideal.mem_span_singleton_self φ₁K)
  let π₁ : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Iφ) →ₐ[ℚ_[r]]
      (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {φ₁K}) := Ideal.Quotient.factorₐ ℚ_[r] hle_φ₁
  have hle_dK : Iφ ≤ Ideal.span {dK} := by
    rw [hIφ_eq, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mul_mem_right φ₁K _ (Ideal.mem_span_singleton_self dK)
  let πd : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Iφ) →ₐ[ℚ_[r]]
      (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {dK}) := Ideal.Quotient.factorₐ ℚ_[r] hle_dK
  let ι₀ : CoordRing ℚ_[r] r (A : ℚ_[r]) →ₗ[ℚ_[r]] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Iφ) :=
    { toFun := fun a => Ideal.Quotient.mk Iφ (a * φ₁K)
      map_add' := fun a b => by rw [add_mul, map_add]
      map_smul' := fun c a => by
        change Ideal.Quotient.mk Iφ ((c • a) * φ₁K) = c • Ideal.Quotient.mk Iφ (a * φ₁K)
        rw [Algebra.smul_def c a, Algebra.smul_def c (Ideal.Quotient.mk Iφ (a * φ₁K)),
          IsScalarTower.algebraMap_apply ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r]))
            (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Iφ),
          Ideal.Quotient.algebraMap_eq, ← map_mul, mul_assoc] }
  have hker_ι₀ : (Ideal.span {dK}).restrictScalars ℚ_[r] ≤ LinearMap.ker ι₀ := fun a ha => by
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change Ideal.Quotient.mk Iφ (dK * w * φ₁K) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hIφ_eq, Ideal.mem_span_singleton]
    exact ⟨w, by ring⟩
  let ι : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {dK}) →ₗ[ℚ_[r]]
      (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Iφ) :=
    Submodule.liftQ ((Ideal.span {dK}).restrictScalars ℚ_[r]) ι₀ hker_ι₀
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk Iφ (a * φ₁K) = 0 at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, hIφ_eq, Ideal.mem_span_singleton] at hq
    obtain ⟨w, hw⟩ := hq
    have ha : a = dK * w := mul_right_cancel₀ hφ₁K_ne (by linear_combination hw)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨w, ha⟩)
  have hπ₁_surj : Function.Surjective π₁.toLinearMap := fun q => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk Iφ a, rfl⟩
  have hex : Function.Exact ι π₁.toLinearMap := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    constructor
    · intro h0
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact ⟨Ideal.Quotient.mk _ w, by change Ideal.Quotient.mk Iφ (w * φ₁K) = _; rw [mul_comm, ← hw]⟩
    · rintro ⟨q', hq'⟩
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q'
      rw [← hq']
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ w (Ideal.mem_span_singleton_self φ₁K))
  have hN_comm : Algebra.lmul ℚ_[r] _ zK ∘ₗ ι = ι ∘ₗ Algebra.lmul ℚ_[r] _ (πd zK) :=
    LinearMap.ext fun q => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective zK
      rw [← hz₀]
      change Ideal.Quotient.mk Iφ z₀ * Ideal.Quotient.mk Iφ (a * φ₁K) =
        Ideal.Quotient.mk Iφ (z₀ * a * φ₁K)
      rw [← map_mul, mul_assoc]
  have hQ_comm : π₁.toLinearMap ∘ₗ Algebra.lmul ℚ_[r] _ zK =
      Algebra.lmul ℚ_[r] _ (π₁ zK) ∘ₗ π₁.toLinearMap :=
    LinearMap.ext fun q => map_mul π₁ zK q
  have htr_split : Algebra.trace ℚ_[r] _ zK =
      Algebra.trace ℚ_[r] _ (πd zK) + Algebra.trace ℚ_[r] _ (π₁ zK) :=
    trace_eq_add_of_exact hι_inj hπ₁_surj hex hN_comm hQ_comm
  -- Term 1: `Algebra.trace ℚ_[r] (CoordRing ⧸ Ideal.span {dK}) (πd zK) = 0` by oddness under `conj`!
  have htr_dK_zero : Algebra.trace ℚ_[r] _ (πd zK) = 0 := by
    let conjQ_hom : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {dK}) →ₐ[ℚ_[r]]
        (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {dK}) :=
      Ideal.Quotient.liftₐ (Ideal.span {dK})
        { toRingHom := (Ideal.Quotient.mk (Ideal.span {dK})).comp (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom
          commutes' := fun c => by
            change Ideal.Quotient.mk _ (conj (AdjoinRoot.of _ (C c))) = _
            rw [conj_of]; rfl }
        (fun z hz => by
          obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
          change Ideal.Quotient.mk _ (conj (dK * w)) = 0
          rw [map_mul, conj_of, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self dK))
    have hconjQ_inv : ∀ x, conjQ_hom (conjQ_hom x) = x := fun x => by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (conj (conj w)) = Ideal.Quotient.mk _ w
      obtain ⟨f₁, f₂, rfl⟩ := exists_rep w
      rw [conj_rep, show AdjoinRoot.of _ f₁ - AdjoinRoot.of _ f₂ * CoordRing.y ℚ_[r] r (A : ℚ_[r]) =
          AdjoinRoot.of _ f₁ + AdjoinRoot.of _ (-f₂) * CoordRing.y ℚ_[r] r (A : ℚ_[r]) by
            rw [map_neg]; ring,
        conj_rep, map_neg]; ring_nf
    let conjEquiv : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {dK}) ≃ₐ[ℚ_[r]]
        (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {dK}) :=
      AlgEquiv.ofAlgHom conjQ_hom conjQ_hom (AlgHom.ext hconjQ_inv) (AlgHom.ext hconjQ_inv)
    have hconj_z : conjEquiv (πd zK) = -(πd zK) := by
      have hy_inv_d : conjEquiv (πd (quotIotaO r A (Ideal.span {φ})
          (↑(isUnit_mk_y_of_isTubeIdeal r A hI).unit⁻¹))) =
          -(πd (quotIotaO r A (Ideal.span {φ}) (↑(isUnit_mk_y_of_isTubeIdeal r A hI).unit⁻¹))) := by
        set yi := πd (quotIotaO r A (Ideal.span {φ}) (↑(isUnit_mk_y_of_isTubeIdeal r A hI).unit⁻¹))
        have hy_mul : Ideal.Quotient.mk (Ideal.span {dK}) (CoordRing.y ℚ_[r] r (A : ℚ_[r])) * yi = 1 := by
          have h1 : Ideal.Quotient.mk (Ideal.span {dK}) (CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
              πd (quotIotaO r A (Ideal.span {φ}) (Ideal.Quotient.mk _ (OInt.y r A))) := by
            rw [quotIotaO_mk, iotaO_y]; rfl
          rw [h1, ← map_mul πd, ← map_mul (quotIotaO r A _), IsUnit.mul_val_inv, map_one, map_one]
        have hconj_y : conjEquiv (Ideal.Quotient.mk (Ideal.span {dK}) (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) =
            -Ideal.Quotient.mk (Ideal.span {dK}) (CoordRing.y ℚ_[r] r (A : ℚ_[r])) := by
          change Ideal.Quotient.mk _ (conj (AdjoinRoot.root _)) = _
          rw [conj_root, map_neg]
        have h2 := congrArg conjEquiv hy_mul
        rw [map_mul, map_one, hconj_y, neg_mul] at h2
        have h3 := congrArg (fun t => yi * t) h2
        rw [← mul_neg, ← mul_assoc, mul_comm yi, hy_mul, one_mul, mul_one] at h3
        exact neg_inj.mp (by rw [neg_neg]; exact h3)
      have hx_d : conjEquiv (πd (quotIotaO r A (Ideal.span {φ}) (Ideal.Quotient.mk _ (OInt.x r A)))) =
          πd (quotIotaO r A (Ideal.span {φ}) (Ideal.Quotient.mk _ (OInt.x r A))) := by
        rw [quotIotaO_mk, iotaO_x]
        change Ideal.Quotient.mk _ (conj (AdjoinRoot.of _ X)) = _
        rw [conj_of]; rfl
      dsimp only [zK, sNOInt]
      rw [map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [quotIotaO_smul, map_smul, map_mul, map_pow, map_intCast, hx_d, hy_inv_d,
        Odd.neg_pow ⟨k, rfl⟩, mul_neg, smul_neg]
    have htr_conj : Algebra.trace ℚ_[r] _ (conjEquiv (πd zK)) = Algebra.trace ℚ_[r] _ (πd zK) :=
      Algebra.trace_eq_of_algEquiv conjEquiv (πd zK)
    rw [hconj_z, map_neg] at htr_conj
    have h2 : (2 : ℚ_[r]) * Algebra.trace ℚ_[r] _ (πd zK) = 0 := by linear_combination -htr_conj
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Term 2: `Algebra.trace ℚ_[r] (CoordRing ⧸ Ideal.span {φ₁K}) (π₁ zK) ∈ r^B ℤ_[r]`!
  have htr_φ₁_dvd : ∃ z : ℤ_[r], (z : ℚ_[r]) = Algebra.trace ℚ_[r] _ (π₁ zK) ∧ (r : ℤ_[r]) ^ B ∣ z := by
    by_cases hq₁0 : q₁ = 0
    · -- `q₁ = 0` ⇒ `IsUnit p₁` ⇒ `φ₁K` is a unit ⇒ quotient is trivial ⇒ trace = 0!
      have hp₁_u : IsUnit p₁ := by
        obtain ⟨a, b, hab⟩ := hcop_p₁q₁
        rw [hq₁0, mul_zero, add_zero] at hab
        exact isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact hab⟩
      have hφ₁_u : IsUnit φ₁K := by
        dsimp only [φ₁K]; rw [hq₁0, map_zero, zero_mul, add_zero]
        exact hp₁_u.map (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])))
      have htop : Ideal.span {φ₁K} = ⊤ := (Ideal.span_singleton_eq_top).mpr hφ₁_u
      haveI : Subsingleton (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {φ₁K}) :=
        Ideal.Quotient.subsingleton_iff.mpr htop
      refine ⟨0, ?_, dvd_zero _⟩
      rw [PadicInt.coe_zero, Subsingleton.eq_zero (π₁ zK), map_zero]
    · -- `q₁ ≠ 0`: apply `exists_coordRingQuotSpanEquiv`, `trace_adjoinRoot_eq_polyTrace`, and `residue_trace_dvd_pow_r` at `e = 0`!
      obtain ⟨e, he_of⟩ := exists_coordRingQuotSpanEquiv r A hcop_p₁q₁ hq₁0
      have hcop_p₁N₁ : IsCoprime p₁ N₁ := by
        have h1 : IsCoprime p₁ (q₁ ^ 2 * U) := (hcop_p₁q₁.pow_right).mul_right hcop_p₁U
        obtain ⟨a, b, hab⟩ := h1
        exact ⟨a + b * p₁, -b, by dsimp only [N₁]; linear_combination hab⟩
      have hcop_UN₁ : IsCoprime U N₁ := by
        have h1 : IsCoprime U (p₁ ^ 2) := (hcop_p₁U.symm).pow_right
        obtain ⟨a, b, hab⟩ := h1
        exact ⟨a + b * q₁ ^ 2, b, by dsimp only [N₁]; linear_combination hab⟩
      obtain ⟨inv_pN, bp, hbez_p⟩ := hcop_p₁N₁
      obtain ⟨inv_UN, bU, hbez_U⟩ := hcop_UN₁
      have hinv_pN : N₁ ∣ p₁ * inv_pN - 1 := ⟨-bp, by linear_combination hbez_p⟩
      have hinv_UN : N₁ ∣ U * inv_UN - 1 := ⟨-bU, by linear_combination hbez_U⟩
      set S_N : ℚ_[r][X] := ∑ k ∈ range M,
        C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * (-q₁ * inv_pN) * inv_UN ^ k
      have he_zK : e (π₁ zK) = AdjoinRoot.mk (monicPart N₁) S_N := by
        have hF_dvd_N : monicPart N₁ ∣ N₁ := ⟨C N₁.leadingCoeff, by rw [mul_comm, leadingCoeff_mul_monicPart]⟩
        have he_x : e (π₁ (quotIotaO r A (Ideal.span {φ}) (Ideal.Quotient.mk _ (OInt.x r A)))) =
            AdjoinRoot.mk (monicPart N₁) X := by
          rw [quotIotaO_mk, iotaO_x]
          exact he_of X
        have he_y : e (Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) *
            AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN) = 1 := by
          -- In `CoordRing / (φ₁K)`, `p₁ + q₁ y = 0`, so `e y` satisfies `mk p₁ + mk q₁ * e y = 0`!
          have hφ₁0 : AdjoinRoot.mk (monicPart N₁) p₁ +
              AdjoinRoot.mk (monicPart N₁) q₁ *
                e (Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) = 0 := by
            have h0 : Ideal.Quotient.mk (Ideal.span {φ₁K}) φ₁K = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self φ₁K)
            have h1 := congrArg e h0
            rw [map_zero] at h1
            dsimp only [φ₁K] at h1
            rw [map_add, map_mul, map_add, map_mul, he_of p₁, he_of q₁] at h1
            exact h1
          have hp_inv : AdjoinRoot.mk (monicPart N₁) p₁ * AdjoinRoot.mk (monicPart N₁) inv_pN = 1 := by
            rw [← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk _), ← map_sub, AdjoinRoot.mk_eq_zero]
            exact hF_dvd_N.trans hinv_pN
          rw [map_mul, map_neg]
          calc e (Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) *
                (-AdjoinRoot.mk (monicPart N₁) q₁ * AdjoinRoot.mk (monicPart N₁) inv_pN)
              = -(AdjoinRoot.mk (monicPart N₁) q₁ *
                  e (Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r])))) *
                  AdjoinRoot.mk (monicPart N₁) inv_pN := by ring
            _ = AdjoinRoot.mk (monicPart N₁) p₁ * AdjoinRoot.mk (monicPart N₁) inv_pN := by
                  rw [show -(AdjoinRoot.mk (monicPart N₁) q₁ *
                    e (Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r])))) =
                    AdjoinRoot.mk (monicPart N₁) p₁ by linear_combination -hφ₁0]
            _ = 1 := hp_inv
        have he_yinv : e (π₁ (quotIotaO r A (Ideal.span {φ})
            (↑(isUnit_mk_y_of_isTubeIdeal r A hI).unit⁻¹))) =
            AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN) := by
          have hy_mul : Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
              π₁ (quotIotaO r A (Ideal.span {φ}) (↑(isUnit_mk_y_of_isTubeIdeal r A hI).unit⁻¹)) = 1 := by
            have h1 : Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
                π₁ (quotIotaO r A (Ideal.span {φ}) (Ideal.Quotient.mk _ (OInt.y r A))) := by
              rw [quotIotaO_mk, iotaO_y]; rfl
            rw [h1, ← map_mul π₁, ← map_mul (quotIotaO r A _), IsUnit.mul_val_inv, map_one, map_one]
          have h2 := congrArg e hy_mul
          rw [map_mul, map_one] at h2
          calc e (π₁ (quotIotaO r A (Ideal.span {φ}) (↑(isUnit_mk_y_of_isTubeIdeal r A hI).unit⁻¹)))
              = (AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN) *
                  e (Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r])))) *
                  e (π₁ (quotIotaO r A (Ideal.span {φ}) (↑(isUnit_mk_y_of_isTubeIdeal r A hI).unit⁻¹))) := by
                    rw [mul_comm (AdjoinRoot.mk _ _), he_y, one_mul]
            _ = AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN) *
                  (e (Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) *
                    e (π₁ (quotIotaO r A (Ideal.span {φ}) (↑(isUnit_mk_y_of_isTubeIdeal r A hI).unit⁻¹)))) := by ring
            _ = AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN) := by rw [h2, mul_one]
        have he_yinv_sq : AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN) ^ 2 =
            AdjoinRoot.mk (monicPart N₁) inv_UN := by
          have hU_inv : AdjoinRoot.mk (monicPart N₁) U * AdjoinRoot.mk (monicPart N₁) inv_UN = 1 := by
            rw [← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk _), ← map_sub, AdjoinRoot.mk_eq_zero]
            exact hF_dvd_N.trans hinv_UN
          have hy2_U : e (Ideal.Quotient.mk (Ideal.span {φ₁K}) (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) ^ 2 =
              AdjoinRoot.mk (monicPart N₁) U := by
            rw [← map_pow, ← map_pow]
            have hy2 : CoordRing.y ℚ_[r] r (A : ℚ_[r]) ^ 2 = AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) U := by
              have h := AdjoinRoot.eval₂_root (poly ℚ_[r] r (A : ℚ_[r]))
              rw [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
              exact sub_eq_zero.mp h
            rw [hy2]
            exact he_of U
          have hmul1 : AdjoinRoot.mk (monicPart N₁) U *
              AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN) ^ 2 = 1 := by
            rw [← hy2_U, ← mul_pow, he_y, one_pow]
          calc AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN) ^ 2
              = (AdjoinRoot.mk (monicPart N₁) inv_UN * AdjoinRoot.mk (monicPart N₁) U) *
                  AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN) ^ 2 := by
                    rw [mul_comm (AdjoinRoot.mk _ inv_UN), hU_inv, one_mul]
            _ = AdjoinRoot.mk (monicPart N₁) inv_UN := by rw [mul_assoc, hmul1, mul_one]
        dsimp only [zK, sNOInt, S_N]
        rw [map_sum, map_sum, map_sum, map_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [quotIotaO_smul, map_smul, map_smul, Algebra.smul_def, AdjoinRoot.algebraMap_eq,
          coe_cCoeffZ]
        rw [map_mul (quotIotaO r A _), map_mul (quotIotaO r A _),
          map_mul π₁, map_mul π₁, map_mul e, map_mul e,
          map_pow (quotIotaO r A _), map_pow (quotIotaO r A _), map_pow (quotIotaO r A _),
          map_pow π₁, map_pow π₁, map_pow π₁, map_pow e, map_pow e, map_pow e,
          map_intCast (quotIotaO r A _), map_intCast π₁, map_intCast e,
          he_x, he_yinv,
          pow_succ (AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN)) (2 * k),
          pow_mul (AdjoinRoot.mk (monicPart N₁) (-q₁ * inv_pN)) 2 k, he_yinv_sq]
        have h_of : (AdjoinRoot.of (monicPart (p₁ ^ 2 - q₁ ^ 2 * (X ^ r + C (A : ℚ_[r]))))) (cCoeffQ r m k) =
            AdjoinRoot.mk (monicPart N₁) (C (cCoeffQ r m k)) := (AdjoinRoot.mk_C _).symm
        rw [h_of]
        simp only [map_mul, map_pow, map_intCast, AdjoinRoot.mk_C]
        ring
      have hN₁_ne : N₁ ≠ 0 := by
        intro h0
        have heq : p₁ ^ 2 = q₁ ^ 2 * U := sub_eq_zero.mp h0
        have hdeg := congrArg natDegree heq
        rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hq₁0) (monic_X_pow_add_C _ hr.out.ne_zero).ne_zero,
          natDegree_pow, natDegree_X_pow_add_C] at hdeg
        obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
      have htr_eq : Algebra.trace ℚ_[r] _ (π₁ zK) = polyTrace (monicPart N₁) S_N := by
        rw [← Algebra.trace_eq_of_algEquiv e (π₁ zK), he_zK,
          trace_adjoinRoot_eq_polyTrace (monicPart_monic hN₁_ne) S_N]
      rw [htr_eq]
      -- Apply `residue_trace_dvd_pow_r` at `e = 0`, `u₀ = 1`, `h₀ = p₁Z^2 - q₁Z^2 * (X^r + A)`!
      set h₀Z : ℤ_[r][X] := p₁Z ^ 2 - q₁Z ^ 2 * (X ^ r + C (A : ℤ_[r]))
      have hh₀_unit : IsUnit (h₀Z.eval (-(A : ℤ_[r]))) := by
        rw [padic_isUnit_iff_toZMod]
        dsimp only [h₀Z]
        simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_intCast, map_sub,
          map_pow, map_mul, map_add, map_neg, map_intCast, (Fact.out : Odd r).neg_pow,
          ZMod.pow_card, neg_add_cancel, mul_zero, sub_zero]
        exact pow_ne_zero 2 ((padic_isUnit_iff_toZMod _).mp hp₁Z_unit)
      exact residue_trace_dvd_pow_r r h7 A hA0 hq hm p₁Z q₁Z 1 h₀Z 0 hr.out.pos
        (by dsimp only [h₀Z]; ring) (by simp) hh₀_unit hcop_p₁U hcop_p₁q₁ B M le_rfl hinv_pN hinv_UN
  obtain ⟨z, hzQ, hz_dvd⟩ := htr_φ₁_dvd
  have heq_Q : (tubeTrSN r A hm (Ideal.span {φ}) hI M : ℚ_[r]) = (z : ℚ_[r]) := by
    rw [hzQ]
    unfold tubeTrSN
    rw [htr_base, htr_split, htr_dK_zero, zero_add]
  rw [PadicInt.coe_inj.mp heq_Q]
  exact hz_dvd

/-- Value of `tubeTrS` at a `ℤ_[r]`-point ideal `ptIdeal r A x₀ y₀`: equals the `r`-adic limit
of `∑_{k < N} c_{m,k} A^k x₀^m y₀^{-(2k+1)}`. -/
theorem tubeTrSN_ptIdeal (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (x₀ y₀ : ℤ_[r]) (h0 : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) (hu : IsUnit y₀) (N : ℕ) :
    tubeTrSN r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu) N =
      ∑ k ∈ range N, cCoeffZ r hm k * ((A : ℤ_[r]) ^ k * x₀ ^ m * (↑hu.unit⁻¹ : ℤ_[r]) ^ (2 * k + 1)) := by
  unfold tubeTrSN
  rw [trace_eq_evBar h0 _]
  have hev_x : evBar h0 (Ideal.Quotient.mk (ptIdeal r A x₀ y₀) (OInt.x r A)) = x₀ := by
    rw [evBar_mk, evO_x]
  have hev_yinv : evBar h0 (↑(isUnit_mk_y_of_isTubeIdeal r A (isTubeIdeal_ptIdeal h0 hu)).unit⁻¹) =
      (↑hu.unit⁻¹ : ℤ_[r]) := by
    have hmul : y₀ * evBar h0 (↑(isUnit_mk_y_of_isTubeIdeal r A (isTubeIdeal_ptIdeal h0 hu)).unit⁻¹) = 1 := by
      have h1 : evBar h0 (Ideal.Quotient.mk (ptIdeal r A x₀ y₀) (OInt.y r A)) = y₀ := by
        rw [evBar_mk, evO_y]
      calc y₀ * evBar h0 (↑(isUnit_mk_y_of_isTubeIdeal r A (isTubeIdeal_ptIdeal h0 hu)).unit⁻¹)
          = evBar h0 (Ideal.Quotient.mk (ptIdeal r A x₀ y₀) (OInt.y r A)) *
              evBar h0 (↑(isUnit_mk_y_of_isTubeIdeal r A (isTubeIdeal_ptIdeal h0 hu)).unit⁻¹) := by rw [h1]
        _ = evBar h0 (Ideal.Quotient.mk (ptIdeal r A x₀ y₀) (OInt.y r A) *
              ↑(isUnit_mk_y_of_isTubeIdeal r A (isTubeIdeal_ptIdeal h0 hu)).unit⁻¹) := (map_mul _ _ _).symm
        _ = 1 := by rw [IsUnit.mul_val_inv, map_one]
    calc evBar h0 (↑(isUnit_mk_y_of_isTubeIdeal r A (isTubeIdeal_ptIdeal h0 hu)).unit⁻¹)
        = (↑hu.unit⁻¹ : ℤ_[r]) * (y₀ * evBar h0 (↑(isUnit_mk_y_of_isTubeIdeal r A (isTubeIdeal_ptIdeal h0 hu)).unit⁻¹)) := by
            rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
      _ = ↑hu.unit⁻¹ := by rw [hmul, mul_one]
  unfold sNOInt
  rw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  have hsmul : evBar h0 (cCoeffZ r hm k • (((A : OInt r A ⧸ ptIdeal r A x₀ y₀) ^ k) *
      (Ideal.Quotient.mk (ptIdeal r A x₀ y₀) (OInt.x r A)) ^ m *
      (↑(isUnit_mk_y_of_isTubeIdeal r A (isTubeIdeal_ptIdeal h0 hu)).unit⁻¹) ^ (2 * k + 1))) =
      cCoeffZ r hm k * evBar h0 (((A : OInt r A ⧸ ptIdeal r A x₀ y₀) ^ k) *
      (Ideal.Quotient.mk (ptIdeal r A x₀ y₀) (OInt.x r A)) ^ m *
      (↑(isUnit_mk_y_of_isTubeIdeal r A (isTubeIdeal_ptIdeal h0 hu)).unit⁻¹) ^ (2 * k + 1)) := by
    rw [Algebra.smul_def, map_mul (evBar h0), evBar_algebraMap]
  rw [hsmul, map_mul (evBar h0), map_mul (evBar h0), map_pow (evBar h0), map_pow (evBar h0),
    map_pow (evBar h0), map_intCast (evBar h0), hev_x, hev_yinv]

/-- **First-order tie (`LogTieStd`) for `tubeTrS`** on residue discs of tube points! -/
theorem tubeTrS_ptIdeal_tie (A : ℤ) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (x₀ y₀ x y : ℤ_[r]) (h0 : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) (h1 : y ^ 2 = x ^ r + (A : ℤ_[r]))
    (hu₀ : IsUnit y₀) (hx : (r : ℤ_[r]) ∣ x - x₀) (hy : (r : ℤ_[r]) ∣ y - y₀) :
    let hu : IsUnit y := LogUnique.isUnit_of_dvd_sub hu₀ hy
    ∃ c : ℤ_[r],
      (tubeTrS r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) -
        tubeTrS r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀)) * y₀ =
      (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c) := by
  intro hu
  have hm1 := (mem_Icc.1 hm).1
  set Δx : ℤ_[r] := x - x₀
  by_cases hΔ0 : Δx = 0
  · have hxeq : x = x₀ := sub_eq_zero.mp hΔ0
    have hyeq : y = y₀ := by
      have h2u : IsUnit (y + y₀) := by
        have h2 : IsUnit (2 : ℤ_[r]) := by
          rw [padic_isUnit_iff_toZMod]
          have hodd := (Fact.out : Odd r)
          have hr2 : 2 < r := by obtain ⟨t, ht⟩ := hodd; have := hr.out.two_le; omega
          change PadicInt.toZMod ((2 : ℕ) : ℤ_[r]) ≠ 0
          rw [map_natCast]
          exact natCast_ne_zero' (by norm_num) hr2
        exact LogUnique.isUnit_of_dvd_sub (h2.mul hu₀) (by
          rw [show y + y₀ - 2 * y₀ = y - y₀ by ring]; exact hy)
      have hmul0 : (y - y₀) * (y + y₀) = 0 := by linear_combination h1 - h0 + congrArg (· ^ r) hxeq
      exact sub_eq_zero.mp (h2u.mul_left_eq_zero.mp hmul0)
    subst hxeq; subst hyeq
    exact ⟨0, by dsimp only [Δx]; simp⟩
  -- `Δx ≠ 0`: choose `N := 2 * Δx.valuation + 1` so `Δx ^ 2 ∣ r ^ N`!
  set N : ℕ := 2 * Δx.valuation + 1
  have hN1 : 1 ≤ N := by omega
  have hΔ2_dvd_rN : Δx ^ 2 ∣ (r : ℤ_[r]) ^ N := by
    have hspec := PadicInt.unitCoeff_spec hΔ0
    set uΔ := PadicInt.unitCoeff hΔ0
    refine ⟨(↑uΔ⁻¹ : ℤ_[r]) ^ 2 * (r : ℤ_[r]), ?_⟩
    have hmul1 : (uΔ : ℤ_[r]) ^ 2 * (↑uΔ⁻¹ : ℤ_[r]) ^ 2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    calc (r : ℤ_[r]) ^ N
        = (r : ℤ_[r]) ^ (2 * Δx.valuation) * (r : ℤ_[r]) := by dsimp only [N]; rw [pow_succ]
      _ = ((uΔ : ℤ_[r]) ^ 2 * (↑uΔ⁻¹ : ℤ_[r]) ^ 2) * (r : ℤ_[r]) ^ (2 * Δx.valuation) * (r : ℤ_[r]) := by
            rw [hmul1, one_mul]
      _ = ((uΔ : ℤ_[r]) * (r : ℤ_[r]) ^ Δx.valuation) ^ 2 * ((↑uΔ⁻¹ : ℤ_[r]) ^ 2 * (r : ℤ_[r])) := by
            rw [mul_pow, ← pow_mul, mul_comm Δx.valuation 2]; ring
      _ = Δx ^ 2 * ((↑uΔ⁻¹ : ℤ_[r]) ^ 2 * (r : ℤ_[r])) := by rw [← hspec]
  -- Suffices to show `Δx ^ 2 ∣ (tubeTrSN x y N - tubeTrSN x₀ y₀ N) * y₀ - Δx * x₀^(m - 1)`!
  suffices hmodN : Δx ^ 2 ∣
      (tubeTrSN r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) N -
        tubeTrSN r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀) N) * y₀ -
      Δx * x₀ ^ (m - 1) by
    have h1_diff := hΔ2_dvd_rN.trans (tubeTrS_spec r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) N)
    have h0_diff := hΔ2_dvd_rN.trans (tubeTrS_spec r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀) N)
    have htot : Δx ^ 2 ∣
        (tubeTrS r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) -
          tubeTrS r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀)) * y₀ -
        Δx * x₀ ^ (m - 1) := by
      have hrew : (tubeTrS r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) -
            tubeTrS r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀)) * y₀ -
          Δx * x₀ ^ (m - 1) =
        ((tubeTrSN r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) N -
            tubeTrSN r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀) N) * y₀ -
          Δx * x₀ ^ (m - 1)) -
        ((tubeTrSN r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) N -
            tubeTrS r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu)) -
          (tubeTrSN r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀) N -
            tubeTrS r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀))) * y₀ := by ring
      rw [hrew]
      exact dvd_sub hmodN (dvd_mul_of_dvd_left (dvd_sub h1_diff h0_diff) y₀)
    obtain ⟨c, hc⟩ := htot
    exact ⟨c, by linear_combination hc⟩
  -- Compute `(tubeTrSN x y N - tubeTrSN x₀ y₀ N) * y₀ (mod Δx^2)` using `cCoeffQ` telescoping!
  have h2u : IsUnit (2 : ℤ_[r]) := by
    rw [padic_isUnit_iff_toZMod]
    have hodd := (Fact.out : Odd r)
    have hr2 : 2 < r := by obtain ⟨t, ht⟩ := hodd; have := hr.out.two_le; omega
    change PadicInt.toZMod ((2 : ℕ) : ℤ_[r]) ≠ 0
    rw [map_natCast]
    exact natCast_ne_zero' (by norm_num) hr2
  have hy_sum_u : IsUnit (y + y₀) :=
    LogUnique.isUnit_of_dvd_sub (h2u.mul hu₀) (by rw [show y + y₀ - 2 * y₀ = y - y₀ by ring]; exact hy)
  -- `y - y₀ = Δx * slope`, with `Δx ∣ 2 * y₀ * slope - r * x₀^(r - 1)`!
  set S_pow : ℤ_[r] := ∑ j ∈ range r, x ^ j * x₀ ^ (r - 1 - j)
  have hxr_sub : x ^ r - x₀ ^ r = Δx * S_pow := by
    dsimp only [Δx, S_pow]
    have := geom_sum₂_mul x x₀ r
    rw [mul_comm] at this; exact this.symm
  set slope : ℤ_[r] := S_pow * (↑hy_sum_u.unit⁻¹ : ℤ_[r])
  have hΔy_eq : y - y₀ = Δx * slope := by
    have hmul : (y - y₀) * (y + y₀) = Δx * S_pow := by linear_combination h1 - h0 + hxr_sub
    calc y - y₀ = ((y - y₀) * (y + y₀)) * (↑hy_sum_u.unit⁻¹ : ℤ_[r]) := by
            rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
      _ = Δx * slope := by rw [hmul]; dsimp only [slope]; ring
  have hS_pow_mod : Δx ∣ S_pow - (r : ℤ_[r]) * x₀ ^ (r - 1) := by
    have hterm : ∀ j ∈ range r, Δx ∣ x ^ j * x₀ ^ (r - 1 - j) - x₀ ^ (r - 1) := fun j hj => by
      have hj_lt := mem_range.mp hj
      have hpow : x₀ ^ j * x₀ ^ (r - 1 - j) = x₀ ^ (r - 1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [← hpow, ← sub_mul]
      exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow x x₀ j) _
    have hsum : S_pow - (r : ℤ_[r]) * x₀ ^ (r - 1) = ∑ j ∈ range r, (x ^ j * x₀ ^ (r - 1 - j) - x₀ ^ (r - 1)) := by
      dsimp only [S_pow]; rw [Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [hsum]; exact Finset.dvd_sum hterm
  have hslope_mod : Δx ∣ 2 * y₀ * slope - (r : ℤ_[r]) * x₀ ^ (r - 1) := by
    have hsum_eq : (y + y₀) * slope = S_pow := by
      dsimp only [slope]; rw [mul_left_comm, IsUnit.mul_val_inv, mul_one]
    have hrew : 2 * y₀ * slope - (r : ℤ_[r]) * x₀ ^ (r - 1) =
        (S_pow - (r : ℤ_[r]) * x₀ ^ (r - 1)) - (y - y₀) * slope := by
      linear_combination hsum_eq
    rw [hrew, hΔy_eq]
    exact dvd_sub hS_pow_mod ⟨slope * slope, by ring⟩
  -- Compute each term `x^m * y_inv^(2k+1) - x₀^m * y₀_inv^(2k+1)` modulo `Δx^2`!
  set yi : ℤ_[r] := ↑hu.unit⁻¹
  set y₀i : ℤ_[r] := ↑hu₀.unit⁻¹
  have hyi_mul : y * yi = 1 := IsUnit.mul_val_inv hu
  have hy₀i_mul : y₀ * y₀i = 1 := IsUnit.mul_val_inv hu₀
  have hΔyi_eq : yi - y₀i = -Δx * slope * yi * y₀i := by
    have h1 : (yi - y₀i) * y * y₀ = -(y - y₀) := by
      linear_combination y₀ * hyi_mul - y * hy₀i_mul
    calc yi - y₀i = ((yi - y₀i) * y * y₀) * yi * y₀i := by
            have : (y * yi) * (y₀ * y₀i) = 1 := by rw [hyi_mul, hy₀i_mul, mul_one]
            linear_combination -(yi - y₀i) * this
      _ = -(y - y₀) * yi * y₀i := by rw [h1]
      _ = -Δx * slope * yi * y₀i := by rw [hΔy_eq]; ring
  have hterm_mod : ∀ k : ℕ, Δx ^ 2 ∣
      2 * y₀ * (x ^ m * yi ^ (2 * k + 1) - x₀ ^ m * y₀i ^ (2 * k + 1)) -
        Δx * x₀ ^ (m - 1) * (2 * (m : ℤ_[r]) * y₀i ^ (2 * k) -
          ((2 * k + 1 : ℕ) : ℤ_[r]) * (r : ℤ_[r]) * x₀ ^ r * y₀i ^ (2 * k + 2)) := by
    intro k
    have hx_diff : Δx ^ 2 ∣ (x ^ m - x₀ ^ m) - Δx * (m : ℤ_[r]) * x₀ ^ (m - 1) := by
      have hgeom : x ^ m - x₀ ^ m = Δx * ∑ j ∈ range m, x ^ j * x₀ ^ (m - 1 - j) := by
        dsimp only [Δx]; rw [mul_comm]; exact (geom_sum₂_mul x x₀ m).symm
      rw [hgeom, show Δx * (∑ j ∈ range m, x ^ j * x₀ ^ (m - 1 - j)) - Δx * (m : ℤ_[r]) * x₀ ^ (m - 1) =
          Δx * ∑ j ∈ range m, (x ^ j * x₀ ^ (m - 1 - j) - x₀ ^ (m - 1)) by
            rw [Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring, sq]
      refine mul_dvd_mul_left Δx (Finset.dvd_sum fun j hj => ?_)
      have hj_lt := mem_range.mp hj
      have hpow : x₀ ^ j * x₀ ^ (m - 1 - j) = x₀ ^ (m - 1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [← hpow, ← sub_mul]
      exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow x x₀ j) _
    have hyi_diff : Δx ^ 2 ∣ (yi ^ (2 * k + 1) - y₀i ^ (2 * k + 1)) +
        Δx * slope * ((2 * k + 1 : ℕ) : ℤ_[r]) * y₀i ^ (2 * k + 2) := by
      have hgeom : yi ^ (2 * k + 1) - y₀i ^ (2 * k + 1) =
          (yi - y₀i) * ∑ j ∈ range (2 * k + 1), yi ^ j * y₀i ^ (2 * k - j) := by
        have := geom_sum₂_mul yi y₀i (2 * k + 1)
        simp only [Nat.add_sub_cancel] at this
        rw [mul_comm] at this; exact this.symm
      have hyi_dvd : Δx ∣ yi - y₀i := ⟨-slope * yi * y₀i, by linear_combination hΔyi_eq⟩
      have hsum_mod : Δx ∣ (∑ j ∈ range (2 * k + 1), yi ^ j * y₀i ^ (2 * k - j)) -
          ((2 * k + 1 : ℕ) : ℤ_[r]) * y₀i ^ (2 * k) := by
        rw [show (∑ j ∈ range (2 * k + 1), yi ^ j * y₀i ^ (2 * k - j)) -
            ((2 * k + 1 : ℕ) : ℤ_[r]) * y₀i ^ (2 * k) =
            ∑ j ∈ range (2 * k + 1), (yi ^ j * y₀i ^ (2 * k - j) - y₀i ^ (2 * k)) by
              rw [Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]]
        refine Finset.dvd_sum fun j hj => ?_
        have hj_lt := mem_range.mp hj
        have hpow : y₀i ^ j * y₀i ^ (2 * k - j) = y₀i ^ (2 * k) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [← hpow, ← sub_mul]
        exact dvd_mul_of_dvd_left (hyi_dvd.trans (sub_dvd_pow_sub_pow yi y₀i j)) _
      have h1 : Δx ^ 2 ∣ (yi - y₀i) * ((∑ j ∈ range (2 * k + 1), yi ^ j * y₀i ^ (2 * k - j)) -
          ((2 * k + 1 : ℕ) : ℤ_[r]) * y₀i ^ (2 * k)) := by
        rw [sq]; exact mul_dvd_mul hyi_dvd hsum_mod
      have h2 : Δx ^ 2 ∣ (yi - y₀i + Δx * slope * y₀i ^ 2) := by
        rw [hΔyi_eq, show -Δx * slope * yi * y₀i + Δx * slope * y₀i ^ 2 =
            -Δx * slope * y₀i * (yi - y₀i) by ring, sq]
        exact ⟨-slope * y₀i * (-slope * yi * y₀i), by
          have : -Δx * slope * y₀i * (yi - y₀i) = Δx * (-slope * y₀i) * (yi - y₀i) := by ring
          rw [this, hΔyi_eq]; ring⟩
      have h3 : Δx ^ 2 ∣ (yi - y₀i + Δx * slope * y₀i ^ 2) * (((2 * k + 1 : ℕ) : ℤ_[r]) * y₀i ^ (2 * k)) :=
        dvd_mul_of_dvd_left h2 _
      have htot := dvd_add h1 h3
      convert htot using 1
      rw [hgeom, show y₀i ^ (2 * k + 2) = y₀i ^ 2 * y₀i ^ (2 * k) by rw [← pow_add, add_comm]]
      ring
    have hsplit : x ^ m * yi ^ (2 * k + 1) - x₀ ^ m * y₀i ^ (2 * k + 1) =
        (x ^ m - x₀ ^ m) * (yi ^ (2 * k + 1) - y₀i ^ (2 * k + 1)) +
        (x ^ m - x₀ ^ m) * y₀i ^ (2 * k + 1) +
        x₀ ^ m * (yi ^ (2 * k + 1) - y₀i ^ (2 * k + 1)) := by ring
    have hcross : Δx ^ 2 ∣ (x ^ m - x₀ ^ m) * (yi ^ (2 * k + 1) - y₀i ^ (2 * k + 1)) := by
      rw [sq]
      exact mul_dvd_mul (sub_dvd_pow_sub_pow x x₀ m)
        (dvd_trans ⟨-slope * yi * y₀i, by linear_combination hΔyi_eq⟩ (sub_dvd_pow_sub_pow yi y₀i _))
    have hxm_split : x₀ ^ m = x₀ ^ (m - 1) * x₀ := by conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
    have hxr_split : x₀ ^ r = x₀ ^ (r - 1) * x₀ := by
      rw [← pow_succ, Nat.sub_add_cancel hr.out.one_le]
    have hy₀_y₀i : y₀ * y₀i ^ (2 * k + 1) = y₀i ^ (2 * k) := by
      rw [pow_succ', ← mul_assoc, hy₀i_mul, one_mul]
    have hd1 : Δx ^ 2 ∣ 2 * y₀ * (x ^ m - x₀ ^ m) * y₀i ^ (2 * k + 1) -
        Δx * x₀ ^ (m - 1) * (2 * (m : ℤ_[r]) * y₀i ^ (2 * k)) := by
      have hrew : 2 * y₀ * (x ^ m - x₀ ^ m) * y₀i ^ (2 * k + 1) -
          Δx * x₀ ^ (m - 1) * (2 * (m : ℤ_[r]) * y₀i ^ (2 * k)) =
          (x ^ m - x₀ ^ m - Δx * (m : ℤ_[r]) * x₀ ^ (m - 1)) * (2 * y₀ * y₀i ^ (2 * k + 1)) := by
        linear_combination 2 * Δx * (m : ℤ_[r]) * x₀ ^ (m - 1) * hy₀_y₀i
      rw [hrew]
      exact dvd_mul_of_dvd_left hx_diff _
    have hd2 : Δx ^ 2 ∣ 2 * y₀ * x₀ ^ m * (yi ^ (2 * k + 1) - y₀i ^ (2 * k + 1)) +
        Δx * x₀ ^ (m - 1) * (((2 * k + 1 : ℕ) : ℤ_[r]) * (r : ℤ_[r]) * x₀ ^ r * y₀i ^ (2 * k + 2)) := by
      have hA := dvd_mul_of_dvd_left hyi_diff (2 * y₀ * x₀ ^ m)
      have hB : Δx ^ 2 ∣ (2 * y₀ * slope - (r : ℤ_[r]) * x₀ ^ (r - 1)) *
          (Δx * x₀ ^ m * ((2 * k + 1 : ℕ) : ℤ_[r]) * y₀i ^ (2 * k + 2)) := by
        obtain ⟨w, hw⟩ := hslope_mod
        refine ⟨w * x₀ ^ m * ((2 * k + 1 : ℕ) : ℤ_[r]) * y₀i ^ (2 * k + 2), ?_⟩
        rw [hw, sq]; ring
      have hAB := dvd_sub hA hB
      convert hAB using 1
      rw [hxm_split, hxr_split]; ring
    have htot := dvd_add (dvd_add (dvd_mul_of_dvd_right hcross (2 * y₀)) hd1) hd2
    convert htot using 1
    rw [hsplit]; ring
  -- Sum over `k ∈ range N` weighted by `cCoeffZ r hm k * A^k` and telescope in `ℚ_[r]`!
  have hsum_dvd : Δx ^ 2 ∣
      2 * y₀ * (tubeTrSN r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) N -
        tubeTrSN r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀) N) -
      Δx * x₀ ^ (m - 1) * ∑ k ∈ range N, cCoeffZ r hm k * (A : ℤ_[r]) ^ k *
        (2 * (m : ℤ_[r]) * y₀i ^ (2 * k) -
          ((2 * k + 1 : ℕ) : ℤ_[r]) * (r : ℤ_[r]) * x₀ ^ r * y₀i ^ (2 * k + 2)) := by
    rw [tubeTrSN_ptIdeal r A hm x y h1 hu N, tubeTrSN_ptIdeal r A hm x₀ y₀ h0 hu₀ N,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    have h1 := dvd_mul_of_dvd_right (hterm_mod k) (cCoeffZ r hm k * (A : ℤ_[r]) ^ k)
    convert h1 using 1
    dsimp only [yi, y₀i]; ring
  -- Telescope the inner sum using `cCoeffQ_zero_mul`, `cCoeffQ_succ_mul`, `cCoeffQ_last_mul`!
  obtain ⟨κZ, hκQ, hκ_dvd⟩ := exists_kappaZ r A hm N
  have hteles_Z : ∑ k ∈ range N, cCoeffZ r hm k * (A : ℤ_[r]) ^ k *
        (2 * (m : ℤ_[r]) * y₀i ^ (2 * k) -
          ((2 * k + 1 : ℕ) : ℤ_[r]) * (r : ℤ_[r]) * x₀ ^ r * y₀i ^ (2 * k + 2)) =
      2 - 2 * κZ * y₀i ^ (2 * N) := by
    apply PadicInt.coe_inj.mp
    have h2coe : ((2 : ℤ_[r]) : ℚ_[r]) = 2 := map_ofNat PadicInt.Coe.ringHom 2
    have hx₀r : (x₀ : ℚ_[r]) ^ r = (y₀ : ℚ_[r]) ^ 2 - (A : ℚ_[r]) := by
      have h := congrArg (Subtype.val : ℤ_[r] → ℚ_[r]) h0
      rw [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_intCast] at h
      linear_combination -h
    have hy₀i_Q : (y₀ : ℚ_[r]) * (y₀i : ℚ_[r]) = 1 := by
      rw [← PadicInt.coe_mul, hy₀i_mul, PadicInt.coe_one]
    have hterm_Q : ∀ k : ℕ, ((cCoeffZ r hm k * (A : ℤ_[r]) ^ k *
        (2 * (m : ℤ_[r]) * y₀i ^ (2 * k) -
          ((2 * k + 1 : ℕ) : ℤ_[r]) * (r : ℤ_[r]) * x₀ ^ r * y₀i ^ (2 * k + 2)) : ℤ_[r]) : ℚ_[r]) =
        cCoeffQ r m k * (2 * (m : ℚ_[r]) - ((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) *
          (A : ℚ_[r]) ^ k * (y₀i : ℚ_[r]) ^ (2 * k) +
        cCoeffQ r m k * (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) *
          (A : ℚ_[r]) ^ (k + 1) * (y₀i : ℚ_[r]) ^ (2 * (k + 1)) := fun k => by
      simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast,
        PadicInt.coe_intCast, h2coe, coe_cCoeffZ, hx₀r]
      have hy2 : (y₀ : ℚ_[r]) ^ 2 * (y₀i : ℚ_[r]) ^ (2 * k + 2) = (y₀i : ℚ_[r]) ^ (2 * k) := by
        rw [pow_add, mul_comm ((y₀i : ℚ_[r]) ^ (2 * k)), ← mul_assoc, ← mul_pow, hy₀i_Q, one_pow, one_mul]
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ (A : ℚ_[r]) k]
      linear_combination -(cCoeffQ r m k * (A : ℚ_[r]) ^ k * ((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) * hy2
    change PadicInt.Coe.ringHom (∑ k ∈ range N, _) = _
    rw [map_sum, show ∑ k ∈ range N, PadicInt.Coe.ringHom _ = ∑ k ∈ range N,
        (cCoeffQ r m k * (2 * (m : ℚ_[r]) - ((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) *
          (A : ℚ_[r]) ^ k * (y₀i : ℚ_[r]) ^ (2 * k) +
        cCoeffQ r m k * (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) *
          (A : ℚ_[r]) ^ (k + 1) * (y₀i : ℚ_[r]) ^ (2 * (k + 1))) from
        sum_congr rfl fun k _ => by rw [PadicInt.Coe.ringHom_apply]; exact hterm_Q k,
      Finset.sum_add_distrib]
    set N' : ℕ := 2 * Δx.valuation
    have hN_eq : N = N' + 1 := rfl
    rw [hN_eq, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul, pow_zero, mul_one]
    have hcancel : ∑ k ∈ range N',
          cCoeffQ r m (k + 1) * (2 * (m : ℚ_[r]) - ((2 * (k + 1) + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) *
            (A : ℚ_[r]) ^ (k + 1) * (y₀i : ℚ_[r]) ^ (2 * (k + 1)) +
        ∑ k ∈ range N',
          cCoeffQ r m k * (((2 * k + 1 : ℕ) : ℚ_[r]) * (r : ℚ_[r])) *
            (A : ℚ_[r]) ^ (k + 1) * (y₀i : ℚ_[r]) ^ (2 * (k + 1)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine sum_eq_zero fun k _ => ?_
      have h := cCoeffQ_succ_mul r hm k
      linear_combination (A : ℚ_[r]) ^ (k + 1) * (y₀i : ℚ_[r]) ^ (2 * (k + 1)) * h
    have hfirst := cCoeffQ_zero_mul r hm
    have hlast := cCoeffQ_last_mul r A hm (show 1 ≤ N' + 1 by omega)
    simp only [Nat.add_sub_cancel] at hlast
    rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_mul, h2coe, hκQ, hN_eq, PadicInt.coe_pow]
    linear_combination hcancel + hfirst + (y₀i : ℚ_[r]) ^ (2 * (N' + 1)) * hlast
  rw [hteles_Z] at hsum_dvd
  have hκ_rN : Δx ^ 2 ∣ κZ := hΔ2_dvd_rN.trans ((dvd_mul_right ((r : ℤ_[r]) ^ N) _).trans hκ_dvd)
  have h2_mul : Δx ^ 2 ∣ 2 * ((tubeTrSN r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) N -
        tubeTrSN r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀) N) * y₀ - Δx * x₀ ^ (m - 1)) := by
    have h1 := dvd_sub hsum_dvd (dvd_mul_of_dvd_left hκ_rN (2 * Δx * x₀ ^ (m - 1) * y₀i ^ (2 * N)))
    convert h1 using 1; ring
  obtain ⟨w, hw⟩ := h2_mul
  refine ⟨(↑h2u.unit⁻¹ : ℤ_[r]) * w, ?_⟩
  have h2inv : (↑h2u.unit⁻¹ : ℤ_[r]) * 2 = 1 := IsUnit.val_inv_mul h2u
  linear_combination (↑h2u.unit⁻¹ : ℤ_[r]) * hw -
    ((tubeTrSN r A hm (ptIdeal r A x y) (isTubeIdeal_ptIdeal h1 hu) N -
      tubeTrSN r A hm (ptIdeal r A x₀ y₀) (isTubeIdeal_ptIdeal h0 hu₀) N) * y₀ - Δx * x₀ ^ (m - 1)) * h2inv

/-- **Master Tube Agreement Theorem:** `tubeTrS` extends uniquely to a homomorphism `H_tube_Q` on
`J ℚ_[r] r A` whose values on `m ∈ Icc 1 ((r - 1)/2)` agree with `D.L (Compl.of (bcQ E)) m`
for EVERY `E : J ℚ_[r] r A` and EVERY `D : LogData r A`! -/
theorem exists_H_tube_eq_DL (h7 : 7 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] [IsSmooth (Kl r) r (A : Kl r)] :
    ∃ H : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]),
      (∀ (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
        H (tubeCls r A I) m = tubeTrS r A hm I hI) ∧
      (∀ (E : J ℚ_[r] r (A : ℚ_[r])) (m : ℕ), m ∈ Icc 1 ((r - 1) / 2) →
        D.L (Compl.of r _ (bcQ r A E)) m = H E m) := by
  classical
  have hA_ndvd : ¬(r : ℤ) ∣ A := fun h => hA0 ((ZMod.intCast_zmod_eq_zero_iff_dvd A r).mpr h)
  have hA_ne : A ≠ 0 := ne_zero_of_zmod_ne_zero r hA0
  have h3 : 3 ≤ r := by omega
  have hmov := LOGm_moving_proved h7 A hA_ndvd hq
  have hprinc := LOGm2_principal_proved h7 A hA_ndvd
  -- For each `m ∈ Icc 1 g`, build `ℓ m : J ℚ_[r] r A →+ ℤ_[r]` via `exists_hom_of_reps`!
  have hcoord : ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
      ∃ ℓ : J ℚ_[r] r (A : ℚ_[r]) →+ ℤ_[r],
        ∀ (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I), ℓ (tubeCls r A I) = tubeTrS r A hm I hI := by
    intro m hm
    let tr : Ideal (OInt r A) → ℤ_[r] := fun I =>
      if hI : IsTubeIdeal r A I then tubeTrS r A hm I hI else 0
    have htr_eq : ∀ (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I), tr I = tubeTrS r A hm I hI :=
      fun I hI => dite_eq_left hI
    obtain ⟨ℓ, hℓ⟩ := exists_hom_of_reps r (IsTubeIdeal r A) (tubeCls r A) tr
      (fun I₁ I₂ h₁ h₂ => by
        have h₁₂ : IsTubeIdeal r A (I₁ * I₂) := (LOGj_mul_proved h7 A hA_ndvd 0 I₁ I₂ h₁ h₂).1
        refine ⟨h₁₂, tubeCls_mul r A (map_iotaO_ne_bot r A h₁) (map_iotaO_ne_bot r A h₂), ?_⟩
        rw [htr_eq _ h₁₂, htr_eq _ h₁, htr_eq _ h₂]
        exact tubeTrS_mul r h7 A hA_ndvd hm I₁ I₂ h₁ h₂ h₁₂)
      hmov
      (fun I hI h0 => by
        obtain ⟨φ, rfl⟩ := hprinc I hI h0
        rw [htr_eq _ hI]
        exact tubeTrS_span_singleton_zero r h7 A hA0 hq hm φ hI)
    exact ⟨ℓ, fun I hI => (hℓ I hI).trans (htr_eq I hI)⟩
  choose ℓ hℓ using hcoord
  let H : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]) :=
    AddMonoidHom.pi fun m => if hm : m ∈ Icc 1 ((r - 1) / 2) then ℓ m hm else 0
  have hH_tube : ∀ (I : Ideal (OInt r A)) (hI : IsTubeIdeal r A I) (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
      H (tubeCls r A I) m = tubeTrS r A hm I hI := fun I hI m hm => by
    show (if hm : m ∈ Icc 1 ((r - 1) / 2) then ℓ m hm else 0) (tubeCls r A I) = _
    rw [dite_eq_left hm, hℓ m hm I hI]
  -- Extend `H` to `HL : JLs r A → ℕ → ℤ_[r]` via `LOGx_extend_proved`, then prove `HL = D.L` via `LOGa_unique_of_LOGa0`!
  obtain ⟨HL, hHL_add, hHL_agree⟩ := LOGx_extend_proved h7 A hA_ne H
  let S : Setting r A :=
    { theSetting r h3 A hA_ne with
      logZ := HL
      logZ_add := fun x y hx hy m => hHL_add x y hx hy m
      logZ_natCast_smul := fun n x hx m => by
        rw [Nat.cast_smul_eq_nsmul]
        exact hHL_add.nsmul n hx m }
  let a : S.Anchor := { theAnchor r h3 A hA_ne with }
  have ha_tie : a.LogTie := by
    intro _ x₀ y₀ x y h0 h1 hu₀ hx hy m hm
    have hu : IsUnit y := LogUnique.isUnit_of_dvd_sub hu₀ hy
    have hsub : ptLs r A x y - ptLs r A x₀ y₀ =
        Compl.of r _ (bcQ r A (tubeCls r A (ptIdeal r A x y) - tubeCls r A (ptIdeal r A x₀ y₀))) := by
      rw [tubeCls_ptIdeal, tubeCls_ptIdeal, map_sub, map_sub, ptLs_eq_bcQ, ptLs_eq_bcQ]
    change ∃ c : ℤ_[r], HL (ptLs r A x y - ptLs r A x₀ y₀) m * y₀ =
      (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c)
    rw [hsub, hHL_agree, map_sub, Pi.sub_apply, hH_tube _ (isTubeIdeal_ptIdeal h1 hu) m hm,
      hH_tube _ (isTubeIdeal_ptIdeal h0 hu₀) m hm]
    exact tubeTrS_ptIdeal_tie r A hm x₀ y₀ x y h0 h1 hu₀ hx hy
  refine ⟨H, hH_tube, fun E m hm => ?_⟩
  have huniq := LOGa_unique_of_LOGa0 h7 A hA_ne D S a ha_tie (LOGa0_fixed S a)
    (Compl.of r _ (bcQ r A E)) (fixedL_bcQ r A E) m hm
  have hHL_E : S.logZ (Compl.of r _ (bcQ r A E)) m = H E m := by
    change HL (Compl.of r _ (bcQ r A E)) m = H E m
    rw [hHL_agree]
  have ha_eL : a.eL (Compl.of r _ (bcQ r A E)) = Compl.of r _ (bcQ r A E) := rfl
  rw [hHL_E, ha_eL] at huniq
  exact huniq.symm

end K4E

/-! ### Section 4B (`K4F`): Master cusp-to-tube evaluation theorem (`eval_DL_cusp_mumford`) -/

section K4F

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- Existence of algebra isomorphism `CoordRing ℚ_[r] r A ⧸ mumfordCoordIdeal r A u v ≃ₐ[ℚ_[r]] AdjoinRoot u`
mapping `mk (of g) ↦ AdjoinRoot.mk u g`, when `u ∣ X^r + A - v^2`. -/
theorem exists_coordRingQuotMumfordEquiv (A : ℤ) {u v : ℚ_[r][X]}
    (hudvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    ∃ e : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ mumfordCoordIdeal r A u v) ≃ₐ[ℚ_[r]] AdjoinRoot u,
      ∀ g : ℚ_[r][X], e (Ideal.Quotient.mk _ (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g)) =
        AdjoinRoot.mk u g := by
  let U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
  let P : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r])) := mumfordCoordIdeal r A u v
  have hy_sq : AdjoinRoot.mk u v ^ 2 = AdjoinRoot.mk u U := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
    obtain ⟨w, hw⟩ := hudvd
    exact ⟨-w, by dsimp only [U]; linear_combination -hw⟩
  let toRaw : CoordRing ℚ_[r] r (A : ℚ_[r]) →+* AdjoinRoot u :=
    AdjoinRoot.lift (AdjoinRoot.mk u) (AdjoinRoot.mk u v) (by
      rw [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hy_sq, sub_self])
  have htoRaw_of (g : ℚ_[r][X]) : toRaw (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g) = AdjoinRoot.mk u g :=
    AdjoinRoot.lift_of _
  have htoRaw_y : toRaw (CoordRing.y ℚ_[r] r (A : ℚ_[r])) = AdjoinRoot.mk u v :=
    AdjoinRoot.lift_root _
  let toRawₐ : CoordRing ℚ_[r] r (A : ℚ_[r]) →ₐ[ℚ_[r]] AdjoinRoot u :=
    { toRaw with
      commutes' := fun c => by
        change toRaw (AdjoinRoot.of _ (C c)) = AdjoinRoot.of u c
        rw [htoRaw_of, AdjoinRoot.mk_C] }
  let toFun : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ P) →ₐ[ℚ_[r]] AdjoinRoot u :=
    Ideal.Quotient.liftₐ P toRawₐ (fun z hz => by
      have hker : P ≤ RingHom.ker toRaw := by
        dsimp only [P, mumfordCoordIdeal]
        rw [Ideal.span_le]
        rintro w (rfl | rfl)
        · rw [SetLike.mem_coe, RingHom.mem_ker, htoRaw_of, AdjoinRoot.mk_self]
        · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, htoRaw_y, htoRaw_of, sub_self]
      exact hker hz)
  let mkP := Ideal.Quotient.mkₐ ℚ_[r] P
  have haev : ∀ g : ℚ_[r][X], aeval (mkP (CoordRing.x ℚ_[r] r (A : ℚ_[r]))) g =
      mkP (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g) := fun g => by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow,
        map_mul, map_pow]
      rfl
  have hbase_u : aeval (mkP (CoordRing.x ℚ_[r] r (A : ℚ_[r]))) u = 0 := by
    rw [haev]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  let invFun : AdjoinRoot u →ₐ[ℚ_[r]] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ P) :=
    AdjoinRoot.liftAlgHom u (Algebra.ofId ℚ_[r] _) (mkP (CoordRing.x ℚ_[r] r (A : ℚ_[r]))) hbase_u
  have hinv_mk : ∀ g : ℚ_[r][X], invFun (AdjoinRoot.mk u g) =
      mkP (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g) := fun g => by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
      have hroot : invFun (AdjoinRoot.root u) = mkP (CoordRing.x ℚ_[r] r (A : ℚ_[r])) :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      have hc_eq : invFun (AdjoinRoot.of u c) = mkP (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (C c)) :=
        invFun.commutes c
      rw [hroot, hc_eq]
  refine ⟨AlgEquiv.ofAlgHom toFun invFun ?_ ?_, fun g => htoRaw_of g⟩
  · apply AdjoinRoot.algHom_ext
    change toFun (invFun (AdjoinRoot.root u)) = AdjoinRoot.root u
    rw [← AdjoinRoot.mk_X, hinv_mk]
    change toRaw (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) X) = AdjoinRoot.mk u X
    exact htoRaw_of X
  · have hy_eq : invFun (AdjoinRoot.mk u v) = mkP (CoordRing.y ℚ_[r] r (A : ℚ_[r])) := by
      rw [hinv_mk]
      have hmem : CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v ∈ P :=
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have h0 : mkP (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [map_sub] at h0
      exact (sub_eq_zero.mp h0).symm
    apply AlgHom.ext; intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f₁, f₂, rfl⟩ := exists_rep w
    change invFun (toRaw (AdjoinRoot.of _ f₁ + AdjoinRoot.of _ f₂ * CoordRing.y ℚ_[r] r (A : ℚ_[r]))) =
      mkP (AdjoinRoot.of _ f₁ + AdjoinRoot.of _ f₂ * CoordRing.y ℚ_[r] r (A : ℚ_[r]))
    rw [map_add, map_mul, htoRaw_of, htoRaw_of, htoRaw_y, map_add, map_mul, hinv_mk, hinv_mk,
      hy_eq, map_add, map_mul]

/-- Trace additivity on the product of two coprime ideals `I₁ ⊔ I₂ = ⊤` of a `ℚ_[r]`-algebra `R`,
when `R ⧸ (I₁ * I₂)` is finite-dimensional over `ℚ_[r]`. -/
theorem trace_quot_mul_of_coprime {R : Type*} [CommRing R] [Algebra ℚ_[r] R]
    (I₁ I₂ : Ideal R) (hcop : I₁ ⊔ I₂ = ⊤)
    [Module.Finite ℚ_[r] (R ⧸ (I₁ * I₂))]
    (z : R ⧸ (I₁ * I₂)) :
    Algebra.trace ℚ_[r] (R ⧸ (I₁ * I₂)) z =
      Algebra.trace ℚ_[r] (R ⧸ I₁) (Ideal.Quotient.factorₐ ℚ_[r] Ideal.mul_le_left z) +
      Algebra.trace ℚ_[r] (R ⧸ I₂) (Ideal.Quotient.factorₐ ℚ_[r] Ideal.mul_le_right z) := by
  let π₁ : R ⧸ (I₁ * I₂) →ₐ[ℚ_[r]] R ⧸ I₁ := Ideal.Quotient.factorₐ ℚ_[r] Ideal.mul_le_left
  let π₂ : R ⧸ (I₁ * I₂) →ₐ[ℚ_[r]] R ⧸ I₂ := Ideal.Quotient.factorₐ ℚ_[r] Ideal.mul_le_right
  have hπ₁_surj : Function.Surjective π₁.toLinearMap := fun q => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hπ₂_surj : Function.Surjective π₂.toLinearMap := fun q => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  haveI : Module.Finite ℚ_[r] (R ⧸ I₁) := Module.Finite.of_surjective π₁.toLinearMap hπ₁_surj
  haveI : Module.Finite ℚ_[r] (R ⧸ I₂) := Module.Finite.of_surjective π₂.toLinearMap hπ₂_surj
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hcop.symm ▸ Submodule.mem_top : (1 : R) ∈ I₁ ⊔ I₂)
  let ι₀ : R →ₗ[ℚ_[r]] (R ⧸ (I₁ * I₂)) :=
    { toFun := fun x => Ideal.Quotient.mk (I₁ * I₂) (x * b)
      map_add' := fun x y => by rw [add_mul, map_add]
      map_smul' := fun c x => by
        change Ideal.Quotient.mk (I₁ * I₂) ((c • x) * b) = c • Ideal.Quotient.mk (I₁ * I₂) (x * b)
        rw [Algebra.smul_def c x, Algebra.smul_def c (Ideal.Quotient.mk (I₁ * I₂) (x * b)),
          IsScalarTower.algebraMap_apply ℚ_[r] R (R ⧸ (I₁ * I₂)),
          Ideal.Quotient.algebraMap_eq, ← map_mul, mul_assoc] }
  have hker : I₁.restrictScalars ℚ_[r] ≤ LinearMap.ker ι₀ := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hx hb)
  let ι : (R ⧸ I₁) →ₗ[ℚ_[r]] (R ⧸ (I₁ * I₂)) := Submodule.liftQ (I₁.restrictScalars ℚ_[r]) ι₀ hker
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (I₁ * I₂) (x * b) = 0 at hq
    have hxb : x * b ∈ I₁ := Ideal.mul_le_left (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    have hx : x ∈ I₁ := by
      have h1 : x = x * a + x * b := by rw [← mul_add, hab, mul_one]
      rw [h1]; exact I₁.add_mem (I₁.mul_mem_left x ha) hxb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hex : Function.Exact ι π₂.toLinearMap := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    constructor
    · intro h0
      have hx₂ : x ∈ I₂ := Ideal.Quotient.eq_zero_iff_mem.mp h0
      refine ⟨Ideal.Quotient.mk I₁ x, ?_⟩
      change Ideal.Quotient.mk (I₁ * I₂) (x * b) = Ideal.Quotient.mk (I₁ * I₂) x
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have hsub : x * b - x = -(a * x) := by linear_combination x * hab
      rw [hsub]
      exact (I₁ * I₂).neg_mem (Ideal.mul_mem_mul ha hx₂)
    · rintro ⟨q', hq'⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q'
      rw [← hq']
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (I₂.mul_mem_left y hb)
  have hN_comm : Algebra.lmul ℚ_[r] _ z ∘ₗ ι = ι ∘ₗ Algebra.lmul ℚ_[r] _ (π₁ z) :=
    LinearMap.ext fun q => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective z
      rw [← hz₀]
      change Ideal.Quotient.mk (I₁ * I₂) z₀ * Ideal.Quotient.mk (I₁ * I₂) (x * b) =
        Ideal.Quotient.mk (I₁ * I₂) (z₀ * x * b)
      rw [← map_mul, mul_assoc]
  have hQ_comm : π₂.toLinearMap ∘ₗ Algebra.lmul ℚ_[r] _ z =
      Algebra.lmul ℚ_[r] _ (π₂ z) ∘ₗ π₂.toLinearMap :=
    LinearMap.ext fun q => map_mul π₂ z q
  exact trace_eq_add_of_exact hι_inj hπ₂_surj hex hN_comm hQ_comm

/-- **Master Cusp-to-Tube Evaluation Theorem:**
For any irreducible cusp-supported Mumford ideal `P = (u(x), y - v(x))` with `u₀ ∈ ℤ_[r][X]` monic,
`u₀ mod r = (X + A)^{2e}` (`1 ≤ e < r`), `u ∣ X^r + A - v^2`, and an integral moving relation
`pZ^2 - qZ^2 (X^r + A) = u₀ * h₀` (`h₀` monic, `IsUnit (h₀(-A))`, `u ∣ p + q * v`), the
logarithm `D.L` on `P` matches `polyTrace u S_M` to arbitrary `r`-adic precision `r^B` for
all `M ≥ (B + 2) * r`! -/
theorem eval_DL_cusp_mumford (h7 : 7 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] [IsSmooth (Kl r) r (A : Kl r)]
    (D : LogData r A) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    (u₀ : ℤ_[r][X]) (hu₀_m : u₀.Monic)
    (hu_irr : Irreducible (u₀.map PadicInt.Coe.ringHom))
    (e : ℕ) (he1 : 1 ≤ e) (he_lt : e < r)
    (hu₀_mod : u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (2 * e))
    (v : ℚ_[r][X])
    (hudvd : u₀.map PadicInt.Coe.ringHom ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2)
    (pZ qZ h₀ : ℤ_[r][X]) (hh₀_m : h₀.Monic) (hh₀_u : IsUnit (h₀.eval (-(A : ℤ_[r]))))
    (hnormZ : pZ ^ 2 - qZ ^ 2 * (X ^ r + C (A : ℤ_[r])) = u₀ * h₀)
    (hpq_u : u₀.map PadicInt.Coe.ringHom ∣
      pZ.map PadicInt.Coe.ringHom + qZ.map PadicInt.Coe.ringHom * v)
    (inv_v : ℚ_[r][X])
    (hinv_v : u₀.map PadicInt.Coe.ringHom ∣ v * inv_v - 1)
    (B M : ℕ) (hM : (B + 2) * r ≤ M) :
    ∃ err : ℤ_[r], (r : ℤ_[r]) ^ B ∣ err ∧
      (D.L (Compl.of r _ (bcQ r A (coordCls r A
        (mumfordCoordIdeal r A (u₀.map PadicInt.Coe.ringHom) v)))) m : ℚ_[r]) =
        polyTrace (u₀.map PadicInt.Coe.ringHom)
          (∑ k ∈ range M, C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * inv_v ^ (2 * k + 1)) +
        (err : ℚ_[r]) := by
  set u : ℚ_[r][X] := u₀.map PadicInt.Coe.ringHom
  set h : ℚ_[r][X] := h₀.map PadicInt.Coe.ringHom
  set p : ℚ_[r][X] := pZ.map PadicInt.Coe.ringHom
  set q : ℚ_[r][X] := qZ.map PadicInt.Coe.ringHom
  set U : ℚ_[r][X] := X ^ r + C (A : ℚ_[r])
  set UZ : ℤ_[r][X] := X ^ r + C (A : ℤ_[r])
  have hu_m : u.Monic := hu₀_m.map PadicInt.Coe.ringHom
  have hh_m : h.Monic := hh₀_m.map PadicInt.Coe.ringHom
  have hU_m : U.Monic := monic_X_pow_add_C (A : ℚ_[r]) hr.out.ne_zero
  have hu₀_prim : u₀.map PadicInt.toZMod ≠ 0 := by
    rw [hu₀_mod]; exact pow_ne_zero _ (monic_X_add_C (A : ZMod r)).ne_zero
  have hu₀_ev_r : (r : ℤ_[r]) ∣ u₀.eval (-(A : ℤ_[r])) := by
    rw [padic_dvd_iff_toZMod]
    have h1 : (u₀.map PadicInt.toZMod).eval (-(A : ZMod r)) = PadicInt.toZMod (u₀.eval (-(A : ℤ_[r]))) := by
      rw [eval_map, show -(A : ZMod r) = PadicInt.toZMod (-(A : ℤ_[r])) by rw [map_neg, map_intCast],
        eval₂_at_apply]
    rw [← h1, hu₀_mod, eval_pow, eval_add, eval_X, eval_C, neg_add_cancel, zero_pow (by omega)]
  have hu_deg : u.natDegree = 2 * e := by
    have h1 : u₀.natDegree = (u₀.map PadicInt.toZMod).natDegree :=
      (hu₀_m.natDegree_map PadicInt.toZMod).symm
    have h2 : u.natDegree = u₀.natDegree := hu₀_m.natDegree_map PadicInt.Coe.ringHom
    rw [h2, h1, hu₀_mod, (monic_X_add_C (A : ZMod r)).natDegree_pow, natDegree_X_add_C, mul_one]
  -- `IsCoprime u h`: if `u ∣ h` then by Gauss `u₀ ∣ h₀`, contradicting `IsUnit (h₀(-A))`!
  have hcop_uh : IsCoprime u h := by
    refine hu_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    obtain ⟨w, hw⟩ := hdvd
    obtain ⟨wZ, -, hh₀_eq⟩ := gauss_dvd_padicInt r hu₀_prim hw
    have hr_h : (r : ℤ_[r]) ∣ h₀.eval (-(A : ℤ_[r])) := by
      rw [hh₀_eq, eval_mul]; exact dvd_mul_of_dvd_left hu₀_ev_r _
    exact (padic_isUnit_iff_toZMod _).mp hh₀_u ((padic_dvd_iff_toZMod _).mp hr_h)
  -- `IsCoprime u U`: both irreducible, `deg u = 2e` (even) ≠ `r = deg U` (odd)!
  have hU_irr : Irreducible U := irreducible_U_padic r A hA0 hq
  have hcop_uU : IsCoprime u U := by
    refine hu_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    obtain ⟨w, hw⟩ := hdvd
    have hw_u : IsUnit w := (hU_irr.isUnit_or_isUnit hw).resolve_left hu_irr.not_isUnit
    have hw_deg : w.natDegree = 0 := natDegree_eq_zero_of_isUnit hw_u
    have hdeg := congrArg natDegree hw
    rw [natDegree_X_pow_add_C, natDegree_mul hu_m.ne_zero hw_u.ne_zero, hu_deg, hw_deg, add_zero] at hdeg
    obtain ⟨t, ht⟩ := (Fact.out : Odd r)
    omega
  have hmap_UZ : UZ.map PadicInt.Coe.ringHom = U := by
    simp [UZ, U, Polynomial.map_add, Polynomial.map_pow]
  have hnormK : p ^ 2 - q ^ 2 * U = u * h := by
    have h1 := congrArg (Polynomial.map PadicInt.Coe.ringHom) hnormZ
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_mul, hmap_UZ] at h1
    exact h1
  -- `pZ ≠ 0` and `qZ ≠ 0`:
  have hqZ_ne : qZ ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by simp [q, h0]
    rw [hq0, zero_pow two_ne_zero, zero_mul, sub_zero] at hnormK
    have hu_p : u ∣ p := hu_irr.prime.dvd_of_dvd_pow ⟨h, hnormK⟩
    obtain ⟨w, hw⟩ := hu_p
    have hu_h : u ∣ h := ⟨w ^ 2, mul_left_cancel₀ hu_m.ne_zero (by rw [hw] at hnormK; linear_combination -hnormK)⟩
    exact (hu_irr.coprime_iff_not_dvd.mp hcop_uh) hu_h
  have hpZ_ne : pZ ≠ 0 := by
    intro h0
    have hp0 : p = 0 := by simp [p, h0]
    rw [hp0, zero_pow two_ne_zero, zero_sub] at hnormK
    have hu_q2U : u ∣ q ^ 2 * U := ⟨-h, by linear_combination -hnormK⟩
    have hu_q2 : u ∣ q ^ 2 := hcop_uU.dvd_of_dvd_mul_right hu_q2U
    have hu_q : u ∣ q := hu_irr.prime.dvd_of_dvd_pow hu_q2
    obtain ⟨w, hw⟩ := hu_q
    have hu_h : u ∣ h := ⟨-(w ^ 2 * U), mul_left_cancel₀ hu_m.ne_zero (by rw [hw] at hnormK; linear_combination -hnormK)⟩
    exact (hu_irr.coprime_iff_not_dvd.mp hcop_uh) hu_h
  -- Factor out primitive gcd `dZ` of `(pZ, qZ)` in `ℤ_[r][X]`!
  obtain ⟨dZ, p₁Z, q₁Z, hpZ_fac, hqZ_fac, hdZ_prim, hcop_p₁q₁⟩ :=
    exists_prim_gcd_padicInt r (qZ := qZ) hpZ_ne
  set d : ℚ_[r][X] := dZ.map PadicInt.Coe.ringHom
  set p₁ : ℚ_[r][X] := p₁Z.map PadicInt.Coe.ringHom
  set q₁ : ℚ_[r][X] := q₁Z.map PadicInt.Coe.ringHom
  set N₁ : ℚ_[r][X] := p₁ ^ 2 - q₁ ^ 2 * U
  have hd_ne : d ≠ 0 := fun h0 => hdZ_prim (by
    have h1 : dZ = 0 := Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective (by simpa [d] using h0)
    rw [h1, Polynomial.map_zero])
  have hq₁_ne : q₁ ≠ 0 := fun h0 => hqZ_ne (by
    have h1 : q₁Z = 0 := Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective (by simpa [q₁] using h0)
    rw [hqZ_fac, h1, mul_zero])
  have hd2_N₁ : d ^ 2 * N₁ = u * h := by
    have hp_fac : p = d * p₁ := by dsimp only [p, d, p₁]; rw [hpZ_fac, Polynomial.map_mul]
    have hq_fac : q = d * q₁ := by dsimp only [q, d, q₁]; rw [hqZ_fac, Polynomial.map_mul]
    rw [← hnormK, hp_fac, hq_fac]; dsimp only [N₁]; ring
  have hcop_ud : IsCoprime u d := by
    refine hu_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    obtain ⟨w, hw⟩ := hdvd
    have hu_h : u ∣ h := ⟨w ^ 2 * N₁, mul_left_cancel₀ hu_m.ne_zero (by rw [hw] at hd2_N₁; linear_combination -hd2_N₁)⟩
    exact (hu_irr.coprime_iff_not_dvd.mp hcop_uh) hu_h
  have hd2_dvd_h : d ^ 2 ∣ h := (hcop_ud.pow_right).symm.dvd_of_dvd_mul_left ⟨N₁, hd2_N₁.symm⟩
  have hd2Z_prim : (dZ ^ 2).map PadicInt.toZMod ≠ 0 := by
    rw [Polynomial.map_pow]; exact pow_ne_zero 2 hdZ_prim
  obtain ⟨h₁K, hh_fac⟩ := hd2_dvd_h
  obtain ⟨h₁Z, hh₁K_map, hh₀_fac⟩ := gauss_dvd_padicInt r (fZ := h₀) hd2Z_prim
    (by rw [Polynomial.map_pow]; exact hh_fac)
  have hnorm₁Z : p₁Z ^ 2 - q₁Z ^ 2 * UZ = u₀ * h₁Z := by
    have h1 : dZ ^ 2 * (p₁Z ^ 2 - q₁Z ^ 2 * UZ) = dZ ^ 2 * (u₀ * h₁Z) := by
      calc dZ ^ 2 * (p₁Z ^ 2 - q₁Z ^ 2 * UZ)
          = (dZ * p₁Z) ^ 2 - (dZ * q₁Z) ^ 2 * UZ := by ring
        _ = pZ ^ 2 - qZ ^ 2 * UZ := by rw [← hpZ_fac, ← hqZ_fac]
        _ = u₀ * (dZ ^ 2 * h₁Z) := by rw [hnormZ, hh₀_fac]
        _ = dZ ^ 2 * (u₀ * h₁Z) := by ring
    have hdZ_ne : dZ ≠ 0 := fun h0 => hdZ_prim (by rw [h0, Polynomial.map_zero])
    exact mul_left_cancel₀ (pow_ne_zero 2 hdZ_ne) h1
  have hN₁_eq : N₁ = u * h₁K :=
    mul_left_cancel₀ (pow_ne_zero 2 hd_ne) (by rw [hd2_N₁, hh_fac]; ring)
  have hh₁Z_u : IsUnit (h₁Z.eval (-(A : ℤ_[r]))) := by
    rw [hh₀_fac, eval_mul] at hh₀_u; exact isUnit_of_mul_isUnit_right hh₀_u
  have hh₁Z_lc_u : IsUnit h₁Z.leadingCoeff := by
    have hlc1 : (dZ ^ 2 * h₁Z).leadingCoeff = 1 := by rw [← hh₀_fac]; exact hh₀_m.leadingCoeff
    rw [leadingCoeff_mul] at hlc1
    exact isUnit_iff_exists_inv.mpr ⟨(dZ ^ 2).leadingCoeff, by rw [mul_comm]; exact hlc1⟩
  -- Scale `h₁Z` by its unit leading coeff inverse to get monic `h₁₀`!
  set h₁₀ : ℤ_[r][X] := C (↑hh₁Z_lc_u.unit⁻¹ : ℤ_[r]) * h₁Z
  have hh₁₀_m : h₁₀.Monic := by
    rw [Polynomial.Monic.def, leadingCoeff_mul, leadingCoeff_C]
    exact IsUnit.val_inv_mul hh₁Z_lc_u
  have hh₁₀_u : IsUnit (h₁₀.eval (-(A : ℤ_[r]))) := by
    dsimp only [h₁₀]; rw [eval_mul, eval_C]
    exact (hh₁Z_lc_u.unit⁻¹.isUnit).mul hh₁Z_u
  set c₁ : ℚ_[r] := (h₁Z.leadingCoeff : ℚ_[r])
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0; exact hh₁Z_lc_u.ne_zero (PadicInt.coe_inj.mp (by simpa [c₁] using h0))
  set h₁₀K : ℚ_[r][X] := h₁₀.map PadicInt.Coe.ringHom
  have hh₁₀K_m : h₁₀K.Monic := hh₁₀_m.map PadicInt.Coe.ringHom
  have hh₁K_eq : h₁K = C c₁ * h₁₀K := by
    rw [hh₁K_map]; dsimp only [h₁₀K, h₁₀, c₁]
    rw [Polynomial.map_mul, Polynomial.map_C, PadicInt.Coe.ringHom_apply, ← mul_assoc, ← C_mul,
      ← PadicInt.coe_mul, IsUnit.mul_val_inv hh₁Z_lc_u, PadicInt.coe_one, C_1, one_mul]
  have hN₁_monic : monicPart N₁ = u * h₁₀K := by
    have hN₁_eq' : N₁ = C c₁ * (u * h₁₀K) := by rw [hN₁_eq, hh₁K_eq]; ring
    have hlc : N₁.leadingCoeff = c₁ := by
      rw [hN₁_eq', leadingCoeff_mul, leadingCoeff_C, (hu_m.mul hh₁₀K_m).leadingCoeff, mul_one]
    have hN₁_ne : N₁ ≠ 0 := by rw [hN₁_eq']; exact mul_ne_zero (C_ne_zero.mpr hc₁_ne) (hu_m.mul hh₁₀K_m).ne_zero
    apply mul_left_cancel₀ (C_ne_zero.mpr hc₁_ne)
    rw [← hlc, leadingCoeff_mul_monicPart, hlc, hN₁_eq']
  have hN₁_ne : N₁ ≠ 0 := by
    rw [hN₁_eq, hh₁K_eq]
    exact mul_ne_zero hu_m.ne_zero (mul_ne_zero (C_ne_zero.mpr hc₁_ne) hh₁₀K_m.ne_zero)
  have hcop_uh₁₀ : IsCoprime u h₁₀K := by
    refine hu_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    exact (hu_irr.coprime_iff_not_dvd.mp hcop_uh) (hdvd.trans ⟨d ^ 2 * C c₁, by rw [hh_fac, hh₁K_eq]; ring⟩)
  have hpq₁_u : u ∣ p₁ + q₁ * v := by
    have h1 : u ∣ d * (p₁ + q₁ * v) := by
      have hp_fac : p = d * p₁ := by dsimp only [p, d, p₁]; rw [hpZ_fac, Polynomial.map_mul]
      have hq_fac : q = d * q₁ := by dsimp only [q, d, q₁]; rw [hqZ_fac, Polynomial.map_mul]
      convert hpq_u using 1; rw [hp_fac, hq_fac]; ring
    exact hcop_ud.dvd_of_dvd_mul_left h1
  -- `IsCoprime p₁ U`: if `U ∣ p₁`, then `U ∣ N₁ = u * h₁K`, impossible since `U ∤ u` and `U ∤ h₁K`!
  have hcop_p₁U : IsCoprime p₁ U := by
    refine (hU_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
    have hU_N₁ : U ∣ N₁ := by
      obtain ⟨w, hw⟩ := hdvd
      exact ⟨U * w ^ 2 - q₁ ^ 2, by dsimp only [N₁]; rw [hw]; ring⟩
    rw [hN₁_eq] at hU_N₁
    rcases hU_irr.prime.dvd_or_dvd hU_N₁ with hU_u | hU_h₁
    · exact (hU_irr.coprime_iff_not_dvd.mp hcop_uU.symm) hU_u
    · have hUZ_prim : UZ.map PadicInt.toZMod ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : (ZMod r)[X] => f.coeff r) h0
        rw [coeff_map, coeff_add, coeff_X_pow, ite_eq_left rfl, coeff_C, ite_eq_right hr.out.ne_zero,
          add_zero, map_one, coeff_zero] at hc
        exact one_ne_zero hc
      obtain ⟨w, hw⟩ := hU_h₁
      obtain ⟨wZ, -, hh₁_dvdZ⟩ := gauss_dvd_padicInt r (fZ := h₁Z) hUZ_prim
        (by rw [hmap_UZ, ← hh₁K_map]; exact hw)
      have hU_ev_r : (r : ℤ_[r]) ∣ UZ.eval (-(A : ℤ_[r])) := by
        rw [padic_dvd_iff_toZMod]; simp [UZ, eval_add, eval_pow, eval_X, map_intCast,
          (Fact.out : Odd r).neg_pow, ZMod.pow_card]
      have hh₁_r : (r : ℤ_[r]) ∣ h₁Z.eval (-(A : ℤ_[r])) := by
        rw [hh₁_dvdZ, eval_mul]; exact dvd_mul_of_dvd_left hU_ev_r _
      exact (padic_isUnit_iff_toZMod _).mp hh₁Z_u ((padic_dvd_iff_toZMod _).mp hh₁_r)
  -- Build the tube ideal `J'` with `Ideal.span {Φ₁} = P * J'` and `ofK h₁₀K ∈ J'`!
  set P : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r])) := mumfordCoordIdeal r A u v
  set Φ₁ : CoordRing ℚ_[r] r (A : ℚ_[r]) :=
    AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p₁ +
      AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) q₁ * CoordRing.y ℚ_[r] r (A : ℚ_[r])
  have hΦ₁_mem : Φ₁ ∈ P := by
    obtain ⟨w, hw⟩ := hpq₁_u
    have hrew : Φ₁ = AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u * AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) w +
        AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) q₁ *
          (CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v) := by
      dsimp only [Φ₁]
      rw [← map_mul (AdjoinRoot.of _), ← hw, map_add (AdjoinRoot.of _), map_mul (AdjoinRoot.of _)]
      ring
    rw [hrew]
    exact P.add_mem (P.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _)))
      (P.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hΦ₁_conj : Φ₁ * conj Φ₁ = AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (C c₁ * u * h₁₀K) := by
    have h1 := rep_mul_conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) p₁ q₁
    have h2 : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p₁ -
        AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) q₁ * AdjoinRoot.root _ = conj Φ₁ :=
      (conj_rep (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r])) p₁ q₁).symm
    rw [← h2, h1]
    congr 1; change N₁ = _; rw [hN₁_eq, hh₁K_eq]; ring
  have hΦ₁_ne : Φ₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hΦ₁_conj
    have hne : C c₁ * u * h₁₀K ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc₁_ne) hu_m.ne_zero) hh₁₀K_m.ne_zero
    exact hne (GenFermat.OddHyperelliptic.of_injective (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))
      (hΦ₁_conj.symm.trans (map_zero _).symm))
  obtain ⟨J', hJ'_eq⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hΦ₁_mem)
  have hJ'_ne : J' ≠ ⊥ := by
    intro hbot; rw [hbot, Submodule.mul_bot, Ideal.span_singleton_eq_bot] at hJ'_eq; exact hΦ₁_ne hJ'_eq
  have hh₁₀_mem_J' : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) h₁₀K ∈ J' := by
    set σ := (conj (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))).toRingHom
    have hconj_eq : Ideal.span {conj Φ₁} = Ideal.map σ P * Ideal.map σ J' := by
      have hm := congrArg (Ideal.map σ) hJ'_eq
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul] at hm; exact hm
    obtain ⟨q_u, hq_u⟩ := hudvd
    have hP_mul_conj : P * Ideal.map σ P = Ideal.span {AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u} := by
      rw [LogCM3.mumfordCoordIdeal_map_conj]
      exact mumfordCoordIdeal_mul_conj r A (u := q_u) (h := u) (v := v) (by rw [hq_u, mul_comm])
    have hfour : ∀ {x₁ x₂ : CoordRing ℚ_[r] r (A : ℚ_[r])},
        x₁ ∈ P * J' → x₂ ∈ Ideal.map σ P * Ideal.map σ J' →
        ∃ m₀ ∈ J', x₁ * x₂ = AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u * m₀ := by
      intro x₁ x₂ hx₁ hx₂
      refine Submodule.mul_induction_on hx₁ ?_ ?_
      · intro p₁' hp₁' j₁' hj₁'
        refine Submodule.mul_induction_on hx₂ ?_ ?_
        · intro p₂' hp₂' j₂' _
          obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton.mp (hP_mul_conj ▸ Ideal.mul_mem_mul hp₁' hp₂')
          exact ⟨r₀ * (j₁' * j₂'), J'.mul_mem_left r₀ (J'.mul_mem_right j₂' hj₁'), by
            calc (p₁' * j₁') * (p₂' * j₂') = (p₁' * p₂') * (j₁' * j₂') := mul_mul_mul_comm _ _ _ _
              _ = (AdjoinRoot.of _ u * r₀) * (j₁' * j₂') := by rw [hr₀]
              _ = AdjoinRoot.of _ u * (r₀ * (j₁' * j₂')) := mul_assoc _ _ _⟩
        · rintro y₁ y₂ ⟨m₁, hm₁, he₁⟩ ⟨m₂, hm₂, he₂⟩
          exact ⟨m₁ + m₂, J'.add_mem hm₁ hm₂, by rw [mul_add, he₁, he₂, mul_add]⟩
      · rintro y₁ y₂ ⟨m₁, hm₁, he₁⟩ ⟨m₂, hm₂, he₂⟩
        exact ⟨m₁ + m₂, J'.add_mem hm₁ hm₂, by rw [add_mul, he₁, he₂, mul_add]⟩
    have hΦ₁_in : Φ₁ ∈ P * J' := hJ'_eq ▸ Ideal.mem_span_singleton_self Φ₁
    have hcΦ₁_in : conj Φ₁ * AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (C c₁⁻¹) ∈ Ideal.map σ P * Ideal.map σ J' :=
      (Ideal.map σ P * Ideal.map σ J').mul_mem_right _ (hconj_eq ▸ Ideal.mem_span_singleton_self (conj Φ₁))
    obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := hfour hΦ₁_in hcΦ₁_in
    have hlhs : Φ₁ * (conj Φ₁ * AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (C c₁⁻¹)) =
        AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u * AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) h₁₀K := by
      have hpoly : C c₁ * u * h₁₀K * C c₁⁻¹ = u * h₁₀K := by
        have hc1 : C c₁ * C c₁⁻¹ = (1 : ℚ_[r][X]) := by rw [← C_mul, mul_inv_cancel₀ hc₁_ne, C_1]
        calc C c₁ * u * h₁₀K * C c₁⁻¹ = (C c₁ * C c₁⁻¹) * (u * h₁₀K) := by ring
          _ = u * h₁₀K := by rw [hc1, one_mul]
      rw [← mul_assoc, hΦ₁_conj, ← map_mul (AdjoinRoot.of _), hpoly, map_mul (AdjoinRoot.of _)]
    have hu_ne_K : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u ≠ 0 :=
      fun h0 => hu_m.ne_zero (GenFermat.OddHyperelliptic.of_injective (K := ℚ_[r]) (ℓ := r) (A := (A : ℚ_[r]))
        (h0.trans (map_zero _).symm))
    exact (mul_left_cancel₀ hu_ne_K (hlhs.symm.trans hm₀_eq)) ▸ hm₀_mem
  have hJ'_tube : HasTubeSupport r A J' := ⟨hJ'_ne, h₁₀, hh₁₀_m, hh₁₀_u, hh₁₀_mem_J'⟩
  -- Pull back `J'` to tube ideal `I_tube` in `OInt r A` and relate `D.L` on `P` to `-tubeTrS I_tube`!
  set I_tube := J'.comap (iotaO r A)
  have hI_tube : IsTubeIdeal r A I_tube := isTubeIdeal_comap_of_hasTubeSupport r A hJ'_tube
  haveI : Module.Free ℤ_[r] (OInt r A ⧸ I_tube) := hI_tube.1
  haveI : Module.Finite ℤ_[r] (OInt r A ⧸ I_tube) := hI_tube.2.1
  have hmap_Itube : Ideal.map (iotaO r A) I_tube = J' := map_comap_iotaO r A J'
  have hP_ne : P ≠ ⊥ := mumfordCoordIdeal_ne_bot r A u v
  have hcls_P : coordCls r A P = -tubeCls r A I_tube := by
    have h0 : coordCls r A P + coordCls r A J' = 0 := by
      rw [← coordCls_mul r A hP_ne hJ'_ne, ← hJ'_eq, coordCls_span_singleton]
    rw [tubeCls_comap]
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨H, hH_tube, hH_DL⟩ := exists_H_tube_eq_DL r h7 A hA0 hq D
  have hDL_eq : D.L (Compl.of r _ (bcQ r A (coordCls r A P))) m = -tubeTrS r A hm I_tube hI_tube := by
    rw [hH_DL _ m hm, hcls_P, map_neg, Pi.neg_apply, hH_tube I_tube hI_tube m hm]
  -- Coprimality `P ⊔ J' = ⊤`:
  have hcop_PJ' : P ⊔ J' = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨a, b, hab⟩ := hcop_uh₁₀
    have h1 : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (a * u) ∈ P :=
      by rw [map_mul]; exact P.mul_mem_left _ (Ideal.subset_span (Set.mem_insert _ _))
    have h2 : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (b * h₁₀K) ∈ J' :=
      by rw [map_mul]; exact J'.mul_mem_left _ hh₁₀_mem_J'
    have hsum : (1 : CoordRing ℚ_[r] r (A : ℚ_[r])) ∈ P ⊔ J' := by
      have heq : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (a * u) +
          AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (b * h₁₀K) = 1 := by
        rw [← map_add, hab, map_one]
      rw [← heq]; exact Submodule.add_mem_sup h1 h2
    exact mul_one x ▸ Ideal.mul_mem_left (P ⊔ J') x hsum
  -- Build `inv_p₁N, inv_UN` modulo `N₁` and the element `z_M` in `CoordRing ⧸ (P * J')`!
  have hcop_p₁N₁ : IsCoprime p₁ N₁ := by
    have h1 : IsCoprime p₁ (q₁ ^ 2 * U) := (hcop_p₁q₁.pow_right).mul_right hcop_p₁U
    obtain ⟨a, b, hab⟩ := h1
    exact ⟨a + b * p₁, -b, by dsimp only [N₁]; linear_combination hab⟩
  have hcop_UN₁ : IsCoprime U N₁ := by
    have h1 : IsCoprime U (p₁ ^ 2) := (hcop_p₁U.symm).pow_right
    obtain ⟨a, b, hab⟩ := h1
    exact ⟨a + b * q₁ ^ 2, b, by dsimp only [N₁]; linear_combination hab⟩
  obtain ⟨inv_pN, bp, hbez_p⟩ := hcop_p₁N₁
  obtain ⟨inv_UN, bU, hbez_U⟩ := hcop_UN₁
  have hinv_pN : N₁ ∣ p₁ * inv_pN - 1 := ⟨-bp, by linear_combination hbez_p⟩
  have hinv_UN : N₁ ∣ U * inv_UN - 1 := ⟨-bU, by linear_combination hbez_U⟩
  set S_M : ℚ_[r][X] := ∑ k ∈ range M,
    C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * (-q₁ * inv_pN) * inv_UN ^ k
  set S_u : ℚ_[r][X] := ∑ k ∈ range M,
    C (cCoeffQ r m k * (A : ℚ_[r]) ^ k) * X ^ m * inv_v ^ (2 * k + 1)
  -- `eΦ : CoordRing / (Φ₁) ≃ₐ[ℚ_[r]] AdjoinRoot (monicPart N₁)` and `eP : CoordRing / P ≃ₐ[ℚ_[r]] AdjoinRoot u`:
  obtain ⟨eΦ, heΦ_of⟩ := exists_coordRingQuotSpanEquiv r A hcop_p₁q₁ hq₁_ne
  obtain ⟨eP, heP_of⟩ := exists_coordRingQuotMumfordEquiv r A hudvd
  let eEq : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ (P * J')) ≃ₐ[ℚ_[r]]
      (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.span {Φ₁}) :=
    Ideal.quotientEquivAlgOfEq ℚ_[r] hJ'_eq.symm
  haveI : Module.Finite ℚ_[r] (AdjoinRoot (monicPart N₁)) :=
    (AdjoinRoot.powerBasis' (monicPart_monic hN₁_ne)).finite
  haveI : Module.Finite ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ (P * J')) :=
    Module.Finite.equiv (eEq.trans eΦ).symm.toLinearEquiv
  -- Define `z_M := Ideal.Quotient.mk (P * J') (AdjoinRoot.of _ S_M)`!
  set z_M : CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ (P * J') :=
    Ideal.Quotient.mk (P * J') (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) S_M)
  -- 1. Total trace of `z_M` = `polyTrace (monicPart N₁) S_M` ∈ `r^B ℤ_[r]` by `residue_trace_dvd_pow_r`!
  have htr_tot : Algebra.trace ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ (P * J')) z_M =
      polyTrace (monicPart N₁) S_M := by
    rw [← Algebra.trace_eq_of_algEquiv (eEq.trans eΦ) z_M]
    have hmap_z : (eEq.trans eΦ) z_M = AdjoinRoot.mk (monicPart N₁) S_M := by
      change eΦ (Ideal.Quotient.mk (Ideal.span {Φ₁}) (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) S_M)) = _
      exact heΦ_of S_M
    rw [hmap_z, trace_adjoinRoot_eq_polyTrace (monicPart_monic hN₁_ne) S_M]
  obtain ⟨w_res, hw_res_Q, hw_res_dvd⟩ :=
    residue_trace_dvd_pow_r r h7 A hA0 hq hm p₁Z q₁Z u₀ h₁Z e he_lt hnorm₁Z hu₀_mod hh₁Z_u
      hcop_p₁U hcop_p₁q₁ B M hM hinv_pN hinv_UN
  -- 2. Trace on `CoordRing / P` = `polyTrace u S_u`!
  have htr_P : Algebra.trace ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ P)
      (Ideal.Quotient.factorₐ ℚ_[r] Ideal.mul_le_left z_M) = polyTrace u S_u := by
    rw [← Algebra.trace_eq_of_algEquiv eP]
    have hmap_P : eP (Ideal.Quotient.factorₐ ℚ_[r] Ideal.mul_le_left z_M) = AdjoinRoot.mk u S_M := by
      change eP (Ideal.Quotient.mk P (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) S_M)) = _
      exact heP_of S_M
    have hSM_eq_Su : AdjoinRoot.mk u S_M = AdjoinRoot.mk u S_u := by
      have hu_dvd_N₁ : u ∣ N₁ := ⟨h₁K, hN₁_eq⟩
      have hmk_inv1 : AdjoinRoot.mk u (-q₁ * inv_pN) = AdjoinRoot.mk u inv_v := by
        have hv_inv : AdjoinRoot.mk u v * AdjoinRoot.mk u inv_v = 1 := by
          rw [← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk u), ← map_sub, AdjoinRoot.mk_eq_zero]
          exact hinv_v
        have hv_q : AdjoinRoot.mk u v * AdjoinRoot.mk u (-q₁ * inv_pN) = 1 := by
          have hp_neg_qv : AdjoinRoot.mk u p₁ = AdjoinRoot.mk u (-q₁ * v) := by
            rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
            obtain ⟨w, hw⟩ := hpq₁_u; exact ⟨w, by linear_combination hw⟩
          have hp_inv : AdjoinRoot.mk u p₁ * AdjoinRoot.mk u inv_pN = 1 := by
            rw [← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk u), ← map_sub, AdjoinRoot.mk_eq_zero]
            exact hu_dvd_N₁.trans hinv_pN
          calc AdjoinRoot.mk u v * AdjoinRoot.mk u (-q₁ * inv_pN)
              = AdjoinRoot.mk u (-q₁ * v) * AdjoinRoot.mk u inv_pN := by simp only [map_mul, map_neg]; ring
            _ = AdjoinRoot.mk u p₁ * AdjoinRoot.mk u inv_pN := by rw [← hp_neg_qv]
            _ = 1 := hp_inv
        calc AdjoinRoot.mk u (-q₁ * inv_pN)
            = (AdjoinRoot.mk u inv_v * AdjoinRoot.mk u v) * AdjoinRoot.mk u (-q₁ * inv_pN) := by
                rw [mul_comm (AdjoinRoot.mk u inv_v), hv_inv, one_mul]
          _ = AdjoinRoot.mk u inv_v * (AdjoinRoot.mk u v * AdjoinRoot.mk u (-q₁ * inv_pN)) := mul_assoc _ _ _
          _ = AdjoinRoot.mk u inv_v := by rw [hv_q, mul_one]
      have hmk_inv2 : AdjoinRoot.mk u inv_UN = AdjoinRoot.mk u inv_v ^ 2 := by
        have hU_inv : AdjoinRoot.mk u U * AdjoinRoot.mk u inv_UN = 1 := by
          rw [← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk u), ← map_sub, AdjoinRoot.mk_eq_zero]
          exact hu_dvd_N₁.trans hinv_UN
        have hU_v2 : AdjoinRoot.mk u U = AdjoinRoot.mk u v ^ 2 := by
          rw [← map_pow, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]; exact hudvd
        have hv_inv : AdjoinRoot.mk u v * AdjoinRoot.mk u inv_v = 1 := by
          rw [← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk u), ← map_sub, AdjoinRoot.mk_eq_zero]
          exact hinv_v
        calc AdjoinRoot.mk u inv_UN
            = (AdjoinRoot.mk u inv_v ^ 2 * AdjoinRoot.mk u v ^ 2) * AdjoinRoot.mk u inv_UN := by
                rw [← mul_pow, mul_comm (AdjoinRoot.mk u inv_v), hv_inv, one_pow, one_mul]
          _ = AdjoinRoot.mk u inv_v ^ 2 * (AdjoinRoot.mk u U * AdjoinRoot.mk u inv_UN) := by rw [hU_v2, mul_assoc]
          _ = AdjoinRoot.mk u inv_v ^ 2 := by rw [hU_inv, mul_one]
      dsimp only [S_M, S_u]
      rw [map_sum, map_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow, hmk_inv1, hmk_inv2, pow_succ]
      ring
    rw [hmap_P, hSM_eq_Su, trace_adjoinRoot_eq_polyTrace hu_m S_u]
  -- 3. Trace on `CoordRing / J'` = `(tubeTrSN I_tube M : ℚ_[r])`!
  have htr_J' : Algebra.trace ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ J')
      (Ideal.Quotient.factorₐ ℚ_[r] Ideal.mul_le_right z_M) =
      (tubeTrSN r A hm I_tube hI_tube M : ℚ_[r]) := by
    have hbase := trace_oInt_quot_eq_trace_coordRing_quot r A I_tube (sNOInt r A hm I_tube hI_tube M)
    let eJ : (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ Ideal.map (iotaO r A) I_tube) ≃ₐ[ℚ_[r]]
        (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ J') := Ideal.quotientEquivAlgOfEq ℚ_[r] hmap_Itube
    rw [tubeTrSN, hbase, ← Algebra.trace_eq_of_algEquiv eJ]
    congr 1
    -- Show `Ideal.Quotient.mk J' (ofK S_M) = eJ (quotIotaO I_tube (sNOInt I_tube M))`!
    have hF_dvd_N : monicPart N₁ ∣ N₁ := ⟨C N₁.leadingCoeff, by rw [mul_comm, leadingCoeff_mul_monicPart]⟩
    have hJ'_le_N₁ : ∀ g : ℚ_[r][X], N₁ ∣ g → AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) g ∈ J' := by
      intro g ⟨w, hw⟩
      have hΦ_in_J' : Φ₁ ∈ P * J' := hJ'_eq ▸ Ideal.mem_span_singleton_self Φ₁
      have hN₁_in : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) N₁ ∈ J' := by
        have h1 : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) N₁ = Φ₁ * conj Φ₁ := by
          rw [hΦ₁_conj]; congr 1; rw [hN₁_eq, hh₁K_eq]; ring
        rw [h1]
        exact J'.mul_mem_right _ (Ideal.mul_le_right hΦ_in_J')
      rw [hw, map_mul]; exact J'.mul_mem_right _ hN₁_in
    have hp_inv_J' : Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p₁) *
        Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) inv_pN) = 1 := by
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J'), ← map_sub,
        ← map_one (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r]))), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hJ'_le_N₁ _ hinv_pN
    have hU_inv_J' : Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) U) *
        Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) inv_UN) = 1 := by
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J'), ← map_sub,
        ← map_one (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r]))), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hJ'_le_N₁ _ hinv_UN
    have hΦ₁_J' : Ideal.Quotient.mk J' Φ₁ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right (hJ'_eq ▸ Ideal.mem_span_singleton_self Φ₁))
    have hy_inv_J' : Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
        Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (-q₁ * inv_pN)) = 1 := by
      have h1 : Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) p₁) +
          Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) q₁) *
            Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r])) = 0 := by
        dsimp only [Φ₁] at hΦ₁_J'; rwa [map_add, map_mul] at hΦ₁_J'
      rw [map_mul (AdjoinRoot.of _), map_neg (AdjoinRoot.of _), map_mul, map_neg]
      calc Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
            (-Ideal.Quotient.mk J' (AdjoinRoot.of _ q₁) * Ideal.Quotient.mk J' (AdjoinRoot.of _ inv_pN))
          = -(Ideal.Quotient.mk J' (AdjoinRoot.of _ q₁) * Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) *
              Ideal.Quotient.mk J' (AdjoinRoot.of _ inv_pN) := by ring
        _ = Ideal.Quotient.mk J' (AdjoinRoot.of _ p₁) * Ideal.Quotient.mk J' (AdjoinRoot.of _ inv_pN) := by
              rw [show -(Ideal.Quotient.mk J' (AdjoinRoot.of _ q₁) *
                Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) =
                Ideal.Quotient.mk J' (AdjoinRoot.of _ p₁) by linear_combination -h1]
        _ = 1 := hp_inv_J'
    have heJ_yinv : eJ (quotIotaO r A I_tube (↑(isUnit_mk_y_of_isTubeIdeal r A hI_tube).unit⁻¹)) =
        Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (-q₁ * inv_pN)) := by
      have hy_mul : Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
          eJ (quotIotaO r A I_tube (↑(isUnit_mk_y_of_isTubeIdeal r A hI_tube).unit⁻¹)) = 1 := by
        have h1 : Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r])) =
            eJ (quotIotaO r A I_tube (Ideal.Quotient.mk I_tube (OInt.y r A))) := by
          rw [quotIotaO_mk, iotaO_y]; rfl
        rw [h1, ← map_mul eJ, ← map_mul (quotIotaO r A I_tube), IsUnit.mul_val_inv, map_one, map_one]
      calc eJ (quotIotaO r A I_tube (↑(isUnit_mk_y_of_isTubeIdeal r A hI_tube).unit⁻¹))
          = (Ideal.Quotient.mk J' (AdjoinRoot.of _ (-q₁ * inv_pN)) *
              Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r]))) *
              eJ (quotIotaO r A I_tube (↑(isUnit_mk_y_of_isTubeIdeal r A hI_tube).unit⁻¹)) := by
                rw [mul_comm (Ideal.Quotient.mk J' (AdjoinRoot.of _ _)), hy_inv_J', one_mul]
        _ = Ideal.Quotient.mk J' (AdjoinRoot.of _ (-q₁ * inv_pN)) *
              (Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r])) *
                eJ (quotIotaO r A I_tube (↑(isUnit_mk_y_of_isTubeIdeal r A hI_tube).unit⁻¹))) := mul_assoc _ _ _
        _ = Ideal.Quotient.mk J' (AdjoinRoot.of _ (-q₁ * inv_pN)) := by rw [hy_mul, mul_one]
    have heJ_yinv_sq : Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (-q₁ * inv_pN)) ^ 2 =
        Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) inv_UN) := by
      have hy2 : Ideal.Quotient.mk J' (CoordRing.y ℚ_[r] r (A : ℚ_[r])) ^ 2 =
          Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) U) := by
        rw [← map_pow]
        congr 1
        have h := AdjoinRoot.eval₂_root (poly ℚ_[r] r (A : ℚ_[r]))
        rw [poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
        exact sub_eq_zero.mp h
      have hmul1 : Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) U) *
          Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (-q₁ * inv_pN)) ^ 2 = 1 := by
        rw [← hy2, ← mul_pow, hy_inv_J', one_pow]
      calc Ideal.Quotient.mk J' (AdjoinRoot.of _ (-q₁ * inv_pN)) ^ 2
          = (Ideal.Quotient.mk J' (AdjoinRoot.of _ inv_UN) * Ideal.Quotient.mk J' (AdjoinRoot.of _ U)) *
              Ideal.Quotient.mk J' (AdjoinRoot.of _ (-q₁ * inv_pN)) ^ 2 := by
                rw [mul_comm (Ideal.Quotient.mk J' (AdjoinRoot.of _ inv_UN)), hU_inv_J', one_mul]
        _ = Ideal.Quotient.mk J' (AdjoinRoot.of _ inv_UN) := by rw [mul_assoc, hmul1, mul_one]
    have heJ_x : eJ (quotIotaO r A I_tube (Ideal.Quotient.mk I_tube (OInt.x r A))) =
        Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) X) := by
      rw [quotIotaO_mk, iotaO_x]; rfl
    let φJ : ℚ_[r][X] →+* (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ J') :=
      (Ideal.Quotient.mk J').comp (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])))
    change φJ S_M = eJ (quotIotaO r A I_tube (sNOInt r A hm I_tube hI_tube M))
    dsimp only [S_M, sNOInt]
    rw [map_sum, map_sum, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [quotIotaO_smul, map_smul, Algebra.smul_def, coe_cCoeffZ,
      map_mul (quotIotaO r A I_tube), map_mul (quotIotaO r A I_tube),
      map_mul eJ, map_mul eJ,
      map_pow (quotIotaO r A I_tube), map_pow (quotIotaO r A I_tube), map_pow (quotIotaO r A I_tube),
      map_pow eJ, map_pow eJ, map_pow eJ,
      map_intCast (quotIotaO r A I_tube), map_intCast eJ,
      heJ_x, heJ_yinv,
      pow_succ (Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (-q₁ * inv_pN))) (2 * k),
      pow_mul (Ideal.Quotient.mk J' (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (-q₁ * inv_pN))) 2 k,
      heJ_yinv_sq]
    have hC_eq : φJ (C (cCoeffQ r m k * (A : ℚ_[r]) ^ k)) =
        algebraMap ℚ_[r] (CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ J') (cCoeffQ r m k) *
          (A : CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ J') ^ k := by
      rw [C_mul, C_pow, map_mul φJ, map_pow φJ]
      have hA_eq : φJ (C (A : ℚ_[r])) = (A : CoordRing ℚ_[r] r (A : ℚ_[r]) ⧸ J') := by
        change algebraMap ℚ_[r] _ (A : ℚ_[r]) = _; rw [map_intCast]
      rw [hA_eq]; rfl
    rw [map_mul φJ, map_mul φJ, map_mul φJ, map_pow φJ, map_pow φJ, hC_eq]
    dsimp only [φJ, RingHom.comp_apply]
    ring
  -- 4. Combine `htr_tot = htr_P + htr_J'` with `tubeTrS_spec`!
  have htr_split := trace_quot_mul_of_coprime r P J' hcop_PJ' z_M
  rw [htr_tot, htr_P, htr_J', ← hw_res_Q] at htr_split
  have hBM : B ≤ M := by have := hr.out.pos; nlinarith
  have hdiff_dvd : (r : ℤ_[r]) ^ B ∣ tubeTrSN r A hm I_tube hI_tube M - tubeTrS r A hm I_tube hI_tube :=
    (pow_dvd_pow (r : ℤ_[r]) hBM).trans (tubeTrS_spec r A hm I_tube hI_tube M)
  refine ⟨(tubeTrSN r A hm I_tube hI_tube M - tubeTrS r A hm I_tube hI_tube) - w_res,
    dvd_sub hdiff_dvd hw_res_dvd, ?_⟩
  rw [hDL_eq, PadicInt.coe_neg, PadicInt.coe_sub, PadicInt.coe_sub]
  linear_combination htr_split

end K4F

/-! ### Section 4C (`K4G`): Galois orbit identification and moving for `δ = -1` and `δ = +1` -/

section K4G

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- Helper: applying a finite sum of `Finsupp`s at an index. -/
theorem finsupp_sum_apply {α β R : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → (β →₀ R)) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- `modR` on `algebraMap ℤ_[r] (OR r) c`. -/
theorem modR_algebraMap (h3 : 3 ≤ r) (c : ℤ_[r]) :
    modR r h3 (algebraMap ℤ_[r] (OR r) c) =
      algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod c) :=
  modR_of r h3 c

/-- `embOR` on `algebraMap ℤ_[r] (OR r) c`. -/
theorem embOR_algebraMap (c : ℤ_[r]) :
    embOR r (algebraMap ℤ_[r] (OR r) c) = algebraMap ℚ_[r] (Kl r) (c : ℚ_[r]) :=
  embOR_of r c

/-- Commutation of `aeval` with `embOR r` and `Polynomial.map PadicInt.Coe.ringHom`. -/
theorem aeval_embOR_map (αO : OR r) (g : ℤ_[r][X]) :
    aeval (embOR r αO) (g.map PadicInt.Coe.ringHom) = embOR r (aeval αO g) := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ => simp only [Polynomial.map_add, map_add, ih₁, ih₂]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X,
      map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow,
      embOR_algebraMap, PadicInt.Coe.ringHom_apply]

/-- Cayley-Hamilton for `Algebra.lmul R A x`: `aeval x (Algebra.lmul R A x).charpoly = 0`. -/
theorem aeval_self_charpoly_lmul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Free R A] [Module.Finite R A] (x : A) :
    aeval x (Algebra.lmul R A x).charpoly = 0 := by
  have hch := LinearMap.aeval_self_charpoly (Algebra.lmul R A x)
  have h1 : Algebra.lmul R A (aeval x (Algebra.lmul R A x).charpoly) =
      aeval (Algebra.lmul R A x) (Algebra.lmul R A x).charpoly :=
    (Polynomial.aeval_algHom_apply (Algebra.lmul R A) x _).symm
  rw [hch] at h1
  have h2 := LinearMap.congr_fun h1 (1 : A)
  simpa using h2

/-- Base-change of `JmapEq` on a Mumford ideal `(u(x), y - v(x))`. -/
theorem JmapEq_span_pair {K K' : Type} [Field K] [Field K'] (f : K →+* K') (a : K) (a' : K')
    (h : f a = a') [IsSmooth K r a] [IsSmooth K' r a']
    (u v : K[X])
    (hI : Ideal.span ({AdjoinRoot.of (poly K r a) u,
        CoordRing.y K r a - AdjoinRoot.of (poly K r a) v} : Set (CoordRing K r a)) ≠ ⊥)
    (hI' : Ideal.span ({AdjoinRoot.of (poly K' r a') (u.map f),
        CoordRing.y K' r a' - AdjoinRoot.of (poly K' r a') (v.map f)} : Set (CoordRing K' r a')) ≠ ⊥) :
    JmapEq (ℓ := r) f a a' h
      (Additive.ofMul (ClassGroup.mk0 ⟨Ideal.span {AdjoinRoot.of (poly K r a) u,
        CoordRing.y K r a - AdjoinRoot.of (poly K r a) v}, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩)) =
    Additive.ofMul (ClassGroup.mk0 ⟨Ideal.span {AdjoinRoot.of (poly K' r a') (u.map f),
        CoordRing.y K' r a' - AdjoinRoot.of (poly K' r a') (v.map f)}, mem_nonZeroDivisors_iff_ne_zero.mpr hI'⟩) := by
  subst h
  show Additive.ofMul (ClassGroup.map (CoordRing.map f) (CoordRing.map_injective f) (ClassGroup.mk0 _)) = _
  rw [ClassGroup.map_mk0]
  congr 2
  refine Subtype.ext ?_
  change Ideal.map (CoordRing.map f)
      (Ideal.span ({AdjoinRoot.of (poly K r a) u,
        CoordRing.y K r a - AdjoinRoot.of (poly K r a) v} : Set (CoordRing K r a))) =
    Ideal.span ({AdjoinRoot.of (poly K' r (f a)) (u.map f),
        CoordRing.y K' r (f a) - AdjoinRoot.of (poly K' r (f a)) (v.map f)} : Set (CoordRing K' r (f a)))
  rw [Ideal.map_span, Set.image_pair, CoordRing.map_of, map_sub, CoordRing.y, CoordRing.y,
    CoordRing.map_root, CoordRing.map_of]

/-- Generic class-group sum of `Additive.ofMul (ClassGroup.mk0 ⟨I a, _⟩)` over a `Finset`. -/
theorem sum_ofMul_mk0 {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (I : ι → Ideal R) (hI : ∀ a, I a ≠ ⊥) :
    ∑ a ∈ s, Additive.ofMul (ClassGroup.mk0 ⟨I a, mem_nonZeroDivisors_iff_ne_zero.mpr (hI a)⟩) =
      Additive.ofMul (ClassGroup.mk0
        ⟨∏ a ∈ s, I a, mem_nonZeroDivisors_iff_ne_zero.mpr
          (Finset.prod_ne_zero_iff.mpr fun a _ => hI a)⟩) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    have htop : ClassGroup.mk0 ⟨(1 : Ideal R), mem_nonZeroDivisors_iff_ne_zero.mpr one_ne_zero⟩ = 1 :=
      (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨1, by simp⟩⟩
    rw [htop]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    show Additive.ofMul (ClassGroup.mk0 _) + Additive.ofMul (ClassGroup.mk0 _) = _
    rw [← ofMul_mul, ← map_mul]
    congr 2
    exact Subtype.ext (Finset.prod_insert ha).symm

/-- Two linear factors `X - C a` and `X - C b` with `a ≠ b` over a field are coprime. -/
theorem isCoprime_X_sub_C_of_ne {K : Type*} [Field K] {a b : K} (hne : a ≠ b) :
    IsCoprime (X - C a : K[X]) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * C (b - a) := by rw [map_sub]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hba, map_one]

/-- Congruence of `v` modulo `u` leaves the Mumford ideal `(u(x), y - v(x))` unchanged. -/
theorem ideal_span_pair_congr_v {K : Type} [Field K] {A : K} {u v₁ v₂ : K[X]}
    (hdvd : u ∣ v₁ - v₂) :
    Ideal.span ({AdjoinRoot.of (poly K r A) u,
      CoordRing.y K r A - AdjoinRoot.of (poly K r A) v₁} : Set (CoordRing K r A)) =
    Ideal.span ({AdjoinRoot.of (poly K r A) u,
      CoordRing.y K r A - AdjoinRoot.of (poly K r A) v₂} : Set (CoordRing K r A)) := by
  obtain ⟨w, hw⟩ := hdvd
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hrew : CoordRing.y K r A - AdjoinRoot.of (poly K r A) v₁ =
          (CoordRing.y K r A - AdjoinRoot.of (poly K r A) v₂) -
            AdjoinRoot.of (poly K r A) u * AdjoinRoot.of (poly K r A) w := by
        rw [← map_mul (AdjoinRoot.of _), ← hw, map_sub (AdjoinRoot.of _)]; ring
      rw [hrew]
      exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hrew : CoordRing.y K r A - AdjoinRoot.of (poly K r A) v₂ =
          (CoordRing.y K r A - AdjoinRoot.of (poly K r A) v₁) +
            AdjoinRoot.of (poly K r A) u * AdjoinRoot.of (poly K r A) w := by
        rw [← map_mul (AdjoinRoot.of _), ← hw, map_sub (AdjoinRoot.of _)]; ring
      rw [hrew]
      exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))

/-- Product of pairwise coprime Mumford ideals `(u_i(x), y - v(x))` equals `(∏ u_i(x), y - v(x))`. -/
theorem ideal_span_pair_prod_eq {K : Type} [Field K] {A : K} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → K[X]) (v : K[X])
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → IsCoprime (u a) (u b)) :
    ∏ a ∈ s, Ideal.span ({AdjoinRoot.of (poly K r A) (u a),
        CoordRing.y K r A - AdjoinRoot.of (poly K r A) v} : Set (CoordRing K r A)) =
      Ideal.span ({AdjoinRoot.of (poly K r A) (∏ a ∈ s, u a),
        CoordRing.y K r A - AdjoinRoot.of (poly K r A) v} : Set (CoordRing K r A)) := by
  set z : CoordRing K r A := CoordRing.y K r A - AdjoinRoot.of (poly K r A) v
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, map_one (AdjoinRoot.of (poly K r A)), Ideal.one_eq_top]
    exact (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert (1 : CoordRing K r A) _))
      isUnit_one).symm
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih fun b hb c hc hne =>
      hcop b (mem_insert_of_mem hb) c (mem_insert_of_mem hc) hne]
    set f := u a
    set g := ∏ b ∈ s, u b
    have hfg : IsCoprime f g := IsCoprime.prod_right fun b hb =>
      hcop a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_pair] at hx hy
      obtain ⟨a₁, b₁, rfl⟩ := hx
      obtain ⟨a₂, b₂, rfl⟩ := hy
      have hrew : (a₁ * AdjoinRoot.of (poly K r A) f + b₁ * z) *
          (a₂ * AdjoinRoot.of (poly K r A) g + b₂ * z) =
          (a₁ * a₂) * AdjoinRoot.of (poly K r A) (f * g) +
            (a₁ * b₂ * AdjoinRoot.of (poly K r A) f + b₁ * a₂ * AdjoinRoot.of (poly K r A) g +
              b₁ * b₂ * z) * z := by
        rw [map_mul (AdjoinRoot.of _)]; ring
      rw [hrew]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Ideal.span_le]
      rintro w (rfl | rfl)
      · rw [map_mul (AdjoinRoot.of _)]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _))
      · obtain ⟨p, q, hpq⟩ := hfg
        have hz_eq : z = (AdjoinRoot.of (poly K r A) p * AdjoinRoot.of (poly K r A) f) * z +
            z * (AdjoinRoot.of (poly K r A) q * AdjoinRoot.of (poly K r A) g) := by
          have h1 : AdjoinRoot.of (poly K r A) p * AdjoinRoot.of (poly K r A) f +
              AdjoinRoot.of (poly K r A) q * AdjoinRoot.of (poly K r A) g = 1 := by
            rw [← map_mul, ← map_mul, ← map_add, hpq, map_one]
          linear_combination -z * h1
        have hmem : (AdjoinRoot.of (poly K r A) p * AdjoinRoot.of (poly K r A) f) * z +
            z * (AdjoinRoot.of (poly K r A) q * AdjoinRoot.of (poly K r A) g) ∈
            Ideal.span {AdjoinRoot.of (poly K r A) f, z} * Ideal.span {AdjoinRoot.of (poly K r A) g, z} :=
          Ideal.add_mem _
            (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
              (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
            (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))))
        have hmem' : ∀ x : CoordRing K r A, x = z →
            x ∈ Ideal.span {AdjoinRoot.of (poly K r A) f, z} * Ideal.span {AdjoinRoot.of (poly K r A) g, z} →
            z ∈ Ideal.span {AdjoinRoot.of (poly K r A) f, z} * Ideal.span {AdjoinRoot.of (poly K r A) g, z} :=
          fun _ h hx => h ▸ hx
        exact hmem' _ hz_eq.symm hmem

/-- Evaluation of `f.charpoly` at `c` equals `LinearMap.det (c • id - f)`. -/
theorem charpoly_eval_eq_det_sub {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (f : V →ₗ[R] V) (c : R) :
    f.charpoly.eval c = LinearMap.det (c • LinearMap.id - f) := by
  classical
  let b := Module.Free.chooseBasis R V
  rw [LinearMap.charpoly_def f, ← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_id]
  unfold Matrix.charpoly Matrix.charmatrix
  change (evalRingHom c) ((Matrix.scalar _ X - (LinearMap.toMatrix b b f).map C).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Helper: if `∑ j, c j • lamO^j` has `coeffPi d = 0` for all `d < k`, then `toZMod (c d) = 0` for `d < k`. -/
theorem or_sum_lamO_coeff_toZMod_eq_zero (h3 : 3 ≤ r) (c : Fin (r - 1) → ℤ_[r])
    {k : ℕ} (hk : k ≤ r - 1)
    (hzero : ∀ d < k, coeffPi r d (modR r h3 (∑ j : Fin (r - 1), c j • lamO r ^ (j : ℕ))) = 0) :
    ∀ d (hd : d < k), PadicInt.toZMod (c ⟨d, by omega⟩) = 0 := by
  have hpsi0 : ∀ n : ℕ, coeffN (r - 1) 0 (psiTrunc r ^ n) = 1 := fun n => by
    induction n with
    | zero => rw [pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
    | succ t iht =>
      rw [pow_succ, coeffN_zero_mul (r - 1) (by omega), iht, ← coeffPi,
        coeffPi_zero_psiTrunc r h3, mul_one]
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ihd =>
    intro hdk
    have hd : d < r - 1 := by omega
    have h0 := hzero d hdk
    rw [map_sum, map_sum, Finset.sum_eq_single (⟨d, hd⟩ : Fin (r - 1))] at h0
    · rw [Algebra.smul_def, map_mul, modR_algebraMap, map_pow, modR_lamO r h3, neg_pow, mul_pow,
        show algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (c ⟨d, hd⟩)) *
          ((-1 : TruncR r (ZMod r)) ^ d * (piT r (ZMod r) ^ d * psiTrunc r ^ d)) =
          (algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (c ⟨d, hd⟩)) *
            (-1 : TruncR r (ZMod r)) ^ d * psiTrunc r ^ d) * piT r (ZMod r) ^ d by ring,
        coeffPi, piT, coeffN_mul_piN_pow_of_lt _ d d hd, ite_eq_right (lt_irrefl _),
        Nat.sub_self, coeffN_zero_mul (r - 1) (by omega), coeffN_zero_mul (r - 1) (by omega),
        coeffN_of (r - 1) (by omega), ite_eq_left rfl] at h0
      have hm1 : coeffN (r - 1) 0 ((-1 : TruncR r (ZMod r)) ^ d) = (-1 : ZMod r) ^ d := by
        have : (-1 : TruncR r (ZMod r)) ^ d = algebraMap (ZMod r) (TruncR r (ZMod r)) ((-1 : ZMod r) ^ d) := by
          simp [map_pow, map_neg, map_one]
        rw [this, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
      rw [hm1, hpsi0 d, mul_one] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))
    · intro j _ hne
      rw [Algebra.smul_def, map_mul, modR_algebraMap]
      by_cases hlt : (j : ℕ) < d
      · have hj_eq : j = ⟨(j : ℕ), by omega⟩ := rfl
        rw [hj_eq, ihd (j : ℕ) hlt (by omega), map_zero, zero_mul, map_zero]
      · have hgt : d < (j : ℕ) := by
          have : (j : ℕ) ≠ d := fun h => hne (Fin.ext h)
          omega
        rw [map_pow, modR_lamO r h3, neg_pow, mul_pow,
          show algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (c j)) *
            ((-1 : TruncR r (ZMod r)) ^ (j : ℕ) * (piT r (ZMod r) ^ (j : ℕ) * psiTrunc r ^ (j : ℕ))) =
            (algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (c j)) *
              (-1 : TruncR r (ZMod r)) ^ (j : ℕ) * psiTrunc r ^ (j : ℕ)) * piT r (ZMod r) ^ (j : ℕ) by ring,
          coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (j : ℕ) d hd, ite_eq_left hgt]
    · intro h; exact absurd (mem_univ _) h

/-- `OR r` has a `ℤ_[r]`-basis `{lamO r ^ j : j : Fin (r - 1)}`. -/
noncomputable def orLamOBasis : Module.Basis (Fin (r - 1)) ℤ_[r] (OR r) := by
  have hspan : ⊤ ≤ Submodule.span ℤ_[r] (Set.range fun j : Fin (r - 1) => lamO r ^ (j : ℕ)) := by
    intro x _
    obtain ⟨c, rfl⟩ := or_lamO_basis r x
    refine Submodule.sum_mem _ fun j _ => ?_
    have hsm : AdjoinRoot.of (cyclotomic r ℤ_[r]) (c j) * lamO r ^ (j : ℕ) =
        c j • lamO r ^ (j : ℕ) := (Algebra.smul_def _ _).symm
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hli : LinearIndependent ℤ_[r] (fun j : Fin (r - 1) => lamO r ^ (j : ℕ)) := by
    have h3 : 3 ≤ r := by
      obtain ⟨k, hk⟩ := (Fact.out : Odd r)
      have := hr.out.two_le; omega
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hdvd_all : ∀ n : ℕ, ∀ j : Fin (r - 1), (r : ℤ_[r]) ^ n ∣ f j := by
      intro n
      induction n with
      | zero => intro j; simp
      | succ n ih =>
        choose q hq using ih
        have hsum_q : ∑ j : Fin (r - 1), q j • lamO r ^ (j : ℕ) = 0 := by
          have h1 : (r : OR r) ^ n * (∑ j : Fin (r - 1), q j • lamO r ^ (j : ℕ)) = 0 := by
            rw [Finset.mul_sum]
            convert hf using 1
            refine sum_congr rfl fun j _ => ?_
            rw [hq j, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc]
          exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero n (by
            intro h0
            have h2 := congrArg (embOR r) h0
            rw [map_natCast, map_zero] at h2
            exact (Nat.cast_ne_zero.mpr hr.out.ne_zero) h2))
        have hq_mod : ∀ j : Fin (r - 1), (r : ℤ_[r]) ∣ q j := fun j => by
          rw [padic_dvd_iff_toZMod]
          exact or_sum_lamO_coeff_toZMod_eq_zero r h3 q le_rfl
            (fun d _ => by rw [hsum_q, map_zero, map_zero]) j.val j.isLt
        intro j
        obtain ⟨t, ht⟩ := hq_mod j
        rw [hq j, ht, pow_succ]; exact ⟨t, by ring⟩
    intro j
    apply InvPow.padic_haus
    exact fun n => hdvd_all n j
  exact Module.Basis.mk hli hspan

@[simp] theorem orLamOBasis_apply (j : Fin (r - 1)) :
    orLamOBasis r j = lamO r ^ (j : ℕ) := by
  dsimp only [orLamOBasis]; rw [Module.Basis.mk_apply]

theorem det_lmul_lamO_eq_r :
    LinearMap.det (Algebra.lmul ℤ_[r] (OR r) (lamO r)) = (r : ℤ_[r]) := by
  let pb := AdjoinRoot.powerBasis' (cyclotomic.monic r ℤ_[r])
  haveI : Module.Free ℤ_[r] (OR r) := Module.Free.of_basis pb.basis
  haveI : Module.Finite ℤ_[r] (OR r) := Module.Finite.of_basis pb.basis
  haveI : Module.Finite ℚ_[r] (Kl r) := ((zetaL_prim r).powerBasis ℚ_[r]).finite
  have hchar_zeta : (Algebra.lmul ℤ_[r] (OR r) (zetaO r)).charpoly = cyclotomic r ℤ_[r] := by
    apply Polynomial.map_injective PadicInt.Coe.ringHom Subtype.coe_injective
    have hmap_cyc : (cyclotomic r ℤ_[r]).map PadicInt.Coe.ringHom = cyclotomic r ℚ_[r] := by
      rw [map_cyclotomic]
    rw [hmap_cyc]
    let pbK := (zetaL_prim r).powerBasis ℚ_[r]
    have hdim : pb.dim = pbK.dim := by
      have h1 : pb.dim = r - 1 := by
        change (cyclotomic r ℤ_[r]).natDegree = r - 1
        rw [natDegree_cyclotomic, Nat.totient_prime hr.out]
      have h2 : pbK.dim = r - 1 := by rw [← pbK.finrank, finrank_Kl]
      rw [h1, h2]
    let bK : Module.Basis (Fin pb.dim) ℚ_[r] (Kl r) := pbK.basis.reindex (finCongr hdim.symm)
    have hmat : (LinearMap.toMatrix pb.basis pb.basis (Algebra.lmul ℤ_[r] (OR r) (zetaO r))).map
        PadicInt.Coe.ringHom = LinearMap.toMatrix bK bK (Algebra.lmul ℚ_[r] (Kl r) (zetaL r)) := by
      ext i j
      simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
      change PadicInt.Coe.ringHom (pb.basis.repr (zetaO r * pb.basis j) i) =
        bK.repr (zetaL r * bK j) i
      have hmul_eq : zetaO r * pb.basis j = ∑ k : Fin pb.dim, pb.basis.repr (zetaO r * pb.basis j) k • pb.basis k :=
        (pb.basis.sum_repr _).symm
      have hmul_K := congrArg (embOR r) hmul_eq
      rw [map_mul, embOR_zetaO, map_sum] at hmul_K
      have hb_emb : ∀ k : Fin pb.dim, embOR r (pb.basis k) = bK k := fun k => by
        rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Module.Basis.reindex_apply,
          PowerBasis.coe_basis, IsPrimitiveRoot.powerBasis_gen, map_pow]
        change (embOR r (zetaO r)) ^ (k : ℕ) = _
        rw [embOR_zetaO]
        rfl
      rw [hb_emb j] at hmul_K
      have hsum_K : zetaL r * bK j = ∑ k : Fin pb.dim,
          (pb.basis.repr (zetaO r * pb.basis j) k : ℚ_[r]) • bK k := by
        rw [hmul_K]
        refine sum_congr rfl fun k _ => ?_
        rw [Algebra.smul_def, map_mul, embOR_algebraMap, hb_emb k, Algebra.smul_def]
      rw [hsum_K, map_sum, finsupp_sum_apply, Finset.sum_eq_single i]
      · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]; rfl
      · intro k _ hne
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero]
      · intro h; exact absurd (mem_univ i) h
    have hcp_map : ((Algebra.lmul ℤ_[r] (OR r) (zetaO r)).charpoly).map PadicInt.Coe.ringHom =
        (Algebra.lmul ℚ_[r] (Kl r) (zetaL r)).charpoly := by
      rw [← LinearMap.charpoly_toMatrix _ pb.basis, ← LinearMap.charpoly_toMatrix _ bK,
        ← Matrix.charpoly_map, hmat]
    rw [hcp_map]
    have hmin : minpoly ℚ_[r] (zetaL r) = cyclotomic r ℚ_[r] :=
      ((zetaL_prim r).minpoly_eq_cyclotomic_of_irreducible (irreducible_cyclotomic_padic r)).symm
    have hdvd : cyclotomic r ℚ_[r] ∣ (Algebra.lmul ℚ_[r] (Kl r) (zetaL r)).charpoly := by
      rw [← hmin]
      exact minpoly.dvd ℚ_[r] (zetaL r) (aeval_self_charpoly_lmul (zetaL r))
    have hdeg_eq : (Algebra.lmul ℚ_[r] (Kl r) (zetaL r)).charpoly.natDegree = (cyclotomic r ℚ_[r]).natDegree := by
      rw [LinearMap.charpoly_natDegree, finrank_Kl, natDegree_cyclotomic, Nat.totient_prime hr.out]
    exact eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic r ℚ_[r])
      (LinearMap.charpoly_monic _) hdvd (le_of_eq hdeg_eq)
  have hev := charpoly_eval_eq_det_sub (Algebra.lmul ℤ_[r] (OR r) (zetaO r)) (1 : ℤ_[r])
  have hcyc1 : (cyclotomic r ℤ_[r]).eval 1 = (r : ℤ_[r]) := by
    rw [cyclotomic_prime]
    change (evalRingHom (1 : ℤ_[r])) (∑ i ∈ range r, X ^ i) = (r : ℤ_[r])
    rw [map_sum]
    simp only [coe_evalRingHom, eval_pow, eval_X, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [hchar_zeta, hcyc1] at hev
  have hlmul : (1 : ℤ_[r]) • LinearMap.id - Algebra.lmul ℤ_[r] (OR r) (zetaO r) =
      Algebra.lmul ℤ_[r] (OR r) (lamO r) :=
    LinearMap.ext fun x => by simp [lamO]
  rw [hlmul] at hev
  exact hev.symm

/-- Structure theorem for `αO : OR r` with `αO + A = lamO r * w` (`IsUnit w`):
1. `u₀ := (Algebra.lmul ℤ_[r] (OR r) αO).charpoly` is monic of degree `r - 1`;
2. `u₀.eval (-A) = r * u_n` with `IsUnit u_n`;
3. `u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (r - 1)`;
4. Every `z : OR r` is `aeval αO f` for some `f : ℤ_[r][X]` of degree `< r - 1`. -/
theorem or_charpoly_and_basis_of_lamO_mul (h3 : 3 ≤ r) (A : ℤ) (αO w : OR r)
    (hα : αO + (A : OR r) = lamO r * w) (hw : IsUnit w) :
    ∃ u₀ : ℤ_[r][X], u₀.Monic ∧ u₀.natDegree = r - 1 ∧ aeval αO u₀ = 0 ∧
    (∃ u_n : ℤ_[r], IsUnit u_n ∧ u₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) * u_n) ∧
    u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (r - 1) ∧
    (∀ z : OR r, ∃ f : ℤ_[r][X], f.natDegree < r - 1 ∧ aeval αO f = z) := by
  haveI : Module.Free ℤ_[r] (OR r) := Module.Free.of_basis (orLamOBasis r)
  haveI : Module.Finite ℤ_[r] (OR r) := Module.Finite.of_basis (orLamOBasis r)
  let u₀ : ℤ_[r][X] := (Algebra.lmul ℤ_[r] (OR r) αO).charpoly
  have hu₀_root : aeval αO u₀ = 0 := aeval_self_charpoly_lmul αO
  have hu₀_m : u₀.Monic := LinearMap.charpoly_monic _
  have hu₀_deg : u₀.natDegree = r - 1 := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis (orLamOBasis r), Fintype.card_fin]
  -- 1. `u₀.eval (-A) = r * det(lmul w)` with `IsUnit (det(lmul w))`:
  have hev_negA : ∃ u_n : ℤ_[r], IsUnit u_n ∧ u₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) * u_n := by
    have hev := charpoly_eval_eq_det_sub (Algebra.lmul ℤ_[r] (OR r) αO) (-(A : ℤ_[r]))
    have hlmul : (-(A : ℤ_[r])) • LinearMap.id - Algebra.lmul ℤ_[r] (OR r) αO =
        (-1 : ℤ_[r]) • Algebra.lmul ℤ_[r] (OR r) (αO + (A : OR r)) :=
      LinearMap.ext fun x => by
        change (-(A : ℤ_[r])) • x - αO * x = (-1 : ℤ_[r]) • ((αO + (A : OR r)) * x)
        rw [Algebra.smul_def, Algebra.smul_def, map_neg, map_intCast, map_neg, map_one]; ring
    rw [hlmul, LinearMap.det_smul, Module.finrank_eq_card_basis (orLamOBasis r), Fintype.card_fin] at hev
    have heven : Even (r - 1) := by obtain ⟨k, hk⟩ := (Fact.out : Odd r); exact ⟨k, by omega⟩
    rw [heven.neg_one_pow, one_mul, hα, show Algebra.lmul ℤ_[r] (OR r) (lamO r * w) =
        (Algebra.lmul ℤ_[r] (OR r) (lamO r)).comp (Algebra.lmul ℤ_[r] (OR r) w) from
          LinearMap.ext fun x => by change (lamO r * w) * x = lamO r * (w * x); ring,
      LinearMap.det_comp, det_lmul_lamO_eq_r] at hev
    have hdet_w_u : IsUnit (LinearMap.det (Algebra.lmul ℤ_[r] (OR r) w)) := by
      obtain ⟨w', hw'⟩ := hw.exists_right_inv
      refine isUnit_iff_exists_inv.mpr ⟨LinearMap.det (Algebra.lmul ℤ_[r] (OR r) w'), ?_⟩
      rw [← LinearMap.det_comp, show (Algebra.lmul ℤ_[r] (OR r) w).comp (Algebra.lmul ℤ_[r] (OR r) w') =
          LinearMap.id from LinearMap.ext fun x => by
            change w * (w' * x) = x; rw [← mul_assoc, hw', one_mul], LinearMap.det_id]
    exact ⟨LinearMap.det (Algebra.lmul ℤ_[r] (OR r) w), hdet_w_u, hev⟩
  -- 2. `u₀.map toZMod = (X + C A)^(r - 1)` via strictly lower-triangular matrix of `lmul (αO + A)` in `orLamOBasis`:
  have hmod : u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (r - 1) := by
    let b := orLamOBasis r
    set M := LinearMap.toMatrix b b (Algebra.lmul ℤ_[r] (OR r) (αO + (A : OR r)))
    have hM_lt : ∀ i j : Fin (r - 1), (i : ℕ) ≤ (j : ℕ) → PadicInt.toZMod (M i j) = 0 := by
      intro i j hij
      have hsum : (αO + (A : OR r)) * b j = ∑ k : Fin (r - 1), M k j • lamO r ^ (k : ℕ) := by
        conv_lhs => rw [← b.sum_repr ((αO + (A : OR r)) * b j)]
        refine sum_congr rfl fun k _ => ?_
        dsimp only [M]; rw [LinearMap.toMatrix_apply]
        congr 1; exact orLamOBasis_apply r k
      have hdvd : lamO r ^ ((j : ℕ) + 1) ∣ (αO + (A : OR r)) * b j := by
        rw [hα, orLamOBasis_apply]; exact ⟨w, by rw [pow_succ]; ring⟩
      have hzero_coeff : ∀ d < (j : ℕ) + 1, coeffPi r d (modR r h3 (∑ k : Fin (r - 1), M k j • lamO r ^ (k : ℕ))) = 0 := by
        rw [← hsum]
        exact (lamO_pow_dvd_iff_coeffPi r h3 j.isLt _).mp hdvd
      exact or_sum_lamO_coeff_toZMod_eq_zero r h3 (fun k => M k j) j.isLt hzero_coeff i.val (by omega)
    have hMα : LinearMap.toMatrix b b (Algebra.lmul ℤ_[r] (OR r) αO) =
        M - (A : ℤ_[r]) • (1 : Matrix (Fin (r - 1)) (Fin (r - 1)) ℤ_[r]) := by
      rw [← LinearMap.toMatrix_id (v₁ := b), ← map_smul (LinearMap.toMatrix b b),
        ← map_sub (LinearMap.toMatrix b b)]
      congr 1
      exact LinearMap.ext fun x => by
        change αO * x = (αO + (A : OR r)) * x - (A : ℤ_[r]) • x
        rw [Algebra.smul_def, map_intCast]; ring
    rw [show u₀ = (LinearMap.toMatrix b b (Algebra.lmul ℤ_[r] (OR r) αO)).charpoly from
        (LinearMap.charpoly_toMatrix _ b).symm,
      ← Matrix.charpoly_map]
    unfold Matrix.charpoly Matrix.charmatrix
    set N : Matrix (Fin (r - 1)) (Fin (r - 1)) (ZMod r)[X] :=
      Matrix.scalar (Fin (r - 1)) X -
        ((LinearMap.toMatrix b b (Algebra.lmul ℤ_[r] (OR r) αO)).map PadicInt.toZMod).map C
    have hN_lt : N.IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      dsimp only [N]
      rw [hMα]
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_eq_right (ne_of_lt hij), mul_zero,
        sub_zero, map_zero, hM_lt i j (le_of_lt hij)]
    change N.det = _
    rw [Matrix.det_of_isLowerTriangular N hN_lt]
    calc ∏ i : Fin (r - 1), N i i
        = ∏ _i : Fin (r - 1), (X + C (A : ZMod r)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [N]
            rw [hMα]
            simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
              Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true, mul_one, map_sub,
              map_intCast, hM_lt i i le_rfl, zero_sub, C_neg, sub_neg_eq_add]
      _ = (X + C (A : ZMod r)) ^ (r - 1) := by rw [Finset.prod_const, Finset.card_fin]
  -- 3. `∀ z : OR r, ∃ f : ℤ_[r][X], f.natDegree < r - 1 ∧ aeval αO f = z`:
  have hgen : ∀ z : OR r, ∃ f : ℤ_[r][X], f.natDegree < r - 1 ∧ aeval αO f = z := by
    let b := orLamOBasis r
    set T : Matrix (Fin (r - 1)) (Fin (r - 1)) ℤ_[r] := fun i j => b.repr ((αO + (A : OR r)) ^ (j : ℕ)) i
    have hw0 : coeffPi r 0 (modR r h3 w) ≠ 0 := by
      intro h0
      obtain ⟨w', hw'⟩ := hw.exists_right_inv
      have h1 := congrArg (fun x => coeffPi r 0 (modR r h3 x)) hw'
      rw [map_one, map_mul] at h1
      change coeffN (r - 1) 0 (modR r h3 w * modR r h3 w') = coeffN (r - 1) 0 1 at h1
      rw [coeffN_zero_mul (r - 1) (by omega), coeffN_one (r - 1) (by omega), ite_eq_left rfl,
        show coeffN (r - 1) 0 (modR r h3 w) = coeffPi r 0 (modR r h3 w) from rfl, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hpsi0 : ∀ n : ℕ, coeffN (r - 1) 0 (psiTrunc r ^ n) = 1 := fun n => by
      induction n with
      | zero => rw [pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
      | succ t iht =>
        rw [pow_succ, coeffN_zero_mul (r - 1) (by omega), iht, ← coeffPi,
          coeffPi_zero_psiTrunc r h3, mul_one]
    have hw_pow0 : ∀ n : ℕ, coeffN (r - 1) 0 (modR r h3 (w ^ n)) = coeffPi r 0 (modR r h3 w) ^ n := fun n => by
      rw [map_pow]
      induction n with
      | zero => rw [pow_zero, pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
      | succ t iht => rw [pow_succ, pow_succ, coeffN_zero_mul (r - 1) (by omega), iht]; rfl
    have hT_mod : ∀ i j : Fin (r - 1), (i : ℕ) ≤ (j : ℕ) →
        PadicInt.toZMod (T i j) = if i = j then coeffPi r 0 (modR r h3 w) ^ (j : ℕ) else 0 := by
      intro i j hij
      have hsum : (αO + (A : OR r)) ^ (j : ℕ) = ∑ k : Fin (r - 1), T k j • lamO r ^ (k : ℕ) := by
        have h := (b.sum_repr ((αO + (A : OR r)) ^ (j : ℕ))).symm
        convert h using 2 with k
        rw [orLamOBasis_apply]
      have hpow : (αO + (A : OR r)) ^ (j : ℕ) = lamO r ^ (j : ℕ) * w ^ (j : ℕ) := by
        rw [hα, mul_pow]
      -- First, for `d < j`, `toZMod (T ⟨d, _⟩ j) = 0` directly from `or_sum_lamO_coeff_toZMod_eq_zero`!
      have hlt_zero : ∀ d (hd : d < (j : ℕ)), PadicInt.toZMod (T ⟨d, by omega⟩ j) = 0 := by
        refine or_sum_lamO_coeff_toZMod_eq_zero r h3 (fun k => T k j) (le_of_lt j.isLt) fun d hd => ?_
        rw [← hsum, hpow]
        exact (lamO_pow_dvd_iff_coeffPi r h3 (le_of_lt j.isLt) _).mp (dvd_mul_right _ _) d hd
      by_cases heq : i = j
      · subst heq
        rw [ite_eq_left rfl]
        have h1 := congrArg (fun x => coeffPi r (i : ℕ) (modR r h3 x)) hsum
        have hlhs : coeffPi r (i : ℕ) (modR r h3 ((αO + (A : OR r)) ^ (i : ℕ))) =
            (-1 : ZMod r) ^ (i : ℕ) * coeffPi r 0 (modR r h3 w) ^ (i : ℕ) := by
          rw [hpow, map_mul, map_pow, modR_lamO r h3, neg_pow, mul_pow,
            show (-1 : TruncR r (ZMod r)) ^ (i : ℕ) * (piT r (ZMod r) ^ (i : ℕ) * psiTrunc r ^ (i : ℕ)) *
                modR r h3 (w ^ (i : ℕ)) =
              ((-1 : TruncR r (ZMod r)) ^ (i : ℕ) * psiTrunc r ^ (i : ℕ) * modR r h3 (w ^ (i : ℕ))) *
                piT r (ZMod r) ^ (i : ℕ) by ring,
            coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (i : ℕ) (i : ℕ) i.isLt, ite_eq_right (lt_irrefl _),
            Nat.sub_self, coeffN_zero_mul (r - 1) (by omega), coeffN_zero_mul (r - 1) (by omega)]
          have hm1 : coeffN (r - 1) 0 ((-1 : TruncR r (ZMod r)) ^ (i : ℕ)) = (-1 : ZMod r) ^ (i : ℕ) := by
            have : (-1 : TruncR r (ZMod r)) ^ (i : ℕ) = algebraMap (ZMod r) (TruncR r (ZMod r)) ((-1 : ZMod r) ^ (i : ℕ)) := by
              simp [map_pow, map_neg, map_one]
            rw [this, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
          rw [hm1, hpsi0 (i : ℕ), hw_pow0 (i : ℕ), mul_one]
        rw [hlhs, map_sum, map_sum, Finset.sum_eq_single i] at h1
        · have hrhs : coeffPi r (i : ℕ) (modR r h3 (T i i • lamO r ^ (i : ℕ))) =
              PadicInt.toZMod (T i i) * (-1 : ZMod r) ^ (i : ℕ) := by
            rw [Algebra.smul_def, map_mul, modR_algebraMap, map_pow, modR_lamO r h3, neg_pow, mul_pow,
              show algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (T i i)) *
                ((-1 : TruncR r (ZMod r)) ^ (i : ℕ) * (piT r (ZMod r) ^ (i : ℕ) * psiTrunc r ^ (i : ℕ))) =
                (algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (T i i)) *
                  (-1 : TruncR r (ZMod r)) ^ (i : ℕ) * psiTrunc r ^ (i : ℕ)) * piT r (ZMod r) ^ (i : ℕ) by ring,
              coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (i : ℕ) (i : ℕ) i.isLt, ite_eq_right (lt_irrefl _),
              Nat.sub_self, coeffN_zero_mul (r - 1) (by omega), coeffN_zero_mul (r - 1) (by omega),
              coeffN_of (r - 1) (by omega), ite_eq_left rfl]
            have hm1 : coeffN (r - 1) 0 ((-1 : TruncR r (ZMod r)) ^ (i : ℕ)) = (-1 : ZMod r) ^ (i : ℕ) := by
              have : (-1 : TruncR r (ZMod r)) ^ (i : ℕ) = algebraMap (ZMod r) (TruncR r (ZMod r)) ((-1 : ZMod r) ^ (i : ℕ)) := by
                simp [map_pow, map_neg, map_one]
              rw [this, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
            rw [hm1, hpsi0 (i : ℕ), mul_one]
          rw [hrhs] at h1
          exact mul_right_cancel₀ (pow_ne_zero (i : ℕ) (neg_ne_zero.mpr one_ne_zero)) (by linear_combination -h1)
        · intro k _ hne
          rw [Algebra.smul_def, map_mul, modR_algebraMap]
          by_cases hlt : (k : ℕ) < (i : ℕ)
          · have hk_eq : k = ⟨(k : ℕ), by omega⟩ := rfl
            rw [hk_eq, hlt_zero (k : ℕ) hlt, map_zero, zero_mul, map_zero]
          · have hgt : (i : ℕ) < (k : ℕ) := by have : (k : ℕ) ≠ (i : ℕ) := fun h => hne (Fin.ext h); omega
            rw [map_pow, modR_lamO r h3, neg_pow, mul_pow,
              show algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (T k i)) *
                ((-1 : TruncR r (ZMod r)) ^ (k : ℕ) * (piT r (ZMod r) ^ (k : ℕ) * psiTrunc r ^ (k : ℕ))) =
                (algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod (T k i)) *
                  (-1 : TruncR r (ZMod r)) ^ (k : ℕ) * psiTrunc r ^ (k : ℕ)) * piT r (ZMod r) ^ (k : ℕ) by ring,
              coeffPi, piT, coeffN_mul_piN_pow_of_lt _ (k : ℕ) (i : ℕ) i.isLt, ite_eq_left hgt]
        · intro h; exact absurd (mem_univ _) h
      · rw [ite_eq_right heq]
        have hlt : (i : ℕ) < (j : ℕ) := by have : (i : ℕ) ≠ (j : ℕ) := fun h => heq (Fin.ext h); omega
        exact hlt_zero (i : ℕ) hlt
    have hdetT_u : IsUnit T.det := by
      rw [padic_isUnit_iff_toZMod, RingHom.map_det]
      have hlt : (T.map PadicInt.toZMod).IsLowerTriangular := fun i j hij => by
        change i < j at hij
        rw [Matrix.map_apply, hT_mod i j (le_of_lt hij), ite_eq_right (ne_of_lt hij)]
      change (T.map PadicInt.toZMod).det ≠ 0
      rw [Matrix.det_of_isLowerTriangular _ hlt]
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      rw [Matrix.map_apply, hT_mod j j le_rfl, ite_eq_left rfl]
      exact pow_ne_zero _ hw0
    obtain ⟨u_det, hu_det⟩ := hdetT_u
    let Tinv : Matrix (Fin (r - 1)) (Fin (r - 1)) ℤ_[r] := (↑u_det⁻¹ : ℤ_[r]) • T.adjugate
    have hTTinv : T * Tinv = 1 := by
      dsimp only [Tinv]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, ← hu_det, smul_smul, Units.inv_mul, one_smul]
    intro z
    let c : Fin (r - 1) → ℤ_[r] := Tinv.mulVec (fun i => b.repr z i)
    have hz_eq : ∑ j : Fin (r - 1), c j • (αO + (A : OR r)) ^ (j : ℕ) = z := by
      apply b.repr.injective
      refine Finsupp.ext fun i => ?_
      rw [map_sum, finsupp_sum_apply]
      calc ∑ j : Fin (r - 1), b.repr (c j • (αO + (A : OR r)) ^ (j : ℕ)) i
          = ∑ j : Fin (r - 1), T i j * c j := sum_congr rfl fun j _ => by
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
        _ = (T.mulVec c) i := rfl
        _ = ((T * Tinv).mulVec (fun k => b.repr z k)) i := by rw [Matrix.mulVec_mulVec]
        _ = b.repr z i := by rw [hTTinv, Matrix.one_mulVec]
    let f : ℤ_[r][X] := ∑ j : Fin (r - 1), C (c j) * (X + C (A : ℤ_[r])) ^ (j : ℕ)
    refine ⟨f, ?_, ?_⟩
    · refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j _ => ?_⟩
      refine (natDegree_C_mul_le _ _).trans_lt ?_
      rw [(monic_X_add_C (A : ℤ_[r])).natDegree_pow, natDegree_X_add_C, mul_one]
      exact j.isLt
    · dsimp only [f]
      rw [map_sum]
      calc ∑ j : Fin (r - 1), aeval αO (C (c j) * (X + C (A : ℤ_[r])) ^ (j : ℕ))
          = ∑ j : Fin (r - 1), c j • (αO + (A : OR r)) ^ (j : ℕ) := by
              refine sum_congr rfl fun j _ => ?_
              rw [map_mul, map_pow, map_add, aeval_C, aeval_X, aeval_C, Algebra.smul_def, map_intCast]
        _ = z := hz_eq
  exact ⟨u₀, hu₀_m, hu₀_deg, hu₀_root, hev_negA, hmod, hgen⟩

/-- `OL r A` has a `ℤ_[r]`-basis `olLamOBasis` indexed by `Fin (r - 1) × Fin 2`
(`(j, 0) ↦ of (lamO^j)`, `(j, 1) ↦ of (lamO^j) * OL.s r A`). -/
noncomputable def olLamOBasis (A : ℤ) : Module.Basis (Fin (r - 1) × Fin 2) ℤ_[r] (OL r A) := by
  let bR := orLamOBasis r
  let v : Fin (r - 1) × Fin 2 → OL r A := fun p =>
    if p.2 = 0 then AdjoinRoot.of _ (bR p.1) else AdjoinRoot.of _ (bR p.1) * OL.s r A
  have hli : LinearIndependent ℤ_[r] v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hre := congrArg (OL.re r A) hf
    have him := congrArg (OL.im r A) hf
    rw [map_zero, map_sum] at hre him
    have hre' : ∑ j : Fin (r - 1), f (j, 0) • bR j = 0 := by
      have h1 : ∑ p : Fin (r - 1) × Fin 2, OL.re r A (f p • v p) =
          ∑ j : Fin (r - 1), f (j, 0) • bR j := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun j _ => ?_
        rw [Fin.sum_univ_two]
        have h0 : OL.re r A (f (j, 0) • v (j, 0)) = f (j, 0) • bR j := by
          dsimp only [v]; rw [ite_eq_left rfl, Algebra.smul_def, Algebra.smul_def]
          have hsc : algebraMap ℤ_[r] (OL r A) (f (j, 0)) = AdjoinRoot.of _ (algebraMap ℤ_[r] (OR r) (f (j, 0))) := rfl
          rw [hsc, ← map_mul, OL.re, quadRe_of]
        have h1' : OL.re r A (f (j, 1) • v (j, 1)) = 0 := by
          dsimp only [v]; rw [ite_eq_right one_ne_zero, Algebra.smul_def]
          have hsc : algebraMap ℤ_[r] (OL r A) (f (j, 1)) = AdjoinRoot.of _ (algebraMap ℤ_[r] (OR r) (f (j, 1))) := rfl
          rw [hsc, ← mul_assoc, ← map_mul, OL.re, OL.s, quadRe_of_mul_root']
        rw [h0, h1', add_zero]
      rwa [h1] at hre
    have him' : ∑ j : Fin (r - 1), f (j, 1) • bR j = 0 := by
      have h1 : ∑ p : Fin (r - 1) × Fin 2, OL.im r A (f p • v p) =
          ∑ j : Fin (r - 1), f (j, 1) • bR j := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun j _ => ?_
        rw [Fin.sum_univ_two]
        have h0 : OL.im r A (f (j, 0) • v (j, 0)) = 0 := by
          dsimp only [v]; rw [ite_eq_left rfl, Algebra.smul_def]
          have hsc : algebraMap ℤ_[r] (OL r A) (f (j, 0)) = AdjoinRoot.of _ (algebraMap ℤ_[r] (OR r) (f (j, 0))) := rfl
          rw [hsc, ← map_mul, OL.im, quadIm_of]
        have h1' : OL.im r A (f (j, 1) • v (j, 1)) = f (j, 1) • bR j := by
          dsimp only [v]; rw [ite_eq_right one_ne_zero, Algebra.smul_def, Algebra.smul_def]
          have hsc : algebraMap ℤ_[r] (OL r A) (f (j, 1)) = AdjoinRoot.of _ (algebraMap ℤ_[r] (OR r) (f (j, 1))) := rfl
          rw [hsc, ← mul_assoc, ← map_mul, OL.im, OL.s, quadIm_of_mul_root']
        rw [h0, h1', zero_add]
      rwa [h1] at him
    have h0 := Fintype.linearIndependent_iff.mp bR.linearIndependent _ hre'
    have h1 := Fintype.linearIndependent_iff.mp bR.linearIndependent _ him'
    rintro ⟨j, b⟩
    fin_cases b
    · exact h0 j
    · exact h1 j
  have hsp : ⊤ ≤ Submodule.span ℤ_[r] (Set.range v) := by
    intro z _
    rw [quad_decomp (c := (A : OR r)) z]
    have hre : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (quadRe (A : OR r) z) ∈
        Submodule.span ℤ_[r] (Set.range v) := by
      rw [← bR.sum_repr (quadRe (A : OR r) z), map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      have h1 : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (bR.repr (quadRe (A : OR r) z) j • bR j) =
          bR.repr (quadRe (A : OR r) z) j • v (j, 0) := by
        dsimp only [v]; rw [ite_eq_left rfl, Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, 0), rfl⟩)
    have him : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (quadIm (A : OR r) z) *
        AdjoinRoot.root (X ^ 2 - C (A : OR r) : (OR r)[X]) ∈ Submodule.span ℤ_[r] (Set.range v) := by
      rw [← bR.sum_repr (quadIm (A : OR r) z), map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      have h1 : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (bR.repr (quadIm (A : OR r) z) j • bR j) *
          AdjoinRoot.root (X ^ 2 - C (A : OR r) : (OR r)[X]) =
          bR.repr (quadIm (A : OR r) z) j • v (j, 1) := by
        dsimp only [v]; rw [ite_eq_right one_ne_zero, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]; rfl
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, 1), rfl⟩)
    exact Submodule.add_mem _ hre him
  exact Module.Basis.mk hli hsp

/-- Structure theorem for `αO : OL r A` with `αO + A = AdjoinRoot.of _ (lamO r) * w` (`IsUnit w`):
1. `u₀ := (Algebra.lmul ℤ_[r] (OL r A) αO).charpoly` is monic of degree `2 * (r - 1)`;
2. `u₀.eval (-A) = r ^ 2 * u_n` with `IsUnit u_n`;
3. `u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (2 * (r - 1))`. -/
theorem ol_charpoly_of_lamO_mul (h3 : 3 ≤ r) (A : ℤ) (αO w : OL r A)
    (hα : αO + (A : OL r A) = AdjoinRoot.of _ (lamO r) * w) (hw : IsUnit w) :
    ∃ u₀ : ℤ_[r][X], u₀.Monic ∧ u₀.natDegree = 2 * (r - 1) ∧ aeval αO u₀ = 0 ∧
    (∃ u_n : ℤ_[r], IsUnit u_n ∧ u₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) ^ 2 * u_n) ∧
    u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (2 * (r - 1)) := by
  haveI : Module.Free ℤ_[r] (OL r A) := Module.Free.of_basis (olLamOBasis r A)
  haveI : Module.Finite ℤ_[r] (OL r A) := Module.Finite.of_basis (olLamOBasis r A)
  let u₀ : ℤ_[r][X] := (Algebra.lmul ℤ_[r] (OL r A) αO).charpoly
  have hu₀_root : aeval αO u₀ = 0 := aeval_self_charpoly_lmul αO
  let b := olLamOBasis r A
  have hb0 : ∀ j : Fin (r - 1), b (j, 0) = AdjoinRoot.of _ (lamO r ^ (j : ℕ)) := fun j => by
    dsimp only [b, olLamOBasis]; rw [Module.Basis.mk_apply, ite_eq_left rfl, orLamOBasis_apply]
  have hb1 : ∀ j : Fin (r - 1), b (j, 1) = AdjoinRoot.of _ (lamO r ^ (j : ℕ)) * OL.s r A := fun j => by
    dsimp only [b, olLamOBasis]; rw [Module.Basis.mk_apply, ite_eq_right one_ne_zero, orLamOBasis_apply]
  have hcard : Fintype.card (Fin (r - 1) × Fin 2) = 2 * (r - 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hu₀_m : u₀.Monic := LinearMap.charpoly_monic _
  have hu₀_deg : u₀.natDegree = 2 * (r - 1) := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis b, hcard]
  have hM_eq : ∀ z : OL r A, ∀ j : Fin (r - 1),
      b.repr z (j, 0) = (orLamOBasis r).repr (OL.re r A z) j ∧
      b.repr z (j, 1) = (orLamOBasis r).repr (OL.im r A z) j := by
    intro z j
    let bR := orLamOBasis r
    have hdecomp : z = ∑ k : Fin (r - 1), bR.repr (OL.re r A z) k • b (k, 0) +
        ∑ k : Fin (r - 1), bR.repr (OL.im r A z) k • b (k, 1) := by
      conv_lhs => rw [quad_decomp (c := (A : OR r)) z]
      change AdjoinRoot.of _ (OL.re r A z) + AdjoinRoot.of _ (OL.im r A z) * OL.s r A = _
      congr 1
      · conv_lhs => rw [← bR.sum_repr (OL.re r A z)]
        rw [map_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [hb0, Algebra.smul_def, Algebra.smul_def, map_mul, orLamOBasis_apply]; rfl
      · conv_lhs => rw [← bR.sum_repr (OL.im r A z)]
        rw [map_sum, Finset.sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [hb1, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc, orLamOBasis_apply]; rfl
    have hrepr : b.repr z = ∑ k : Fin (r - 1), bR.repr (OL.re r A z) k • Finsupp.single (k, 0) 1 +
        ∑ k : Fin (r - 1), bR.repr (OL.im r A z) k • Finsupp.single (k, 1) 1 := by
      conv_lhs => rw [hdecomp]
      simp only [map_add, map_sum, map_smul, Module.Basis.repr_self]
    rw [hrepr]
    constructor
    · rw [Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply,
        Finset.sum_eq_single j, Finset.sum_eq_zero]
      · simp; rfl
      · intro k _; simp
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (mem_univ j) h
    · rw [Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply,
        Finset.sum_eq_zero, Finset.sum_eq_single j]
      · simp; rfl
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (mem_univ j) h
      · intro k _; simp
  -- 1. `det (lmul (of lamO)) = r^2` (block-diagonal in `b`):
  have hdet_lam : LinearMap.det (Algebra.lmul ℤ_[r] (OL r A) (AdjoinRoot.of _ (lamO r))) = (r : ℤ_[r]) ^ 2 := by
    let bR := orLamOBasis r
    haveI : Module.Free ℤ_[r] (OR r) := Module.Free.of_basis bR
    haveI : Module.Finite ℤ_[r] (OR r) := Module.Finite.of_basis bR
    set MR := LinearMap.toMatrix bR bR (Algebra.lmul ℤ_[r] (OR r) (lamO r))
    have hMR_det : MR.det = (r : ℤ_[r]) := by
      rw [LinearMap.det_toMatrix]; exact det_lmul_lamO_eq_r r
    let eSum : Fin (r - 1) ⊕ Fin (r - 1) ≃ Fin (r - 1) × Fin 2 :=
      { toFun := Sum.elim (fun j => (j, 0)) (fun j => (j, 1))
        invFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
        left_inv := fun x => by cases x <;> simp
        right_inv := fun ⟨j, k⟩ => by fin_cases k <;> simp }
    let bS := b.reindex eSum.symm
    rw [← LinearMap.det_toMatrix bS]
    have hmat_blk : LinearMap.toMatrix bS bS (Algebra.lmul ℤ_[r] (OL r A) (AdjoinRoot.of _ (lamO r))) =
        Matrix.fromBlocks MR 0 0 MR := by
      refine Matrix.ext fun i j => ?_
      rw [LinearMap.toMatrix_apply]
      have hlmul_app : (Algebra.lmul ℤ_[r] (OL r A) (AdjoinRoot.of _ (lamO r))) (bS j) =
          AdjoinRoot.of _ (lamO r) * bS j := rfl
      rw [hlmul_app, Module.Basis.repr_reindex_apply (e := eSum.symm) b]
      cases i with
      | inl i =>
        have he_inl : eSum (Sum.inl i) = (i, 0) := rfl
        rw [show eSum.symm.symm (Sum.inl i) = (i, 0) from he_inl, (hM_eq _ i).1]
        cases j with
        | inl j =>
          have hbS : bS (Sum.inl j) = AdjoinRoot.of _ (bR j) := by
            dsimp only [bS, eSum]; rw [Module.Basis.reindex_apply]
            change b (j, 0) = _; rw [hb0, orLamOBasis_apply]
          rw [hbS, ← map_mul, OL.re, quadRe_of]
          simp only [Matrix.fromBlocks_apply₁₁, MR, LinearMap.toMatrix_apply]; rfl
        | inr j =>
          have hbS : bS (Sum.inr j) = AdjoinRoot.of _ (bR j) * OL.s r A := by
            dsimp only [bS, eSum]; rw [Module.Basis.reindex_apply]
            change b (j, 1) = _; rw [hb1, orLamOBasis_apply]
          rw [hbS, ← mul_assoc, ← map_mul, OL.re, OL.s, quadRe_of_mul_root', map_zero]
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          rfl
      | inr i =>
        have he_inr : eSum (Sum.inr i) = (i, 1) := rfl
        rw [show eSum.symm.symm (Sum.inr i) = (i, 1) from he_inr, (hM_eq _ i).2]
        cases j with
        | inl j =>
          have hbS : bS (Sum.inl j) = AdjoinRoot.of _ (bR j) := by
            dsimp only [bS, eSum]; rw [Module.Basis.reindex_apply]
            change b (j, 0) = _; rw [hb0, orLamOBasis_apply]
          rw [hbS, ← map_mul, OL.im, quadIm_of, map_zero]
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          rfl
        | inr j =>
          have hbS : bS (Sum.inr j) = AdjoinRoot.of _ (bR j) * OL.s r A := by
            dsimp only [bS, eSum]; rw [Module.Basis.reindex_apply]
            change b (j, 1) = _; rw [hb1, orLamOBasis_apply]
          rw [hbS, ← mul_assoc, ← map_mul, OL.im, OL.s, quadIm_of_mul_root']
          simp only [Matrix.fromBlocks_apply₂₂, MR, LinearMap.toMatrix_apply]; rfl
    rw [hmat_blk, Matrix.det_fromBlocks_zero₂₁, hMR_det, sq]
  -- 2. `u₀.eval (-A) = r^2 * det(lmul w)`:
  have hA_ol : algebraMap ℤ_[r] (OL r A) (A : ℤ_[r]) = (A : OL r A) :=
    map_intCast (algebraMap ℤ_[r] (OL r A)) A
  have hev_negA : ∃ u_n : ℤ_[r], IsUnit u_n ∧ u₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) ^ 2 * u_n := by
    have hev := charpoly_eval_eq_det_sub (Algebra.lmul ℤ_[r] (OL r A) αO) (-(A : ℤ_[r]))
    have hlmul : (-(A : ℤ_[r])) • LinearMap.id - Algebra.lmul ℤ_[r] (OL r A) αO =
        (-1 : ℤ_[r]) • Algebra.lmul ℤ_[r] (OL r A) (αO + (A : OL r A)) :=
      LinearMap.ext fun x => by
        change (-(A : ℤ_[r])) • x - αO * x = (-1 : ℤ_[r]) • ((αO + (A : OL r A)) * x)
        rw [Algebra.smul_def, Algebra.smul_def, map_neg, hA_ol, map_neg, map_one]; ring
    rw [hlmul, LinearMap.det_smul, Module.finrank_eq_card_basis b, hcard] at hev
    have heven : Even (2 * (r - 1)) := ⟨r - 1, by ring⟩
    rw [heven.neg_one_pow, one_mul, hα, show Algebra.lmul ℤ_[r] (OL r A) (AdjoinRoot.of _ (lamO r) * w) =
        (Algebra.lmul ℤ_[r] (OL r A) (AdjoinRoot.of _ (lamO r))).comp (Algebra.lmul ℤ_[r] (OL r A) w) from
          LinearMap.ext fun x => by change (AdjoinRoot.of _ (lamO r) * w) * x = AdjoinRoot.of _ (lamO r) * (w * x); ring,
      LinearMap.det_comp, hdet_lam] at hev
    have hdet_w_u : IsUnit (LinearMap.det (Algebra.lmul ℤ_[r] (OL r A) w)) := by
      obtain ⟨w', hw'⟩ := hw.exists_right_inv
      refine isUnit_iff_exists_inv.mpr ⟨LinearMap.det (Algebra.lmul ℤ_[r] (OL r A) w'), ?_⟩
      rw [← LinearMap.det_comp, show (Algebra.lmul ℤ_[r] (OL r A) w).comp (Algebra.lmul ℤ_[r] (OL r A) w') =
          LinearMap.id from LinearMap.ext fun x => by
            change w * (w' * x) = x; rw [← mul_assoc, hw', one_mul], LinearMap.det_id]
    exact ⟨LinearMap.det (Algebra.lmul ℤ_[r] (OL r A) w), hdet_w_u, hev⟩
  -- 3. `u₀.map toZMod = (X + C A)^(2 * (r - 1))`: strictly lower-triangular in `b` reindexed by `eOrd`!
  have hmod : u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (2 * (r - 1)) := by
    set M := LinearMap.toMatrix b b (Algebra.lmul ℤ_[r] (OL r A) (αO + (A : OL r A)))
    have hM_lt : ∀ p q : Fin (r - 1) × Fin 2, (p.1 : ℕ) ≤ (q.1 : ℕ) → PadicInt.toZMod (M p q) = 0 := by
      intro p q hpq
      have hdvd_q : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r ^ ((q.1 : ℕ) + 1)) ∣
          (αO + (A : OL r A)) * b q := by
        rw [hα]
        rcases q with ⟨qj, qb⟩
        fin_cases qb <;> dsimp only
        · change AdjoinRoot.of _ (lamO r ^ ((qj : ℕ) + 1)) ∣ AdjoinRoot.of _ (lamO r) * w * b (qj, 0)
          have hp : lamO r ^ ((qj : ℕ) + 1) = lamO r ^ (qj : ℕ) * lamO r := pow_succ _ _
          rw [hb0, hp, map_mul]; exact ⟨w, by ring⟩
        · change AdjoinRoot.of _ (lamO r ^ ((qj : ℕ) + 1)) ∣ AdjoinRoot.of _ (lamO r) * w * b (qj, 1)
          have hp : lamO r ^ ((qj : ℕ) + 1) = lamO r ^ (qj : ℕ) * lamO r := pow_succ _ _
          rw [hb1, hp, map_mul]; exact ⟨w * OL.s r A, by ring⟩
      have hre_dvd : lamO r ^ ((q.1 : ℕ) + 1) ∣ OL.re r A ((αO + (A : OL r A)) * b q) := by
        obtain ⟨z, hz⟩ := hdvd_q
        rw [hz]
        have hsm : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r ^ ((q.1 : ℕ) + 1)) * z =
            (lamO r ^ ((q.1 : ℕ) + 1)) • z := by rw [Algebra.smul_def]; rfl
        rw [hsm, LinearMap.map_smul, smul_eq_mul]
        exact dvd_mul_right _ _
      have him_dvd : lamO r ^ ((q.1 : ℕ) + 1) ∣ OL.im r A ((αO + (A : OL r A)) * b q) := by
        obtain ⟨z, hz⟩ := hdvd_q
        rw [hz]
        have hsm : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r ^ ((q.1 : ℕ) + 1)) * z =
            (lamO r ^ ((q.1 : ℕ) + 1)) • z := by rw [Algebra.smul_def]; rfl
        rw [hsm, LinearMap.map_smul, smul_eq_mul]
        exact dvd_mul_right _ _
      have hrepr_zero : ∀ (y : OR r) (k : ℕ) (hk : k ≤ r - 1), lamO r ^ k ∣ y →
          ∀ d (hd : d < k), PadicInt.toZMod ((orLamOBasis r).repr y ⟨d, by omega⟩) = 0 := by
        intro y k hk hdvd
        refine or_sum_lamO_coeff_toZMod_eq_zero r h3 (fun j => (orLamOBasis r).repr y j) hk fun d hdk => ?_
        have hsum : ∑ j : Fin (r - 1), (orLamOBasis r).repr y j • lamO r ^ (j : ℕ) = y := by
          convert (orLamOBasis r).sum_repr y using 2 with j; rw [orLamOBasis_apply]
        rw [hsum]
        exact (lamO_pow_dvd_iff_coeffPi r h3 hk y).mp hdvd d hdk
      rcases p with ⟨pj, pb⟩
      dsimp only [M]; rw [LinearMap.toMatrix_apply]
      change PadicInt.toZMod (b.repr ((αO + (A : OL r A)) * b q) (pj, pb)) = 0
      fin_cases pb <;> dsimp only
      · change PadicInt.toZMod (b.repr ((αO + (A : OL r A)) * b q) (pj, 0)) = 0
        dsimp only at hpq
        rw [(hM_eq _ pj).1]; exact hrepr_zero _ ((q.1 : ℕ) + 1) q.1.isLt hre_dvd pj.val (by omega)
      · change PadicInt.toZMod (b.repr ((αO + (A : OL r A)) * b q) (pj, 1)) = 0
        dsimp only at hpq
        rw [(hM_eq _ pj).2]; exact hrepr_zero _ ((q.1 : ℕ) + 1) q.1.isLt him_dvd pj.val (by omega)
    have hMα : LinearMap.toMatrix b b (Algebra.lmul ℤ_[r] (OL r A) αO) =
        M - (A : ℤ_[r]) • (1 : Matrix (Fin (r - 1) × Fin 2) (Fin (r - 1) × Fin 2) ℤ_[r]) := by
      rw [← LinearMap.toMatrix_id (v₁ := b), ← map_smul (LinearMap.toMatrix b b),
        ← map_sub (LinearMap.toMatrix b b)]
      congr 1
      exact LinearMap.ext fun x => by
        change αO * x = (αO + (A : OL r A)) * x - (A : ℤ_[r]) • x
        rw [Algebra.smul_def, hA_ol]; ring
    rw [show u₀ = (LinearMap.toMatrix b b (Algebra.lmul ℤ_[r] (OL r A) αO)).charpoly from
        (LinearMap.charpoly_toMatrix _ b).symm,
      ← Matrix.charpoly_map]
    unfold Matrix.charpoly Matrix.charmatrix
    set N : Matrix (Fin (r - 1) × Fin 2) (Fin (r - 1) × Fin 2) (ZMod r)[X] :=
      Matrix.scalar (Fin (r - 1) × Fin 2) X -
        ((LinearMap.toMatrix b b (Algebra.lmul ℤ_[r] (OL r A) αO)).map PadicInt.toZMod).map C
    let eOrd : Fin (2 * (r - 1)) ≃ Fin (r - 1) × Fin 2 :=
      { toFun := fun n => (⟨n.val / 2, by omega⟩, ⟨n.val % 2, Nat.mod_lt _ two_pos⟩)
        invFun := fun p => ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
        left_inv := fun n => Fin.ext (by dsimp; omega)
        right_inv := fun ⟨p1, p2⟩ => by
          have := p2.isLt
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
    have hdet_eq : N.det = (N.submatrix eOrd eOrd).det := (Matrix.det_reindex_self eOrd.symm N).symm
    have hlt' : (N.submatrix eOrd eOrd).IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      have hne : eOrd i ≠ eOrd j := fun h => ne_of_lt hij (eOrd.injective h)
      have h1le : ((eOrd i).1 : ℕ) ≤ ((eOrd j).1 : ℕ) :=
        Nat.div_le_div_right (le_of_lt hij)
      change N (eOrd i) (eOrd j) = 0
      dsimp only [N]
      rw [hMα]
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_eq_right hne, mul_zero,
        sub_zero, map_zero, hM_lt (eOrd i) (eOrd j) h1le]
    change N.det = _
    rw [hdet_eq, Matrix.det_of_isLowerTriangular _ hlt']
    calc ∏ i : Fin (2 * (r - 1)), N (eOrd i) (eOrd i)
        = ∏ _i : Fin (2 * (r - 1)), (X + C (A : ZMod r)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [N]
            rw [hMα]
            simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
              Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true, mul_one, map_sub,
              map_intCast, hM_lt (eOrd i) (eOrd i) le_rfl, zero_sub, C_neg, sub_neg_eq_add]
      _ = (X + C (A : ZMod r)) ^ (2 * (r - 1)) := by rw [Finset.prod_const, Finset.card_fin]
  exact ⟨u₀, hu₀_m, hu₀_deg, hu₀_root, hev_negA, hmod⟩

/-- `coeffPi r 0` is multiplicative on `TruncR r (ZMod r)`. -/
theorem coeffPi_zero_mul (h3 : 3 ≤ r) (x y : TruncR r (ZMod r)) :
    coeffPi r 0 (x * y) = coeffPi r 0 x * coeffPi r 0 y :=
  coeffN_zero_mul (r - 1) (by omega) x y

/-- `coeffPi r 0 (modR r h3 (zetaO r ^ j)) = 1` for all `j : ℕ`. -/
theorem coeffPi_zero_modR_zetaO_pow (h3 : 3 ≤ r) (j : ℕ) :
    coeffPi r 0 (modR r h3 (zetaO r ^ j)) = 1 := by
  have hz1 : coeffPi r 0 (modR r h3 (zetaO r)) = 1 := by
    have hlam0 : coeffPi r 0 (modR r h3 (lamO r)) = 0 :=
      (lamO_pow_dvd_iff_coeffPi r h3 (by omega) (lamO r)).mp (by rw [pow_one]) 0 one_pos
    have hzeta : zetaO r = 1 - lamO r := by rw [lamO]; ring
    rw [hzeta, map_sub, map_one, map_sub, hlam0, sub_zero, coeffPi, coeffN_one (r - 1) (by omega),
      ite_eq_left rfl]
  induction j with
  | zero => rw [pow_zero, map_one, coeffPi, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
  | succ j ihj =>
    rw [pow_succ, map_mul, coeffPi_zero_mul r h3, ihj, hz1, mul_one]

/-- Helper: `aeval α f` lies in `Algebra.adjoin K {α}`. -/
theorem aeval_mem_adjoin_singleton' {K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
    (α : L) (f : K[X]) : aeval α f ∈ Algebra.adjoin K ({α} : Set L) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton α)) n)

/-- Helper: algebraic simplification of `aeval α S_u` in the `δ = -1` case. -/
theorem eval_S_u_neg (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (hA_ne : A ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ : ℤ_[r]ˣ)
    (hρ : (ρ : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]))
    (i : Fin ((r - 1) / 2)) (m k M : ℕ)
    (inv_v : ℚ_[r][X])
    (hβ_ne : embOR r (cuspPtYNeg r h3 A hA0 hq ρ (cuspParamNeg r i)) ≠ 0)
    (hinv_v_eq : aeval (embOR r (zetaO r ^ k * (-(A : OR r) + lamO r * cuspParamNeg r i))) inv_v =
      (embOR r (cuspPtYNeg r h3 A hA0 hq ρ (cuspParamNeg r i)))⁻¹) :
    let t₀ := cuspParamNeg r i
    let xO := -(A : OR r) + lamO r * t₀
    let wO := cuspInvSqrtOR r h3 A hA0 hq t₀
    let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
    let vO := iq • wO ^ 2
    let α := embOR r (zetaO r ^ k * xO)
    aeval α (∑ j ∈ range M, C (cCoeffQ r m j * (A : ℚ_[r]) ^ j) * X ^ m * inv_v ^ (2 * j + 1)) =
      zetaL r ^ (m * k) *
        ((embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ *
          embOR r (xO ^ m * wO) *
          ∑ j ∈ range M,
            algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
              embOR r vO ^ j) := by
  intro t₀ xO wO iq vO α
  set yO : OR r := cuspPtYNeg r h3 A hA0 hq ρ t₀
  set β : Kl r := embOR r yO
  have hβ_inv : β⁻¹ = (embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ * embOR r wO := by
    have hyw : yO * wO = (ρ : ℤ_[r]) • gaussSumOR r := by
      dsimp only [yO, cuspPtYNeg]
      have hw2 := cuspInvSqrtOR_sq_mul r h3 A hA0 hq t₀
      calc ((ρ : ℤ_[r]) • gaussSumOR r) * ((iq • cuspYOR r h3 A hA0 t₀) * wO) * wO
          = ((ρ : ℤ_[r]) • gaussSumOR r) * (wO ^ 2 * (iq • cuspYOR r h3 A hA0 t₀)) := by ring
        _ = (ρ : ℤ_[r]) • gaussSumOR r := by rw [hw2, mul_one]
    have hρg_ne : embOR r ((ρ : ℤ_[r]) • gaussSumOR r) ≠ 0 := by
      intro h0
      have h1 := congrArg (embOR r) hyw
      rw [map_mul, h0] at h1
      exact hβ_ne ((mul_eq_zero.mp h1).resolve_right fun hw0 => by
        have h2 := congrArg (embOR r) (cuspInvSqrtOR_sq_mul r h3 A hA0 hq t₀)
        rw [map_mul, map_pow, hw0, zero_pow two_ne_zero, zero_mul, map_one] at h2
        exact zero_ne_one h2)
    have hmul : β * ((embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ * embOR r wO) = 1 := by
      calc embOR r yO * ((embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ * embOR r wO)
          = (embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ * embOR r (yO * wO) := by rw [map_mul]; ring
        _ = 1 := by rw [hyw, inv_mul_cancel₀ hρg_ne]
    exact mul_left_cancel₀ hβ_ne (by rw [mul_inv_cancel₀ hβ_ne, hmul])
  have hA_βinv2 : (A : Kl r) * β⁻¹ ^ 2 = (-(r : Kl r))⁻¹ * embOR r vO := by
    have hρg_sq : ((ρ : ℤ_[r]) • gaussSumOR r) ^ 2 =
        -(r : OR r) * (A : OR r) * (fermatQuotient r A : OR r) := by
      have hpm_int : legendreSym r (-1) * legendreSym r (-1) = 1 := by
        rw [← legendreSym.mul, neg_one_mul, neg_neg]; simp
      have hpm : (legendreSym r (-1) : OR r) * (legendreSym r (-1) : OR r) = 1 := by
        rw [← Int.cast_mul, hpm_int, Int.cast_one]
      rw [_root_.smul_pow, hρ, gaussSumOR_sq r h3, Algebra.smul_def, map_mul, map_mul, map_neg,
        map_intCast, map_intCast, map_intCast]
      calc -(legendreSym r (-1) : OR r) * (A : OR r) * (fermatQuotient r A : OR r) *
              ((legendreSym r (-1) : OR r) * (r : OR r))
          = -(((legendreSym r (-1) : OR r) * (legendreSym r (-1) : OR r)) *
              (r : OR r) * (A : OR r) * (fermatQuotient r A : OR r)) := by ring
        _ = -(r : OR r) * (A : OR r) * (fermatQuotient r A : OR r) := by rw [hpm]; ring
    have hρg_K : embOR r ((ρ : ℤ_[r]) • gaussSumOR r) ^ 2 =
        -(r : Kl r) * (A : Kl r) * (fermatQuotient r A : Kl r) := by
      rw [← map_pow, hρg_sq, map_mul, map_mul, map_neg, map_natCast, map_intCast, map_intCast]
    have hqiq : (fermatQuotient r A : Kl r) * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r]) = 1 := by
      have h1 : (fermatQuotient r A : ℤ_[r]) * iq = 1 := mul_padicInv r _ (by rwa [map_intCast])
      have h2 := congrArg (fun z : ℤ_[r] => algebraMap ℚ_[r] (Kl r) (z : ℚ_[r])) h1
      rw [PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_one, map_mul, map_intCast, map_one] at h2
      exact h2
    have hne_q : (fermatQuotient r A : Kl r) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hqiq; exact zero_ne_one hqiq
    have hne_A : (A : Kl r) ≠ 0 := Int.cast_ne_zero.mpr hA_ne
    have hne_r : (-(r : Kl r)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hr.out.ne_zero)
    have hinv_sq : (A : Kl r) * (embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ ^ 2 =
        (-(r : Kl r))⁻¹ * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r]) := by
      rw [inv_pow, hρg_K]
      apply mul_left_cancel₀ (mul_ne_zero hne_r (mul_ne_zero hne_A hne_q))
      calc (-(r : Kl r) * ((A : Kl r) * (fermatQuotient r A : Kl r))) *
              ((A : Kl r) * (-(r : Kl r) * (A : Kl r) * (fermatQuotient r A : Kl r))⁻¹)
          = (A : Kl r) * ((-(r : Kl r) * (A : Kl r) * (fermatQuotient r A : Kl r)) *
              (-(r : Kl r) * (A : Kl r) * (fermatQuotient r A : Kl r))⁻¹) := by ring
        _ = (A : Kl r) := by
              rw [mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hne_r hne_A) hne_q), mul_one]
        _ = (A : Kl r) * (-(r : Kl r) * (-(r : Kl r))⁻¹) *
              ((fermatQuotient r A : Kl r) * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r])) := by
              rw [mul_inv_cancel₀ hne_r, hqiq, mul_one, mul_one]
        _ = (-(r : Kl r) * ((A : Kl r) * (fermatQuotient r A : Kl r))) *
              ((-(r : Kl r))⁻¹ * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r])) := by ring
    have hvO_emb : embOR r vO = algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r]) * embOR r wO ^ 2 := by
      dsimp only [vO]; rw [Algebra.smul_def, map_mul, embOR_algebraMap, map_pow]
    rw [hβ_inv, mul_pow, ← mul_assoc, hinv_sq, hvO_emb, mul_assoc]
  have hα_pow : α ^ m = zetaL r ^ (m * k) * embOR r xO ^ m := by
    dsimp only [α]
    rw [map_mul, map_pow, embOR_zetaO, mul_pow, ← pow_mul, mul_comm k m]
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hpowj : (A : Kl r) ^ j * β⁻¹ ^ (2 * j + 1) =
      β⁻¹ * ((A : Kl r) * β⁻¹ ^ 2) ^ j := by
    rw [pow_succ', pow_mul, mul_pow]; ring
  rw [map_mul (aeval α), map_mul (aeval α), aeval_C, map_pow (aeval α), aeval_X,
    map_pow (aeval α), hinv_v_eq, hα_pow,
    map_mul (algebraMap ℚ_[r] (Kl r)), map_pow (algebraMap ℚ_[r] (Kl r)),
    map_intCast (algebraMap ℚ_[r] (Kl r)),
    map_mul (embOR r), map_pow (embOR r) xO m, map_mul (algebraMap ℚ_[r] (Kl r)),
    map_pow (algebraMap ℚ_[r] (Kl r)), map_neg (algebraMap ℚ_[r] (Kl r)),
    map_inv₀ (algebraMap ℚ_[r] (Kl r)), map_natCast (algebraMap ℚ_[r] (Kl r))]
  calc (algebraMap ℚ_[r] (Kl r)) (cCoeffQ r m j) * (A : Kl r) ^ j *
          (zetaL r ^ (m * k) * embOR r xO ^ m) * β⁻¹ ^ (2 * j + 1)
      = (algebraMap ℚ_[r] (Kl r)) (cCoeffQ r m j) * zetaL r ^ (m * k) * embOR r xO ^ m *
          ((A : Kl r) ^ j * β⁻¹ ^ (2 * j + 1)) := by ring
    _ = (algebraMap ℚ_[r] (Kl r)) (cCoeffQ r m j) * zetaL r ^ (m * k) * embOR r xO ^ m *
          (β⁻¹ * ((A : Kl r) * β⁻¹ ^ 2) ^ j) := by rw [hpowj]
    _ = zetaL r ^ (m * k) *
          ((embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ * (embOR r xO ^ m * embOR r wO) *
            ((algebraMap ℚ_[r] (Kl r)) (cCoeffQ r m j) * (-(r : Kl r)⁻¹) ^ j * embOR r vO ^ j)) := by
          rw [hA_βinv2, inv_neg, mul_pow, hβ_inv]; ring

/-- Galois-orbit identification for a `Kl r`-rational point `(α, β)` generating `Kl r` over `ℚ_[r]`. -/
theorem trG_ofPoint_eq_mumford (A : ℤ) (hA_ne : A ≠ 0)
    (α β : Kl r) (u v : ℚ_[r][X])
    (hu_m : u.Monic) (hu_deg : u.natDegree = r - 1)
    (hα_root : aeval α u = 0) (hv_α : aeval α v = β)
    (hsurj_α : ∀ z : Kl r, ∃ f : ℚ_[r][X], aeval α f = z) :
    haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) hA_ne
    haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
    trG r A (Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kl r)) α β)) =
      Compl.of r _ (bcQ r A (coordCls r A (mumfordCoordIdeal r A u v))) := by
  classical
  haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) hA_ne
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
  rw [trG_apply]
  have hterm_sLs : ∀ σ : (ZMod r)ˣ, sLs r A σ (Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kl r)) α β)) =
      Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kl r)) (autL r σ α) (autL r σ β)) := fun σ => by
    change Compl.map r (gL r A σ) (Compl.of r _ _) = _
    rw [Compl.map_of_apply]
    congr 1
    change JmapInt r A (autL r σ : Kl r →+* Kl r) (ofPoint α β) = _
    rw [JmapInt_ofPoint_eq]; rfl
  simp_rw [hterm_sLs]
  rw [← map_sum (Compl.of r (J (Kl r) r (A : Kl r)))]
  congr 1
  have hα_inj : Function.Injective (fun σ : (ZMod r)ˣ => autL r σ α) := by
    intro σ τ heq
    dsimp only at heq
    have hall : ∀ z : Kl r, autL r σ z = autL r τ z := fun z => by
      obtain ⟨f, rfl⟩ := hsurj_α z
      rw [← aeval_algHom_apply (autL r σ), ← aeval_algHom_apply (autL r τ), heq]
    have hz := hall (zetaL r)
    rw [autL_zeta, autL_zeta] at hz
    have hval : ((σ : ZMod r).val) = ((τ : ZMod r).val) :=
      (zetaL_prim r).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hz
    exact Units.ext (by
      rw [← ZMod.natCast_zmod_val (σ : ZMod r), ← ZMod.natCast_zmod_val (τ : ZMod r), hval])
  have hu_split : u.map (algebraMap ℚ_[r] (Kl r)) = ∏ σ : (ZMod r)ˣ, (X - C (autL r σ α)) := by
    have hprod_m : (∏ σ : (ZMod r)ˣ, (X - C (autL r σ α))).Monic :=
      monic_prod_of_monic _ _ fun σ _ => monic_X_sub_C _
    have hprod_deg : (∏ σ : (ZMod r)ˣ, (X - C (autL r σ α))).natDegree = r - 1 := by
      rw [natDegree_prod_of_monic _ _ fun σ _ => monic_X_sub_C _]
      simp [ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
    have hprod_dvd : ∏ σ : (ZMod r)ˣ, (X - C (autL r σ α)) ∣ u.map (algebraMap ℚ_[r] (Kl r)) := by
      refine Finset.prod_dvd_of_coprime (fun σ _ τ _ hne => ?_) (fun σ _ => ?_)
      · exact isCoprime_X_sub_C_of_ne (fun h => hne (hα_inj h))
      · rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
        have h1 := congrArg (autL r σ) hα_root
        rw [map_zero, ← aeval_algHom_apply (autL r σ)] at h1
        exact h1
    exact eq_of_monic_of_dvd_of_natDegree_le hprod_m (hu_m.map _) hprod_dvd
      (by rw [hu_m.natDegree_map, hu_deg, hprod_deg])
  have hprod_ideal : ∏ σ : (ZMod r)ˣ, pointIdeal (ℓ := r) (A := (A : Kl r)) (autL r σ α) (autL r σ β) =
      Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u.map (algebraMap ℚ_[r] (Kl r))),
        CoordRing.y (Kl r) r (A : Kl r) -
          AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v.map (algebraMap ℚ_[r] (Kl r)))} :
        Set (CoordRing (Kl r) r (A : Kl r))) := by
    have hcongr : ∀ σ : (ZMod r)ˣ,
        pointIdeal (ℓ := r) (A := (A : Kl r)) (autL r σ α) (autL r σ β) =
        Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (X - C (autL r σ α)),
          CoordRing.y (Kl r) r (A : Kl r) -
            AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v.map (algebraMap ℚ_[r] (Kl r)))} :
          Set (CoordRing (Kl r) r (A : Kl r))) := fun σ => by
      refine ideal_span_pair_congr_v r ?_
      rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, eval_map, ← aeval_def]
      have h1 := congrArg (autL r σ) hv_α
      rw [← aeval_algHom_apply (autL r σ)] at h1
      rw [h1, sub_self]
    calc ∏ σ : (ZMod r)ˣ, pointIdeal (ℓ := r) (A := (A : Kl r)) (autL r σ α) (autL r σ β)
        = ∏ σ : (ZMod r)ˣ, Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (X - C (autL r σ α)),
            CoordRing.y (Kl r) r (A : Kl r) -
              AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v.map (algebraMap ℚ_[r] (Kl r)))} :
            Set (CoordRing (Kl r) r (A : Kl r))) := Finset.prod_congr rfl fun σ _ => hcongr σ
      _ = Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (∏ σ : (ZMod r)ˣ, (X - C (autL r σ α))),
            CoordRing.y (Kl r) r (A : Kl r) -
              AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v.map (algebraMap ℚ_[r] (Kl r)))} :
            Set (CoordRing (Kl r) r (A : Kl r))) :=
          ideal_span_pair_prod_eq r _ _ _ fun σ _ τ _ hne => isCoprime_X_sub_C_of_ne (fun h => hne (hα_inj h))
      _ = _ := by rw [← hu_split]
  have hprod_ne : ∏ σ : (ZMod r)ˣ, pointIdeal (ℓ := r) (A := (A : Kl r)) (autL r σ α) (autL r σ β) ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => pointIdeal_ne_bot _ _
  have hlhs_cg : ∑ σ : (ZMod r)ˣ, ofPoint (ℓ := r) (A := (A : Kl r)) (autL r σ α) (autL r σ β) =
      Additive.ofMul (ClassGroup.mk0
        ⟨∏ σ : (ZMod r)ˣ, pointIdeal (ℓ := r) (A := (A : Kl r)) (autL r σ α) (autL r σ β),
          mem_nonZeroDivisors_iff_ne_zero.mpr hprod_ne⟩) :=
    sum_ofMul_mk0 Finset.univ
      (fun σ : (ZMod r)ˣ => pointIdeal (ℓ := r) (A := (A : Kl r)) (autL r σ α) (autL r σ β))
      (fun σ => pointIdeal_ne_bot _ _)
  rw [hlhs_cg]
  unfold bcQ coordCls
  rw [dite_eq_left (mumfordCoordIdeal_ne_bot r A u v), JmapInt_eq]
  have hI'_ne : Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u.map (algebraMap ℚ_[r] (Kl r))),
      CoordRing.y (Kl r) r (A : Kl r) -
        AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v.map (algebraMap ℚ_[r] (Kl r)))} :
      Set (CoordRing (Kl r) r (A : Kl r))) ≠ ⊥ := by
    rw [← hprod_ideal]; exact hprod_ne
  change _ = JmapEq (ℓ := r) (algebraMap ℚ_[r] (Kl r)) (A : ℚ_[r]) (A : Kl r)
      (map_intCast (algebraMap ℚ_[r] (Kl r)) A)
      (Additive.ofMul (ClassGroup.mk0 ⟨Ideal.span {AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u,
        CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v},
        mem_nonZeroDivisors_iff_ne_zero.mpr (mumfordCoordIdeal_ne_bot r A u v)⟩))
  rw [JmapEq_span_pair r (algebraMap ℚ_[r] (Kl r)) (A : ℚ_[r]) (A : Kl r)
    (map_intCast (algebraMap ℚ_[r] (Kl r)) A) u v
    (mumfordCoordIdeal_ne_bot r A u v) hI'_ne]
  congr 2
  exact Subtype.ext hprod_ideal

/-- Action of `zLsEnd r A ^ n` on `Compl.of (ofPoint x y)`. -/
theorem zLsEnd_pow_ofPoint (A : ℤ) (hA_ne : A ≠ 0) (x y : Kl r) (n : ℕ) :
    haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
    (zLsEnd r A ^ n) (Compl.of r (J (Kl r) r (A : Kl r)) (ofPoint x y)) =
      Compl.of r (J (Kl r) r (A : Kl r)) (ofPoint (zetaL r ^ n * x) y) := by
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [pow_succ']
    change zLsEnd r A ((zLsEnd r A ^ n) _) = _
    rw [ihn]
    let f : J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r) := TL r A
    change Compl.map r f (Compl.of r _ _) = _
    rw [Compl.map_of_apply]
    congr 1
    change J.zeta (A := (A : Kl r)) (zetaL r) (zetaL_prim r).pow_eq_one (ofPoint (zetaL r ^ n * x) y) = _
    rw [J.zeta_ofPoint, pow_succ', mul_assoc]

/-- Helper: moving construction `pZ := u₀ - v₀`, `qZ := 1`, `h₀` for the `δ = -1` case. -/
theorem cuspNeg_moving_data (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0)
    (u₀ v₀ : ℤ_[r][X]) (hu₀_m : u₀.Monic) (hu₀_deg : u₀.natDegree = r - 1)
    (u_n : ℤ_[r]) (hu_n : IsUnit u_n) (hu₀_ev : u₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) * u_n)
    (hu₀_mod : u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (r - 1))
    (hv₀_deg : v₀.natDegree < r - 1) (hv₀_ev_r : (r : ℤ_[r]) ∣ v₀.eval (-(A : ℤ_[r])))
    (hudvd : u₀.map PadicInt.Coe.ringHom ∣ X ^ r + C (A : ℚ_[r]) - (v₀.map PadicInt.Coe.ringHom) ^ 2) :
    let pZ : ℤ_[r][X] := u₀ - v₀
    let qZ : ℤ_[r][X] := 1
    ∃ h₀ : ℤ_[r][X], h₀.Monic ∧ IsUnit (h₀.eval (-(A : ℤ_[r]))) ∧
      pZ ^ 2 - qZ ^ 2 * (X ^ r + C (A : ℤ_[r])) = u₀ * h₀ ∧
      u₀.map PadicInt.Coe.ringHom ∣
        pZ.map PadicInt.Coe.ringHom + qZ.map PadicInt.Coe.ringHom * (v₀.map PadicInt.Coe.ringHom) := by
  have hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
  have hA_ndvd : ¬(r : ℤ) ∣ A := not_dvd_of_legendre r hA
  intro pZ qZ
  set u : ℚ_[r][X] := u₀.map PadicInt.Coe.ringHom
  set v : ℚ_[r][X] := v₀.map PadicInt.Coe.ringHom
  set UZ : ℤ_[r][X] := X ^ r + C (A : ℤ_[r])
  have hv₀_deg_lt : v₀.degree < u₀.degree := by
    by_cases hv0 : v₀ = 0
    · rw [hv0, degree_zero]; exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hu₀_m.ne_zero)
    · rw [degree_eq_natDegree hv0, degree_eq_natDegree hu₀_m.ne_zero, hu₀_deg]
      exact WithBot.coe_lt_coe.mpr hv₀_deg
  have hpZ_m : pZ.Monic := hu₀_m.sub_of_left hv₀_deg_lt
  have hpZ_deg : pZ.natDegree = r - 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hu₀_deg]; exact hv₀_deg), hu₀_deg]
  have hnorm_m : (pZ ^ 2 - qZ ^ 2 * UZ).Monic := by
    rw [show qZ = 1 from rfl, one_pow, one_mul]
    refine (hpZ_m.pow 2).sub_of_left ?_
    have hdeg1 : (pZ ^ 2).natDegree = 2 * (r - 1) := by rw [hpZ_m.natDegree_pow, hpZ_deg]
    have hdeg2 : UZ.natDegree = r := natDegree_X_pow_add_C
    have hlt_nat : UZ.natDegree < (pZ ^ 2).natDegree := by rw [hdeg1, hdeg2]; omega
    rw [degree_eq_natDegree (monic_X_pow_add_C _ hr.out.ne_zero).ne_zero,
      degree_eq_natDegree (hpZ_m.pow 2).ne_zero]
    exact WithBot.coe_lt_coe.mpr hlt_nat
  have hu_dvd_norm : u ∣ (pZ ^ 2 - qZ ^ 2 * UZ).map PadicInt.Coe.ringHom := by
    have hmap : (pZ ^ 2 - qZ ^ 2 * UZ).map PadicInt.Coe.ringHom = (u - v) ^ 2 - (X ^ r + C (A : ℚ_[r])) := by
      simp [pZ, qZ, UZ, u, v, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add]
    rw [hmap]
    obtain ⟨w, hw⟩ := hudvd
    exact ⟨u - 2 * v - w, by linear_combination -hw⟩
  have hu₀_prim : u₀.map PadicInt.toZMod ≠ 0 := by
    rw [hu₀_mod]; exact pow_ne_zero _ (monic_X_add_C (A : ZMod r)).ne_zero
  obtain ⟨w_h, hw_h⟩ := hu_dvd_norm
  obtain ⟨h₀, -, hnormZ⟩ := gauss_dvd_padicInt r (fZ := pZ ^ 2 - qZ ^ 2 * UZ) hu₀_prim hw_h
  have hh₀_m : h₀.Monic := by
    have hlc := congrArg leadingCoeff hnormZ
    rw [hnorm_m.leadingCoeff, leadingCoeff_mul, hu₀_m.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hh₀_u : IsUnit (h₀.eval (-(A : ℤ_[r]))) := by
    have hev := congrArg (eval (-(A : ℤ_[r]))) hnormZ
    rw [eval_sub, eval_pow, eval_mul, eval_pow, eval_one, one_pow, one_mul, eval_mul, hu₀_ev] at hev
    have hp_ev_r : (r : ℤ_[r]) ∣ pZ.eval (-(A : ℤ_[r])) := by
      dsimp only [pZ]; rw [eval_sub, hu₀_ev]
      exact dvd_sub (dvd_mul_right _ _) hv₀_ev_r
    obtain ⟨cp, hcp⟩ := hp_ev_r
    have hc_eq : ((-A) ^ r + A : ℤ) = -(r : ℤ) * A * fermatQuotient r A := cusp_const_eq hA_ndvd
    have hUZ_ev : UZ.eval (-(A : ℤ_[r])) = -(r : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) := by
      dsimp only [UZ]; simp only [eval_add, eval_pow, eval_X, eval_C]
      have h1 : (-(A : ℤ_[r])) ^ r + (A : ℤ_[r]) = (((-A) ^ r + A : ℤ) : ℤ_[r]) := by push_cast; rfl
      rw [h1, hc_eq]; push_cast; ring
    rw [hcp, hUZ_ev] at hev
    have hcancel : u_n * h₀.eval (-(A : ℤ_[r])) =
        (r : ℤ_[r]) * cp ^ 2 + (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.out.ne_zero) (by linear_combination -hev)
    have hprod_u : IsUnit (u_n * h₀.eval (-(A : ℤ_[r]))) := by
      rw [hcancel, padic_isUnit_iff_toZMod, map_add, map_mul, map_natCast, ZMod.natCast_self,
        zero_mul, zero_add, map_mul, map_intCast, map_intCast]
      exact mul_ne_zero hA0 hq
    exact isUnit_of_mul_isUnit_right hprod_u
  have hpq_u : u ∣ pZ.map PadicInt.Coe.ringHom + qZ.map PadicInt.Coe.ringHom * v := by
    have hmap : pZ.map PadicInt.Coe.ringHom + qZ.map PadicInt.Coe.ringHom * v = u := by
      simp [pZ, qZ, u, v, Polynomial.map_sub]
    rw [hmap]
  exact ⟨h₀, hh₀_m, hh₀_u, hnormZ, hpq_u⟩

/-- **Case `δ = -1` evaluation of `D.L (trG ((zLsEnd ^ k) cuspGenNeg)) m` for `k ∈ Icc 1 (r - 1)`:**
directly in terms of `cCoeffQ`, `cuspInvSqrtOR`, and `embOR (ρ • gaussSumOR r)`. -/
theorem eval_trG_cuspGenNeg (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A)
    (ρ : ℤ_[r]ˣ)
    (hρ : (ρ : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]))
    (i : Fin ((r - 1) / 2)) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    {k : ℕ} (hk : k ∈ Icc 1 (r - 1))
    (B M : ℕ) (hM : (B + 2) * r ≤ M) :
    let h3 : 3 ≤ r := by omega
    let hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
    let t₀ := cuspParamNeg r i
    let xO := -(A : OR r) + lamO r * t₀
    let wO := cuspInvSqrtOR r h3 A hA0 hq t₀
    let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
    let vO := iq • wO ^ 2
    ∃ err : ℤ_[r], (r : ℤ_[r]) ^ B ∣ err ∧
      (D.L (trG r A ((zLsEnd r A ^ k) (cuspGenNeg r h3 A hA0 hq ρ i))) m : ℚ_[r]) =
        Algebra.trace ℚ_[r] (Kl r)
          (zetaL r ^ (m * k) *
            ((embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ *
              embOR r (xO ^ m * wO) *
              ∑ j ∈ range M,
                algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
                  embOR r vO ^ j)) +
        (err : ℚ_[r]) := by
  classical
  intro h3 hA0 t₀ xO wO iq vO
  have hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) hA_ne
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
  haveI : Module.Finite ℚ_[r] (Kl r) := ((zetaL_prim r).powerBasis ℚ_[r]).finite
  set yO : OR r := cuspPtYNeg r h3 A hA0 hq ρ t₀
  set αO : OR r := zetaO r ^ k * xO
  have hyO_sq : yO ^ 2 = xO ^ r + (A : OR r) := cuspPtYNeg_sq r h3 A hA0 hq ρ hρ t₀
  have hαO_curve : yO ^ 2 = αO ^ r + (A : OR r) := by
    dsimp only [αO]
    rw [mul_pow, ← pow_mul, mul_comm k r, pow_mul, zetaO_pow, one_pow, one_mul, hyO_sq]
  have h1_sub_zk : 1 - zetaO r ^ k = lamO r * ∑ j ∈ range k, zetaO r ^ j := by
    rw [lamO, mul_comm]; exact (geom_sum_mul_neg (zetaO r) k).symm
  set w_α : OR r := (A : OR r) * (∑ j ∈ range k, zetaO r ^ j) + zetaO r ^ k * t₀
  have hα_eq : αO + (A : OR r) = lamO r * w_α := by
    dsimp only [αO, xO, w_α]
    linear_combination (A : OR r) * h1_sub_zk
  have hw_α_u : IsUnit w_α := by
    refine isUnit_or_of_coeffPi_zero_ne r h3 w_α ?_
    have ht₀_zero : coeffPi r 0 (modR r h3 t₀) = 0 := by
      dsimp only [t₀, cuspParamNeg]
      split_ifs with hi0
      · simp
      · have hi_le : (i : ℕ) ≤ r - 1 := by have := i.isLt; omega
        exact (lamO_pow_dvd_iff_coeffPi r h3 hi_le (lamO r ^ (i : ℕ))).mp dvd_rfl 0 (by omega)
    have hsum_z0 : coeffPi r 0 (modR r h3 (∑ j ∈ range k, zetaO r ^ j)) = (k : ZMod r) := by
      rw [map_sum, map_sum]
      calc ∑ j ∈ range k, coeffPi r 0 (modR r h3 (zetaO r ^ j))
          = ∑ _j ∈ range k, (1 : ZMod r) := sum_congr rfl fun j _ => coeffPi_zero_modR_zetaO_pow r h3 j
        _ = (k : ZMod r) := by rw [sum_const, card_range, nsmul_one]
    have hcoeff_w : coeffPi r 0 (modR r h3 w_α) = (A : ZMod r) * (k : ZMod r) := by
      dsimp only [w_α]
      have hA_c0 : coeffPi r 0 (modR r h3 (A : OR r)) = (A : ZMod r) := by
        rw [map_intCast,
          show (A : TruncR r (ZMod r)) = algebraMap (ZMod r) (TruncR r (ZMod r)) (A : ZMod r) from
            (map_intCast (algebraMap (ZMod r) (TruncR r (ZMod r))) A).symm,
          coeffPi, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
      rw [map_add (modR r h3), map_add (coeffPi r 0), map_mul (modR r h3), map_mul (modR r h3),
        coeffPi_zero_mul r h3, coeffPi_zero_mul r h3, ht₀_zero, mul_zero, add_zero, hA_c0, hsum_z0]
    rw [hcoeff_w]
    have hk_ne : (k : ZMod r) ≠ 0 := natCast_ne_zero' (mem_Icc.mp hk).1 (by have := (mem_Icc.mp hk).2; omega)
    exact mul_ne_zero hA0 hk_ne
  obtain ⟨u₀, hu₀_m, hu₀_deg, hu₀_root, ⟨u_n, hu_n, hu₀_ev⟩, hu₀_mod, hgen⟩ :=
    or_charpoly_and_basis_of_lamO_mul r h3 A αO w_α hα_eq hw_α_u
  set u : ℚ_[r][X] := u₀.map PadicInt.Coe.ringHom
  have hu_m : u.Monic := hu₀_m.map PadicInt.Coe.ringHom
  have hu_deg : u.natDegree = r - 1 := by rw [hu₀_m.natDegree_map, hu₀_deg]
  set α : Kl r := embOR r αO
  set β : Kl r := embOR r yO
  have hα_root : aeval α u = 0 := by
    rw [aeval_embOR_map, hu₀_root, map_zero]
  have hsurj_α : ∀ z : Kl r, ∃ f : ℚ_[r][X], aeval α f = z := by
    intro z
    obtain ⟨n, zO, hzO⟩ := exists_pow_r_mul_mem_embOR r z
    obtain ⟨fZ, -, hfZ⟩ := hgen zO
    refine ⟨C (((r : ℚ_[r]) ^ n)⁻¹) * fZ.map PadicInt.Coe.ringHom, ?_⟩
    have hrn : (r : Kl r) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hr.out.ne_zero)
    rw [map_mul, aeval_C, aeval_embOR_map, hfZ, ← hzO, map_inv₀, map_pow, map_natCast, ← mul_assoc,
      inv_mul_cancel₀ hrn, one_mul]
  have hu_eq_min : u = minpoly ℚ_[r] α := by
    have hα_int : IsIntegral ℚ_[r] α := IsIntegral.of_finite ℚ_[r] α
    have hmin_dvd : minpoly ℚ_[r] α ∣ u := minpoly.dvd ℚ_[r] α hα_root
    have hmin_deg : r - 1 ≤ (minpoly ℚ_[r] α).natDegree := by
      let eA := Algebra.adjoin.powerBasis hα_int
      have htop : (Algebra.adjoin ℚ_[r] {α} : Subalgebra ℚ_[r] (Kl r)) = ⊤ := by
        rw [eq_top_iff]; intro z _
        obtain ⟨f, rfl⟩ := hsurj_α z
        exact aeval_mem_adjoin_singleton' α f
      have hfin : Module.finrank ℚ_[r] (Algebra.adjoin ℚ_[r] ({α} : Set (Kl r))) = r - 1 := by
        rw [htop, LinearEquiv.finrank_eq Subalgebra.topEquiv.toLinearEquiv, finrank_Kl]
      have hdim : eA.dim = (minpoly ℚ_[r] α).natDegree := Algebra.adjoin.powerBasis_dim hα_int
      rw [← hdim, ← eA.finrank, hfin]
    exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα_int) hu_m
      hmin_dvd (by rw [hu_deg]; exact hmin_deg)
  have hu_irr : Irreducible u := hu_eq_min ▸ minpoly.irreducible (IsIntegral.of_finite ℚ_[r] α)
  let toKl : AdjoinRoot u →ₐ[ℚ_[r]] Kl r := AdjoinRoot.liftAlgHom u (Algebra.ofId ℚ_[r] (Kl r)) α hα_root
  have htoKl_root : toKl (AdjoinRoot.root u) = α :=
    AdjoinRoot.liftAlgHom_root u (Algebra.ofId ℚ_[r] (Kl r)) α hα_root
  have htoKl_mk : ∀ g : ℚ_[r][X], toKl (AdjoinRoot.mk u g) = aeval α g := fun g => by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul (AdjoinRoot.mk u), map_pow (AdjoinRoot.mk u),
        AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul toKl, map_pow toKl,
        map_mul (aeval α), map_pow (aeval α), aeval_C, aeval_X, htoKl_root,
        show toKl (AdjoinRoot.of u c) = algebraMap ℚ_[r] (Kl r) c from toKl.commutes c]
  have htoKl_bij : Function.Bijective toKl := by
    haveI : Fact (Irreducible u) := ⟨hu_irr⟩
    letI : Field (AdjoinRoot u) := AdjoinRoot.instField
    refine ⟨toKl.toRingHom.injective, fun z => ?_⟩
    obtain ⟨f, rfl⟩ := hsurj_α z
    exact ⟨AdjoinRoot.mk u f, htoKl_mk f⟩
  let eKl : AdjoinRoot u ≃ₐ[ℚ_[r]] Kl r := AlgEquiv.ofBijective toKl htoKl_bij
  obtain ⟨v₀, hv₀_deg, hv₀_eq⟩ := hgen yO
  set v : ℚ_[r][X] := v₀.map PadicInt.Coe.ringHom
  have hv_α : aeval α v = β := by
    dsimp only [v, α, β]; rw [aeval_embOR_map, hv₀_eq]
  have hudvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 := by
    rw [hu_eq_min]
    refine minpoly.dvd ℚ_[r] α ?_
    rw [map_sub, map_add, map_pow, map_pow, aeval_X, aeval_C, hv_α, map_intCast]
    have h := congrArg (embOR r) hαO_curve
    rw [map_pow, map_add, map_pow, map_intCast] at h
    linear_combination -h
  have hv₀_ev_r : (r : ℤ_[r]) ∣ v₀.eval (-(A : ℤ_[r])) := by
    rw [padic_dvd_iff_toZMod]
    obtain ⟨w_g, hw_g⟩ := gaussSumOR_eq_lamO_pow_g_mul_unit r h3
    have hlam_yO : lamO r ∣ yO := by
      dsimp only [yO, cuspPtYNeg]
      rw [Algebra.smul_def, hw_g, show (r - 1) / 2 = ((r - 1) / 2 - 1) + 1 by omega, pow_succ']
      exact ⟨algebraMap ℤ_[r] (OR r) (ρ : ℤ_[r]) * lamO r ^ ((r - 1) / 2 - 1) * (w_g : OR r) *
        ((iq • cuspYOR r h3 A hA0 t₀) * wO), by ring⟩
    have hyO_c0 : coeffPi r 0 (modR r h3 yO) = 0 :=
      (lamO_pow_dvd_iff_coeffPi r h3 (by omega) yO).mp (by simpa using hlam_yO) 0 one_pos
    have hα_c0 : coeffPi r 0 (modR r h3 αO) = -(A : ZMod r) := by
      have h0 : coeffPi r 0 (modR r h3 (αO + (A : OR r))) = 0 :=
        (lamO_pow_dvd_iff_coeffPi r h3 (by omega) _).mp (by rw [hα_eq, pow_one]; exact dvd_mul_right _ _) 0 one_pos
      rw [map_add, map_add, map_intCast,
        show (A : TruncR r (ZMod r)) = algebraMap (ZMod r) (TruncR r (ZMod r)) (A : ZMod r) from
          (map_intCast (algebraMap (ZMod r) (TruncR r (ZMod r))) A).symm,
        coeffPi, coeffN_of (r - 1) (by omega), ite_eq_left rfl] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hev_c0 : ∀ g : ℤ_[r][X], coeffPi r 0 (modR r h3 (aeval αO g)) = PadicInt.toZMod (g.eval (-(A : ℤ_[r]))) := by
      intro g
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ => simp only [map_add, eval_add, ih₁, ih₂]
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul (aeval αO), map_pow (aeval αO), aeval_C, aeval_X,
          map_mul (modR r h3), map_pow (modR r h3), eval_mul, eval_C, eval_pow, eval_X,
          map_mul PadicInt.toZMod, map_pow PadicInt.toZMod, map_neg PadicInt.toZMod,
          map_intCast PadicInt.toZMod, coeffPi, coeffN_zero_mul (r - 1) (by omega),
          modR_algebraMap, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
        congr 1
        induction n with
        | zero => rw [pow_zero, pow_zero, coeffN_one (r - 1) (by omega), ite_eq_left rfl]
        | succ n ihn =>
          rw [pow_succ, pow_succ, coeffN_zero_mul (r - 1) (by omega), ihn, ← coeffPi, hα_c0]
    rw [← hev_c0 v₀, hv₀_eq, hyO_c0]
  -- **Explicit 5-line moving for `δ = -1`:** `pZ := u₀ - v₀`, `qZ := 1`!
  set pZ : ℤ_[r][X] := u₀ - v₀
  set qZ : ℤ_[r][X] := 1
  obtain ⟨h₀, hh₀_m, hh₀_u, hnormZ, hpq_u⟩ :=
    cuspNeg_moving_data r h7 A hA hq u₀ v₀ hu₀_m hu₀_deg u_n hu_n hu₀_ev hu₀_mod hv₀_deg hv₀_ev_r hudvd
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hU0 : aeval α (X ^ r + C (A : ℚ_[r])) = 0 := by
      have h := congrArg (embOR r) hαO_curve
      rw [map_pow, map_add, map_pow, map_intCast] at h
      change β ^ 2 = α ^ r + (A : Kl r) at h
      rw [h0, zero_pow two_ne_zero] at h
      rw [map_add, map_pow, aeval_X, aeval_C, map_intCast]
      exact h.symm
    have hU_dvd : u ∣ X ^ r + C (A : ℚ_[r]) := hu_eq_min ▸ minpoly.dvd ℚ_[r] α hU0
    have hU_irr := irreducible_U_padic r A hA0 hq
    obtain ⟨w, hw⟩ := hU_dvd
    have hw_u := (hU_irr.isUnit_or_isUnit hw).resolve_left hu_irr.not_isUnit
    have hdeg := congrArg natDegree hw
    rw [natDegree_X_pow_add_C, natDegree_mul hu_m.ne_zero hw_u.ne_zero, hu_deg,
      natDegree_eq_zero_of_isUnit hw_u, add_zero] at hdeg
    omega
  obtain ⟨inv_v, hinv_v_eq⟩ := hsurj_α β⁻¹
  have hinv_v : u ∣ v * inv_v - 1 := by
    rw [hu_eq_min]
    refine minpoly.dvd ℚ_[r] α ?_
    rw [map_sub, map_mul, map_one, hv_α, hinv_v_eq, mul_inv_cancel₀ hβ_ne, sub_self]
  -- **Galois orbit identification:** `trG ((zLsEnd^k) cuspGenNeg) = Compl.of (bcQ (coordCls (mumfordCoordIdeal u v)))`!
  have htrG_eq : trG r A ((zLsEnd r A ^ k) (cuspGenNeg r h3 A hA0 hq ρ i)) =
      Compl.of r _ (bcQ r A (coordCls r A (mumfordCoordIdeal r A u v))) := by
    have hzk : (zLsEnd r A ^ k) (cuspGenNeg r h3 A hA0 hq ρ i) =
        Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kl r)) α β) := by
      have h1 := zLsEnd_pow_ofPoint r A hA_ne (embOR r xO) β k
      change (zLsEnd r A ^ k) (cuspGenNeg r h3 A hA0 hq ρ i) = _ at h1
      rw [h1]
      congr 2
      dsimp only [α, αO]; rw [map_mul, map_pow, embOR_zetaO]
    rw [hzk]
    exact trG_ofPoint_eq_mumford r A hA_ne α β u v hu_m hu_deg hα_root hv_α hsurj_α
  -- Apply `eval_DL_cusp_mumford` with `e = (r - 1) / 2`!
  have hg1 : 1 ≤ (r - 1) / 2 := by omega
  have hg_lt : (r - 1) / 2 < r := by omega
  have h2g : 2 * ((r - 1) / 2) = r - 1 := by obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
  obtain ⟨err, herr_dvd, herr_eq⟩ := eval_DL_cusp_mumford r h7 A hA0 hq D hm u₀ hu₀_m hu_irr
    ((r - 1) / 2) hg1 hg_lt (by rw [h2g]; exact hu₀_mod) v hudvd pZ qZ h₀ hh₀_m hh₀_u hnormZ
    hpq_u inv_v hinv_v B M hM
  refine ⟨err, herr_dvd, ?_⟩
  rw [htrG_eq, herr_eq]
  refine congrArg (· + (err : ℚ_[r])) ?_
  set S_u : ℚ_[r][X] := ∑ j ∈ range M, C (cCoeffQ r m j * (A : ℚ_[r]) ^ j) * X ^ m * inv_v ^ (2 * j + 1)
  rw [← trace_adjoinRoot_eq_polyTrace hu_m S_u, ← Algebra.trace_eq_of_algEquiv eKl]
  refine congrArg (Algebra.trace ℚ_[r] (Kl r)) ?_
  change toKl (AdjoinRoot.mk u S_u) = _
  rw [htoKl_mk S_u]
  exact eval_S_u_neg r h3 A hA0 hA_ne hq ρ hρ i m k M inv_v hβ_ne hinv_v_eq

/-! ### Section 4C Part 2: `δ = +1` evaluation (`eval_trG_cuspGenPos`) -/

/-- Underlying ring hom of `autLL`: lifts `autL r σ` to `DescentAlg (Kl r) (A : Kl r)` fixing `sqrtA`. -/
noncomputable def autLLHom (A : ℤ) (σ : (ZMod r)ˣ) :
    DescentAlg (Kl r) (A : Kl r) →+* DescentAlg (Kl r) (A : Kl r) :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])).comp
      ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r))
    (sqrtA (Kl r) (A : Kl r)) (by
      have hmap : ((X ^ 2 - C (A : Kl r) : (Kl r)[X]).map
          ((AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])).comp
            ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r))) =
          X ^ 2 - C (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (A : Kl r)) := by
        simp [Polynomial.map_sub, Polynomial.map_pow, map_intCast]
      rw [← eval_map, hmap, eval_sub, eval_pow, eval_X, eval_C, sqrtA_sq, sub_self])

/-- Lift of `autL r σ : Kl r ≃ₐ[ℚ_[r]] Kl r` to `DescentAlg (Kl r) (A : Kl r)` fixing `sqrtA`. -/
noncomputable def autLL (A : ℤ) (σ : (ZMod r)ˣ) :
    DescentAlg (Kl r) (A : Kl r) ≃ₐ[ℚ_[r]] DescentAlg (Kl r) (A : Kl r) :=
  have hpow_mod : ∀ n : ℕ, zetaL r ^ n = zetaL r ^ (n % r) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n r, pow_add, pow_mul, (zetaL_prim r).pow_eq_one, one_pow, one_mul]
  have hcomp : ∀ τ₁ τ₂ : (ZMod r)ˣ, (autLLHom r A τ₁).comp (autLLHom r A τ₂) = autLLHom r A (τ₁ * τ₂) := fun τ₁ τ₂ => by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x => ?_) ?_
    · change autLLHom r A τ₁ (autLLHom r A τ₂ (AdjoinRoot.of _ x)) = autLLHom r A (τ₁ * τ₂) (AdjoinRoot.of _ x)
      simp only [autLLHom, AdjoinRoot.lift_of, RingHom.comp_apply]
      congr 1
      have h1 : (autL r τ₁ : Kl r →ₐ[ℚ_[r]] Kl r).comp (autL r τ₂ : Kl r →ₐ[ℚ_[r]] Kl r) =
          (autL r (τ₁ * τ₂) : Kl r →ₐ[ℚ_[r]] Kl r) := by
        refine algHom_ext_Kl r ?_
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, autL_zeta, map_pow]
        rw [← pow_mul, hpow_mod, hpow_mod ((τ₁ * τ₂ : (ZMod r)ˣ) : ZMod r).val]
        congr 1
        have hmod : ((τ₁ : ZMod r).val * (τ₂ : ZMod r).val) ≡ ((τ₁ * τ₂ : (ZMod r)ˣ) : ZMod r).val [MOD r] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simp
        exact hmod
      exact AlgHom.congr_fun h1 x
    · change autLLHom r A τ₁ (autLLHom r A τ₂ (sqrtA (Kl r) (A : Kl r))) = autLLHom r A (τ₁ * τ₂) (sqrtA (Kl r) (A : Kl r))
      simp only [autLLHom, sqrtA, AdjoinRoot.lift_root]
  have hone : autLLHom r A 1 = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x => ?_) ?_
    · change autLLHom r A 1 (AdjoinRoot.of _ x) = AdjoinRoot.of _ x
      simp only [autLLHom, AdjoinRoot.lift_of, RingHom.comp_apply]
      congr 1
      have h1 : (autL r 1 : Kl r →ₐ[ℚ_[r]] Kl r) = AlgHom.id ℚ_[r] (Kl r) := by
        refine algHom_ext_Kl r ?_
        simp only [AlgEquiv.coe_toAlgHom, AlgHom.id_apply, autL_zeta, Units.val_one]
        haveI : Fact (1 < r) := ⟨hr.out.one_lt⟩
        rw [ZMod.val_one, pow_one]
      exact AlgHom.congr_fun h1 x
    · change autLLHom r A 1 (sqrtA (Kl r) (A : Kl r)) = sqrtA (Kl r) (A : Kl r)
      simp only [autLLHom, sqrtA, AdjoinRoot.lift_root]
  { toRingEquiv :=
      { toFun := autLLHom r A σ
        invFun := autLLHom r A σ⁻¹
        left_inv := fun z => by
          have h := RingHom.congr_fun ((hcomp σ⁻¹ σ).trans (by rw [inv_mul_cancel, hone])) z
          exact h
        right_inv := fun z => by
          have h := RingHom.congr_fun ((hcomp σ σ⁻¹).trans (by rw [mul_inv_cancel, hone])) z
          exact h
        map_mul' := (autLLHom r A σ).map_mul
        map_add' := (autLLHom r A σ).map_add }
    commutes' := fun q => by
      change autLLHom r A σ (AdjoinRoot.of _ (algebraMap ℚ_[r] (Kl r) q)) =
        AdjoinRoot.of _ (algebraMap ℚ_[r] (Kl r) q)
      simp only [autLLHom, AdjoinRoot.lift_of, RingHom.comp_apply]
      congr 1
      exact (autL r σ).commutes q }

@[simp] theorem autLL_of (A : ℤ) (σ : (ZMod r)ˣ) (x : Kl r) :
    autLL r A σ (AdjoinRoot.of _ x) = AdjoinRoot.of _ (autL r σ x) := by
  change autLLHom r A σ (AdjoinRoot.of _ x) = _
  simp only [autLLHom, AdjoinRoot.lift_of, RingHom.comp_apply]
  rfl

@[simp] theorem autLL_sqrtA (A : ℤ) (σ : (ZMod r)ˣ) :
    autLL r A σ (sqrtA (Kl r) (A : Kl r)) = sqrtA (Kl r) (A : Kl r) := by
  change autLLHom r A σ (sqrtA (Kl r) (A : Kl r)) = _
  simp only [autLLHom, sqrtA, AdjoinRoot.lift_root]

/-- `conjL r A` packaged as a `(Kl r)`-algebra automorphism of `DescentAlg (Kl r) (A : Kl r)`. -/
noncomputable def conjLK (A : ℤ) :
    DescentAlg (Kl r) (A : Kl r) ≃ₐ[Kl r] DescentAlg (Kl r) (A : Kl r) :=
  { toRingEquiv :=
      { toFun := conjL r A
        invFun := conjL r A
        left_inv := conjL_conjL r A
        right_inv := conjL_conjL r A
        map_mul' := (conjL r A).map_mul
        map_add' := (conjL r A).map_add }
    commutes' := fun x => conjL_of r A x }

/-- `conjL r A` packaged as a `ℚ_[r]`-algebra automorphism of `DescentAlg (Kl r) (A : Kl r)`. -/
noncomputable def conjLAlg (A : ℤ) :
    DescentAlg (Kl r) (A : Kl r) ≃ₐ[ℚ_[r]] DescentAlg (Kl r) (A : Kl r) :=
  (conjLK r A).restrictScalars ℚ_[r]

/-- Trace from `DescentAlg (Kl r) (A : Kl r)` down to `Kl r` equals `2 * quadRe`. -/
theorem trace_descentAlg (A : ℤ) (z : DescentAlg (Kl r) (A : Kl r)) :
    Algebra.trace (Kl r) (DescentAlg (Kl r) (A : Kl r)) z = 2 * quadRe (A : Kl r) z := by
  have hmon : (X ^ 2 - C (A : Kl r) : (Kl r)[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hfin : Module.finrank (Kl r) (DescentAlg (Kl r) (A : Kl r)) = 2 := by
    let pb := AdjoinRoot.powerBasis hmon.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  conv_lhs => rw [quad_decomp (c := (A : Kl r)) z]
  rw [map_add]
  have h1 : Algebra.trace (Kl r) (DescentAlg (Kl r) (A : Kl r))
      (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (quadRe (A : Kl r) z)) =
      2 * quadRe (A : Kl r) z := by
    change Algebra.trace (Kl r) (DescentAlg (Kl r) (A : Kl r))
      (algebraMap (Kl r) (DescentAlg (Kl r) (A : Kl r)) (quadRe (A : Kl r) z)) = _
    rw [Algebra.trace_algebraMap, hfin, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : Algebra.trace (Kl r) (DescentAlg (Kl r) (A : Kl r))
      (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (quadIm (A : Kl r) z) *
        AdjoinRoot.root (X ^ 2 - C (A : Kl r) : (Kl r)[X])) = 0 := by
    set w := AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (quadIm (A : Kl r) z) *
      AdjoinRoot.root (X ^ 2 - C (A : Kl r) : (Kl r)[X])
    have hconj : conjLK r A w = -w := by
      change conjL r A (AdjoinRoot.of _ (quadIm (A : Kl r) z) * sqrtA (Kl r) (A : Kl r)) = _
      rw [map_mul, conjL_of, conjL_sqrtA, mul_neg]
    have heq := Algebra.trace_eq_of_algEquiv (conjLK r A) w
    rw [hconj, map_neg] at heq
    have h2t : (2 : Kl r) * Algebra.trace (Kl r) (DescentAlg (Kl r) (A : Kl r)) w = 0 := by
      linear_combination heq.symm
    exact (mul_eq_zero.mp h2t).resolve_left two_ne_zero
  rw [h1, h2, add_zero]

/-- Coefficient-wise `quadRe` on polynomials over `DescentAlg (Kl r) (A : Kl r)`. -/
noncomputable def polyQuadRe (A : ℤ) (p : (DescentAlg (Kl r) (A : Kl r))[X]) : (Kl r)[X] :=
  ∑ i ∈ range (p.natDegree + 1), C (quadRe (A : Kl r) (p.coeff i)) * X ^ i

theorem polyQuadRe_coeff (A : ℤ) (p : (DescentAlg (Kl r) (A : Kl r))[X]) (k : ℕ) :
    (polyQuadRe r A p).coeff k = quadRe (A : Kl r) (p.coeff k) := by
  dsimp only [polyQuadRe]
  change (lcoeff (Kl r) k) (∑ i ∈ range (p.natDegree + 1), C (quadRe (A : Kl r) (p.coeff i)) * X ^ i) = _
  rw [map_sum]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne
      change (C (quadRe (A : Kl r) (p.coeff i)) * X ^ i).coeff k = 0
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne.symm, mul_zero]
    · intro h; exact absurd (mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    intro i hi
    have hne : k ≠ i := by have := mem_range.mp hi; omega
    change (C (quadRe (A : Kl r) (p.coeff i)) * X ^ i).coeff k = 0
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]

theorem polyQuadRe_add (A : ℤ) (p q : (DescentAlg (Kl r) (A : Kl r))[X]) :
    polyQuadRe r A (p + q) = polyQuadRe r A p + polyQuadRe r A q := by
  ext k; simp only [polyQuadRe_coeff, coeff_add, map_add]

theorem polyQuadRe_mul_map_of (A : ℤ) (p : (DescentAlg (Kl r) (A : Kl r))[X]) (g : (Kl r)[X]) :
    polyQuadRe r A (p * g.map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))) =
      polyQuadRe r A p * g := by
  ext k
  rw [polyQuadRe_coeff, coeff_mul, coeff_mul, map_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [coeff_map, polyQuadRe_coeff, mul_comm (p.coeff ij.1),
    show AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (g.coeff ij.2) * p.coeff ij.1 =
      g.coeff ij.2 • p.coeff ij.1 from (Algebra.smul_def _ _).symm,
    LinearMap.map_smul, smul_eq_mul, mul_comm]

theorem polyQuadRe_map_of (A : ℤ) (g : (Kl r)[X]) :
    polyQuadRe r A (g.map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))) = g := by
  ext k; rw [polyQuadRe_coeff, coeff_map, quadRe_of]

theorem dvd_of_map_of_dvd (A : ℤ) {g h : (Kl r)[X]}
    (hdvd : g.map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])) ∣
      h.map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))) : g ∣ h := by
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨polyQuadRe r A q, ?_⟩
  have h1 := congrArg (polyQuadRe r A) hq
  rw [polyQuadRe_map_of, mul_comm, polyQuadRe_mul_map_of, mul_comm] at h1
  exact h1

theorem isCoprime_of_map_of_isCoprime (A : ℤ) {g h : (Kl r)[X]}
    (hcop : IsCoprime (g.map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])))
      (h.map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])))) : IsCoprime g h := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨polyQuadRe r A a, polyQuadRe r A b, ?_⟩
  have h1 := congrArg (polyQuadRe r A) hab
  rw [polyQuadRe_add, polyQuadRe_mul_map_of, polyQuadRe_mul_map_of,
    show (1 : (DescentAlg (Kl r) (A : Kl r))[X]) = (1 : (Kl r)[X]).map (AdjoinRoot.of _) by simp,
    polyQuadRe_map_of] at h1
  exact h1

/-- Helper for `exists_moving_of_deg_2rm1`: `(r : OInt r A)` lies in `I_P ⊔ Ideal.span {x + A}`
because `OInt r A ⧸ (I_P ⊔ (x + A))` has cardinality `r^2` and cannot be `ZMod (r^2)` when `q_r(A) ≠ 0`. -/
private theorem r_mem_comap_mumford_sup_xA (h7 : 7 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0)
    (u₀ : ℤ_[r][X]) (hu₀_m : u₀.Monic) (hu₀_deg : u₀.natDegree = 2 * (r - 1))
    (hu_irr : Irreducible (u₀.map PadicInt.Coe.ringHom))
    (u_n : ℤ_[r]) (hu_n : IsUnit u_n)
    (hu₀_ev : u₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) ^ 2 * u_n)
    (v : ℚ_[r][X])
    (hudvd : u₀.map PadicInt.Coe.ringHom ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    (r : OInt r A) ∈ (mumfordCoordIdeal r A (u₀.map PadicInt.Coe.ringHom) v).comap (iotaO r A) ⊔
      Ideal.span {OInt.x r A + (A : OInt r A)} := by
  classical
  have hA_ndvd : ¬(r : ℤ) ∣ A := fun hd => hA0 ((ZMod.intCast_zmod_eq_zero_iff_dvd A r).mpr hd)
  set u : ℚ_[r][X] := u₀.map PadicInt.Coe.ringHom
  set P : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r])) := mumfordCoordIdeal r A u v
  set I_P : Ideal (OInt r A) := P.comap (iotaO r A)
  obtain ⟨hfree_M, hfin_M, hchar_Tx⟩ := LogCM3.charpoly_mul_x_comap_mumford r A hu₀_m hu_irr hudvd
  letI : Module.Free ℤ_[r] (OInt r A ⧸ I_P) := hfree_M
  letI : Module.Finite ℤ_[r] (OInt r A ⧸ I_P) := hfin_M
  let M := OInt r A ⧸ I_P
  set xA : OInt r A := OInt.x r A + (A : OInt r A)
  set F : M →ₗ[ℤ_[r]] M := Algebra.lmul ℤ_[r] M (Ideal.Quotient.mk I_P xA)
  -- 1. Compute `LinearMap.det F = u₀.eval (-A) = r^2 * u_n`:
  have hdetF : LinearMap.det F = (r : ℤ_[r]) ^ 2 * u_n := by
    have hev := charpoly_eval_eq_det_sub
      (Algebra.lmul ℤ_[r] M (Ideal.Quotient.mk I_P (OInt.x r A))) (-(A : ℤ_[r]))
    rw [hchar_Tx, hu₀_ev] at hev
    have hA_M1 : Ideal.Quotient.mk I_P (A : OInt r A) = (A : M) := map_intCast _ A
    have hA_M2 : algebraMap ℤ_[r] M (A : ℤ_[r]) = (A : M) := map_intCast _ A
    have hlmul : (-(A : ℤ_[r])) • LinearMap.id -
        Algebra.lmul ℤ_[r] M (Ideal.Quotient.mk I_P (OInt.x r A)) = (-1 : ℤ_[r]) • F :=
      LinearMap.ext fun z => by
        change (-(A : ℤ_[r])) • z - Ideal.Quotient.mk I_P (OInt.x r A) * z =
          (-1 : ℤ_[r]) • (Ideal.Quotient.mk I_P (OInt.x r A + (A : OInt r A)) * z)
        rw [map_add (Ideal.Quotient.mk I_P), hA_M1, Algebra.smul_def, Algebra.smul_def,
          map_neg, hA_M2, map_neg, map_one]; ring
    rw [hlmul, LinearMap.det_smul] at hev
    have hfinM : Module.finrank ℤ_[r] M = 2 * (r - 1) := by
      have h1 := LinearMap.charpoly_natDegree
        (Algebra.lmul ℤ_[r] M (Ideal.Quotient.mk I_P (OInt.x r A)))
      rw [hchar_Tx, hu₀_deg] at h1
      exact h1.symm
    rw [hfinM] at hev
    have heven : Even (2 * (r - 1)) := ⟨r - 1, by ring⟩
    rw [heven.neg_one_pow, one_mul] at hev
    exact hev.symm
  have hdetF_ne : LinearMap.det F ≠ 0 := by
    rw [hdetF]; exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hr.out.ne_zero)) hu_n.ne_zero
  have hdetF_val : (LinearMap.det F).valuation = 2 := by
    have hr_ne : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
    have hu_val : u_n.valuation = 0 := by
      obtain ⟨v_n, hv_n⟩ := hu_n.exists_right_inv
      have hv_ne : v_n ≠ 0 := fun h0 => by rw [h0, mul_zero] at hv_n; exact zero_ne_one hv_n
      have h1 := congrArg PadicInt.valuation hv_n
      rw [PadicInt.valuation_mul hu_n.ne_zero hv_ne, PadicInt.valuation_one] at h1
      omega
    rw [hdetF, PadicInt.valuation_mul (pow_ne_zero 2 hr_ne) hu_n.ne_zero,
      sq, PadicInt.valuation_mul hr_ne hr_ne, PadicInt.valuation_p, hu_val]
  have hcard_F : Nat.card (M ⧸ LinearMap.range F) = r ^ 2 := by
    rw [LogCM3.natCard_quot_range_eq_pow_valuation_det r F hdetF_ne, hdetF_val]
  -- 2. Identify `M ⧸ LinearMap.range F` with `Q := OInt r A ⧸ (I_P ⊔ Ideal.span {xA})`:
  set I_tot : Ideal (OInt r A) := I_P ⊔ Ideal.span {xA}
  let Q := OInt r A ⧸ I_tot
  have hxA_mem_tot : xA ∈ I_tot :=
    (le_sup_right : Ideal.span {xA} ≤ I_tot) (Ideal.subset_span (Set.mem_singleton xA))
  have hcardQ : Nat.card Q = r ^ 2 := by
    have hI_le : I_P ≤ I_tot := le_sup_left
    let π₁ : M →+* Q := Ideal.Quotient.factor hI_le
    let π₁_lin : M →ₗ[ℤ_[r]] Q :=
      { toFun := π₁
        map_add' := π₁.map_add
        map_smul' := fun c m => by
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective m
          change π₁ (Ideal.Quotient.mk I_P (c • z)) = c • π₁ (Ideal.Quotient.mk I_P z)
          rw [Ideal.Quotient.factor_mk, Algebra.smul_def, Algebra.smul_def, map_mul]
          rfl }
    have hπ₁_ker : LinearMap.range F ≤ LinearMap.ker π₁_lin := by
      rintro _ ⟨m, rfl⟩
      rw [LinearMap.mem_ker]
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective m
      change π₁ (Ideal.Quotient.mk I_P xA * Ideal.Quotient.mk I_P z) = 0
      rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hxA_mem_tot, zero_mul]
    let fwd : M ⧸ LinearMap.range F → Q := Submodule.liftQ (LinearMap.range F) π₁_lin hπ₁_ker
    let bwd_ring : OInt r A →+ M ⧸ LinearMap.range F :=
      (Submodule.mkQ (LinearMap.range F)).toAddMonoidHom.comp (Ideal.Quotient.mk I_P).toAddMonoidHom
    have hbwd_ker : ∀ z ∈ I_tot, bwd_ring z = 0 := by
      intro z hz
      rw [Submodule.mem_sup] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      rw [map_add bwd_ring]
      have ha0 : bwd_ring a = 0 := by
        change Submodule.mkQ _ (Ideal.Quotient.mk I_P a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      have hb0 : bwd_ring b = 0 := by
        rw [Ideal.mem_span_singleton] at hb
        obtain ⟨c, rfl⟩ := hb
        change Submodule.mkQ _ (Ideal.Quotient.mk I_P (xA * c)) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨Ideal.Quotient.mk I_P c, ?_⟩
        change Ideal.Quotient.mk I_P xA * Ideal.Quotient.mk I_P c = Ideal.Quotient.mk I_P (xA * c)
        rw [map_mul]
      rw [ha0, hb0, add_zero]
    let bwd : Q → M ⧸ LinearMap.range F :=
      QuotientAddGroup.lift I_tot.toAddSubgroup bwd_ring hbwd_ker
    have hEquiv : (M ⧸ LinearMap.range F) ≃ Q :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun q => by
          obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective m
          rfl
        right_inv := fun q => by
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
          rfl }
    rw [← Nat.card_congr hEquiv, hcard_F]
  -- 3. Deduce `(r : Q) = 0`, i.e., `(r : OInt r A) ∈ I_P ⊔ Ideal.span {xA}`!
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  have hfinQ : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact pow_ne_zero 2 hr.out.ne_zero)
  have hdvd : addOrderOf (1 : Q) ∣ r ^ 2 := by
    rw [← hcardQ]; exact addOrderOf_dvd_natCard (1 : Q)
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hr.out).mp hdvd
  have hj_ne0 : j ≠ 0 := by
    intro h0; subst h0
    have h10 : (1 : Q) = 0 := by
      have h := addOrderOf_nsmul_eq_zero (1 : Q)
      rwa [hj_eq, pow_zero, one_nsmul] at h
    haveI hsub : Subsingleton Q := subsingleton_of_zero_eq_one h10.symm
    haveI : Unique Q := uniqueOfSubsingleton (0 : Q)
    have hcard1 : Nat.card Q = 1 := Nat.card_unique
    rw [hcardQ] at hcard1
    have : 7 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h7 2
    omega
  have hj_ne2 : j ≠ 2 := by
    intro h2; subst h2
    letI : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.out.ne_zero⟩
    haveI hcharQ : CharP Q (r ^ 2) := by
      refine ⟨fun n => ?_⟩
      rw [← nsmul_one, ← addOrderOf_dvd_iff_nsmul_eq_zero, hj_eq]
    let ψ : ZMod (r ^ 2) →+* Q := ZMod.castHom (dvd_refl (r ^ 2)) Q
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h1 : ((a.val : ℕ) : Q) = 0 := by
        have hcast : (a.val : ZMod (r ^ 2)) = a := ZMod.natCast_zmod_val a
        rw [← hcast, map_natCast] at ha
        exact ha
      have hdvd_a : r ^ 2 ∣ a.val := (CharP.cast_eq_zero_iff Q (r ^ 2) a.val).mp h1
      have hlt : a.val < r ^ 2 := ZMod.val_lt a
      have ha0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_a hlt
      rw [← ZMod.natCast_zmod_val a, ha0, Nat.cast_zero]
    have hψ_bij : Function.Bijective ψ := by
      haveI : Fintype Q := Fintype.ofFinite Q
      refine (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, ?_⟩
      rw [ZMod.card, ← Nat.card_eq_fintype_card, hcardQ]
    obtain ⟨c, hc⟩ := hψ_bij.2 (Ideal.Quotient.mk I_tot (OInt.y r A))
    let m : ℤ := (c.val : ℤ)
    have hm_eq : (m : Q) = Ideal.Quotient.mk I_tot (OInt.y r A) := by
      rw [← hc]
      change ((c.val : ℕ) : Q) = ψ c
      rw [← map_natCast ψ c.val, ZMod.natCast_zmod_val c]
    have hA_Q : Ideal.Quotient.mk I_tot (A : OInt r A) = (A : Q) := map_intCast _ A
    have hx_negA : Ideal.Quotient.mk I_tot (OInt.x r A) = -(A : Q) := by
      have h0 : Ideal.Quotient.mk I_tot xA = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxA_mem_tot
      dsimp only [xA] at h0
      rw [map_add (Ideal.Quotient.mk I_tot), hA_Q] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hsq : ((m ^ 2 : ℤ) : Q) = (((-A) ^ r + A : ℤ) : Q) := by
      let polyZ : (ℤ_[r][X])[X] := X ^ 2 - C (X ^ r + C (A : ℤ_[r]))
      have hy2 : OInt.y r A ^ 2 = OInt.x r A ^ r + (A : OInt r A) := by
        have hA_of : AdjoinRoot.of polyZ (C (A : ℤ_[r])) = (A : OInt r A) := by
          change ((AdjoinRoot.of polyZ).comp (C : ℤ_[r] →+* ℤ_[r][X])) (A : ℤ_[r]) = (A : OInt r A)
          exact map_intCast _ A
        have h1 : OInt.y r A ^ 2 = AdjoinRoot.of polyZ (X ^ r + C (A : ℤ_[r])) := OInt.y_sq r A
        rw [h1, map_add (AdjoinRoot.of polyZ), map_pow (AdjoinRoot.of polyZ), hA_of]; rfl
      rw [Int.cast_pow, hm_eq, ← map_pow (Ideal.Quotient.mk I_tot), hy2,
        map_add (Ideal.Quotient.mk I_tot), map_pow (Ideal.Quotient.mk I_tot), hA_Q, hx_negA]
      push_cast; rfl
    have hc_eq : ((-A) ^ r + A : ℤ) = -(r : ℤ) * A * fermatQuotient r A := cusp_const_eq hA_ndvd
    rw [hc_eq] at hsq
    have hψ_zero : ψ ((m ^ 2 + (r : ℤ) * A * fermatQuotient r A : ℤ) : ZMod (r ^ 2)) = 0 := by
      have hcast : ψ ((m ^ 2 + (r : ℤ) * A * fermatQuotient r A : ℤ) : ZMod (r ^ 2)) =
          ((m ^ 2 + (r : ℤ) * A * fermatQuotient r A : ℤ) : Q) := map_intCast ψ _
      rw [hcast]
      push_cast at hsq ⊢
      linear_combination hsq
    have hmod0 : ((m ^ 2 + (r : ℤ) * A * fermatQuotient r A : ℤ) : ZMod (r ^ 2)) = 0 :=
      hψ_inj (hψ_zero.trans (map_zero ψ).symm)
    have hdvd_r2 : ((r ^ 2 : ℕ) : ℤ) ∣ m ^ 2 + (r : ℤ) * A * fermatQuotient r A :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod0
    have hr_dvd_m2 : (r : ℤ) ∣ m ^ 2 := by
      have h1 : (r : ℤ) ∣ m ^ 2 + (r : ℤ) * A * fermatQuotient r A :=
        dvd_trans ⟨(r : ℤ), by push_cast; ring⟩ hdvd_r2
      exact (dvd_add_left ⟨A * fermatQuotient r A, by ring⟩).mp h1
    have hr_dvd_m : (r : ℤ) ∣ m :=
      (Nat.prime_iff_prime_int.mp hr.out).dvd_of_dvd_pow hr_dvd_m2
    obtain ⟨k_m, hk_m⟩ := hr_dvd_m
    have hr2_dvd_m2 : ((r ^ 2 : ℕ) : ℤ) ∣ m ^ 2 := ⟨k_m ^ 2, by rw [hk_m]; push_cast; ring⟩
    have hr2_dvd_rAq : ((r ^ 2 : ℕ) : ℤ) ∣ (r : ℤ) * A * fermatQuotient r A :=
      (dvd_add_right hr2_dvd_m2).mp hdvd_r2
    obtain ⟨t_q, ht_q⟩ := hr2_dvd_rAq
    have hr_dvd_Aq : (r : ℤ) ∣ A * fermatQuotient r A := by
      refine ⟨t_q, ?_⟩
      apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hr.out.ne_zero)
      push_cast at ht_q
      linear_combination ht_q
    have h0z : ((A * fermatQuotient r A : ℤ) : ZMod r) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr_dvd_Aq
    rw [Int.cast_mul] at h0z
    exact mul_ne_zero hA0 hq h0z
  have hj1 : j = 1 := by omega
  rw [hj1, pow_one] at hj_eq
  have h1 := addOrderOf_nsmul_eq_zero (1 : Q)
  rw [hj_eq, nsmul_one] at h1
  exact h1

/-- Helper 2 for `exists_moving_of_deg_2rm1`: extract `p₀, q₀ : ℤ_[r][X]` from `(r : OInt) ∈ I_P ⊔ (x + A)`. -/
private theorem exists_p0_q0_of_r_mem (h7 : 7 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0)
    (u₀ : ℤ_[r][X]) (hu₀_m : u₀.Monic) (hu₀_deg : u₀.natDegree = 2 * (r - 1))
    (hu_irr : Irreducible (u₀.map PadicInt.Coe.ringHom))
    (u_n : ℤ_[r]) (hu_n : IsUnit u_n)
    (hu₀_ev : u₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) ^ 2 * u_n)
    (v : ℚ_[r][X])
    (hudvd : u₀.map PadicInt.Coe.ringHom ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    ∃ p₀ q₀ : ℤ_[r][X], p₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) ∧
      q₀.eval (-(A : ℤ_[r])) = 0 ∧
      u₀.map PadicInt.Coe.ringHom ∣
        p₀.map PadicInt.Coe.ringHom + q₀.map PadicInt.Coe.ringHom * v := by
  classical
  set u : ℚ_[r][X] := u₀.map PadicInt.Coe.ringHom
  set P : Ideal (CoordRing ℚ_[r] r (A : ℚ_[r])) := mumfordCoordIdeal r A u v
  set I_P : Ideal (OInt r A) := P.comap (iotaO r A)
  set xA : OInt r A := OInt.x r A + (A : OInt r A)
  have hr_mem : (r : OInt r A) ∈ I_P ⊔ Ideal.span {xA} :=
    r_mem_comap_mumford_sup_xA r h7 A hA0 hq u₀ hu₀_m hu₀_deg hu_irr u_n hu_n hu₀_ev v hudvd
  rw [Submodule.mem_sup] at hr_mem
  obtain ⟨g₀, hg₀_mem, hx_term, hx_mem, hsum_r⟩ := hr_mem
  rw [Ideal.mem_span_singleton] at hx_mem
  obtain ⟨h_x, rfl⟩ := hx_mem
  obtain ⟨p₀, q₀, rfl⟩ := OInt.exists_rep r A g₀
  obtain ⟨a₀, b₀, rfl⟩ := OInt.exists_rep r A h_x
  set polyZ : (ℤ_[r][X])[X] := X ^ 2 - C (X ^ r + C (A : ℤ_[r]))
  have hrep_eq : AdjoinRoot.of polyZ (p₀ + (X + C (A : ℤ_[r])) * a₀ - C (r : ℤ_[r])) +
      AdjoinRoot.of polyZ (q₀ + (X + C (A : ℤ_[r])) * b₀) * OInt.y r A = 0 := by
    have hA_of : AdjoinRoot.of polyZ (C (A : ℤ_[r])) = (A : OInt r A) := by
      change ((AdjoinRoot.of polyZ).comp (C : ℤ_[r] →+* ℤ_[r][X])) (A : ℤ_[r]) = (A : OInt r A)
      exact map_intCast _ A
    have hxA_of : xA = AdjoinRoot.of polyZ (X + C (A : ℤ_[r])) := by
      dsimp only [xA]
      rw [map_add (AdjoinRoot.of polyZ), hA_of]; rfl
    have hr_of : AdjoinRoot.of polyZ (C (r : ℤ_[r])) = (r : OInt r A) := by
      change ((AdjoinRoot.of polyZ).comp (C : ℤ_[r] →+* ℤ_[r][X])) (r : ℤ_[r]) = (r : OInt r A)
      exact map_natCast _ r
    rw [hxA_of] at hsum_r
    have h1 : AdjoinRoot.of polyZ (p₀ + (X + C (A : ℤ_[r])) * a₀) +
        AdjoinRoot.of polyZ (q₀ + (X + C (A : ℤ_[r])) * b₀) * OInt.y r A =
        AdjoinRoot.of polyZ (C (r : ℤ_[r])) := by
      have hre : AdjoinRoot.of polyZ p₀ + AdjoinRoot.of polyZ q₀ * OInt.y r A +
          AdjoinRoot.of polyZ (X + C (A : ℤ_[r])) *
            (AdjoinRoot.of polyZ a₀ + AdjoinRoot.of polyZ b₀ * OInt.y r A) =
          AdjoinRoot.of polyZ (p₀ + (X + C (A : ℤ_[r])) * a₀) +
            AdjoinRoot.of polyZ (q₀ + (X + C (A : ℤ_[r])) * b₀) * OInt.y r A := by
        rw [map_add (AdjoinRoot.of polyZ) p₀, map_mul (AdjoinRoot.of polyZ) (X + C (A : ℤ_[r])) a₀,
          map_add (AdjoinRoot.of polyZ) q₀, map_mul (AdjoinRoot.of polyZ) (X + C (A : ℤ_[r])) b₀,
          mul_add, add_mul, ← mul_assoc, add_assoc,
          add_left_comm (AdjoinRoot.of polyZ q₀ * OInt.y r A), ← add_assoc]
      exact hre.symm.trans (hsum_r.trans hr_of.symm)
    rw [map_sub (AdjoinRoot.of polyZ), sub_add_eq_add_sub, h1, sub_self]
  have hiotaO_of : ∀ p : ℤ_[r][X], iotaO r A (AdjoinRoot.of polyZ p) =
      AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (p.map PadicInt.Coe.ringHom) := fun p => by
    unfold iotaO; rw [AdjoinRoot.map_of]; rfl
  have hrep_Q : AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r]))
        ((p₀ + (X + C (A : ℤ_[r])) * a₀ - C (r : ℤ_[r])).map PadicInt.Coe.ringHom) +
      AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r]))
        ((q₀ + (X + C (A : ℤ_[r])) * b₀).map PadicInt.Coe.ringHom) *
        AdjoinRoot.root (poly ℚ_[r] r (A : ℚ_[r])) = 0 := by
    have h := congrArg (iotaO r A) hrep_eq
    rw [map_add (iotaO r A), map_mul (iotaO r A), hiotaO_of, hiotaO_of, iotaO_y, map_zero] at h
    exact h
  obtain ⟨hp₀_Q, hq₀_Q⟩ := GenFermat.OddHyperelliptic.rep_eq_zero hrep_Q
  have hcoe_inj : Function.Injective (PadicInt.Coe.ringHom : ℤ_[r] →+* ℚ_[r]) := Subtype.coe_injective
  have hp₀_eq : p₀ + (X + C (A : ℤ_[r])) * a₀ - C (r : ℤ_[r]) = 0 :=
    (Polynomial.map_eq_zero_iff hcoe_inj).mp hp₀_Q
  have hq₀_eq : q₀ + (X + C (A : ℤ_[r])) * b₀ = 0 :=
    (Polynomial.map_eq_zero_iff hcoe_inj).mp hq₀_Q
  refine ⟨p₀, q₀, ?_, ?_, ?_⟩
  · have h1 := congrArg (eval (-(A : ℤ_[r]))) hp₀_eq
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_zero, neg_add_cancel, zero_mul,
      add_zero] at h1
    exact sub_eq_zero.mp h1
  · have h1 := congrArg (eval (-(A : ℤ_[r]))) hq₀_eq
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_zero, neg_add_cancel, zero_mul, add_zero] at h1
    exact h1
  · obtain ⟨eM, heM_of⟩ := exists_coordRingQuotMumfordEquiv r A hudvd
    have heM_y : eM (Ideal.Quotient.mk P (AdjoinRoot.root (poly ℚ_[r] r (A : ℚ_[r])))) =
        AdjoinRoot.mk u v := by
      have hmem_y : CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v ∈ P :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have heq_y : Ideal.Quotient.mk P (AdjoinRoot.root (poly ℚ_[r] r (A : ℚ_[r]))) =
          Ideal.Quotient.mk P (AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v) :=
        sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem_y)
      rw [heq_y, heM_of]
    have hmk0 : Ideal.Quotient.mk P
        (iotaO r A (AdjoinRoot.of polyZ p₀ + AdjoinRoot.of polyZ q₀ * OInt.y r A)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hg₀_mem
    have he0 := congrArg eM hmk0
    rw [map_zero, map_add (iotaO r A), map_mul (iotaO r A), hiotaO_of, hiotaO_of, iotaO_y,
      map_add (Ideal.Quotient.mk P), map_mul (Ideal.Quotient.mk P), map_add eM, map_mul eM,
      heM_of, heM_of, heM_y, ← map_mul (AdjoinRoot.mk u), ← map_add (AdjoinRoot.mk u)] at he0
    exact AdjoinRoot.mk_eq_zero.mp he0

/-- **Elementary moving for `δ = +1` (no `CuspDVR` required!):**
Given `u₀` monic of degree `2 * (r - 1)`, `u = u₀.map Coe` irreducible, `u₀(-A) = r^2 * u_n`
(`IsUnit u_n`), and `u ∣ X^r + A - v^2`, there exist `pZ, qZ, h₀ : ℤ_[r][X]` with `h₀` monic,
`IsUnit (h₀.eval (-A))`, `pZ^2 - qZ^2 * (X^r + A) = u₀ * h₀`, and `u ∣ pZ.map Coe + qZ.map Coe * v`. -/
theorem exists_moving_of_deg_2rm1 (h7 : 7 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0)
    (u₀ : ℤ_[r][X]) (hu₀_m : u₀.Monic) (hu₀_deg : u₀.natDegree = 2 * (r - 1))
    (hu_irr : Irreducible (u₀.map PadicInt.Coe.ringHom))
    (u_n : ℤ_[r]) (hu_n : IsUnit u_n)
    (hu₀_ev : u₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) ^ 2 * u_n)
    (v : ℚ_[r][X])
    (hudvd : u₀.map PadicInt.Coe.ringHom ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2) :
    ∃ pZ qZ h₀ : ℤ_[r][X], h₀.Monic ∧ IsUnit (h₀.eval (-(A : ℤ_[r]))) ∧
      pZ ^ 2 - qZ ^ 2 * (X ^ r + C (A : ℤ_[r])) = u₀ * h₀ ∧
      u₀.map PadicInt.Coe.ringHom ∣
        pZ.map PadicInt.Coe.ringHom + qZ.map PadicInt.Coe.ringHom * v := by
  set u : ℚ_[r][X] := u₀.map PadicInt.Coe.ringHom
  obtain ⟨p₀, q₀, hp₀_ev, hq₀_ev, hu_dvd_pq0⟩ :=
    exists_p0_q0_of_r_mem r h7 A hA0 hq u₀ hu₀_m hu₀_deg hu_irr u_n hu_n hu₀_ev v hudvd
  let N : ℕ := max (p₀.natDegree + 1) (q₀.natDegree + r)
  have hN_ge1 : 1 ≤ N := le_trans (by omega) (le_max_right _ _)
  set pZ : ℤ_[r][X] := p₀ + (X + C (A : ℤ_[r])) ^ N * u₀
  set qZ : ℤ_[r][X] := q₀
  set UZ : ℤ_[r][X] := X ^ r + C (A : ℤ_[r])
  have hterm_m : ((X + C (A : ℤ_[r])) ^ N * u₀).Monic :=
    ((monic_X_add_C (A : ℤ_[r])).pow N).mul hu₀_m
  have hterm_deg : ((X + C (A : ℤ_[r])) ^ N * u₀).natDegree = N + 2 * (r - 1) := by
    rw [Monic.natDegree_mul ((monic_X_add_C (A : ℤ_[r])).pow N) hu₀_m,
      (monic_X_add_C (A : ℤ_[r])).natDegree_pow, natDegree_X_add_C, mul_one, hu₀_deg]
  have hp₀_lt : p₀.degree < ((X + C (A : ℤ_[r])) ^ N * u₀).degree := by
    by_cases hp0 : p₀ = 0
    · rw [hp0, degree_zero]; exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hterm_m.ne_zero)
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree hterm_m.ne_zero, hterm_deg]
      have hN1 : p₀.natDegree + 1 ≤ N := le_max_left _ _
      have hlt_nat : p₀.natDegree < N + 2 * (r - 1) := by omega
      exact WithBot.coe_lt_coe.mpr hlt_nat
  have hpZ_m : pZ.Monic := by
    rw [show pZ = (X + C (A : ℤ_[r])) ^ N * u₀ + p₀ from add_comm p₀ _]
    exact hterm_m.add_of_left hp₀_lt
  have hpZ_deg : pZ.natDegree = N + 2 * (r - 1) := by
    rw [show pZ = (X + C (A : ℤ_[r])) ^ N * u₀ + p₀ from add_comm p₀ _,
      natDegree_add_eq_left_of_degree_lt hp₀_lt, hterm_deg]
  have hnorm_m : (pZ ^ 2 - qZ ^ 2 * UZ).Monic := by
    refine (hpZ_m.pow 2).sub_of_left ?_
    by_cases hq0 : qZ ^ 2 * UZ = 0
    · rw [hq0, degree_zero]; exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp (hpZ_m.pow 2).ne_zero)
    · rw [degree_eq_natDegree hq0, degree_eq_natDegree (hpZ_m.pow 2).ne_zero,
        (hpZ_m.natDegree_pow 2), hpZ_deg]
      have hle : (qZ ^ 2 * UZ).natDegree ≤ 2 * q₀.natDegree + r :=
        le_trans (natDegree_mul_le) (by
          have h1 : (qZ ^ 2).natDegree ≤ 2 * q₀.natDegree := by
            simpa [sq, two_mul] using natDegree_mul_le (p := q₀) (q := q₀)
          have h2 : UZ.natDegree = r := natDegree_X_pow_add_C
          omega)
      have hN2 : q₀.natDegree + r ≤ N := le_max_right _ _
      have hlt_nat : (qZ ^ 2 * UZ).natDegree < 2 * (N + 2 * (r - 1)) := by omega
      exact WithBot.coe_lt_coe.mpr hlt_nat
  have hpq_u : u ∣ pZ.map PadicInt.Coe.ringHom + qZ.map PadicInt.Coe.ringHom * v := by
    have hmap : pZ.map PadicInt.Coe.ringHom + qZ.map PadicInt.Coe.ringHom * v =
        (p₀.map PadicInt.Coe.ringHom + q₀.map PadicInt.Coe.ringHom * v) +
          (X + C (A : ℚ_[r])) ^ N * u := by
      simp only [pZ, qZ, u, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, PadicInt.Coe.ringHom_apply, PadicInt.coe_intCast]
      exact add_right_comm _ _ _
    rw [hmap]
    exact dvd_add hu_dvd_pq0 (dvd_mul_left u _)
  have hu_dvd_norm : u ∣ (pZ ^ 2 - qZ ^ 2 * UZ).map PadicInt.Coe.ringHom := by
    have hmap : (pZ ^ 2 - qZ ^ 2 * UZ).map PadicInt.Coe.ringHom =
        (pZ.map PadicInt.Coe.ringHom + qZ.map PadicInt.Coe.ringHom * v) *
          (pZ.map PadicInt.Coe.ringHom - qZ.map PadicInt.Coe.ringHom * v) -
        (qZ.map PadicInt.Coe.ringHom) ^ 2 * (X ^ r + C (A : ℚ_[r]) - v ^ 2) := by
      simp only [UZ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, PadicInt.Coe.ringHom_apply,
        PadicInt.coe_intCast]
      ring
    rw [hmap]
    exact dvd_sub (dvd_mul_of_dvd_left hpq_u _) (dvd_mul_of_dvd_right hudvd _)
  have hu₀_prim : u₀.map PadicInt.toZMod ≠ 0 := by
    intro h0
    have hlc := congrArg (fun p : (ZMod r)[X] => p.coeff (2 * (r - 1))) h0
    rw [coeff_map, ← hu₀_deg, coeff_natDegree, hu₀_m.leadingCoeff, map_one, coeff_zero] at hlc
    exact one_ne_zero hlc
  obtain ⟨w_h, hw_h⟩ := hu_dvd_norm
  obtain ⟨h₀, -, hnormZ⟩ := gauss_dvd_padicInt r (fZ := pZ ^ 2 - qZ ^ 2 * UZ) hu₀_prim hw_h
  have hh₀_m : h₀.Monic := by
    have hlc := congrArg leadingCoeff hnormZ
    rw [hnorm_m.leadingCoeff, leadingCoeff_mul, hu₀_m.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hh₀_u : IsUnit (h₀.eval (-(A : ℤ_[r]))) := by
    have hev := congrArg (eval (-(A : ℤ_[r]))) hnormZ
    have hpZ_ev : pZ.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) := by
      dsimp only [pZ]
      rw [eval_add, hp₀_ev, eval_mul, eval_pow, eval_add, eval_X, eval_C, neg_add_cancel,
        zero_pow (by omega), zero_mul, add_zero]
    rw [eval_sub, eval_pow, eval_mul, eval_pow, hpZ_ev, hq₀_ev, zero_pow two_ne_zero, zero_mul,
      sub_zero, eval_mul, hu₀_ev] at hev
    have hmul1 : u_n * h₀.eval (-(A : ℤ_[r])) = 1 :=
      mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hr.out.ne_zero))
        (by linear_combination -hev)
    exact isUnit_iff_exists_inv'.mpr ⟨u_n, hmul1⟩
  exact ⟨pZ, qZ, h₀, hh₀_m, hh₀_u, hnormZ, hpq_u⟩

/-- Scaled conjugate-pair Mumford ideal `((x + c A)^2 - A (c x₁)^2, y - (y₀ + y₁ (c x₁)⁻¹ (x + c A)))`. -/
noncomputable def scaledCuspPairIdeal (A : ℤ) (c x₁ y₀ y₁ : Kl r) :
    Ideal (CoordRing (Kl r) r (A : Kl r)) :=
  Ideal.span (insert
    (AdjoinRoot.of (poly (Kl r) r (A : Kl r))
      ((X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2)))
    {CoordRing.y (Kl r) r (A : Kl r) - AdjoinRoot.of (poly (Kl r) r (A : Kl r))
      (C y₀ + C (y₁ * (c * x₁)⁻¹) * (X + C (c * (A : Kl r))))} :
    Set (CoordRing (Kl r) r (A : Kl r)))

theorem scaledCuspPairIdeal_ne_bot (A : ℤ) (c x₁ y₀ y₁ : Kl r) :
    scaledCuspPairIdeal r A c x₁ y₀ y₁ ≠ ⊥ := by
  intro hbot
  have hmem : AdjoinRoot.of (poly (Kl r) r (A : Kl r))
      ((X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2)) ∈
      scaledCuspPairIdeal r A c x₁ y₀ y₁ :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [hbot, Ideal.mem_bot] at hmem
  have hp0 : ((X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2) : (Kl r)[X]) = 0 :=
    GenFermat.OddHyperelliptic.of_injective (by rw [hmem, map_zero])
  have hmon : ((X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2) : (Kl r)[X]).Monic := by
    refine ((monic_X_add_C _).pow 2).sub_of_left ?_
    have hdeg1 : ((X + C (c * (A : Kl r))) ^ 2).natDegree = 2 := by
      rw [(monic_X_add_C _).natDegree_pow, natDegree_X_add_C, mul_one]
    exact lt_of_le_of_lt degree_C_le (by
      rw [degree_eq_natDegree ((monic_X_add_C _).pow 2).ne_zero, hdeg1]; decide)
  exact hmon.ne_zero hp0

theorem scaledCuspPairIdeal_one (A : ℤ) (x₁ y₀ y₁ : Kl r) :
    scaledCuspPairIdeal r A 1 x₁ y₀ y₁ = cuspPairIdeal r A x₁ y₀ y₁ := by
  simp only [scaledCuspPairIdeal, cuspPairIdeal, one_mul]

/-- Action of `zLsEnd r A ^ n` on `Compl.of (mk0 cuspPairIdeal)`. -/
theorem zLsEnd_pow_cuspPairIdeal (A : ℤ) (hA_ne : A ≠ 0) (x₁ y₀ y₁ : Kl r) (n : ℕ) :
    haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
    (zLsEnd r A ^ n) (Compl.of r (J (Kl r) r (A : Kl r))
        (Additive.ofMul (ClassGroup.mk0
          ⟨cuspPairIdeal r A x₁ y₀ y₁,
            mem_nonZeroDivisors_iff_ne_zero.mpr (cuspPairIdeal_ne_bot r A x₁ y₀ y₁)⟩))) =
      Compl.of r (J (Kl r) r (A : Kl r))
        (Additive.ofMul (ClassGroup.mk0
          ⟨scaledCuspPairIdeal r A (zetaL r ^ n) x₁ y₀ y₁,
            mem_nonZeroDivisors_iff_ne_zero.mpr (scaledCuspPairIdeal_ne_bot r A _ x₁ y₀ y₁)⟩)) := by
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
  have hmap_step : ∀ c : Kl r,
      (scaledCuspPairIdeal r A c x₁ y₀ y₁).map
          (scaleEquiv (A := (A : Kl r)) (zetaL r)⁻¹ (by rw [inv_pow, (zetaL_prim r).pow_eq_one, inv_one])) =
        scaledCuspPairIdeal r A (zetaL r * c) x₁ y₀ y₁ := by
    intro c
    have hz_ne : zetaL r ≠ 0 := (zetaL_prim r).ne_zero hr.out.ne_zero
    set ζ := zetaL r
    set hc_inv : (ζ⁻¹ : Kl r) ^ r = 1 := by rw [inv_pow, (zetaL_prim r).pow_eq_one, inv_one]
    have h1 : scaleEquiv (A := (A : Kl r)) ζ⁻¹ hc_inv
        (AdjoinRoot.of (poly (Kl r) r (A : Kl r))
          ((X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2))) =
        AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (C (ζ⁻¹ ^ 2)) *
          AdjoinRoot.of (poly (Kl r) r (A : Kl r))
            ((X + C (ζ * c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (ζ * c * x₁) ^ 2)) := by
      rw [scaleEquiv_of, ← map_mul]
      congr 1
      simp only [map_sub, map_pow, map_add, aeval_X, aeval_C, Polynomial.algebraMap_eq]
      have hmul_inv : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hz_ne
      have h1a : C ζ⁻¹ * (X + C (ζ * c * (A : Kl r))) = C ζ⁻¹ * X + C (c * (A : Kl r)) := by
        rw [mul_add, ← C_mul]
        congr 1; congr 1
        calc ζ⁻¹ * (ζ * c * (A : Kl r)) = (ζ⁻¹ * ζ) * (c * (A : Kl r)) := by ring
          _ = c * (A : Kl r) := by rw [hmul_inv, one_mul]
      have h1b : ζ⁻¹ ^ 2 * ((A : Kl r) * (ζ * c * x₁) ^ 2) = (A : Kl r) * (c * x₁) ^ 2 := by
        calc ζ⁻¹ ^ 2 * ((A : Kl r) * (ζ * c * x₁) ^ 2)
            = (ζ⁻¹ * ζ) ^ 2 * ((A : Kl r) * (c * x₁) ^ 2) := by ring
          _ = (A : Kl r) * (c * x₁) ^ 2 := by rw [hmul_inv, one_pow, one_mul]
      calc (C ζ⁻¹ * X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2)
          = (C ζ⁻¹ * (X + C (ζ * c * (A : Kl r)))) ^ 2 -
              C (ζ⁻¹ ^ 2 * ((A : Kl r) * (ζ * c * x₁) ^ 2)) := by rw [h1a, h1b]
        _ = C (ζ⁻¹ ^ 2) * (X + C (ζ * c * (A : Kl r))) ^ 2 -
              C (ζ⁻¹ ^ 2) * C ((A : Kl r) * (ζ * c * x₁) ^ 2) := by
            rw [mul_pow, ← C_pow, C_mul (a := ζ⁻¹ ^ 2)]
        _ = C (ζ⁻¹ ^ 2) * ((X + C (ζ * c * (A : Kl r))) ^ 2 -
              C ((A : Kl r) * (ζ * c * x₁) ^ 2)) := by ring
        _ = C ζ⁻¹ ^ 2 * ((X + C (ζ * c * (A : Kl r))) ^ 2 -
              C ((A : Kl r) * (ζ * c * x₁) ^ 2)) := by rw [C_pow]
    have h2 : scaleEquiv (A := (A : Kl r)) ζ⁻¹ hc_inv
        (CoordRing.y (Kl r) r (A : Kl r) - AdjoinRoot.of (poly (Kl r) r (A : Kl r))
          (C y₀ + C (y₁ * (c * x₁)⁻¹) * (X + C (c * (A : Kl r))))) =
        CoordRing.y (Kl r) r (A : Kl r) - AdjoinRoot.of (poly (Kl r) r (A : Kl r))
          (C y₀ + C (y₁ * (ζ * c * x₁)⁻¹) * (X + C (ζ * c * (A : Kl r)))) := by
      rw [map_sub, CoordRing.y, scaleEquiv_y, scaleEquiv_of]
      congr 2
      rw [map_add (aeval _), map_mul (aeval _), map_add (aeval _), aeval_C, aeval_C, aeval_C,
        aeval_X, Polynomial.algebraMap_eq]
      congr 1
      have hmul_inv : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hz_ne
      have hcoeff1 : y₁ * (c * x₁)⁻¹ * ζ⁻¹ = y₁ * (ζ * c * x₁)⁻¹ := by
        rw [mul_assoc ζ c x₁, mul_inv]; ring
      have hcoeff2 : y₁ * (c * x₁)⁻¹ * (c * (A : Kl r)) =
          y₁ * (ζ * c * x₁)⁻¹ * (ζ * c * (A : Kl r)) := by
        calc y₁ * (c * x₁)⁻¹ * (c * (A : Kl r))
            = y₁ * (c * x₁)⁻¹ * ((ζ⁻¹ * ζ) * (c * (A : Kl r))) := by rw [hmul_inv, one_mul]
          _ = (y₁ * (c * x₁)⁻¹ * ζ⁻¹) * (ζ * c * (A : Kl r)) := by ring
          _ = y₁ * (ζ * c * x₁)⁻¹ * (ζ * c * (A : Kl r)) := by rw [hcoeff1]
      calc C (y₁ * (c * x₁)⁻¹) * (C ζ⁻¹ * X + C (c * (A : Kl r)))
          = C (y₁ * (c * x₁)⁻¹ * ζ⁻¹) * X + C (y₁ * (c * x₁)⁻¹ * (c * (A : Kl r))) := by
              rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul]
        _ = C (y₁ * (ζ * c * x₁)⁻¹) * X + C (y₁ * (ζ * c * x₁)⁻¹ * (ζ * c * (A : Kl r))) := by
              rw [hcoeff1, hcoeff2]
        _ = C (y₁ * (ζ * c * x₁)⁻¹) * (X + C (ζ * c * (A : Kl r))) := by
              rw [mul_add, ← C_mul]
    have hu : IsUnit (AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (C (ζ⁻¹ ^ 2))) :=
      (isUnit_C.mpr (IsUnit.mk0 (ζ⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hz_ne)))).map _
    rw [scaledCuspPairIdeal, scaledCuspPairIdeal, Ideal.map_span, Set.image_pair, h1, h2,
      span_pair_unit_mul hu]
  induction n with
  | zero =>
    simp only [pow_zero]
    exact congrArg (fun I => Compl.of r (J (Kl r) r (A : Kl r)) (Additive.ofMul (ClassGroup.mk0 I)))
      (Subtype.ext (scaledCuspPairIdeal_one r A x₁ y₀ y₁).symm)
  | succ n ihn =>
    rw [pow_succ']
    change zLsEnd r A ((zLsEnd r A ^ n) _) = _
    rw [ihn]
    let f : J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r) := TL r A
    change Compl.map r f (Compl.of r _ _) = _
    rw [Compl.map_of_apply]
    congr 1
    show Additive.ofMul (ClassGroup.mulEquiv (scaleEquiv (A := (A : Kl r)) (zetaL r)⁻¹ _)
        (ClassGroup.mk0 _)) = _
    rw [ClassGroup.mulEquiv_mk0]
    congr 2
    exact Subtype.ext ((hmap_step (zetaL r ^ n)).trans (by rw [pow_succ']))

/-- Galois-orbit identification for `scaledCuspPairIdeal` in the `δ = +1` case. -/
theorem trG_scaledCuspPairIdeal_eq_mumford (A : ℤ) (hA : legendreSym r A = -1)
    (c x₁ y₀ y₁ : Kl r)
    (u v : ℚ_[r][X])
    (hsplit : u.map (algebraMap ℚ_[r] (Kl r)) =
      ∏ σ : (ZMod r)ˣ,
        (((X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2)).map
          (autL r σ : Kl r →+* Kl r)))
    (hcop : ∀ σ τ : (ZMod r)ˣ, σ ≠ τ →
      IsCoprime
        (((X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2)).map
          (autL r σ : Kl r →+* Kl r))
        (((X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2)).map
          (autL r τ : Kl r →+* Kl r)))
    (hv_congr : ∀ σ : (ZMod r)ˣ,
      (((X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2)).map
          (autL r σ : Kl r →+* Kl r)) ∣
        (C y₀ + C (y₁ * (c * x₁)⁻¹) * (X + C (c * (A : Kl r)))).map (autL r σ : Kl r →+* Kl r) -
          v.map (algebraMap ℚ_[r] (Kl r))) :
    haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) (ne_zero_of_legendre hA)
    haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) (ne_zero_of_legendre hA)
    trG r A (Compl.of r (J (Kl r) r (A : Kl r))
        (Additive.ofMul (ClassGroup.mk0
          ⟨scaledCuspPairIdeal r A c x₁ y₀ y₁,
            mem_nonZeroDivisors_iff_ne_zero.mpr (scaledCuspPairIdeal_ne_bot r A c x₁ y₀ y₁)⟩))) =
      Compl.of r _ (bcQ r A (coordCls r A (mumfordCoordIdeal r A u v))) := by
  classical
  have hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) hA_ne
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
  set u_p : (Kl r)[X] := (X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2)
  set v_p : (Kl r)[X] := C y₀ + C (y₁ * (c * x₁)⁻¹) * (X + C (c * (A : Kl r)))
  have hI_σ_ne : ∀ σ : (ZMod r)ˣ,
      Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u_p.map (autL r σ : Kl r →+* Kl r)),
        CoordRing.y (Kl r) r (A : Kl r) -
          AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v_p.map (autL r σ : Kl r →+* Kl r))} :
        Set (CoordRing (Kl r) r (A : Kl r))) ≠ ⊥ := fun σ hbot => by
    have hmem : AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u_p.map (autL r σ : Kl r →+* Kl r)) ∈
        Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u_p.map (autL r σ : Kl r →+* Kl r)),
          CoordRing.y (Kl r) r (A : Kl r) -
            AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v_p.map (autL r σ : Kl r →+* Kl r))} :
          Set (CoordRing (Kl r) r (A : Kl r))) :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [hbot, Ideal.mem_bot] at hmem
    have hp0 : u_p.map (autL r σ : Kl r →+* Kl r) = 0 := GenFermat.OddHyperelliptic.of_injective (by rw [hmem, map_zero])
    have hmon : u_p.Monic := ((monic_X_add_C _).pow 2).sub_of_left (lt_of_le_of_lt degree_C_le (by
      rw [degree_eq_natDegree ((monic_X_add_C _).pow 2).ne_zero,
        (monic_X_add_C _).natDegree_pow, natDegree_X_add_C, mul_one]; decide))
    exact (hmon.map (autL r σ : Kl r →+* Kl r)).ne_zero hp0
  rw [trG_apply]
  have hterm_sLs : ∀ σ : (ZMod r)ˣ,
      sLs r A σ (Compl.of r _ (Additive.ofMul (ClassGroup.mk0
        ⟨scaledCuspPairIdeal r A c x₁ y₀ y₁,
          mem_nonZeroDivisors_iff_ne_zero.mpr (scaledCuspPairIdeal_ne_bot r A c x₁ y₀ y₁)⟩))) =
      Compl.of r _ (Additive.ofMul (ClassGroup.mk0
        ⟨Ideal.span {AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u_p.map (autL r σ : Kl r →+* Kl r)),
          CoordRing.y (Kl r) r (A : Kl r) -
            AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v_p.map (autL r σ : Kl r →+* Kl r))},
          mem_nonZeroDivisors_iff_ne_zero.mpr (hI_σ_ne σ)⟩)) := fun σ => by
    change Compl.map r (gL r A σ) (Compl.of r _ _) = _
    rw [Compl.map_of_apply]
    congr 1
    change JmapInt r A (autL r σ : Kl r →+* Kl r) _ = _
    rw [JmapInt_eq]
    exact JmapEq_span_pair r (autL r σ : Kl r →+* Kl r) (A : Kl r) (A : Kl r)
      (map_intCast (autL r σ : Kl r →+* Kl r) A) u_p v_p
      (scaledCuspPairIdeal_ne_bot r A c x₁ y₀ y₁) (hI_σ_ne σ)
  simp_rw [hterm_sLs]
  rw [← map_sum (Compl.of r (J (Kl r) r (A : Kl r)))]
  congr 1
  rw [sum_ofMul_mk0 Finset.univ
    (fun σ : (ZMod r)ˣ => Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u_p.map (autL r σ : Kl r →+* Kl r)),
      CoordRing.y (Kl r) r (A : Kl r) -
        AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v_p.map (autL r σ : Kl r →+* Kl r))} :
      Set (CoordRing (Kl r) r (A : Kl r)))) hI_σ_ne]
  have hprod_ideal :
      ∏ σ : (ZMod r)ˣ, Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u_p.map (autL r σ : Kl r →+* Kl r)),
        CoordRing.y (Kl r) r (A : Kl r) -
          AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v_p.map (autL r σ : Kl r →+* Kl r))} :
        Set (CoordRing (Kl r) r (A : Kl r))) =
      Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u.map (algebraMap ℚ_[r] (Kl r))),
        CoordRing.y (Kl r) r (A : Kl r) -
          AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v.map (algebraMap ℚ_[r] (Kl r)))} :
        Set (CoordRing (Kl r) r (A : Kl r))) := by
    calc ∏ σ : (ZMod r)ˣ, Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u_p.map (autL r σ : Kl r →+* Kl r)),
            CoordRing.y (Kl r) r (A : Kl r) -
              AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v_p.map (autL r σ : Kl r →+* Kl r))} :
            Set (CoordRing (Kl r) r (A : Kl r)))
        = ∏ σ : (ZMod r)ˣ, Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u_p.map (autL r σ : Kl r →+* Kl r)),
            CoordRing.y (Kl r) r (A : Kl r) -
              AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v.map (algebraMap ℚ_[r] (Kl r)))} :
            Set (CoordRing (Kl r) r (A : Kl r))) :=
          Finset.prod_congr rfl fun σ _ => ideal_span_pair_congr_v r (hv_congr σ)
      _ = Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (∏ σ : (ZMod r)ˣ, u_p.map (autL r σ : Kl r →+* Kl r)),
            CoordRing.y (Kl r) r (A : Kl r) -
              AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v.map (algebraMap ℚ_[r] (Kl r)))} :
            Set (CoordRing (Kl r) r (A : Kl r))) :=
          ideal_span_pair_prod_eq r _ _ _ fun σ _ τ _ hne => hcop σ τ hne
      _ = _ := by rw [← hsplit]
  have hprod_ne : ∏ σ : (ZMod r)ˣ, Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u_p.map (autL r σ : Kl r →+* Kl r)),
      CoordRing.y (Kl r) r (A : Kl r) -
        AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v_p.map (autL r σ : Kl r →+* Kl r))} :
      Set (CoordRing (Kl r) r (A : Kl r))) ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => hI_σ_ne σ
  have hI'_ne : Ideal.span ({AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (u.map (algebraMap ℚ_[r] (Kl r))),
      CoordRing.y (Kl r) r (A : Kl r) -
        AdjoinRoot.of (poly (Kl r) r (A : Kl r)) (v.map (algebraMap ℚ_[r] (Kl r)))} :
      Set (CoordRing (Kl r) r (A : Kl r))) ≠ ⊥ := by
    rw [← hprod_ideal]; exact hprod_ne
  unfold bcQ coordCls
  rw [dite_eq_left (mumfordCoordIdeal_ne_bot r A u v), JmapInt_eq]
  change _ = JmapEq (ℓ := r) (algebraMap ℚ_[r] (Kl r)) (A : ℚ_[r]) (A : Kl r)
      (map_intCast (algebraMap ℚ_[r] (Kl r)) A)
      (Additive.ofMul (ClassGroup.mk0 ⟨Ideal.span {AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) u,
        CoordRing.y ℚ_[r] r (A : ℚ_[r]) - AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) v},
        mem_nonZeroDivisors_iff_ne_zero.mpr (mumfordCoordIdeal_ne_bot r A u v)⟩))
  rw [JmapEq_span_pair r (algebraMap ℚ_[r] (Kl r)) (A : ℚ_[r]) (A : Kl r)
    (map_intCast (algebraMap ℚ_[r] (Kl r)) A) u v
    (mumfordCoordIdeal_ne_bot r A u v) hI'_ne]
  congr 2
  exact Subtype.ext hprod_ideal

/-- Helper: algebraic evaluation of `2 * quadRe (A : Kl r) (aeval α S_u)` in the `δ = +1` case. -/
theorem eval_S_u_pos (h3 : 3 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ' : ℤ_[r]ˣ)
    (hρ' : (ρ' : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]))
    (i : Fin ((r - 1) / 2)) (m k M : ℕ)
    (inv_v : ℚ_[r][X]) (β_inv : DescentAlg (Kl r) (A : Kl r)) :
    let hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
    let t := cuspParamPos r A i
    let xO := -(A : OL r A) + AdjoinRoot.of _ (lamO r) * t
    let wO := cuspInvSqrtOL r h3 A hA0 hq t
    let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
    let vO := iq • wO ^ 2
    let α := embOL r A (AdjoinRoot.of _ (zetaO r ^ k) * xO)
    let β := embOL r A (cuspPtYPos r h3 A hA0 hq ρ' t)
    β * β_inv = 1 → aeval α inv_v = β_inv →
    2 * quadRe (A : Kl r)
        (aeval α (∑ j ∈ range M, C (cCoeffQ r m j * (A : ℚ_[r]) ^ j) * X ^ m * inv_v ^ (2 * j + 1))) =
      zetaL r ^ (m * k) *
        ((embOR r ((ρ' : ℤ_[r]) • gaussSumOR r))⁻¹ *
          (2 * ∑ j ∈ range M,
            algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
              embOR r (OL.im r A (xO ^ m * wO * vO ^ j)))) := by
  intro hA0 t xO wO iq vO α β hβ_mul_inv hinv_v_eq
  have hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  let L := DescentAlg (Kl r) (A : Kl r)
  set yO : OL r A := cuspPtYPos r h3 A hA0 hq ρ' t
  set ρg : OR r := (ρ' : ℤ_[r]) • gaussSumOR r
  have hρg_sq : ρg ^ 2 = -(r : OR r) * (fermatQuotient r A : OR r) := by
    have hpm_int : legendreSym r (-1) * legendreSym r (-1) = 1 := by
      rw [← legendreSym.mul, neg_one_mul, neg_neg]; simp
    have hpm : (legendreSym r (-1) : OR r) * (legendreSym r (-1) : OR r) = 1 := by
      rw [← Int.cast_mul, hpm_int, Int.cast_one]
    dsimp only [ρg]
    rw [_root_.smul_pow, hρ', gaussSumOR_sq r h3, Algebra.smul_def, map_mul, map_neg,
      map_intCast, map_intCast]
    calc -(legendreSym r (-1) : OR r) * (fermatQuotient r A : OR r) *
            ((legendreSym r (-1) : OR r) * (r : OR r))
        = -(((legendreSym r (-1) : OR r) * (legendreSym r (-1) : OR r)) *
            (r : OR r) * (fermatQuotient r A : OR r)) := by ring
      _ = -(r : OR r) * (fermatQuotient r A : OR r) := by rw [hpm]; ring
  have hρg_K : embOR r ρg ^ 2 = -(r : Kl r) * (fermatQuotient r A : Kl r) := by
    rw [← map_pow, hρg_sq, map_mul, map_neg, map_natCast, map_intCast]
  have hqiq : (fermatQuotient r A : Kl r) * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r]) = 1 := by
    have h1 : (fermatQuotient r A : ℤ_[r]) * iq = 1 := mul_padicInv r _ (by rwa [map_intCast])
    have h2 := congrArg (fun z : ℤ_[r] => algebraMap ℚ_[r] (Kl r) (z : ℚ_[r])) h1
    rw [PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_one, map_mul, map_intCast, map_one] at h2
    exact h2
  have hne_q : (fermatQuotient r A : Kl r) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hqiq; exact zero_ne_one hqiq
  have hne_A : (A : Kl r) ≠ 0 := Int.cast_ne_zero.mpr hA_ne
  have hne_r : (-(r : Kl r)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hr.out.ne_zero)
  have hρg_ne : embOR r ρg ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hρg_K
    exact mul_ne_zero hne_r hne_q hρg_K.symm
  have hβ_inv : β_inv =
      AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) *
        sqrtA (Kl r) (A : Kl r) * embOL r A wO := by
    have hyw : yO * wO = AdjoinRoot.of _ ρg * OL.s r A := by
      dsimp only [yO, cuspPtYPos]
      have hw2 := cuspInvSqrtOL_sq_mul r h3 A hA0 hq t
      calc (AdjoinRoot.of _ ρg * OL.s r A) * ((iq • cuspY r h3 A hA0 t) * wO) * wO
          = (AdjoinRoot.of _ ρg * OL.s r A) * (wO ^ 2 * (iq • cuspY r h3 A hA0 t)) := by ring
        _ = AdjoinRoot.of _ ρg * OL.s r A := by rw [hw2, mul_one]
    have hmul : β * (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) *
        sqrtA (Kl r) (A : Kl r) * embOL r A wO) = 1 := by
      calc β * (AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) * sqrtA (Kl r) (A : Kl r) * embOL r A wO)
          = AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) * sqrtA (Kl r) (A : Kl r) *
              embOL r A (yO * wO) := by rw [map_mul (embOL r A)]; ring
        _ = AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) *
              AdjoinRoot.of _ (embOR r ρg) * sqrtA (Kl r) (A : Kl r) ^ 2 := by
            rw [hyw, map_mul (embOL r A), embOL_of, embOL_s]; ring
        _ = AdjoinRoot.of _ (((embOR r ρg)⁻¹ * embOR r ρg) * ((A : Kl r)⁻¹ * (A : Kl r))) := by
            rw [sqrtA_sq, ← map_mul (AdjoinRoot.of _), ← map_mul (AdjoinRoot.of _)]; congr 1; ring
        _ = 1 := by rw [inv_mul_cancel₀ hρg_ne, inv_mul_cancel₀ hne_A, mul_one, map_one]
    calc β_inv = 1 * β_inv := (one_mul _).symm
      _ = (β * (AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) *
            sqrtA (Kl r) (A : Kl r) * embOL r A wO)) * β_inv := by rw [hmul]
      _ = (β * β_inv) * (AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) *
            sqrtA (Kl r) (A : Kl r) * embOL r A wO) := by ring
      _ = AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) *
            sqrtA (Kl r) (A : Kl r) * embOL r A wO := by rw [hβ_mul_inv, one_mul]
  have hA_βinv2 : (A : L) * β_inv ^ 2 =
      algebraMap ℚ_[r] L (-(r : ℚ_[r])⁻¹) * embOL r A vO := by
    have hρg_inv2 : (embOR r ρg)⁻¹ ^ 2 = (-(r : Kl r))⁻¹ * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r]) := by
      rw [inv_pow, hρg_K]
      apply mul_left_cancel₀ (mul_ne_zero hne_r hne_q)
      calc (-(r : Kl r) * (fermatQuotient r A : Kl r)) * (-(r : Kl r) * (fermatQuotient r A : Kl r))⁻¹
          = 1 := mul_inv_cancel₀ (mul_ne_zero hne_r hne_q)
        _ = (-(r : Kl r) * (-(r : Kl r))⁻¹) *
              ((fermatQuotient r A : Kl r) * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r])) := by
            rw [mul_inv_cancel₀ hne_r, hqiq, mul_one]
        _ = (-(r : Kl r) * (fermatQuotient r A : Kl r)) *
              ((-(r : Kl r))⁻¹ * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r])) := by ring
    have hvO_emb : embOL r A vO =
        AdjoinRoot.of _ (algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r])) * embOL r A wO ^ 2 := by
      dsimp only [vO]
      have hsm : iq • wO ^ 2 = AdjoinRoot.of _ (algebraMap ℤ_[r] (OR r) iq) * wO ^ 2 := by
        rw [Algebra.smul_def]; rfl
      rw [hsm, map_mul (embOL r A), embOL_of, embOR_algebraMap, map_pow (embOL r A)]
    have hA_of : (A : L) = AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (A : Kl r) :=
      (map_intCast (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])) A).symm
    have hneg_r_of : algebraMap ℚ_[r] L (-(r : ℚ_[r])⁻¹) =
        AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (-(r : Kl r))⁻¹ := by
      change AdjoinRoot.of _ (algebraMap ℚ_[r] (Kl r) (-(r : ℚ_[r])⁻¹)) = _
      rw [map_neg, map_inv₀, map_natCast, inv_neg]
    rw [hβ_inv, hA_of, hneg_r_of, hvO_emb, mul_pow, mul_pow, sqrtA_sq]
    have hcoeff : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (A : Kl r) *
        (AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) ^ 2 * AdjoinRoot.of _ (A : Kl r)) =
        AdjoinRoot.of _ (-(r : Kl r))⁻¹ * AdjoinRoot.of _ (algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r])) := by
      rw [← map_pow (AdjoinRoot.of _), ← map_mul (AdjoinRoot.of _), ← map_mul (AdjoinRoot.of _),
        ← map_mul (AdjoinRoot.of _)]
      congr 1
      rw [mul_pow, hρg_inv2]
      calc (A : Kl r) * ((-(r : Kl r))⁻¹ * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r]) * (A : Kl r)⁻¹ ^ 2 * (A : Kl r))
          = ((A : Kl r) * (A : Kl r)⁻¹) ^ 2 * (-(r : Kl r))⁻¹ * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r]) := by ring
        _ = (-(r : Kl r))⁻¹ * algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r]) := by
            rw [mul_inv_cancel₀ hne_A, one_pow, one_mul]
    calc AdjoinRoot.of _ (A : Kl r) *
            (AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) ^ 2 *
              AdjoinRoot.of _ (A : Kl r) * embOL r A wO ^ 2)
        = (AdjoinRoot.of _ (A : Kl r) *
            (AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) ^ 2 * AdjoinRoot.of _ (A : Kl r))) *
            embOL r A wO ^ 2 := by ring
      _ = AdjoinRoot.of _ (-(r : Kl r))⁻¹ *
            (AdjoinRoot.of _ (algebraMap ℚ_[r] (Kl r) (iq : ℚ_[r])) * embOL r A wO ^ 2) := by
          rw [hcoeff]; ring
  have hα_pow : α ^ m = AdjoinRoot.of _ (zetaL r ^ (m * k)) * embOL r A (xO ^ m) := by
    dsimp only [α]
    rw [map_mul (embOL r A), embOL_of, map_pow (embOR r), embOR_zetaO, mul_pow,
      ← map_pow (AdjoinRoot.of _), ← pow_mul, mul_comm k m, map_pow (embOL r A)]
  have hqRe_sqrt : ∀ (c : Kl r) (Z : OL r A),
      quadRe (A : Kl r) (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) c *
        sqrtA (Kl r) (A : Kl r) * embOL r A Z) = c * (A : Kl r) * embOR r (OL.im r A Z) := by
    intro c Z
    conv_lhs => rw [quad_decomp (c := (A : OR r)) Z]
    change quadRe (A : Kl r) (AdjoinRoot.of _ c * sqrtA (Kl r) (A : Kl r) *
      embOL r A (AdjoinRoot.of _ (OL.re r A Z) + AdjoinRoot.of _ (OL.im r A Z) * OL.s r A)) = _
    rw [map_add (embOL r A), map_mul (embOL r A), embOL_of, embOL_of, embOL_s, mul_add]
    have h1 : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) c * sqrtA (Kl r) (A : Kl r) *
        AdjoinRoot.of _ (embOR r (OL.re r A Z)) =
        AdjoinRoot.of _ (c * embOR r (OL.re r A Z)) * AdjoinRoot.root (X ^ 2 - C (A : Kl r) : (Kl r)[X]) := by
      rw [map_mul (AdjoinRoot.of _)]; change _ = _ * sqrtA (Kl r) (A : Kl r); ring
    have h2 : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) c * sqrtA (Kl r) (A : Kl r) *
        (AdjoinRoot.of _ (embOR r (OL.im r A Z)) * sqrtA (Kl r) (A : Kl r)) =
        AdjoinRoot.of _ (c * (A : Kl r) * embOR r (OL.im r A Z)) := by
      calc AdjoinRoot.of _ c * sqrtA (Kl r) (A : Kl r) *
              (AdjoinRoot.of _ (embOR r (OL.im r A Z)) * sqrtA (Kl r) (A : Kl r))
          = AdjoinRoot.of _ c * AdjoinRoot.of _ (embOR r (OL.im r A Z)) * sqrtA (Kl r) (A : Kl r) ^ 2 := by ring
        _ = AdjoinRoot.of _ (c * (A : Kl r) * embOR r (OL.im r A Z)) := by
            rw [sqrtA_sq, ← map_mul (AdjoinRoot.of _), ← map_mul (AdjoinRoot.of _)]; congr 1; ring
    rw [h1, h2, map_add, quadRe_of_mul_root', quadRe_of, zero_add]
  have hA_algL : algebraMap ℚ_[r] L (A : ℚ_[r]) = (A : L) := map_intCast _ A
  rw [map_sum (aeval α), map_sum (quadRe (A : Kl r)), Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hpowj : (A : L) ^ j * β_inv ^ (2 * j + 1) = β_inv * ((A : L) * β_inv ^ 2) ^ j := by
    rw [pow_succ' β_inv (2 * j), pow_mul β_inv 2 j, mul_pow (A : L) (β_inv ^ 2) j]; ring
  have hterm_L : aeval α (C (cCoeffQ r m j * (A : ℚ_[r]) ^ j) * X ^ m * inv_v ^ (2 * j + 1)) =
      AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])
        (zetaL r ^ (m * k) * (embOR r ρg)⁻¹ * (A : Kl r)⁻¹ *
          algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j)) *
        sqrtA (Kl r) (A : Kl r) * embOL r A (xO ^ m * wO * vO ^ j) := by
    rw [map_mul (aeval α), map_mul (aeval α), aeval_C, map_pow (aeval α), aeval_X,
      map_pow (aeval α), hinv_v_eq, hα_pow, map_mul (algebraMap ℚ_[r] L),
      map_pow (algebraMap ℚ_[r] L), hA_algL]
    have halg_of : ∀ q : ℚ_[r], algebraMap ℚ_[r] L q =
        AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (algebraMap ℚ_[r] (Kl r) q) := fun _ => rfl
    calc algebraMap ℚ_[r] L (cCoeffQ r m j) * (A : L) ^ j *
            (AdjoinRoot.of _ (zetaL r ^ (m * k)) * embOL r A (xO ^ m)) * β_inv ^ (2 * j + 1)
        = algebraMap ℚ_[r] L (cCoeffQ r m j) * AdjoinRoot.of _ (zetaL r ^ (m * k)) *
            embOL r A (xO ^ m) * ((A : L) ^ j * β_inv ^ (2 * j + 1)) := by ring
      _ = algebraMap ℚ_[r] L (cCoeffQ r m j) * AdjoinRoot.of _ (zetaL r ^ (m * k)) *
            embOL r A (xO ^ m) * (β_inv * ((A : L) * β_inv ^ 2) ^ j) := by rw [hpowj]
      _ = AdjoinRoot.of _ (algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j)) *
            AdjoinRoot.of _ (zetaL r ^ (m * k)) *
            AdjoinRoot.of _ ((embOR r ρg)⁻¹ * (A : Kl r)⁻¹) *
            AdjoinRoot.of _ (algebraMap ℚ_[r] (Kl r) ((-(r : ℚ_[r])⁻¹) ^ j)) *
            sqrtA (Kl r) (A : Kl r) *
            (embOL r A (xO ^ m) * embOL r A wO * embOL r A vO ^ j) := by
          rw [hA_βinv2, mul_pow, hβ_inv, ← map_pow (algebraMap ℚ_[r] L), halg_of, halg_of]; ring
      _ = AdjoinRoot.of _ (zetaL r ^ (m * k) * (embOR r ρg)⁻¹ * (A : Kl r)⁻¹ *
              algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j)) *
            sqrtA (Kl r) (A : Kl r) * embOL r A (xO ^ m * wO * vO ^ j) := by
          rw [map_mul (embOL r A), map_mul (embOL r A), map_pow (embOL r A) vO j,
            map_mul (algebraMap ℚ_[r] (Kl r)), ← map_mul (AdjoinRoot.of _),
            ← map_mul (AdjoinRoot.of _), ← map_mul (AdjoinRoot.of _)]
          congr 2; congr 1; ring
  rw [hterm_L, hqRe_sqrt]
  calc 2 * (zetaL r ^ (m * k) * (embOR r ρg)⁻¹ * (A : Kl r)⁻¹ *
          algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
          (A : Kl r) * embOR r (OL.im r A (xO ^ m * wO * vO ^ j)))
      = 2 * ((A : Kl r)⁻¹ * (A : Kl r)) * zetaL r ^ (m * k) * (embOR r ρg)⁻¹ *
          (algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
            embOR r (OL.im r A (xO ^ m * wO * vO ^ j))) := by ring
    _ = zetaL r ^ (m * k) * ((embOR r ρg)⁻¹ * (2 *
          (algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
            embOR r (OL.im r A (xO ^ m * wO * vO ^ j))))) := by
        rw [inv_mul_cancel₀ hne_A]; ring

/-- Helper 1 for `eval_trG_cuspGenPos`: characteristic polynomial `u₀ ∈ ℤ_[r][X]` of `αO` over `ℤ_[r]`
with `u₀(-A) = r^2 * u_n` (`IsUnit u_n`) and `u₀ ≡ (X + A)^(2*(r-1)) (mod r)`. -/
private theorem cuspPos_charpoly_u0 (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (i : Fin ((r - 1) / 2)) {k : ℕ} (hk : k ∈ Icc 1 (r - 1)) :
    let h3 : 3 ≤ r := by omega
    let t := cuspParamPos r A i
    let xO := -(A : OL r A) + AdjoinRoot.of _ (lamO r) * t
    let αO : OL r A := AdjoinRoot.of _ (zetaO r ^ k) * xO
    ∃ u₀ : ℤ_[r][X], u₀.Monic ∧ u₀.natDegree = 2 * (r - 1) ∧ aeval αO u₀ = 0 ∧
      (∃ u_n : ℤ_[r], IsUnit u_n ∧ u₀.eval (-(A : ℤ_[r])) = (r : ℤ_[r]) ^ 2 * u_n) ∧
      u₀.map PadicInt.toZMod = (X + C (A : ZMod r)) ^ (2 * (r - 1)) := by
  intro h3 t xO αO
  have hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
  have h1_sub_zk : 1 - zetaO r ^ k = lamO r * ∑ j ∈ range k, zetaO r ^ j := by
    rw [lamO, mul_comm]; exact (geom_sum_mul_neg (zetaO r) k).symm
  set s_k : OR r := ∑ j ∈ range k, zetaO r ^ j
  set w_OL : OL r A := AdjoinRoot.of _ ((A : OR r) * s_k) +
    AdjoinRoot.of _ (zetaO r ^ k * lamO r ^ (i : ℕ)) * OL.s r A
  have hα_eq : αO + (A : OL r A) = AdjoinRoot.of _ (lamO r) * w_OL := by
    have hA_of : (A : OL r A) =
        AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (A : OR r) :=
      (map_intCast (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])) A).symm
    have hlam_s : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) *
        AdjoinRoot.of _ ((A : OR r) * s_k) =
        AdjoinRoot.of _ ((A : OR r) * (1 - zetaO r ^ k)) := by
      rw [← map_mul]; congr 1; linear_combination -(A : OR r) * h1_sub_zk
    have hmul_of : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) *
        (AdjoinRoot.of _ (zetaO r ^ k * lamO r ^ (i : ℕ)) * OL.s r A) =
        AdjoinRoot.of _ (zetaO r ^ k) *
          (AdjoinRoot.of _ (lamO r) * (AdjoinRoot.of _ (lamO r ^ (i : ℕ)) * OL.s r A)) := by
      rw [map_mul]; ring
    dsimp only [αO, xO, t, cuspParamPos, w_OL]
    conv_rhs => rw [mul_add, hlam_s, hmul_of]
    rw [hA_of, map_mul, map_sub, map_one]; ring
  have hw_OL_u : IsUnit w_OL := by
    set n_OR : OR r := ((A : OR r) * s_k) ^ 2 - (A : OR r) * (zetaO r ^ k * lamO r ^ (i : ℕ)) ^ 2
    have hnorm_eq : w_OL * conjOL r A w_OL = AdjoinRoot.of _ n_OR := by
      dsimp only [w_OL, n_OR]
      rw [map_add (conjOL r A), map_mul (conjOL r A), conjOL_of, conjOL_of, conjOL_s, mul_neg]
      have hs2 : OL.s r A ^ 2 = AdjoinRoot.of _ (A : OR r) := quad_root_sq (A : OR r)
      calc (AdjoinRoot.of _ ((A : OR r) * s_k) +
              AdjoinRoot.of _ (zetaO r ^ k * lamO r ^ (i : ℕ)) * OL.s r A) *
            (AdjoinRoot.of _ ((A : OR r) * s_k) +
              -(AdjoinRoot.of _ (zetaO r ^ k * lamO r ^ (i : ℕ)) * OL.s r A))
          = AdjoinRoot.of _ ((A : OR r) * s_k) ^ 2 -
              AdjoinRoot.of _ (zetaO r ^ k * lamO r ^ (i : ℕ)) ^ 2 * OL.s r A ^ 2 := by ring
        _ = AdjoinRoot.of _ (((A : OR r) * s_k) ^ 2 -
              (A : OR r) * (zetaO r ^ k * lamO r ^ (i : ℕ)) ^ 2) := by
            rw [hs2, ← map_pow (AdjoinRoot.of _), ← map_pow (AdjoinRoot.of _),
              ← map_mul (AdjoinRoot.of _), ← map_sub (AdjoinRoot.of _)]; congr 1; ring
    have hn_u : IsUnit n_OR := by
      refine isUnit_or_of_coeffPi_zero_ne r h3 n_OR ?_
      have hA_c0 : coeffPi r 0 (modR r h3 (A : OR r)) = (A : ZMod r) := by
        rw [map_intCast,
          show (A : TruncR r (ZMod r)) = algebraMap (ZMod r) (TruncR r (ZMod r)) (A : ZMod r) from
            (map_intCast (algebraMap (ZMod r) (TruncR r (ZMod r))) A).symm,
          coeffPi, coeffN_of (r - 1) (by omega), ite_eq_left rfl]
      have hsk_c0 : coeffPi r 0 (modR r h3 s_k) = (k : ZMod r) := by
        dsimp only [s_k]; rw [map_sum, map_sum]
        calc ∑ j ∈ range k, coeffPi r 0 (modR r h3 (zetaO r ^ j))
            = ∑ _j ∈ range k, (1 : ZMod r) := sum_congr rfl fun j _ => coeffPi_zero_modR_zetaO_pow r h3 j
          _ = (k : ZMod r) := by rw [sum_const, card_range, nsmul_one]
      have hk_ne : (k : ZMod r) ≠ 0 := natCast_ne_zero' (mem_Icc.mp hk).1 (by have := (mem_Icc.mp hk).2; omega)
      have hsq_c0 : ∀ x : OR r, coeffPi r 0 (modR r h3 (x ^ 2)) = coeffPi r 0 (modR r h3 x) ^ 2 := fun x => by
        rw [sq, sq, map_mul, coeffPi_zero_mul r h3]
      dsimp only [n_OR]
      rw [map_sub (modR r h3), map_sub (coeffPi r 0), hsq_c0, map_mul (modR r h3),
        coeffPi_zero_mul r h3, hA_c0, hsk_c0, map_mul (modR r h3), coeffPi_zero_mul r h3,
        hA_c0, hsq_c0, map_mul (modR r h3), coeffPi_zero_mul r h3,
        coeffPi_zero_modR_zetaO_pow r h3 k, one_mul]
      by_cases hi0 : (i : ℕ) = 0
      · rw [hi0, pow_zero, map_one, coeffPi, coeffN_one (r - 1) (by omega), ite_eq_left rfl,
          one_pow, mul_one]
        intro h0
        have hAk2 : (A : ZMod r) * (k : ZMod r) ^ 2 = 1 :=
          mul_left_cancel₀ hA0 (by linear_combination h0)
        have hsqA : IsSquare (A : ZMod r) := ⟨(k : ZMod r)⁻¹, by
          apply mul_right_cancel₀ (pow_ne_zero 2 hk_ne)
          calc (A : ZMod r) * (k : ZMod r) ^ 2 = 1 := hAk2
            _ = (k : ZMod r)⁻¹ * (k : ZMod r)⁻¹ * (k : ZMod r) ^ 2 := by
                rw [sq, ← mul_assoc, mul_assoc (k : ZMod r)⁻¹, inv_mul_cancel₀ hk_ne, mul_one,
                  inv_mul_cancel₀ hk_ne]⟩
        have hleg_ne : legendreSym r A ≠ -1 :=
          mt (legendreSym.eq_neg_one_iff r).mp (not_not.mpr hsqA)
        exact hleg_ne hA
      · have hlam_c0 : coeffPi r 0 (modR r h3 (lamO r ^ (i : ℕ))) = 0 :=
          (lamO_pow_dvd_iff_coeffPi r h3 (by have := i.isLt; omega) _).mp dvd_rfl 0 (by omega)
        rw [hlam_c0, zero_pow two_ne_zero, mul_zero, sub_zero]
        exact pow_ne_zero 2 (mul_ne_zero hA0 hk_ne)
    obtain ⟨n_inv, hn_inv⟩ := hn_u.exists_right_inv
    refine isUnit_iff_exists_inv.mpr ⟨conjOL r A w_OL * AdjoinRoot.of _ n_inv, ?_⟩
    rw [← mul_assoc, hnorm_eq, ← map_mul, hn_inv, map_one]
  exact ol_charpoly_of_lamO_mul r h3 A αO w_OL hα_eq hw_OL_u

/-- Helper 2 for `eval_trG_cuspGenPos`: Galois orbit, irreducibility, `v`, `inv_v`, `trG` Mumford
identification, and `polyTrace` identity for `u₀`. -/
private theorem cuspPos_orbit_data (h7 : 7 ≤ r) (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ' : ℤ_[r]ˣ)
    (hρ' : (ρ' : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]))
    (i : Fin ((r - 1) / 2)) {k : ℕ} (hk : k ∈ Icc 1 (r - 1))
    (u₀ : ℤ_[r][X]) (hu₀_m : u₀.Monic) (hu₀_deg : u₀.natDegree = 2 * (r - 1))
    (hu₀_root : aeval (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (zetaO r ^ k) *
      (-(A : OL r A) + AdjoinRoot.of _ (lamO r) * cuspParamPos r A i)) u₀ = 0) :
    let h3 : 3 ≤ r := by omega
    let hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
    let t := cuspParamPos r A i
    let xO := -(A : OL r A) + AdjoinRoot.of _ (lamO r) * t
    let α := embOL r A (AdjoinRoot.of _ (zetaO r ^ k) * xO)
    let β := embOL r A (cuspPtYPos r h3 A hA0 hq ρ' t)
    let u := u₀.map PadicInt.Coe.ringHom
    ∃ v inv_v : ℚ_[r][X], ∃ β_inv : DescentAlg (Kl r) (A : Kl r),
      Irreducible u ∧
      u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 ∧
      u ∣ v * inv_v - 1 ∧
      β * β_inv = 1 ∧ aeval α inv_v = β_inv ∧
      trG r A ((zLsEnd r A ^ k) (cuspGenPos r h3 A hA0 hq ρ' i)) =
        Compl.of r _ (bcQ r A (coordCls r A (mumfordCoordIdeal r A u v))) ∧
      (∀ S_u : ℚ_[r][X], polyTrace u S_u =
        Algebra.trace ℚ_[r] (Kl r) (2 * quadRe (A : Kl r) (aeval α S_u))) := by
  classical
  intro h3 hA0 t xO α β u
  have hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) hA_ne
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) hA_ne
  haveI : Module.Finite ℚ_[r] (Kl r) := ((zetaL_prim r).powerBasis ℚ_[r]).finite
  haveI : Fact (Irreducible (X ^ 2 - C (A : Kl r) : (Kl r)[X])) :=
    ⟨irreducible_X_sq_sub_padicCyclo r A hA⟩
  let L := DescentAlg (Kl r) (A : Kl r)
  letI : Field L := AdjoinRoot.instField
  have hmon_L : (X ^ 2 - C (A : Kl r) : (Kl r)[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  haveI : Module.Finite (Kl r) L := hmon_L.finite_adjoinRoot
  haveI : Module.Finite ℚ_[r] L := Module.Finite.trans (Kl r) L
  have hfin_L_K : Module.finrank (Kl r) L = 2 := by
    let pb := AdjoinRoot.powerBasis hmon_L.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have hfin_L_Q : Module.finrank ℚ_[r] L = 2 * (r - 1) := by
    rw [← Module.finrank_mul_finrank ℚ_[r] (Kl r) L, finrank_Kl, hfin_L_K, mul_comm]
  set yO : OL r A := cuspPtYPos r h3 A hA0 hq ρ' t
  set αO : OL r A := AdjoinRoot.of _ (zetaO r ^ k) * xO
  have hyO_sq : yO ^ 2 = xO ^ r + (A : OL r A) := cuspPtYPos_sq r h3 A hA0 hq ρ' hρ' t
  have hαO_curve : yO ^ 2 = αO ^ r + (A : OL r A) := by
    dsimp only [αO]
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm k r, pow_mul, zetaO_pow, one_pow, map_one,
      one_mul, hyO_sq]
  have hu_m : u.Monic := hu₀_m.map PadicInt.Coe.ringHom
  have hu_deg : u.natDegree = 2 * (r - 1) := by rw [hu₀_m.natDegree_map, hu₀_deg]
  set c : Kl r := zetaL r ^ k
  set x₁ : Kl r := embOR r (lamO r ^ ((i : ℕ) + 1))
  set y₀ : Kl r := embOR r (OL.re r A yO)
  set y₁ : Kl r := embOR r (OL.im r A yO)
  have hA_autL : ∀ σ : (ZMod r)ˣ, autL r σ (A : Kl r) = (A : Kl r) := fun σ => map_intCast _ A
  have hA_embOL : embOL r A (A : OL r A) = (A : L) := map_intCast _ A
  have hA_algL : algebraMap ℚ_[r] L (A : ℚ_[r]) = (A : L) := map_intCast _ A
  have hx₁_ne : x₁ ≠ 0 := by
    dsimp only [x₁]
    rw [map_pow]
    refine pow_ne_zero _ ?_
    rw [lamO, map_sub, map_one, embOR_zetaO]
    exact sub_ne_zero.mpr ((zetaL_prim r).ne_one hr.out.one_lt).symm
  have hc_ne : c ≠ 0 := pow_ne_zero k ((zetaL_prim r).ne_zero hr.out.ne_zero)
  have hcx₁_ne : c * x₁ ≠ 0 := mul_ne_zero hc_ne hx₁_ne
  have hα_decomp : α = AdjoinRoot.of _ (-(c * (A : Kl r))) +
      AdjoinRoot.of _ (c * x₁) * sqrtA (Kl r) (A : Kl r) := by
    have hαO_decomp : αO = AdjoinRoot.of _ (-(zetaO r ^ k * (A : OR r))) +
        AdjoinRoot.of _ (zetaO r ^ k * lamO r ^ ((i : ℕ) + 1)) * OL.s r A := by
      have hA_ofO : (A : OL r A) =
          AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (A : OR r) :=
        (map_intCast (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])) A).symm
      have hpow : lamO r * lamO r ^ (i : ℕ) = lamO r ^ ((i : ℕ) + 1) := by rw [pow_succ']
      dsimp only [αO, xO, t, cuspParamPos]
      rw [hA_ofO, mul_add, mul_neg, ← map_mul (AdjoinRoot.of _), ← map_neg (AdjoinRoot.of _),
        ← mul_assoc, ← mul_assoc, ← map_mul (AdjoinRoot.of _), ← map_mul (AdjoinRoot.of _),
        mul_assoc, hpow]
    dsimp only [α, c, x₁]
    change embOL r A αO = _
    rw [hαO_decomp, map_add (embOL r A), map_mul (embOL r A), embOL_of, embOL_of, embOL_s,
      map_neg (embOR r), map_mul (embOR r), map_pow (embOR r), embOR_zetaO,
      map_intCast (embOR r), map_mul (embOR r), map_pow (embOR r), embOR_zetaO]
  have hβ_decomp : β = AdjoinRoot.of _ y₀ + AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r) := by
    dsimp only [β, y₀, y₁]
    change embOL r A yO = _
    conv_lhs => rw [quad_decomp (c := (A : OR r)) yO]
    change embOL r A (AdjoinRoot.of _ (OL.re r A yO) + AdjoinRoot.of _ (OL.im r A yO) * OL.s r A) = _
    rw [map_add (embOL r A), map_mul (embOL r A), embOL_of, embOL_of, embOL_s]
  have hα_root : aeval α u = 0 := by
    have hemb : ∀ (z : OL r A) (g : ℤ_[r][X]), aeval (embOL r A z) (g.map PadicInt.Coe.ringHom) =
        embOL r A (aeval z g) := fun z g => by
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ => simp only [Polynomial.map_add, map_add, ih₁, ih₂]
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X,
          map_mul (aeval (embOL r A z)), map_pow (aeval (embOL r A z)), aeval_C, aeval_X,
          map_mul (aeval z), map_pow (aeval z), aeval_C, aeval_X,
          map_mul (embOL r A), map_pow (embOL r A), PadicInt.Coe.ringHom_apply]
        congr 1
        change AdjoinRoot.of _ (algebraMap ℚ_[r] (Kl r) (a : ℚ_[r])) =
          embOL r A (AdjoinRoot.of _ (algebraMap ℤ_[r] (OR r) a))
        rw [embOL_of, embOR_algebraMap]
    change aeval (embOL r A αO) (u₀.map PadicInt.Coe.ringHom) = 0
    rw [hemb αO u₀, hu₀_root, map_zero]
  have haut_α : ∀ σ : (ZMod r)ˣ,
      autLL r A σ α = AdjoinRoot.of _ (-(autL r σ c * (A : Kl r))) +
        AdjoinRoot.of _ (autL r σ (c * x₁)) * sqrtA (Kl r) (A : Kl r) ∧
      autLL r A σ (conjL r A α) = AdjoinRoot.of _ (-(autL r σ c * (A : Kl r))) -
        AdjoinRoot.of _ (autL r σ (c * x₁)) * sqrtA (Kl r) (A : Kl r) := fun σ => by
    constructor
    · rw [hα_decomp, map_add (autLL r A σ), map_mul (autLL r A σ), autLL_of, autLL_of, autLL_sqrtA,
        map_neg (autL r σ), map_mul (autL r σ), hA_autL σ]
    · rw [hα_decomp, map_add (conjL r A), map_mul (conjL r A), conjL_of, conjL_of, conjL_sqrtA,
        mul_neg, map_add (autLL r A σ), map_neg (autLL r A σ), map_mul (autLL r A σ), autLL_of,
        autLL_of, autLL_sqrtA, map_neg (autL r σ), map_mul (autL r σ), hA_autL σ]; ring
  have hre_aut : ∀ σ : (ZMod r)ˣ,
      quadRe (A : Kl r) (autLL r A σ α) = -(autL r σ c * (A : Kl r)) ∧
      quadRe (A : Kl r) (autLL r A σ (conjL r A α)) = -(autL r σ c * (A : Kl r)) := fun σ => by
    constructor
    · rw [(haut_α σ).1, map_add, quadRe_of, sqrtA, quadRe_of_mul_root', add_zero]
    · rw [(haut_α σ).2, map_sub, quadRe_of, sqrtA, quadRe_of_mul_root', sub_zero]
  have him_aut : ∀ σ : (ZMod r)ˣ,
      quadIm (A : Kl r) (autLL r A σ α) = autL r σ (c * x₁) ∧
      quadIm (A : Kl r) (autLL r A σ (conjL r A α)) = -(autL r σ (c * x₁)) := fun σ => by
    constructor
    · rw [(haut_α σ).1, map_add, quadIm_of, sqrtA, quadIm_of_mul_root', zero_add]
    · rw [(haut_α σ).2, map_sub, quadIm_of, sqrtA, quadIm_of_mul_root', zero_sub]
  have hc_inj : Function.Injective (fun σ : (ZMod r)ˣ => autL r σ c) := by
    intro σ τ heq
    dsimp only [c] at heq
    have hpow_mod : ∀ n : ℕ, zetaL r ^ n = zetaL r ^ (n % r) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n r, pow_add, pow_mul, (zetaL_prim r).pow_eq_one, one_pow, one_mul]
    rw [map_pow, map_pow, autL_zeta, autL_zeta, ← pow_mul, ← pow_mul,
      hpow_mod ((σ : ZMod r).val * k), hpow_mod ((τ : ZMod r).val * k)] at heq
    have hmod : ((σ : ZMod r).val * k) % r = ((τ : ZMod r).val * k) % r :=
      (zetaL_prim r).pow_inj (Nat.mod_lt _ hr.out.pos) (Nat.mod_lt _ hr.out.pos) heq
    have hzmod : ((σ : ZMod r) * (k : ZMod r)) = ((τ : ZMod r) * (k : ZMod r)) := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ r).mpr hmod
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h1
    have hk_ne : (k : ZMod r) ≠ 0 := natCast_ne_zero' (mem_Icc.mp hk).1 (by have := (mem_Icc.mp hk).2; omega)
    exact Units.ext (mul_right_cancel₀ hk_ne hzmod)
  let rootsL : (ZMod r)ˣ × Fin 2 → L := fun p =>
    if p.2 = 0 then autLL r A p.1 α else autLL r A p.1 (conjL r A α)
  have hroots_inj : Function.Injective rootsL := by
    rintro ⟨σ, b₁⟩ ⟨τ, b₂⟩ heq
    have hre := congrArg (quadRe (A : Kl r)) heq
    have hre1 : quadRe (A : Kl r) (rootsL (σ, b₁)) = -(autL r σ c * (A : Kl r)) := by
      dsimp only [rootsL]; split_ifs
      · exact (hre_aut σ).1
      · exact (hre_aut σ).2
    have hre2 : quadRe (A : Kl r) (rootsL (τ, b₂)) = -(autL r τ c * (A : Kl r)) := by
      dsimp only [rootsL]; split_ifs
      · exact (hre_aut τ).1
      · exact (hre_aut τ).2
    rw [hre1, hre2] at hre
    have hστ : σ = τ := hc_inj (mul_right_cancel₀ (Int.cast_ne_zero.mpr hA_ne) (neg_inj.mp hre))
    subst hστ
    have him := congrArg (quadIm (A : Kl r)) heq
    fin_cases b₁ <;> fin_cases b₂
    · rfl
    · exfalso
      change quadIm (A : Kl r) (autLL r A σ α) = quadIm (A : Kl r) (autLL r A σ (conjL r A α)) at him
      rw [(him_aut σ).1, (him_aut σ).2] at him
      have h2x : (2 : Kl r) * autL r σ (c * x₁) = 0 := by linear_combination him
      exact (map_ne_zero (autL r σ)).mpr hcx₁_ne ((mul_eq_zero.mp h2x).resolve_left two_ne_zero)
    · exfalso
      change quadIm (A : Kl r) (autLL r A σ (conjL r A α)) = quadIm (A : Kl r) (autLL r A σ α) at him
      rw [(him_aut σ).1, (him_aut σ).2] at him
      have h2x : (2 : Kl r) * autL r σ (c * x₁) = 0 := by linear_combination -him
      exact (map_ne_zero (autL r σ)).mpr hcx₁_ne ((mul_eq_zero.mp h2x).resolve_left two_ne_zero)
    · rfl
  have hroot_all : ∀ (p : (ZMod r)ˣ × Fin 2) (f : ℚ_[r][X]),
      aeval α f = 0 → aeval (rootsL p) f = 0 := by
    rintro ⟨σ, b⟩ f hf
    dsimp only [rootsL]
    split_ifs
    · have h1 := congrArg (autLL r A σ) hf
      rw [map_zero, ← aeval_algHom_apply (autLL r A σ)] at h1; exact h1
    · have h1 := congrArg (conjLAlg r A) hf
      rw [map_zero, ← aeval_algHom_apply (conjLAlg r A)] at h1
      have h2 := congrArg (autLL r A σ) h1
      rw [map_zero, ← aeval_algHom_apply (autLL r A σ)] at h2; exact h2
  have hprod_dvd_of_root : ∀ f : ℚ_[r][X], aeval α f = 0 →
      ∏ p : (ZMod r)ˣ × Fin 2, (X - C (rootsL p)) ∣ f.map (algebraMap ℚ_[r] L) := fun f hf => by
    refine Finset.prod_dvd_of_coprime (fun p _ q _ hne => isCoprime_X_sub_C_of_ne fun h => hne (hroots_inj h)) ?_
    intro p _
    rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
    exact hroot_all p f hf
  have hprod_deg : (∏ p : (ZMod r)ˣ × Fin 2, (X - C (rootsL p))).natDegree = 2 * (r - 1) := by
    rw [natDegree_prod_of_monic _ _ fun p _ => monic_X_sub_C _]
    simp [ZMod.card_units_eq_totient, Nat.totient_prime hr.out, mul_comm]
  have hu_eq_min : u = minpoly ℚ_[r] α := by
    have hα_int : IsIntegral ℚ_[r] α := IsIntegral.of_finite ℚ_[r] α
    have hmin_dvd : minpoly ℚ_[r] α ∣ u := minpoly.dvd ℚ_[r] α hα_root
    have hmin_m : (minpoly ℚ_[r] α).Monic := minpoly.monic hα_int
    have hdvd_L := hprod_dvd_of_root (minpoly ℚ_[r] α) (minpoly.aeval ℚ_[r] α)
    have hdeg_le : 2 * (r - 1) ≤ (minpoly ℚ_[r] α).natDegree := by
      rw [← hprod_deg, ← hmin_m.natDegree_map (algebraMap ℚ_[r] L)]
      exact Polynomial.natDegree_le_of_dvd hdvd_L (hmin_m.map _).ne_zero
    exact eq_of_monic_of_dvd_of_natDegree_le hmin_m hu_m hmin_dvd (by rw [hu_deg]; exact hdeg_le)
  have hu_irr : Irreducible u := hu_eq_min ▸ minpoly.irreducible (IsIntegral.of_finite ℚ_[r] α)
  let toL : AdjoinRoot u →ₐ[ℚ_[r]] L := AdjoinRoot.liftAlgHom u (Algebra.ofId ℚ_[r] L) α hα_root
  have htoL_root : toL (AdjoinRoot.root u) = α :=
    AdjoinRoot.liftAlgHom_root u (Algebra.ofId ℚ_[r] L) α hα_root
  have htoL_mk : ∀ g : ℚ_[r][X], toL (AdjoinRoot.mk u g) = aeval α g := fun g => by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul (AdjoinRoot.mk u), map_pow (AdjoinRoot.mk u),
        AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul toL, map_pow toL,
        map_mul (aeval α), map_pow (aeval α), aeval_C, aeval_X, htoL_root,
        show toL (AdjoinRoot.of u a) = algebraMap ℚ_[r] L a from toL.commutes a]
  have htoL_bij : Function.Bijective toL := by
    haveI : Fact (Irreducible u) := ⟨hu_irr⟩
    letI : Field (AdjoinRoot u) := AdjoinRoot.instField
    have hinj : Function.Injective toL := toL.toRingHom.injective
    have hfin_adj : Module.finrank ℚ_[r] (AdjoinRoot u) = 2 * (r - 1) := by
      let pb := AdjoinRoot.powerBasis hu_m.ne_zero
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hu_deg]
    haveI : Module.Finite ℚ_[r] (AdjoinRoot u) := hu_m.finite_adjoinRoot
    have hsurj : Function.Surjective toL :=
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := toL.toLinearMap)
        (hfin_adj.trans hfin_L_Q.symm) |>.mp hinj
    exact ⟨hinj, hsurj⟩
  let eL : AdjoinRoot u ≃ₐ[ℚ_[r]] L := AlgEquiv.ofBijective toL htoL_bij
  have hsurj_α : ∀ z : L, ∃ f : ℚ_[r][X], aeval α f = z := fun z => by
    obtain ⟨w, hw⟩ := htoL_bij.2 z
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective w
    exact ⟨f, (htoL_mk f).symm.trans hw⟩
  obtain ⟨v, hv_α⟩ := hsurj_α β
  have hβ_sq : β ^ 2 = α ^ r + (A : L) := by
    have h := congrArg (embOL r A) hαO_curve
    rw [map_pow (embOL r A), map_add (embOL r A), map_pow (embOL r A), hA_embOL] at h; exact h
  have hudvd : u ∣ X ^ r + C (A : ℚ_[r]) - v ^ 2 := by
    rw [hu_eq_min]
    refine minpoly.dvd ℚ_[r] α ?_
    rw [map_sub, map_add, map_pow, map_pow, aeval_X, aeval_C, hv_α, hA_algL]
    linear_combination -hβ_sq
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hU0 : aeval α (X ^ r + C (A : ℚ_[r])) = 0 := by
      rw [h0, zero_pow two_ne_zero] at hβ_sq
      rw [map_add, map_pow, aeval_X, aeval_C, hA_algL]; exact hβ_sq.symm
    have hU_dvd : u ∣ X ^ r + C (A : ℚ_[r]) := hu_eq_min ▸ minpoly.dvd ℚ_[r] α hU0
    have hdeg_le := Polynomial.natDegree_le_of_dvd hU_dvd (monic_X_pow_add_C _ hr.out.ne_zero).ne_zero
    rw [hu_deg, natDegree_X_pow_add_C] at hdeg_le
    omega
  obtain ⟨inv_v, hinv_v_eq⟩ := hsurj_α β⁻¹
  have hinv_v : u ∣ v * inv_v - 1 := by
    rw [hu_eq_min]
    refine minpoly.dvd ℚ_[r] α ?_
    rw [map_sub, map_mul, map_one, hv_α, hinv_v_eq, mul_inv_cancel₀ hβ_ne, sub_self]
  set u_p : (Kl r)[X] := (X + C (c * (A : Kl r))) ^ 2 - C ((A : Kl r) * (c * x₁) ^ 2)
  set v_p : (Kl r)[X] := C y₀ + C (y₁ * (c * x₁)⁻¹) * (X + C (c * (A : Kl r)))
  have hu_σ_split : ∀ σ : (ZMod r)ˣ,
      (u_p.map (autL r σ : Kl r →+* Kl r)).map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])) =
        (X - C (autLL r A σ α)) * (X - C (autLL r A σ (conjL r A α))) := fun σ => by
    have hu_map : (u_p.map (autL r σ : Kl r →+* Kl r)).map
        (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])) =
        (X + C (AdjoinRoot.of _ (autL r σ c * (A : Kl r)))) ^ 2 -
          C (AdjoinRoot.of _ ((A : Kl r) * (autL r σ (c * x₁)) ^ 2)) := by
      dsimp only [u_p]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_C]
      have h1a : (autL r σ : Kl r →+* Kl r) (c * (A : Kl r)) = autL r σ c * (A : Kl r) := by
        change autL r σ (c * (A : Kl r)) = autL r σ c * (A : Kl r)
        rw [map_mul (autL r σ), hA_autL σ]
      have h1b : (autL r σ : Kl r →+* Kl r) ((A : Kl r) * (c * x₁) ^ 2) =
          (A : Kl r) * (autL r σ (c * x₁)) ^ 2 := by
        change autL r σ ((A : Kl r) * (c * x₁) ^ 2) = (A : Kl r) * (autL r σ (c * x₁)) ^ 2
        rw [map_mul (autL r σ), map_pow (autL r σ), hA_autL σ]
      rw [h1a, h1b]
    rw [hu_map, (haut_α σ).1, (haut_α σ).2]
    have hneg : C (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (-(autL r σ c * (A : Kl r)))) =
        -C (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (autL r σ c * (A : Kl r))) := by
      rw [map_neg, C_neg]
    have hsq : (C (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (autL r σ (c * x₁))) *
        C (sqrtA (Kl r) (A : Kl r))) ^ 2 =
        C (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) ((A : Kl r) * (autL r σ (c * x₁)) ^ 2)) := by
      rw [mul_pow, ← C_pow, ← C_pow, sqrtA_sq, ← C_mul, ← map_pow, ← map_mul, mul_comm]
    rw [C_add, C_sub, C_mul, hneg]
    linear_combination hsq
  have hu_split_L : u.map (algebraMap ℚ_[r] L) =
      ∏ σ : (ZMod r)ˣ, (u_p.map (autL r σ : Kl r →+* Kl r)).map
        (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])) := by
    have hprod_eq : ∏ p : (ZMod r)ˣ × Fin 2, (X - C (rootsL p)) =
        ∏ σ : (ZMod r)ˣ, (u_p.map (autL r σ : Kl r →+* Kl r)).map
          (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [Fin.prod_univ_two, hu_σ_split σ]
      rfl
    have hprod_m : (∏ p : (ZMod r)ˣ × Fin 2, (X - C (rootsL p))).Monic :=
      monic_prod_of_monic _ _ fun p _ => monic_X_sub_C _
    rw [← hprod_eq]
    exact eq_of_monic_of_dvd_of_natDegree_le hprod_m (hu_m.map _) (hprod_dvd_of_root u hα_root)
      (by rw [hu_m.natDegree_map, hu_deg, hprod_deg])
  have hu_split_K : u.map (algebraMap ℚ_[r] (Kl r)) =
      ∏ σ : (ZMod r)ˣ, u_p.map (autL r σ : Kl r →+* Kl r) := by
    have halg_comp : algebraMap ℚ_[r] L =
        (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])).comp (algebraMap ℚ_[r] (Kl r)) :=
      RingHom.ext fun _ => rfl
    have h1 := congrArg (polyQuadRe r A) hu_split_L
    have hlhs : u.map (algebraMap ℚ_[r] L) =
        (u.map (algebraMap ℚ_[r] (Kl r))).map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])) := by
      rw [halg_comp, ← Polynomial.map_map]
    rw [hlhs, ← Polynomial.map_prod, polyQuadRe_map_of, polyQuadRe_map_of] at h1
    exact h1
  have hcop_K : ∀ σ τ : (ZMod r)ˣ, σ ≠ τ →
      IsCoprime (u_p.map (autL r σ : Kl r →+* Kl r)) (u_p.map (autL r τ : Kl r →+* Kl r)) := by
    intro σ τ hne
    refine isCoprime_of_map_of_isCoprime r A ?_
    rw [hu_σ_split σ, hu_σ_split τ]
    have h00 : autLL r A σ α ≠ autLL r A τ α := fun h =>
      hne (congrArg Prod.fst (hroots_inj (a₁ := (σ, 0)) (a₂ := (τ, 0)) h))
    have h01 : autLL r A σ α ≠ autLL r A τ (conjL r A α) := fun h =>
      hne (congrArg Prod.fst (hroots_inj (a₁ := (σ, 0)) (a₂ := (τ, 1)) h))
    have h10 : autLL r A σ (conjL r A α) ≠ autLL r A τ α := fun h =>
      hne (congrArg Prod.fst (hroots_inj (a₁ := (σ, 1)) (a₂ := (τ, 0)) h))
    have h11 : autLL r A σ (conjL r A α) ≠ autLL r A τ (conjL r A α) := fun h =>
      hne (congrArg Prod.fst (hroots_inj (a₁ := (σ, 1)) (a₂ := (τ, 1)) h))
    exact IsCoprime.mul_left
      (IsCoprime.mul_right (isCoprime_X_sub_C_of_ne h00) (isCoprime_X_sub_C_of_ne h01))
      (IsCoprime.mul_right (isCoprime_X_sub_C_of_ne h10) (isCoprime_X_sub_C_of_ne h11))
  have hv_congr_K : ∀ σ : (ZMod r)ˣ,
      u_p.map (autL r σ : Kl r →+* Kl r) ∣
        v_p.map (autL r σ : Kl r →+* Kl r) - v.map (algebraMap ℚ_[r] (Kl r)) := by
    intro σ
    refine dvd_of_map_of_dvd r A ?_
    rw [hu_σ_split σ]
    have hcop_pair : IsCoprime (X - C (autLL r A σ α)) (X - C (autLL r A σ (conjL r A α))) :=
      isCoprime_X_sub_C_of_ne fun h =>
        (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (hroots_inj (a₁ := (σ, 0)) (a₂ := (σ, 1)) h))
    have hmap_comp : (v_p.map (autL r σ : Kl r →+* Kl r)).map
          (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X])) =
        (v_p.map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))).map (autLL r A σ : L →+* L) := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1; ext x; exact (autLL_of r A σ x).symm
    refine hcop_pair.mul_dvd ?_ ?_
    · rw [Polynomial.dvd_iff_isRoot, IsRoot.def, Polynomial.map_sub, eval_sub]
      have h1 : eval (autLL r A σ α) ((v_p.map (autL r σ : Kl r →+* Kl r)).map
            (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))) =
          autLL r A σ β := by
        have hv0 : eval α (v_p.map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))) = β := by
          dsimp only [v_p]
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
            Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, eval_add, eval_mul, eval_add,
            eval_C, eval_C, eval_C, eval_X, hα_decomp, hβ_decomp]
          have hcancel : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (y₁ * (c * x₁)⁻¹) *
              (AdjoinRoot.of _ (c * x₁) * sqrtA (Kl r) (A : Kl r)) =
              AdjoinRoot.of _ y₁ * sqrtA (Kl r) (A : Kl r) := by
            rw [← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hcx₁_ne, mul_one]
          have hadd0 : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (-(c * (A : Kl r))) +
              AdjoinRoot.of _ (c * x₁) * sqrtA (Kl r) (A : Kl r) +
              AdjoinRoot.of _ (c * (A : Kl r)) =
              AdjoinRoot.of _ (c * x₁) * sqrtA (Kl r) (A : Kl r) := by
            rw [map_neg]; ring
          rw [hadd0, hcancel]
        rw [hmap_comp, eval_map]
        change eval₂ (autLL r A σ : L →+* L) ((autLL r A σ : L →+* L) α) _ = (autLL r A σ : L →+* L) β
        rw [Polynomial.eval₂_hom, hv0]
      have h2 : eval (autLL r A σ α) ((v.map (algebraMap ℚ_[r] (Kl r))).map
            (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))) =
          autLL r A σ β := by
        rw [Polynomial.map_map, eval_map]
        change aeval (autLL r A σ α) v = autLL r A σ β
        rw [aeval_algHom_apply (autLL r A σ), hv_α]
      rw [h1, h2, sub_self]
    · rw [Polynomial.dvd_iff_isRoot, IsRoot.def, Polynomial.map_sub, eval_sub]
      have h1 : eval (autLL r A σ (conjL r A α)) ((v_p.map (autL r σ : Kl r →+* Kl r)).map
            (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))) =
          autLL r A σ (conjL r A β) := by
        have hv0 : eval (conjL r A α)
            (v_p.map (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))) = conjL r A β := by
          dsimp only [v_p]
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
            Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, eval_add, eval_mul, eval_add,
            eval_C, eval_C, eval_C, eval_X, hα_decomp, hβ_decomp,
            map_add (conjL r A), map_mul (conjL r A), conjL_of, conjL_of, conjL_sqrtA,
            map_add (conjL r A), map_mul (conjL r A), conjL_of, conjL_of, conjL_sqrtA]
          have hcancel : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (y₁ * (c * x₁)⁻¹) *
              (AdjoinRoot.of _ (c * x₁) * -sqrtA (Kl r) (A : Kl r)) =
              AdjoinRoot.of _ y₁ * -sqrtA (Kl r) (A : Kl r) := by
            rw [← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hcx₁_ne, mul_one]
          have hadd0 : AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]) (-(c * (A : Kl r))) +
              AdjoinRoot.of _ (c * x₁) * -sqrtA (Kl r) (A : Kl r) +
              AdjoinRoot.of _ (c * (A : Kl r)) =
              AdjoinRoot.of _ (c * x₁) * -sqrtA (Kl r) (A : Kl r) := by
            rw [map_neg]; ring
          rw [hadd0, hcancel]
        rw [hmap_comp, eval_map]
        change eval₂ (autLL r A σ : L →+* L) ((autLL r A σ : L →+* L) (conjL r A α)) _ =
          (autLL r A σ : L →+* L) (conjL r A β)
        rw [Polynomial.eval₂_hom, hv0]
      have h2 : eval (autLL r A σ (conjL r A α)) ((v.map (algebraMap ℚ_[r] (Kl r))).map
            (AdjoinRoot.of (X ^ 2 - C (A : Kl r) : (Kl r)[X]))) =
          autLL r A σ (conjL r A β) := by
        rw [Polynomial.map_map, eval_map]
        change aeval (autLL r A σ (conjLAlg r A α)) v = autLL r A σ (conjLAlg r A β)
        rw [aeval_algHom_apply (autLL r A σ), aeval_algHom_apply (conjLAlg r A), hv_α]
      rw [h1, h2, sub_self]
  have htrG_eq : trG r A ((zLsEnd r A ^ k) (cuspGenPos r h3 A hA0 hq ρ' i)) =
      Compl.of r _ (bcQ r A (coordCls r A (mumfordCoordIdeal r A u v))) := by
    have hzk := zLsEnd_pow_cuspPairIdeal r A hA_ne x₁ y₀ y₁ k
    change (zLsEnd r A ^ k) (cuspGenPos r h3 A hA0 hq ρ' i) = _ at hzk
    rw [hzk]
    exact trG_scaledCuspPairIdeal_eq_mumford r A hA c x₁ y₀ y₁ u v hu_split_K hcop_K hv_congr_K
  refine ⟨v, inv_v, β⁻¹, hu_irr, hudvd, hinv_v, mul_inv_cancel₀ hβ_ne, hinv_v_eq, htrG_eq, fun S_u => ?_⟩
  rw [← trace_adjoinRoot_eq_polyTrace hu_m S_u, ← Algebra.trace_eq_of_algEquiv eL,
    ← Algebra.trace_trace (R := ℚ_[r]) (S := Kl r) (T := L)]
  refine congrArg (Algebra.trace ℚ_[r] (Kl r)) ?_
  rw [trace_descentAlg r A]
  change 2 * quadRe (A : Kl r) (toL (AdjoinRoot.mk u S_u)) = _
  rw [htoL_mk S_u]

/-- **Case `δ = +1` evaluation of `D.L (trG ((zLsEnd ^ k) cuspGenPos)) m` for `k ∈ Icc 1 (r - 1)`:**
directly in terms of `cCoeffQ`, `cuspInvSqrtOL`, `OL.im`, and `embOR (ρ' • gaussSumOR r)`. -/
theorem eval_trG_cuspGenPos (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A)
    (ρ' : ℤ_[r]ˣ)
    (hρ' : (ρ' : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]))
    (i : Fin ((r - 1) / 2)) {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2))
    {k : ℕ} (hk : k ∈ Icc 1 (r - 1))
    (B M : ℕ) (hM : (B + 2) * r ≤ M) :
    let h3 : 3 ≤ r := by omega
    let hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
    let t := cuspParamPos r A i
    let xO := -(A : OL r A) + AdjoinRoot.of _ (lamO r) * t
    let wO := cuspInvSqrtOL r h3 A hA0 hq t
    let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
    let vO := iq • wO ^ 2
    ∃ err : ℤ_[r], (r : ℤ_[r]) ^ B ∣ err ∧
      (D.L (trG r A ((zLsEnd r A ^ k) (cuspGenPos r h3 A hA0 hq ρ' i))) m : ℚ_[r]) =
        Algebra.trace ℚ_[r] (Kl r)
          (zetaL r ^ (m * k) *
            ((embOR r ((ρ' : ℤ_[r]) • gaussSumOR r))⁻¹ *
              (2 * ∑ j ∈ range M,
                algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
                  embOR r (OL.im r A (xO ^ m * wO * vO ^ j))))) +
        (err : ℚ_[r]) := by
  intro h3 hA0 t xO wO iq vO
  haveI : IsSmooth ℚ_[r] r (A : ℚ_[r]) := isSmooth_intCast ℚ_[r] (NeZero.ne r) (ne_zero_of_legendre hA)
  haveI : IsSmooth (Kl r) r (A : Kl r) := isSmooth_intCast (Kl r) (NeZero.ne r) (ne_zero_of_legendre hA)
  obtain ⟨u₀, hu₀_m, hu₀_deg, hu₀_root, ⟨u_n, hu_n, hu₀_ev⟩, hu₀_mod⟩ :=
    cuspPos_charpoly_u0 r h7 A hA i hk
  obtain ⟨v, inv_v, β_inv, hu_irr, hudvd, hinv_v, hβ_mul_inv, hinv_v_eq, htrG_eq, hpolyTrace⟩ :=
    cuspPos_orbit_data r h7 A hA hq ρ' hρ' i hk u₀ hu₀_m hu₀_deg hu₀_root
  obtain ⟨pZ, qZ, h₀, hh₀_m, hh₀_u, hnormZ, hpq_u⟩ :=
    exists_moving_of_deg_2rm1 r h7 A hA0 hq u₀ hu₀_m hu₀_deg hu_irr u_n hu_n hu₀_ev v hudvd
  have he1 : 1 ≤ r - 1 := by omega
  have he_lt : r - 1 < r := by omega
  obtain ⟨err, herr_dvd, herr_eq⟩ := eval_DL_cusp_mumford r h7 A hA0 hq D hm u₀ hu₀_m hu_irr
    (r - 1) he1 he_lt hu₀_mod v hudvd pZ qZ h₀ hh₀_m hh₀_u hnormZ hpq_u inv_v hinv_v B M hM
  refine ⟨err, herr_dvd, ?_⟩
  rw [htrG_eq, herr_eq]
  refine congrArg (· + (err : ℚ_[r])) ?_
  rw [hpolyTrace]
  refine congrArg (Algebra.trace ℚ_[r] (Kl r)) ?_
  exact eval_S_u_pos r h3 A hA hq ρ' hρ' i m k M inv_v β_inv hβ_mul_inv hinv_v_eq

end K4G

/-! ### Section 4D (`K4H`): Fourier inversion and proof of `LOGk4_prop` -/

section K4H

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- `lamO r ^ (r - 1)` divides `(r : OR r)` in `OR r`. -/
theorem lamO_pow_rm1_dvd_r (h3 : 3 ≤ r) : lamO r ^ (r - 1) ∣ (r : OR r) :=
  (lamO_pow_dvd_iff_coeffPi r h3 le_rfl (r : OR r)).mpr fun _ _ => by
    rw [modR_natCast_r, map_zero]

/-- Dividing `r * z` by `ρ • gaussSumOR r` produces a multiple of `lamO r ^ ((r - 1) / 2)` in `OR r`. -/
theorem inv_rho_gauss_mul_embOR_r_mul (h3 : 3 ≤ r) (ρ : ℤ_[r]ˣ) (z : OR r) :
    ∃ rem : OR r,
      (embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ * embOR r ((r : OR r) * z) =
        embOR r (lamO r ^ ((r - 1) / 2) * rem) := by
  have h2g : 2 * ((r - 1) / 2) = r - 1 := by obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
  obtain ⟨q_r, hq_r⟩ := lamO_pow_rm1_dvd_r r h3
  obtain ⟨w, hw⟩ := gaussSumOR_eq_lamO_pow_g_mul_unit r h3
  have hrg_ne : embOR r ((ρ : ℤ_[r]) • gaussSumOR r) ≠ 0 := by
    intro h0
    have h1 : (ρ : ℤ_[r]) • gaussSumOR r = 0 := embOR_injective r (h0.trans (map_zero _).symm)
    have h2 : gaussSumOR r = 0 := by
      have := congrArg (((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) • ·) h1
      rw [smul_zero, smul_smul, Units.inv_mul, one_smul] at this; exact this
    have h3' := congrArg (· ^ 2) h2
    rw [zero_pow two_ne_zero, gaussSumOR_sq r h3] at h3'
    have h4 := congrArg (embOR r) h3'
    rw [map_mul, map_intCast, map_natCast, map_zero] at h4
    have hleg_ne : (legendreSym r (-1) : Kl r) ≠ 0 := by
      have hm1 : ((-1 : ℤ) : ZMod r) ≠ 0 := by push_cast; exact neg_ne_zero.mpr one_ne_zero
      rcases legendreSym.eq_one_or_neg_one (p := r) hm1 with h | h <;> rw [h] <;> simp
    exact mul_ne_zero hleg_ne (Nat.cast_ne_zero.mpr hr.out.ne_zero) h4
  let rem : OR r := (((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) • ((w⁻¹ : (OR r)ˣ) : OR r)) * q_r * z
  refine ⟨rem, ?_⟩
  apply mul_left_cancel₀ hrg_ne
  rw [← mul_assoc, mul_inv_cancel₀ hrg_ne, one_mul, ← map_mul (embOR r)]
  congr 1
  have hpow2 : lamO r ^ ((r - 1) / 2) * lamO r ^ ((r - 1) / 2) = lamO r ^ (r - 1) := by
    rw [← pow_add, show (r - 1) / 2 + (r - 1) / 2 = r - 1 by omega]
  have hmul_rho : (ρ : ℤ_[r]) • ((((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) • ((w⁻¹ : (OR r)ˣ) : OR r)) * (w : OR r)) = 1 := by
    rw [smul_mul_assoc, smul_smul, Units.mul_inv, one_smul, Units.inv_mul]
  calc (r : OR r) * z
      = (lamO r ^ ((r - 1) / 2) * lamO r ^ ((r - 1) / 2)) * q_r * z := by rw [hq_r, ← hpow2]
    _ = 1 * (lamO r ^ ((r - 1) / 2) * lamO r ^ ((r - 1) / 2) * q_r * z) := by ring
    _ = ((ρ : ℤ_[r]) • ((((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) • ((w⁻¹ : (OR r)ˣ) : OR r)) * (w : OR r))) *
          (lamO r ^ ((r - 1) / 2) * lamO r ^ ((r - 1) / 2) * q_r * z) := by rw [hmul_rho]
    _ = ((ρ : ℤ_[r]) • (lamO r ^ ((r - 1) / 2) * (w : OR r))) *
          (lamO r ^ ((r - 1) / 2) * ((((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) • ((w⁻¹ : (OR r)ˣ) : OR r)) * q_r * z)) := by
        simp only [Algebra.smul_def]; ring
    _ = ((ρ : ℤ_[r]) • gaussSumOR r) * (lamO r ^ ((r - 1) / 2) * rem) := by rw [hw]

/-- From approximate trace formulas for `D.L (trG ((zLsEnd ^ k) x)) m` (`k ∈ Icc 1 (r - 1)`) up to
`r^2 ℤ_[r]`, Fourier inversion recovers `ext.L x m = α + embOR (lamO^g * rem)`. -/
theorem ext_L_eq_of_trG_eval (h7 : 7 ≤ r) (A : ℤ) (hA_ne : A ≠ 0) (D : LogData r A)
    (ext : ExtLogData r h7 A hA_ne D) (x : JLs r A)
    {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) (α : Kl r)
    (h_eval : ∀ k ∈ Icc 1 (r - 1), ∃ err : ℤ_[r], (r : ℤ_[r]) ^ 2 ∣ err ∧
      (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) =
        Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * k) * α) + (err : ℚ_[r])) :
    ∃ rem : OR r, ext.L x m = α + embOR r (lamO r ^ ((r - 1) / 2) * rem) := by
  classical
  have h3 : 3 ≤ r := by omega
  have hm1 := (mem_Icc.mp hm).1
  have hm2 := (mem_Icc.mp hm).2
  have hr_ne : (r : Kl r) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  -- Extend `h_eval` from `Icc 1 (r - 1)` to all `k ∈ range r` using `sum_zLs_pow`:
  have hrange : range r = insert 0 (Icc 1 (r - 1)) := by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ Icc 1 (r - 1) := by simp
  have hsum_DL : ∑ k ∈ range r, (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) = 0 := by
    have hsum0 : ∑ k ∈ range r, trG r A ((zLsEnd r A ^ k) x) = 0 := by
      rw [← map_sum (trG r A), sum_zLs_pow r A hA_ne x, map_zero]
    have hL_sum : ∀ (s : Finset ℕ) (f : ℕ → JLs r A), ext.L (∑ k ∈ s, f k) m = ∑ k ∈ s, ext.L (f k) m := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        have h := ext.map_add 0 0 m
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ext.map_add, ih]
    have hL0 : ext.L (0 : JLs r A) m = 0 := by
      have h := ext.map_add 0 0 m
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have h1 := congrArg (fun y => ext.L y m) hsum0
    rw [hL_sum, hL0] at h1
    have h2 : ∑ k ∈ range r, algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) = 0 := by
      rw [← h1]
      exact sum_congr rfl fun k _ => (ext.agree_fixed _ (fixedL_trG r A _) m hm).symm
    rw [← map_sum (algebraMap ℚ_[r] (Kl r))] at h2
    exact (algebraMap ℚ_[r] (Kl r)).injective (h2.trans (map_zero _).symm)
  have hprim_m : IsPrimitiveRoot (zetaL r ^ m) r :=
    (zetaL_prim r).pow_of_coprime m
      (hr.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hsum_tr : ∑ k ∈ range r, Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * k) * α) = 0 := by
    rw [← map_sum (Algebra.trace ℚ_[r] (Kl r)), ← Finset.sum_mul]
    have hgeom : ∑ k ∈ range r, zetaL r ^ (m * k) = 0 := by
      have h1 : ∀ k : ℕ, zetaL r ^ (m * k) = (zetaL r ^ m) ^ k := fun k => pow_mul (zetaL r) m k
      simp_rw [h1]
      exact hprim_m.geom_sum_eq_zero hr.out.one_lt
    rw [hgeom, zero_mul, map_zero]
  have h_all : ∀ k ∈ range r, ∃ c : ℤ_[r],
      (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) =
        Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * k) * α) +
          (((r : ℤ_[r]) ^ 2 * c : ℤ_[r]) : ℚ_[r]) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have h_nz : ∀ j : ℕ, ∃ c : ℤ_[r], j ∈ Icc 1 (r - 1) →
          (D.L (trG r A ((zLsEnd r A ^ j) x)) m : ℚ_[r]) =
            Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * j) * α) +
              (((r : ℤ_[r]) ^ 2 * c : ℤ_[r]) : ℚ_[r]) := fun j => by
        by_cases hj : j ∈ Icc 1 (r - 1)
        · obtain ⟨err, ⟨c, rfl⟩, heq⟩ := h_eval j hj
          exact ⟨c, fun _ => heq⟩
        · exact ⟨0, fun h => absurd h hj⟩
      choose c_nz hc_nz using h_nz
      refine ⟨-(∑ j ∈ Icc 1 (r - 1), c_nz j), ?_⟩
      rw [hrange, sum_insert h0_not] at hsum_DL hsum_tr
      have hDL0 : (D.L (trG r A ((zLsEnd r A ^ 0) x)) m : ℚ_[r]) =
          -(∑ j ∈ Icc 1 (r - 1), (D.L (trG r A ((zLsEnd r A ^ j) x)) m : ℚ_[r])) :=
        eq_neg_of_add_eq_zero_left hsum_DL
      have htr0 : Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * 0) * α) =
          -(∑ j ∈ Icc 1 (r - 1), Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * j) * α)) :=
        eq_neg_of_add_eq_zero_left hsum_tr
      rw [hDL0, htr0, sum_congr rfl fun j hj => hc_nz j hj, sum_add_distrib, neg_add]
      congr 1
      have hcoe_sum : (((r : ℤ_[r]) ^ 2 * -(∑ j ∈ Icc 1 (r - 1), c_nz j) : ℤ_[r]) : ℚ_[r]) =
          -(∑ j ∈ Icc 1 (r - 1), (((r : ℤ_[r]) ^ 2 * c_nz j : ℤ_[r]) : ℚ_[r])) := by
        rw [PadicInt.coe_mul, PadicInt.coe_neg, mul_neg,
          show ((∑ j ∈ Icc 1 (r - 1), c_nz j : ℤ_[r]) : ℚ_[r]) =
            ∑ j ∈ Icc 1 (r - 1), (c_nz j : ℚ_[r]) from map_sum PadicInt.Coe.ringHom _ _,
          Finset.mul_sum]
        congr 1
      exact hcoe_sum.symm
    · have hk_icc : k ∈ Icc 1 (r - 1) := by
        have := mem_range.mp hk; rw [mem_Icc]; omega
      obtain ⟨err, ⟨c, rfl⟩, heq⟩ := h_eval k hk_icc
      exact ⟨c, heq⟩
  -- Pick `c k : ℤ_[r]` for all `k ∈ range r` and plug into `ExtLogData.eq_fourier`:
  have h_all' : ∀ k : ℕ, ∃ c : ℤ_[r], k ∈ range r →
      (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) =
        Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * k) * α) +
          (((r : ℤ_[r]) ^ 2 * c : ℤ_[r]) : ℚ_[r]) := fun k => by
    by_cases hk : k ∈ range r
    · obtain ⟨c, hc⟩ := h_all k hk; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using h_all'
  obtain ⟨q_r, hq_r⟩ := lamO_pow_rm1_dvd_r r h3
  have h2g : 2 * ((r - 1) / 2) = r - 1 := by obtain ⟨t, ht⟩ := (Fact.out : Odd r); omega
  have hinv_zeta : (zetaL r ^ m)⁻¹ = zetaL r ^ (r - m) := by
    have hmul : zetaL r ^ m * zetaL r ^ (r - m) = 1 := by
      rw [← pow_add, show m + (r - m) = r by omega, (zetaL_prim r).pow_eq_one]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  refine ⟨lamO r ^ ((r - 1) / 2) * q_r *
      ∑ k ∈ range r, (zetaO r ^ (r - m)) ^ k * AdjoinRoot.of _ (c k), ?_⟩
  rw [ExtLogData.eq_fourier r ext x hm]
  have hsum_split :
      ∑ k ∈ range r, (zetaL r ^ m)⁻¹ ^ k *
          algebraMap ℚ_[r] (Kl r) (D.L (trG r A ((zLsEnd r A ^ k) x)) m : ℚ_[r]) =
        (∑ k ∈ range r, (zetaL r ^ m)⁻¹ ^ k *
          algebraMap ℚ_[r] (Kl r) (Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (m * k) * α))) +
        ∑ k ∈ range r, (zetaL r ^ m)⁻¹ ^ k *
          algebraMap ℚ_[r] (Kl r) (((r : ℤ_[r]) ^ 2 * c k : ℤ_[r]) : ℚ_[r]) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [hc k hk, map_add, mul_add]
  rw [hsum_split, mul_add, fourier_inversion_Kl r h7 hm α, ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
  congr 1
  have hr_eq : lamO r ^ ((r - 1) / 2) * (lamO r ^ ((r - 1) / 2) * q_r) = (r : OR r) := by
    rw [← mul_assoc, ← pow_add, show (r - 1) / 2 + (r - 1) / 2 = r - 1 by omega, ← hq_r]
  rw [← mul_assoc, hr_eq, map_mul (embOR r), map_natCast (embOR r), map_sum (embOR r),
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hinv_zeta, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, map_mul, map_pow,
    map_natCast, map_mul (embOR r), map_pow (embOR r), map_pow (embOR r), embOR_zetaO, embOR_of]
  calc (r : Kl r)⁻¹ * ((zetaL r ^ (r - m)) ^ k * ((r : Kl r) ^ 2 * algebraMap ℚ_[r] (Kl r) (c k : ℚ_[r])))
      = ((r : Kl r)⁻¹ * (r : Kl r)) * ((r : Kl r) * ((zetaL r ^ (r - m)) ^ k * algebraMap ℚ_[r] (Kl r) (c k : ℚ_[r]))) := by
          ring
    _ = (r : Kl r) * ((zetaL r ^ (r - m)) ^ k * algebraMap ℚ_[r] (Kl r) (c k : ℚ_[r])) := by
          rw [inv_mul_cancel₀ hr_ne, one_mul]

/-- **Sub-statement `k4` (`LOGk4_prop`), proved unconditionally for both `δ = -1` and `δ = +1`.** -/
theorem LOGk4_proved_aux (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A)
    (ext : ExtLogData r h7 A (ne_zero_of_legendre hA) D) :
    LOGk4_prop r h7 A hA hq D ext := by
  have h3 : 3 ≤ r := by omega
  have hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
  have hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  set g : ℕ := (r - 1) / 2
  have hg_lt : g + 1 ≤ 4 * r := by omega
  have hsmul_emb : ∀ (z : ℤ_[r]) (o : OR r),
      algebraMap ℚ_[r] (Kl r) (z : ℚ_[r]) * embOR r o = embOR r (z • o) := fun z o => by
    rw [Algebra.smul_def, map_mul (embOR r), embOR_algebraMap]
  have hr_smul : ∀ o : OR r, (r : ℤ_[r]) • o = (r : OR r) * o := fun o => by
    rw [Algebra.smul_def, map_natCast]
  constructor
  · -- Case `δ = -1`:
    intro _ ρ hρ i m hm
    set t₀ := cuspParamNeg r i
    set xO := -(A : OR r) + lamO r * t₀
    set wO := cuspInvSqrtOR r h3 A hA0 hq t₀
    set iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
    set vO := iq • wO ^ 2
    obtain ⟨rem₁, hrem₁⟩ := ext_L_eq_of_trG_eval r h7 A hA_ne D ext
      (cuspGenNeg r h3 A hA0 hq ρ i) hm _
      (fun k hk => eval_trG_cuspGenNeg r h7 A hA hq D ρ hρ i hm hk 2 (4 * r) (by omega))
    choose cs hcs_eq hcs_lo hcs_hi using fun j => exists_cCoeffScaledZ r hm j
    have hsum_OR :
        embOR r (xO ^ m * wO) *
          ∑ j ∈ range (4 * r),
            algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
              embOR r vO ^ j =
        embOR r (∑ j ∈ range (4 * r), cs j • (xO ^ m * wO * vO ^ j)) := by
      rw [Finset.mul_sum, map_sum (embOR r)]
      refine sum_congr rfl fun j _ => ?_
      rw [← hcs_eq j, ← map_pow (embOR r), mul_left_comm, ← map_mul (embOR r), hsmul_emb]
    have hdiff_lo : ∀ j : ℕ, ∃ d : ℤ_[r], j ∈ range (g + 1) →
        cs j = pochHalfPadic r j * padicInvNat r m ^ (j + 1) + (r : ℤ_[r]) * d := fun j => by
      by_cases hj : j ∈ range (g + 1)
      · obtain ⟨d, hd⟩ := hcs_lo j (by have := mem_range.mp hj; omega)
        exact ⟨d, fun _ => by linear_combination hd⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose d_lo hd_lo using hdiff_lo
    have hdiff_hi : ∀ j : ℕ, ∃ d : ℤ_[r], j ∈ Ico (g + 1) (4 * r) →
        cs j = (r : ℤ_[r]) * d := fun j => by
      by_cases hj : j ∈ Ico (g + 1) (4 * r)
      · obtain ⟨d, hd⟩ := hcs_hi j (mem_Ico.mp hj).1
        exact ⟨d, fun _ => hd⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose d_hi hd_hi using hdiff_hi
    set Z_err : OR r := (∑ j ∈ range (g + 1), d_lo j • (xO ^ m * wO * vO ^ j)) +
      ∑ j ∈ Ico (g + 1) (4 * r), d_hi j • (xO ^ m * wO * vO ^ j)
    have hser_eq : ∑ j ∈ range (4 * r), cs j • (xO ^ m * wO * vO ^ j) =
        cuspSeriesOR r h3 A hA0 hq t₀ m + (r : OR r) * Z_err := by
      rw [← Finset.sum_range_add_sum_Ico _ hg_lt]
      have hpart1 : ∑ j ∈ range (g + 1), cs j • (xO ^ m * wO * vO ^ j) =
          cuspSeriesOR r h3 A hA0 hq t₀ m +
            (r : OR r) * ∑ j ∈ range (g + 1), d_lo j • (xO ^ m * wO * vO ^ j) := by
        have h1 : ∑ j ∈ range (g + 1), cs j • (xO ^ m * wO * vO ^ j) =
            (∑ j ∈ range (g + 1), (pochHalfPadic r j * padicInvNat r m ^ (j + 1)) • (xO ^ m * wO * vO ^ j)) +
            ∑ j ∈ range (g + 1), ((r : ℤ_[r]) * d_lo j) • (xO ^ m * wO * vO ^ j) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j hj => by rw [hd_lo j hj, add_smul]
        rw [h1]
        congr 1
        · unfold cuspSeriesOR
          dsimp only [t₀, xO, wO, iq, vO, g]
          rw [Finset.mul_sum]
          exact sum_congr rfl fun j _ => by rw [mul_smul_comm]
        · rw [Finset.mul_sum]
          exact sum_congr rfl fun j _ => by rw [mul_smul, hr_smul]
      have hpart2 : ∑ j ∈ Ico (g + 1) (4 * r), cs j • (xO ^ m * wO * vO ^ j) =
          (r : OR r) * ∑ j ∈ Ico (g + 1) (4 * r), d_hi j • (xO ^ m * wO * vO ^ j) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun j hj => by rw [hd_hi j hj, mul_smul, hr_smul]
      rw [hpart1, hpart2, mul_add]; ring
    obtain ⟨rem₂, hrem₂⟩ := inv_rho_gauss_mul_embOR_r_mul r h3 ρ Z_err
    refine ⟨rem₁ + rem₂, ?_⟩
    rw [hrem₁, mul_assoc ((embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹)]
    change (embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ *
        (embOR r (xO ^ m * wO) *
          ∑ j ∈ range (4 * r),
            algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
              embOR r vO ^ j) +
      embOR r (lamO r ^ ((r - 1) / 2) * rem₁) = _
    rw [hsum_OR, hser_eq, map_add (embOR r), mul_add, hrem₂]
    rw [mul_add (lamO r ^ ((r - 1) / 2)), map_add (embOR r)]
    ring
  · -- Case `δ = +1`:
    intro _ ρ' hρ' i m hm
    set t := cuspParamPos r A i
    set xO := -(A : OL r A) + AdjoinRoot.of _ (lamO r) * t
    set wO := cuspInvSqrtOL r h3 A hA0 hq t
    set iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
    set vO := iq • wO ^ 2
    obtain ⟨rem₁, hrem₁⟩ := ext_L_eq_of_trG_eval r h7 A hA_ne D ext
      (cuspGenPos r h3 A hA0 hq ρ' i) hm _
      (fun k hk => eval_trG_cuspGenPos r h7 A hA hq D ρ' hρ' i hm hk 2 (4 * r) (by omega))
    choose cs hcs_eq hcs_lo hcs_hi using fun j => exists_cCoeffScaledZ r hm j
    have hsum_OR :
        ∑ j ∈ range (4 * r),
          algebraMap ℚ_[r] (Kl r) (cCoeffQ r m j * (-(r : ℚ_[r])⁻¹) ^ j) *
            embOR r (OL.im r A (xO ^ m * wO * vO ^ j)) =
        embOR r (∑ j ∈ range (4 * r), cs j • OL.im r A (xO ^ m * wO * vO ^ j)) := by
      rw [map_sum (embOR r)]
      refine sum_congr rfl fun j _ => by rw [← hcs_eq j, hsmul_emb]
    have hdiff_lo : ∀ j : ℕ, ∃ d : ℤ_[r], j ∈ range (g + 1) →
        cs j = pochHalfPadic r j * padicInvNat r m ^ (j + 1) + (r : ℤ_[r]) * d := fun j => by
      by_cases hj : j ∈ range (g + 1)
      · obtain ⟨d, hd⟩ := hcs_lo j (by have := mem_range.mp hj; omega)
        exact ⟨d, fun _ => by linear_combination hd⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose d_lo hd_lo using hdiff_lo
    have hdiff_hi : ∀ j : ℕ, ∃ d : ℤ_[r], j ∈ Ico (g + 1) (4 * r) →
        cs j = (r : ℤ_[r]) * d := fun j => by
      by_cases hj : j ∈ Ico (g + 1) (4 * r)
      · obtain ⟨d, hd⟩ := hcs_hi j (mem_Ico.mp hj).1
        exact ⟨d, fun _ => hd⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose d_hi hd_hi using hdiff_hi
    set Z_err : OR r := (∑ j ∈ range (g + 1), d_lo j • OL.im r A (xO ^ m * wO * vO ^ j)) +
      ∑ j ∈ Ico (g + 1) (4 * r), d_hi j • OL.im r A (xO ^ m * wO * vO ^ j)
    have hser_eq : ∑ j ∈ range (4 * r), cs j • OL.im r A (xO ^ m * wO * vO ^ j) =
        OL.im r A (cuspSeriesOL r h3 A hA0 hq t m) + (r : OR r) * Z_err := by
      rw [← Finset.sum_range_add_sum_Ico _ hg_lt]
      have hpart1 : ∑ j ∈ range (g + 1), cs j • OL.im r A (xO ^ m * wO * vO ^ j) =
          OL.im r A (cuspSeriesOL r h3 A hA0 hq t m) +
            (r : OR r) * ∑ j ∈ range (g + 1), d_lo j • OL.im r A (xO ^ m * wO * vO ^ j) := by
        have h1 : ∑ j ∈ range (g + 1), cs j • OL.im r A (xO ^ m * wO * vO ^ j) =
            (∑ j ∈ range (g + 1), (pochHalfPadic r j * padicInvNat r m ^ (j + 1)) •
              OL.im r A (xO ^ m * wO * vO ^ j)) +
            ∑ j ∈ range (g + 1), ((r : ℤ_[r]) * d_lo j) • OL.im r A (xO ^ m * wO * vO ^ j) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j hj => by rw [hd_lo j hj, add_smul]
        rw [h1]
        congr 1
        · unfold cuspSeriesOL
          dsimp only [t, xO, wO, iq, vO, g]
          rw [Finset.mul_sum, map_sum (OL.im r A)]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_smul_comm]
          exact (LinearMap.map_smul_of_tower (OL.im r A) _ _).symm
        · rw [Finset.mul_sum]
          exact sum_congr rfl fun j _ => by rw [mul_smul, hr_smul]
      have hpart2 : ∑ j ∈ Ico (g + 1) (4 * r), cs j • OL.im r A (xO ^ m * wO * vO ^ j) =
          (r : OR r) * ∑ j ∈ Ico (g + 1) (4 * r), d_hi j • OL.im r A (xO ^ m * wO * vO ^ j) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun j hj => by rw [hd_hi j hj, mul_smul, hr_smul]
      rw [hpart1, hpart2, mul_add]; ring
    obtain ⟨rem₂, hrem₂⟩ := inv_rho_gauss_mul_embOR_r_mul r h3 ρ' (2 * Z_err)
    refine ⟨rem₁ + rem₂, ?_⟩
    rw [hrem₁, hsum_OR, hser_eq, map_add (embOR r), mul_add (2 : Kl r), mul_add]
    have h2r : (2 : Kl r) * embOR r ((r : OR r) * Z_err) = embOR r ((r : OR r) * (2 * Z_err)) := by
      rw [map_mul (embOR r), map_mul (embOR r), map_mul (embOR r), map_ofNat]; ring
    rw [h2r, hrem₂, mul_add (lamO r ^ ((r - 1) / 2)), map_add (embOR r)]
    ring

end K4H

end LogLevelTwo2

/-- **Sub-statement `k1` (`LOGk1_prop`), proved unconditionally.** -/
theorem LOGk1_proved {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) :
    LOGk1_prop r h7 A hA0 D :=
  ⟨LogLevelTwo2.extLogOfLogData r h7 A hA0 D⟩

/-- **Sub-statement `k3` (`LOGk3_prop`), proved unconditionally from `D : LogData r A`.** -/
theorem LOGk3_of_logData {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A) :
    LOGk3_prop r h7 A hA hq := by
  constructor
  · intro _ ρ hρ y
    exact LogLevelTwo2.nakayama_span_OR r h7 A hA D _
      (LogLevelTwo2.cuspGenNeg_linIndep r h7 A hA hq ρ hρ) y
  · intro _ ρ' hρ' y
    exact LogLevelTwo2.nakayama_span_OR r h7 A hA D _
      (LogLevelTwo2.cuspGenPos_linIndep r h7 A hA hq ρ' hρ') y

/-! ## 5. Headline theorems (`LOGk4_proved` and unconditional `LOGk_levelTwo_proved`) -/

/-- **Sub-statement `k4` (`LOGk4_prop`), proved unconditionally.** -/
theorem LOGk4_proved {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A)
    (ext : ExtLogData r h7 A (ne_zero_of_legendre hA) D) :
    LOGk4_prop r h7 A hA hq D ext :=
  LogLevelTwo2.LOGk4_proved_aux r h7 A hA hq D ext

/-- **Unconditional proof of `LOGk_levelTwo` (the final open target of the bridge specification).**
Matches the bridge specification line 192 word for word with zero published theorems assumed. -/
theorem LOGk_levelTwo_proved {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A) :
    LevelTwoStd r A D :=
  LOGk_levelTwo_of_k1_k3_k4 r h7 A hA hq D
    (LOGk1_proved h7 A (ne_zero_of_legendre hA) D)
    (LOGk3_of_logData h7 A hA hq D)
    (fun ext => LOGk4_proved h7 A hA hq D ext)

end GenFermat.Bridge

end

