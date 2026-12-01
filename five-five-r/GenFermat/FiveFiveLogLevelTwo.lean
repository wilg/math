/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogAssembly
public import GenFermat.FiveFiveLogInvPow
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Wilson
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-!
# Level two for the logarithm of the fifth-powers bridge: sub-statements `k1` to `k6`

Skeleton the bridge specification (`LOGk_levelTwo`);

Every proof in this file is complete.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false

open Polynomial Finset
open scoped Nat nonZeroDivisors
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag GenFermat.OddHyperelliptic

/-! ### 1. Cyclotomic ring `OR r`, embedding into `Kl r`, traces, and Gauss sum -/

section CycloAndGauss

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- The `ℤ_r`-algebra embedding `OR r = ℤ_r[ζ_r] → Kl r = ℚ_r(ζ_r)`, sending `ζ_r ↦ ζ_r`. -/
noncomputable def embOR : OR r →ₐ[ℤ_[r]] Kl r :=
  AdjoinRoot.liftAlgHom (cyclotomic r ℤ_[r]) (Algebra.ofId ℤ_[r] (Kl r)) (zetaL r) (by
    rw [← eval_map]
    have hmap : (cyclotomic r ℤ_[r]).map (↑(Algebra.ofId ℤ_[r] (Kl r))) = cyclotomic r (Kl r) :=
      map_cyclotomic r _
    rw [hmap]
    exact (zetaL_prim r).isRoot_cyclotomic hr.out.pos)

@[simp] theorem embOR_zetaO : embOR r (zetaO r) = zetaL r := by
  simp [embOR, zetaO]

@[simp] theorem embOR_lamO : embOR r (lamO r) = 1 - zetaL r := by
  simp [lamO]

theorem embOR_of (c : ℤ_[r]) :
    embOR r (AdjoinRoot.of _ c) = algebraMap ℚ_[r] (Kl r) (c : ℚ_[r]) := by
  rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes]
  rfl

theorem finrank_Kl : Module.finrank ℚ_[r] (Kl r) = r - 1 := by
  rw [IsCyclotomicExtension.finrank (Kl r) (irreducible_cyclotomic_padic r),
    Nat.totient_prime hr.out]

theorem embOR_injective : Function.Injective (embOR r) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have hmon : (cyclotomic r ℤ_[r]).Monic := cyclotomic.monic r ℤ_[r]
  let pbO := AdjoinRoot.powerBasis' hmon
  let pbL := (zetaL_prim r).powerBasis ℚ_[r]
  have hdimO : pbO.dim = r - 1 := by
    rw [AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic, Nat.totient_prime hr.out]
  have hdimL : pbL.dim = r - 1 := by rw [← pbL.finrank, finrank_Kl]
  let e : Fin pbO.dim ≃ Fin pbL.dim := finCongr (hdimO.trans hdimL.symm)
  have hmap_basis : ∀ i : Fin pbO.dim, embOR r (pbO.basis i) = pbL.basis (e i) := by
    intro i
    rw [PowerBasis.coe_basis, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      IsPrimitiveRoot.powerBasis_gen, map_pow]
    exact embOR_zetaO r ▸ rfl
  have hsum :
      ∑ j : Fin pbL.dim, (((pbO.basis.repr x (e.symm j)) : ℤ_[r]) : ℚ_[r]) • pbL.basis j = 0 := by
    rw [← hx]
    conv_rhs => rw [← pbO.basis.sum_repr x]
    rw [map_sum, ← Equiv.sum_comp e.symm]
    refine sum_congr rfl fun j _ => ?_
    rw [AlgHom.map_smul_of_tower, hmap_basis, Equiv.apply_symm_apply]
    rfl
  refine pbO.basis.ext_elem fun i => ?_
  rw [map_zero, Finsupp.zero_apply]
  have hrepr := congrArg (fun w => pbL.basis.repr w (e i)) hsum
  simp only [Module.Basis.repr_sum_self, Equiv.symm_apply_apply, map_zero,
    Finsupp.zero_apply] at hrepr
  exact (FaithfulSMul.algebraMap_injective ℤ_[r] ℚ_[r]) hrepr

theorem trace_algEquiv_Kl (e : Kl r ≃ₐ[ℚ_[r]] Kl r) (x : Kl r) :
    Algebra.trace ℚ_[r] (Kl r) (e x) = Algebra.trace ℚ_[r] (Kl r) x := by
  let pb := (zetaL_prim r).powerBasis ℚ_[r]
  rw [Algebra.trace_eq_matrix_trace (pb.basis.map e.toLinearEquiv),
      Algebra.trace_eq_matrix_trace pb.basis]
  congr 1
  ext i j
  simp only [Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.map_repr, LinearEquiv.trans_apply,
    AlgEquiv.toLinearEquiv_apply, Module.Basis.map_apply, PowerBasis.coe_basis]
  rw [← map_mul]
  simp

theorem trace_zetaL_pow (c : ℕ) :
    Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ c) =
      if r ∣ c then ((r - 1 : ℕ) : ℚ_[r]) else -1 := by
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rw [pow_mul, (zetaL_prim r).pow_eq_one, one_pow, ← map_one (algebraMap ℚ_[r] (Kl r)),
      Algebra.trace_algebraMap, finrank_Kl, nsmul_one]
  · have htr_eq : ∀ k : ℕ, 1 ≤ k → k < r →
        Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ k) = Algebra.trace ℚ_[r] (Kl r) (zetaL r) := by
      intro k hk1 hkr
      have hk0 : (k : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' hk1 hkr
      let σ : (ZMod r)ˣ := Units.mk0 (k : ZMod r) hk0
      have hσ : (σ : ZMod r).val = k := ZMod.val_natCast_of_lt hkr
      have hz : zetaL r ^ k = autL r σ (zetaL r) := by rw [autL_zeta, hσ]
      rw [hz, trace_algEquiv_Kl]
    have hsum0 : ∑ k ∈ range r, zetaL r ^ k = 0 :=
      (zetaL_prim r).geom_sum_eq_zero hr.out.one_lt
    have htr_sum := congrArg (Algebra.trace ℚ_[r] (Kl r)) hsum0
    rw [map_zero, map_sum] at htr_sum
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := hr.out.one_le; omega⟩
    rw [show range r = range (m + 1) by rw [hm], sum_range_succ', pow_zero,
      ← map_one (algebraMap ℚ_[r] (Kl r)), Algebra.trace_algebraMap, finrank_Kl,
      show r - 1 = m by omega, nsmul_one] at htr_sum
    have hrest : ∑ k ∈ range m, Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ (k + 1)) =
        (m : ℚ_[r]) * Algebra.trace ℚ_[r] (Kl r) (zetaL r) := by
      rw [sum_congr rfl fun k hk => htr_eq (k + 1) (by omega) (by have := mem_range.1 hk; omega),
        sum_const, card_range, nsmul_eq_mul]
    rw [hrest] at htr_sum
    have hm0 : (m : ℚ_[r]) ≠ 0 := by
      have : 0 < m := by have := hr.out.two_le; omega
      exact_mod_cast (by omega : m ≠ 0)
    have hz1 : Algebra.trace ℚ_[r] (Kl r) (zetaL r) = -1 := by
      apply mul_left_cancel₀ hm0
      linear_combination htr_sum
    have hmod : zetaL r ^ c = zetaL r ^ (c % r) := by
      conv_lhs => rw [← Nat.div_add_mod c r, pow_add, pow_mul, (zetaL_prim r).pow_eq_one,
        one_pow, one_mul]
    have hcm1 : 1 ≤ c % r := by
      have := Nat.mod_lt c hr.out.pos
      have : c % r ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      omega
    rw [hmod, htr_eq (c % r) hcm1 (Nat.mod_lt c hr.out.pos), hz1]

theorem trace_lamO_mul (o : OR r) :
    ∃ z : ℤ_[r], (z : ℚ_[r]) = Algebra.trace ℚ_[r] (Kl r) (embOR r (lamO r * o)) ∧
      PadicInt.toZMod z = 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective o
  suffices ∀ q : ℤ_[r][X], ∃ d : ℤ_[r],
      Algebra.trace ℚ_[r] (Kl r) (embOR r (lamO r * AdjoinRoot.mk _ q)) =
        ((r : ℤ_[r]) * d : ℤ_[r]) by
    obtain ⟨d, hd⟩ := this p
    refine ⟨(r : ℤ_[r]) * d, hd.symm, ?_⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  intro q
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁⟩ := ih₁
    obtain ⟨d₂, hd₂⟩ := ih₂
    refine ⟨d₁ + d₂, ?_⟩
    rw [map_add, mul_add, map_add, map_add, hd₁, hd₂]
    push_cast; ring
  | monomial n c =>
    have hmon : AdjoinRoot.mk (cyclotomic r ℤ_[r]) (monomial n c) =
        c • zetaO r ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        Algebra.smul_def, AdjoinRoot.algebraMap_eq, zetaO]
    have hstep : embOR r (lamO r * AdjoinRoot.mk _ (monomial n c)) =
        (c : ℚ_[r]) • (zetaL r ^ n - zetaL r ^ (n + 1)) := by
      rw [hmon, mul_smul_comm, map_smul, lamO, sub_mul, one_mul, ← pow_succ', map_sub,
        map_pow, map_pow, embOR_zetaO]
      rfl
    rw [hstep, LinearMap.map_smul, map_sub, trace_zetaL_pow, trace_zetaL_pow]
    by_cases hn0 : r ∣ n
    · have hn1 : ¬ r ∣ n + 1 := fun h => by
        have hd : r ∣ (n + 1) - n := Nat.dvd_sub h hn0
        have hle := Nat.le_of_dvd (by omega) hd
        have := hr.out.two_le; omega
      simp only [hn0, hn1, ↓reduceIte]
      refine ⟨c, ?_⟩
      have hr1 : ((r - 1 : ℕ) : ℚ_[r]) - (-1) = (r : ℚ_[r]) := by
        rw [Nat.cast_sub hr.out.one_le]; push_cast; ring
      rw [hr1, smul_eq_mul]; push_cast; ring
    · by_cases hn1 : r ∣ n + 1
      · simp only [hn0, hn1, ↓reduceIte]
        refine ⟨-c, ?_⟩
        have hr1 : (-1 : ℚ_[r]) - ((r - 1 : ℕ) : ℚ_[r]) = -(r : ℚ_[r]) := by
          rw [Nat.cast_sub hr.out.one_le]; push_cast; ring
        rw [hr1, smul_eq_mul]; push_cast; ring
      · simp only [hn0, hn1, ↓reduceIte, sub_self, smul_zero]
        exact ⟨0, by simp⟩

/-- The quadratic Gauss sum `𝔤 = ∑_{a=0}^{r-1} (a/r) ζ^a` in `OR r` (§9). -/
noncomputable def gaussSumOR : OR r :=
  ∑ a ∈ range r, (legendreSym r a : OR r) * zetaO r ^ a

theorem legendreSym_eq_of_cast_eq {a b : ℤ} (h : (a : ZMod r) = (b : ZMod r)) :
    legendreSym r a = legendreSym r b := by
  rw [legendreSym.mod r a, legendreSym.mod r b, (ZMod.intCast_eq_intCast_iff' a b r).mp h]

private theorem legendreSym_zmod_mul (x y : ZMod r) :
    legendreSym r ((x * y).val : ℤ) = legendreSym r x.val * legendreSym r y.val := by
  rw [← legendreSym.mul]
  apply legendreSym_eq_of_cast_eq r
  simp

private theorem sum_legendreSym_units :
    ∑ u : (ZMod r)ˣ, legendreSym r (u : ZMod r).val = 0 := by
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_monoid_generator (α := (ZMod r)ˣ)
  have hg_neg : legendreSym r (g₀ : ZMod r).val = -1 := by
    have hne : (((g₀ : ZMod r).val : ℤ) : ZMod r) ≠ 0 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact Units.ne_zero g₀
    rcases legendreSym.eq_one_or_neg_one r hne with h1 | hm1
    · exfalso
      have hpow := legendreSym.eq_pow r (g₀ : ZMod r).val
      rw [h1, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] at hpow
      have hp' : g₀ ^ (r / 2) = 1 := Units.ext (by simpa using hpow.symm)
      have hcard : Nat.card (ZMod r)ˣ = r - 1 := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
      have hdvd : r - 1 ∣ r / 2 := by
        have hord : orderOf g₀ = Nat.card (ZMod r)ˣ :=
          orderOf_eq_card_of_forall_mem_zpowers fun y => by
            obtain ⟨n, rfl⟩ := hg₀ y; exact ⟨n, zpow_natCast g₀ n⟩
        rw [← hcard, ← hord]; exact orderOf_dvd_of_pow_eq_one hp'
      have h2 := hr.out.two_le
      have hodd : Odd r := Fact.out
      obtain ⟨k, hk⟩ := hodd
      have hpos : 0 < r / 2 := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    · exact hm1
  have hperm : ∑ u : (ZMod r)ˣ, legendreSym r (u : ZMod r).val =
      ∑ u : (ZMod r)ˣ, legendreSym r ((g₀ * u : (ZMod r)ˣ) : ZMod r).val :=
    (Equiv.sum_comp (Equiv.mulLeft g₀) _).symm
  have hneg : ∑ u : (ZMod r)ˣ, legendreSym r ((g₀ * u : (ZMod r)ˣ) : ZMod r).val =
      -(∑ u : (ZMod r)ˣ, legendreSym r (u : ZMod r).val) := by
    simp_rw [Units.val_mul, legendreSym_zmod_mul, hg_neg, neg_one_mul, sum_neg_distrib]
  linarith

private theorem sum_legendreSym_zmod : ∑ x : ZMod r, legendreSym r x.val = 0 := by
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : ZMod r)), ZMod.val_zero, Nat.cast_zero,
    legendreSym.at_zero, add_zero]
  refine (Finset.sum_bij (fun u (_ : u ∈ (univ : Finset (ZMod r)ˣ)) => (u : ZMod r))
    (fun u _ => mem_erase.2 ⟨Units.ne_zero u, mem_univ _⟩)
    (fun u₁ _ u₂ _ h => Units.ext h)
    (fun x hx => ⟨Units.mk0 x (mem_erase.1 hx).1, mem_univ _, rfl⟩)
    (fun _ _ => rfl)).symm.trans (sum_legendreSym_units r)

private theorem zetaO_pow_zmod_add (x y : ZMod r) :
    zetaO r ^ (x + y).val = zetaO r ^ x.val * zetaO r ^ y.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) r, pow_add, pow_mul, zetaO_pow,
    one_pow, one_mul]

private theorem sum_zetaO_zmod (h3 : 3 ≤ r) : ∑ x : ZMod r, zetaO r ^ x.val = 0 := by
  have hbij : ∑ x : ZMod r, zetaO r ^ x.val = ∑ a ∈ range r, zetaO r ^ a :=
    Finset.sum_nbij' ZMod.val (fun a => (a : ZMod r))
      (fun x _ => mem_range.2 (ZMod.val_lt x))
      (fun a _ => mem_univ _)
      (fun x _ => ZMod.natCast_zmod_val x)
      (fun a ha => ZMod.val_natCast_of_lt (mem_range.1 ha))
      (fun _ _ => rfl)
  rw [hbij]
  exact (zetaO_prim r h3).geom_sum_eq_zero hr.out.one_lt

theorem gaussSumOR_eq_zmod :
    gaussSumOR r = ∑ x : ZMod r, (legendreSym r x.val : OR r) * zetaO r ^ x.val := by
  unfold gaussSumOR
  symm
  exact Finset.sum_nbij' ZMod.val (fun a => (a : ZMod r))
    (fun x _ => mem_range.2 (ZMod.val_lt x))
    (fun a _ => mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x)
    (fun a ha => ZMod.val_natCast_of_lt (mem_range.1 ha))
    (fun _ _ => rfl)

/-- Quadratic Gauss sum identity `𝔤^2 = (-1/r) r` in `OR r`. -/
theorem gaussSumOR_sq (h3 : 3 ≤ r) :
    gaussSumOR r ^ 2 = legendreSym r (-1) * (r : OR r) := by
  rw [sq, gaussSumOR_eq_zmod]
  have hu : ∑ x : ZMod r, (legendreSym r x.val : OR r) * zetaO r ^ x.val =
      ∑ u : (ZMod r)ˣ, (legendreSym r (u : ZMod r).val : OR r) * zetaO r ^ (u : ZMod r).val := by
    rw [← Finset.sum_erase_add _ _ (mem_univ (0 : ZMod r)), ZMod.val_zero, Nat.cast_zero,
      legendreSym.at_zero, Int.cast_zero, zero_mul, add_zero]
    exact (Finset.sum_bij (fun u (_ : u ∈ (univ : Finset (ZMod r)ˣ)) => (u : ZMod r))
      (fun u _ => mem_erase.2 ⟨Units.ne_zero u, mem_univ _⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun x hx => ⟨Units.mk0 x (mem_erase.1 hx).1, mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  rw [hu, Finset.mul_sum]
  have hreindex : ∀ u ∈ (univ : Finset (ZMod r)ˣ),
      (∑ x : (ZMod r)ˣ, (legendreSym r (x : ZMod r).val : OR r) * zetaO r ^ (x : ZMod r).val) *
        ((legendreSym r (u : ZMod r).val : OR r) * zetaO r ^ (u : ZMod r).val) =
      ∑ t : (ZMod r)ˣ, (legendreSym r (t : ZMod r).val : OR r) *
        zetaO r ^ (((t : ZMod r) + 1) * (u : ZMod r)).val := by
    intro u _
    rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulRight u)]
    refine Finset.sum_congr rfl fun t _ => ?_
    change ((legendreSym r ((t * u : (ZMod r)ˣ) : ZMod r).val : OR r) *
        zetaO r ^ ((t * u : (ZMod r)ˣ) : ZMod r).val) *
        ((legendreSym r (u : ZMod r).val : OR r) * zetaO r ^ (u : ZMod r).val) = _
    have hsq1 : legendreSym r (u : ZMod r).val * legendreSym r (u : ZMod r).val = 1 := by
      rw [← legendreSym.mul, ← sq]
      exact legendreSym.sq_one' r
        (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact Units.ne_zero u)
    have hleg : legendreSym r ((t * u : (ZMod r)ˣ) : ZMod r).val * legendreSym r (u : ZMod r).val =
        legendreSym r (t : ZMod r).val := by
      rw [Units.val_mul, legendreSym_zmod_mul, mul_assoc, hsq1, mul_one]
    have hpow : zetaO r ^ ((t * u : (ZMod r)ˣ) : ZMod r).val * zetaO r ^ (u : ZMod r).val =
        zetaO r ^ (((t : ZMod r) + 1) * (u : ZMod r)).val := by
      rw [← zetaO_pow_zmod_add, Units.val_mul, add_one_mul]
    calc _ = ((legendreSym r ((t * u : (ZMod r)ˣ) : ZMod r).val *
          legendreSym r (u : ZMod r).val : ℤ) : OR r) *
          (zetaO r ^ ((t * u : (ZMod r)ˣ) : ZMod r).val * zetaO r ^ (u : ZMod r).val) := by
            push_cast; ring
      _ = _ := by rw [hleg, hpow]
  have hcomm := Finset.sum_comm (s := (univ : Finset (ZMod r)ˣ)) (t := (univ : Finset (ZMod r)ˣ))
    (f := fun u t => (legendreSym r (t : ZMod r).val : OR r) *
      zetaO r ^ (((t : ZMod r) + 1) * (u : ZMod r)).val)
  rw [Finset.sum_congr rfl hreindex, hcomm]
  have dinner : ∀ t ∈ (univ : Finset (ZMod r)ˣ),
      ∑ u : (ZMod r)ˣ, (legendreSym r (t : ZMod r).val : OR r) *
          zetaO r ^ (((t : ZMod r) + 1) * (u : ZMod r)).val =
        (legendreSym r (t : ZMod r).val : OR r) *
          (if t = -1 then ((r - 1 : ℕ) : OR r) else -1) := by
    intro t _
    rw [← Finset.mul_sum]
    congr 1
    split_ifs with ht
    · subst ht
      simp only [Units.val_neg, Units.val_one, neg_add_cancel, zero_mul, ZMod.val_zero, pow_zero,
        sum_const, card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hr.out, nsmul_one]
    · have hne : (t : ZMod r) + 1 ≠ 0 := by
        intro h0
        apply ht; apply Units.ext
        simpa using eq_neg_of_add_eq_zero_left h0
      let w : (ZMod r)ˣ := Units.mk0 ((t : ZMod r) + 1) hne
      have hw : ∑ u : (ZMod r)ˣ, zetaO r ^ ((w : ZMod r) * (u : ZMod r)).val =
          ∑ v : (ZMod r)ˣ, zetaO r ^ (v : ZMod r).val := by
        simp_rw [← Units.val_mul]
        exact Equiv.sum_comp (Equiv.mulLeft w) (fun v : (ZMod r)ˣ => zetaO r ^ (v : ZMod r).val)
      have hall := sum_zetaO_zmod r h3
      rw [← Finset.sum_erase_add _ _ (mem_univ (0 : ZMod r)), ZMod.val_zero, pow_zero] at hall
      have hunits : ∑ v : (ZMod r)ˣ, zetaO r ^ (v : ZMod r).val =
          ∑ x ∈ univ.erase (0 : ZMod r), zetaO r ^ x.val :=
        Finset.sum_bij (fun v _ => (v : ZMod r))
          (fun v _ => mem_erase.2 ⟨Units.ne_zero v, mem_univ _⟩)
          (fun _ _ _ _ h => Units.ext h)
          (fun x hx => ⟨Units.mk0 x (mem_erase.1 hx).1, mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      show ∑ u : (ZMod r)ˣ, zetaO r ^ ((w : ZMod r) * (u : ZMod r)).val = -1
      rw [hw, hunits]
      linear_combination hall
  rw [Finset.sum_congr rfl dinner]
  have hsum_leg : (∑ t : (ZMod r)ˣ, (legendreSym r (t : ZMod r).val : OR r)) = 0 := by
    have := congrArg (Int.cast : ℤ → OR r) (sum_legendreSym_units r)
    simpa using this
  rw [← Finset.add_sum_erase _ _ (mem_univ (-1 : (ZMod r)ˣ))] at hsum_leg ⊢
  simp only [↓reduceIte]
  have herase : ∑ x ∈ univ.erase (-1 : (ZMod r)ˣ),
      (legendreSym r (x : ZMod r).val : OR r) * (if x = -1 then ((r - 1 : ℕ) : OR r) else -1) =
      -(∑ x ∈ univ.erase (-1 : (ZMod r)ˣ), (legendreSym r (x : ZMod r).val : OR r)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hnx : x ≠ -1 := (mem_erase.1 hx).1
    simp [hnx]
  rw [herase]
  have hneg1 : legendreSym r ((-1 : (ZMod r)ˣ) : ZMod r).val = legendreSym r (-1) := by
    apply legendreSym_eq_of_cast_eq r; simp
  rw [hneg1] at hsum_leg ⊢
  have hr_cast : ((r - 1 : ℕ) : OR r) + 1 = (r : OR r) := by
    rw [Nat.cast_sub hr.out.one_le]; ring
  linear_combination -hsum_leg + (legendreSym r (-1) : OR r) * hr_cast

theorem trace_zetaL_div_gaussSum (h3 : 3 ≤ r) (c : ℕ) :
    Algebra.trace ℚ_[r] (Kl r) (zetaL r ^ c * (embOR r (gaussSumOR r))⁻¹) =
      (legendreSym r c : ℚ_[r]) := by
  have hg_sq : embOR r (gaussSumOR r) ^ 2 =
      algebraMap ℚ_[r] (Kl r) ((legendreSym r (-1) : ℚ_[r]) * (r : ℚ_[r])) := by
    have h := congrArg (embOR r) (gaussSumOR_sq r h3)
    simpa [map_pow, map_mul] using h
  have hpm_int : legendreSym r (-1) * legendreSym r (-1) = 1 := by
    rw [← legendreSym.mul, neg_one_mul, neg_neg, legendreSym.at_one]
  have hr0 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  have hinv : (embOR r (gaussSumOR r))⁻¹ =
      ((legendreSym r (-1) : ℚ_[r]) * (r : ℚ_[r])⁻¹) • embOR r (gaussSumOR r) := by
    apply inv_eq_of_mul_eq_one_right
    rw [Algebra.smul_def, map_mul, ← mul_assoc, mul_comm (embOR r (gaussSumOR r)),
      mul_assoc, ← sq, hg_sq, ← map_mul, ← map_mul]
    have h1 : (legendreSym r (-1) : ℚ_[r]) * (r : ℚ_[r])⁻¹ *
        ((legendreSym r (-1) : ℚ_[r]) * (r : ℚ_[r])) = 1 := by
      have hpq : (legendreSym r (-1) : ℚ_[r]) * (legendreSym r (-1) : ℚ_[r]) = 1 := by
        exact_mod_cast hpm_int
      calc _ = ((legendreSym r (-1) : ℚ_[r]) * (legendreSym r (-1) : ℚ_[r])) *
            ((r : ℚ_[r])⁻¹ * (r : ℚ_[r])) := by ring
        _ = 1 := by rw [hpq, inv_mul_cancel₀ hr0, mul_one]
    rw [h1, map_one]
  rw [hinv, mul_smul_comm, LinearMap.map_smul, smul_eq_mul, gaussSumOR_eq_zmod, map_sum,
    Finset.mul_sum, map_sum]
  simp only [map_mul, map_intCast, map_pow, embOR_zetaO]
  have hzc : zetaL r ^ c = zetaL r ^ (c : ZMod r).val := by
    conv_lhs => rw [← Nat.div_add_mod c r, pow_add, pow_mul, (zetaL_prim r).pow_eq_one,
      one_pow, one_mul, ← ZMod.val_natCast r c]
  simp_rw [hzc]
  have hterm : ∀ x : ZMod r,
      Algebra.trace ℚ_[r] (Kl r)
          (zetaL r ^ (c : ZMod r).val * ((legendreSym r x.val : Kl r) * zetaL r ^ x.val)) =
        (if x = -(c : ZMod r) then
          (legendreSym r (-(c : ZMod r)).val : ℚ_[r]) * (r : ℚ_[r]) else 0) -
          (legendreSym r x.val : ℚ_[r]) := by
    intro x
    have heq : zetaL r ^ (c : ZMod r).val * ((legendreSym r x.val : Kl r) * zetaL r ^ x.val) =
        (legendreSym r x.val : ℚ_[r]) • zetaL r ^ ((c : ZMod r) + x).val := by
      rw [Algebra.smul_def, map_intCast, ← embOR_zetaO, ← map_pow, ← map_pow, ← map_pow,
        zetaO_pow_zmod_add, map_mul]
      ring
    rw [heq, LinearMap.map_smul, trace_zetaL_pow, smul_eq_mul]
    by_cases hx : x = -(c : ZMod r)
    · subst hx
      simp only [add_neg_cancel, ZMod.val_zero, dvd_zero, ↓reduceIte]
      rw [Nat.cast_sub hr.out.one_le]; push_cast; ring
    · have hnd : ¬ r ∣ ((c : ZMod r) + x).val := by
        intro hd
        have hv0 : ((c : ZMod r) + x).val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)
        have h0 : (c : ZMod r) + x = 0 := by
          rw [← ZMod.natCast_zmod_val ((c : ZMod r) + x), hv0, Nat.cast_zero]
        exact hx (eq_neg_of_add_eq_zero_right h0)
      simp [hx, hnd]
  simp_rw [hterm]
  rw [sum_sub_distrib, Fintype.sum_ite_eq' (-(c : ZMod r))]
  have hsum_leg0 : ∑ x : ZMod r, (legendreSym r x.val : ℚ_[r]) = 0 := by
    have := congrArg (Int.cast : ℤ → ℚ_[r]) (sum_legendreSym_zmod r)
    simpa using this
  rw [hsum_leg0, sub_zero]
  have hnegc : legendreSym r (-(c : ZMod r)).val = legendreSym r (-1) * legendreSym r c := by
    rw [← legendreSym.mul]
    apply legendreSym_eq_of_cast_eq r
    simp
  rw [hnegc]
  push_cast
  have hpq : (legendreSym r (-1) : ℚ_[r]) * (legendreSym r (-1) : ℚ_[r]) = 1 := by
    exact_mod_cast hpm_int
  calc _ = ((legendreSym r (-1) : ℚ_[r]) * (legendreSym r (-1) : ℚ_[r])) *
        ((r : ℚ_[r])⁻¹ * (r : ℚ_[r])) * (legendreSym r c : ℚ_[r]) := by ring
    _ = (legendreSym r c : ℚ_[r]) := by rw [hpq, inv_mul_cancel₀ hr0, one_mul, one_mul]

/-- The element `λ^r / r = v⁻¹ λ` in `OR r` (Lemma 9.8(c)). -/
noncomputable def lamPowDivR (h3 : 3 ≤ r) : OR r :=
  ↑(vO r h3)⁻¹ * lamO r

theorem r_mul_lamPowDivR (h3 : 3 ≤ r) :
    (r : OR r) * lamPowDivR r h3 = lamO r ^ r := by
  unfold lamPowDivR
  have hv : (vO r h3 : OR r) * ↑(vO r h3)⁻¹ = 1 := Units.mul_inv (vO r h3)
  rw [natCast_eq_vO r h3]
  calc (vO r h3 : OR r) * lamO r ^ (r - 1) * (↑(vO r h3)⁻¹ * lamO r)
      = ((vO r h3 : OR r) * ↑(vO r h3)⁻¹) * (lamO r ^ (r - 1) * lamO r) := by ring
    _ = lamO r ^ r := by rw [hv, one_mul, ← pow_succ, Nat.sub_add_cancel hr.out.one_le]

end CycloAndGauss

/-! ### 2. Truncated polynomial rings and formal series -/

section TruncPoly

variable (N : ℕ) {k : Type*} [CommRing k]

/-- The truncated polynomial ring `k[π] / (π ^ N)`. -/
abbrev TruncN (N : ℕ) (k : Type*) [CommRing k] : Type _ :=
  AdjoinRoot (X ^ N : k[X])

/-- The nilpotent generator `π` of `TruncN N k`. -/
noncomputable def piN (N : ℕ) (k : Type*) [CommRing k] : TruncN N k :=
  AdjoinRoot.root (X ^ N : k[X])

theorem piN_pow (N : ℕ) (k : Type*) [CommRing k] : (piN N k) ^ N = 0 := by
  unfold piN
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- Extraction of the `d`-th coefficient `[π^d] : TruncN N k →ₗ[k] k`. -/
noncomputable def coeffN (N : ℕ) {k : Type*} [CommRing k] (d : ℕ) : TruncN N k →ₗ[k] k :=
  (lcoeff k d).comp (AdjoinRoot.modByMonicHom (monic_X_pow N))

theorem mk_modByMonic_X_pow (f : TruncN N k) :
    AdjoinRoot.mk (X ^ N : k[X]) (AdjoinRoot.modByMonicHom (monic_X_pow N) f) = f := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  rw [AdjoinRoot.modByMonicHom_mk]
  conv_rhs => rw [← modByMonic_add_div P (X ^ N : k[X])]
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

theorem coeffN_mk_of_lt {d : ℕ} (hd : d < N) (P : k[X]) :
    coeffN N d (AdjoinRoot.mk (X ^ N : k[X]) P) = P.coeff d :=
  coeff_modByMonic_X_pow P hd

theorem coeffN_of_ge {d : ℕ} (_hN : 0 < N) (hd : N ≤ d) (f : TruncN N k) :
    coeffN N d f = 0 := by
  rcases subsingleton_or_nontrivial k with _ | _
  · exact Subsingleton.elim _ _
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  show (AdjoinRoot.modByMonicHom (monic_X_pow N) (AdjoinRoot.mk _ P)).coeff d = 0
  rw [AdjoinRoot.modByMonicHom_mk]
  set Q := P %ₘ (X ^ N : k[X])
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hlt := degree_modByMonic_lt P (monic_X_pow (R := k) N)
    rw [degree_eq_natDegree hQ, degree_eq_natDegree (monic_X_pow N).ne_zero,
      natDegree_X_pow] at hlt
    have hlt' : Q.natDegree < N := WithBot.coe_lt_coe.mp hlt
    exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt' hd)

theorem ext_coeffN {f g : TruncN N k} (h : ∀ d < N, coeffN N d f = coeffN N d g) : f = g := by
  by_cases hN : N = 0
  · subst hN
    have h1 : (1 : TruncN 0 k) = 0 := by simpa using piN_pow 0 k
    calc f = f * 1 := (mul_one f).symm
      _ = g * 1 := by rw [h1, mul_zero, mul_zero]
      _ = g := mul_one g
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    rw [← mk_modByMonic_X_pow N f, ← mk_modByMonic_X_pow N g]
    congr 1
    ext d
    by_cases hd : d < N
    · exact h d hd
    · exact (coeffN_of_ge N hpos (by omega) f).trans (coeffN_of_ge N hpos (by omega) g).symm

theorem coeffN_of {d : ℕ} (hd : d < N) (c : k) :
    coeffN N d (algebraMap k (TruncN N k) c) = if d = 0 then c else 0 := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, coeffN_mk_of_lt N hd, coeff_C]

theorem coeffN_one {d : ℕ} (hd : d < N) :
    coeffN N d (1 : TruncN N k) = if d = 0 then 1 else 0 := by
  rw [← map_one (algebraMap k (TruncN N k)), coeffN_of N hd]

theorem coeffN_piN_pow {d j : ℕ} (hd : d < N) :
    coeffN N d (piN N k ^ j) = if d = j then 1 else 0 := by
  unfold piN
  rw [← AdjoinRoot.mk_X, ← map_pow, coeffN_mk_of_lt N hd, coeff_X_pow]

theorem coeffN_mul {d : ℕ} (hd : d < N) (f g : TruncN N k) :
    coeffN N d (f * g) = ∑ i ∈ range (d + 1), coeffN N i f * coeffN N (d - i) g := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective g
  rw [← map_mul, coeffN_mk_of_lt N hd, Polynomial.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [coeffN_mk_of_lt N (by omega), coeffN_mk_of_lt N (by omega)]

theorem coeffN_zero_mul (hN : 0 < N) (f g : TruncN N k) :
    coeffN N 0 (f * g) = coeffN N 0 f * coeffN N 0 g := by
  rw [coeffN_mul N hN, range_one, sum_singleton, Nat.sub_zero]

theorem coeffN_zero_prod (hN : 0 < N) {ι : Type*} (s : Finset ι) (f : ι → TruncN N k) :
    coeffN N 0 (∏ i ∈ s, f i) = ∏ i ∈ s, coeffN N 0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffN_one N hN]
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, coeffN_zero_mul N hN, ih]

theorem sum_coeffN_piN_pow (f : TruncN N k) :
    ∑ d ∈ range N, coeffN N d f • piN N k ^ d = f := by
  apply ext_coeffN N
  intro d hd
  rw [map_sum]
  simp_rw [LinearMap.map_smul, coeffN_piN_pow N hd, smul_eq_mul]
  rw [sum_eq_single d (fun j _ hj => by simp [hj.symm]) (fun h => absurd (mem_range.2 hd) h)]
  simp

/-- Scaling substitution `π ↦ c • π` on `TruncN N k`. -/
noncomputable def scalePiN (N : ℕ) (c : k) : TruncN N k →ₐ[k] TruncN N k :=
  AdjoinRoot.liftAlgHom (X ^ N : k[X]) (Algebra.ofId k (TruncN N k)) (c • piN N k) (by
    rw [eval₂_X_pow, smul_pow, piN_pow, smul_zero])

@[simp] theorem scalePiN_piN (c : k) : scalePiN N c (piN N k) = c • piN N k := by
  simp [scalePiN, piN]

theorem coeffN_scalePiN {d : ℕ} (hd : d < N) (c : k) (f : TruncN N k) :
    coeffN N d (scalePiN N c f) = c ^ d * coeffN N d f := by
  conv_lhs => rw [← sum_coeffN_piN_pow N f]
  rw [map_sum, map_sum]
  simp_rw [AlgHom.map_smul_of_tower, map_pow, scalePiN_piN, smul_pow, LinearMap.map_smul,
    coeffN_piN_pow N hd, smul_eq_mul]
  rw [sum_eq_single d (fun j _ hj => by simp [hj.symm]) (fun h => absurd (mem_range.2 hd) h)]
  simp [mul_comm]

end TruncPoly

section FormalModelCharP

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]
variable {k : Type*} [CommRing k] [Algebra (ZMod r) k]

/-- The formal-model ring `k[π] / (π ^ (r - 1))` (§9.4). -/
abbrev TruncR (r : ℕ) (k : Type*) [CommRing k] : Type _ :=
  TruncN (r - 1) k

/-- The uniformizer `π` of `TruncR r k`. -/
noncomputable def piT (r : ℕ) (k : Type*) [CommRing k] : TruncR r k :=
  piN (r - 1) k

/-- Extraction of `[π^d]` on `TruncR r k`. -/
noncomputable def coeffPi (r : ℕ) {k : Type*} [CommRing k] (d : ℕ) : TruncR r k →ₗ[k] k :=
  coeffN (r - 1) d

/-- Truncation `k[π]/(π^(r-1)) →ₐ[k] k[π]/(π^(r-2))` for `3 ≤ r`. -/
noncomputable def redTruncR (h3 : 3 ≤ r) : TruncR r k →ₐ[k] TruncN (r - 2) k :=
  AdjoinRoot.liftAlgHom (X ^ (r - 1) : k[X]) (Algebra.ofId k (TruncN (r - 2) k))
    (piN (r - 2) k) (by
      rw [eval₂_X_pow, show r - 1 = (r - 2) + 1 by omega, pow_succ, piN_pow, zero_mul])

@[simp] theorem redTruncR_mk (h3 : 3 ≤ r) (P : k[X]) :
    redTruncR r h3 (AdjoinRoot.mk (X ^ (r - 1) : k[X]) P) =
      AdjoinRoot.mk (X ^ (r - 2) : k[X]) P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      map_mul, map_pow, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    simp [redTruncR, piN, ← AdjoinRoot.algebraMap_eq]

@[simp] theorem redTruncR_piT (h3 : 3 ≤ r) : redTruncR r h3 (piT r k) = piN (r - 2) k := by
  simp [redTruncR, piT, piN]

theorem coeffN_redTruncR (h3 : 3 ≤ r) {d : ℕ} (hd : d < r - 2) (f : TruncR r k) :
    coeffN (r - 2) d (redTruncR r h3 f) = coeffPi r d f := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  rw [redTruncR_mk, coeffN_mk_of_lt (r - 2) hd, coeffPi, coeffN_mk_of_lt (r - 1) (by omega)]

/-- Formal derivative `k[π]/(π^(r-1)) →ₗ[k] k[π]/(π^(r-2))` for `3 ≤ r`. -/
noncomputable def derivTruncR (_h3 : 3 ≤ r) : TruncR r k →ₗ[k] TruncN (r - 2) k :=
  (AdjoinRoot.mkₐ (X ^ (r - 2) : k[X])).toLinearMap.comp
    (Polynomial.derivative.comp (AdjoinRoot.modByMonicHom (monic_X_pow (r - 1))))

theorem derivTruncR_mk (h3 : 3 ≤ r) (P : k[X]) :
    derivTruncR r h3 (AdjoinRoot.mk (X ^ (r - 1) : k[X]) P) =
      AdjoinRoot.mk (X ^ (r - 2) : k[X]) (Polynomial.derivative P) := by
  show AdjoinRoot.mk (X ^ (r - 2) : k[X])
    (Polynomial.derivative (AdjoinRoot.modByMonicHom (monic_X_pow (r - 1))
      (AdjoinRoot.mk _ P))) = _
  rw [AdjoinRoot.modByMonicHom_mk]
  conv_rhs => rw [← modByMonic_add_div P (X ^ (r - 1) : k[X])]
  have hsub : r - 1 - 1 = r - 2 := by omega
  have hpow : (X ^ (r - 1) : k[X]) = X ^ (r - 2) * X := by
    rw [← pow_succ, show r - 2 + 1 = r - 1 by omega]
  rw [derivative_add, derivative_mul, derivative_X_pow, hsub, map_add, map_add,
    map_mul, map_mul, map_mul, hpow, map_mul, AdjoinRoot.mk_self]
  simp

theorem derivTruncR_mul (h3 : 3 ≤ r) (f g : TruncR r k) :
    derivTruncR r h3 (f * g) =
      derivTruncR r h3 f * redTruncR r h3 g + redTruncR r h3 f * derivTruncR r h3 g := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective g
  rw [← map_mul, derivTruncR_mk, derivative_mul, map_add, map_mul, map_mul,
    derivTruncR_mk, derivTruncR_mk, redTruncR_mk, redTruncR_mk]

theorem derivTruncR_pow (h3 : 3 ≤ r) (f : TruncR r k) (j : ℕ) :
    derivTruncR r h3 (f ^ j) = (j : k) • (redTruncR r h3 f ^ (j - 1) * derivTruncR r h3 f) := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  rw [← map_pow, derivTruncR_mk, derivative_pow, map_mul, map_mul, map_pow,
    AdjoinRoot.mk_C, redTruncR_mk, derivTruncR_mk, Algebra.smul_def,
    AdjoinRoot.algebraMap_eq, map_natCast, mul_assoc]

theorem derivTruncR_of (h3 : 3 ≤ r) (c : k) :
    derivTruncR r h3 (algebraMap k (TruncR r k) c) = 0 := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, derivTruncR_mk, derivative_C, map_zero]

theorem derivTruncR_one (h3 : 3 ≤ r) :
    derivTruncR r h3 (1 : TruncR r k) = 0 := by
  rw [← map_one (algebraMap k (TruncR r k)), derivTruncR_of]

theorem derivTruncR_piT (h3 : 3 ≤ r) :
    derivTruncR r h3 (piT r k) = 1 := by
  unfold piT piN
  rw [← AdjoinRoot.mk_X, derivTruncR_mk, derivative_X, map_one]

theorem coeffN_derivTruncR (h3 : 3 ≤ r) {d : ℕ} (hd : d < r - 2) (f : TruncR r k) :
    coeffN (r - 2) d (derivTruncR r h3 f) = ((d + 1 : ℕ) : k) * coeffPi r (d + 1) f := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective f
  rw [derivTruncR_mk, coeffN_mk_of_lt (r - 2) hd, coeff_derivative,
    coeffPi, coeffN_mk_of_lt (r - 1) (by omega)]
  push_cast; ring

/-- Truncated exponential `∑_{j < N} u^j / j!` on `TruncN N k`. -/
noncomputable def expTruncN (N : ℕ) (u : TruncN N k) : TruncN N k :=
  ∑ j ∈ range N, (((j ! : ℕ) : ZMod r)⁻¹) • u ^ j

/-- Truncated exponential `e(u) = ∑_{j < r - 1} u^j / j!` on `TruncR r k`. -/
noncomputable def expTrunc (u : TruncR r k) : TruncR r k :=
  expTruncN r (r - 1) u

/-- Truncated logarithm `log(1 + u) = ∑_{j = 1}^{r - 2} (-1)^(j - 1) u^j / j` on `TruncR r k`. -/
noncomputable def logTrunc (u : TruncR r k) : TruncR r k :=
  ∑ j ∈ Icc 1 (r - 2), ((-1 : ZMod r) ^ (j - 1) * (j : ZMod r)⁻¹) • u ^ j

/-- Truncated inverse `(q₀ + u)⁻¹ = q₀⁻¹ ∑_{j < r - 1} (-u / q₀)^j` on `TruncR r k`. -/
noncomputable def invTrunc (q₀ : ZMod r) (u : TruncR r k) : TruncR r k :=
  q₀⁻¹ • ∑ j ∈ range (r - 1), ((-q₀⁻¹) • u) ^ j

/-- Truncated inverse square root `(1 + u)^(-1/2)` via `r` steps of Newton iteration. -/
noncomputable def invSqrtTrunc (u : TruncR r k) : TruncR r k :=
  ((fun w : TruncR r k => w * (1 - (2 : ZMod r)⁻¹ • (w ^ 2 * (1 + u) - 1)))^[r]) 1

theorem mul_pow_eq_zero_of_ge {N i j : ℕ} (hij : N ≤ i + j) (u₀ v₀ : TruncN N k) :
    (piN N k * u₀) ^ i * (piN N k * v₀) ^ j = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, i + j = N + m := ⟨i + j - N, by omega⟩
  calc (piN N k * u₀) ^ i * (piN N k * v₀) ^ j
      = piN N k ^ (i + j) * (u₀ ^ i * v₀ ^ j) := by ring
    _ = piN N k ^ N * piN N k ^ m * (u₀ ^ i * v₀ ^ j) := by rw [hm, pow_add]
    _ = 0 := by rw [piN_pow, zero_mul, zero_mul]

theorem expTruncN_add {N : ℕ} (hNr : N ≤ r) (u₀ v₀ : TruncN N k) :
    expTruncN r N (piN N k * u₀ + piN N k * v₀) =
      expTruncN r N (piN N k * u₀) * expTruncN r N (piN N k * v₀) := by
  set u := piN N k * u₀
  set v := piN N k * v₀
  unfold expTruncN
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hkill : ∑ i ∈ range N, ∑ j ∈ range N,
      (((i ! : ZMod r)⁻¹ * (j ! : ZMod r)⁻¹)) • (u ^ i * v ^ j) =
      ∑ n ∈ range N, ∑ i ∈ range (n + 1),
        (((i ! : ZMod r)⁻¹ * (((n - i)! : ℕ) : ZMod r)⁻¹)) • (u ^ i * v ^ (n - i)) := by
    have hsplit : ∀ i ∈ range N,
        ∑ j ∈ range N, (((i ! : ZMod r)⁻¹ * (j ! : ZMod r)⁻¹)) • (u ^ i * v ^ j) =
        ∑ j ∈ range (N - i), (((i ! : ZMod r)⁻¹ * (j ! : ZMod r)⁻¹)) • (u ^ i * v ^ j) := by
      intro i hi
      have hi' := mem_range.1 hi
      conv_lhs => rw [show range N = range ((N - i) + i) by congr 1; omega, sum_range_add]
      have hzero : ∑ x ∈ range i,
          (((i ! : ZMod r)⁻¹ * (((N - i + x)! : ℕ) : ZMod r)⁻¹)) •
            (u ^ i * v ^ (N - i + x)) = 0 :=
        sum_eq_zero fun x _ => by
          rw [mul_pow_eq_zero_of_ge (by omega) u₀ v₀, smul_zero]
      rw [hzero, add_zero]
    rw [sum_congr rfl hsplit, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => ⟨p.1 + p.2, p.1⟩)
      (fun q => ⟨q.2, q.1 - q.2⟩)
      (fun p hp => by simp only [mem_sigma, mem_range] at hp ⊢; omega)
      (fun q hq => by simp only [mem_sigma, mem_range] at hq ⊢; omega)
      (fun p hp => by
        rcases p with ⟨i, j⟩
        exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left i j)))
      (fun q hq => by
        simp only [mem_sigma, mem_range] at hq
        rcases q with ⟨n, i⟩
        exact Sigma.ext (by dsimp only at hq ⊢; omega) (heq_of_eq rfl))
      (fun p hp => by simp only [mem_sigma, mem_range] at hp; dsimp; rw [Nat.add_sub_cancel_left])
  rw [hkill]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.1 hn
  rw [add_pow, Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hfi : ((i ! : ℕ) : ZMod r) ≠ 0 := factorial_ne_zero' (by omega)
  have hfn : ((n ! : ℕ) : ZMod r) ≠ 0 := factorial_ne_zero' (by omega)
  have hfni : (((n - i)! : ℕ) : ZMod r) ≠ 0 := factorial_ne_zero' (by omega)
  have hchoose : ((n ! : ℕ) : ZMod r)⁻¹ * (n.choose i : ZMod r) =
      ((i ! : ℕ) : ZMod r)⁻¹ * (((n - i)! : ℕ) : ZMod r)⁻¹ := by
    have hnat := congrArg (Nat.cast : ℕ → ZMod r) (Nat.choose_mul_factorial_mul_factorial hi')
    push_cast at hnat
    field_simp
    linear_combination hnat
  rw [Algebra.smul_def, Algebra.smul_def, ← hchoose, map_mul, map_natCast]
  ring

theorem expTruncN_zero {N : ℕ} (hN1 : 1 ≤ N) :
    expTruncN r N (0 : TruncN N k) = 1 := by
  unfold expTruncN
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [show range N = range (m + 1) by rw [hm], sum_range_succ', pow_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul]
  have hz : ∑ j ∈ range m, ((((j + 1)! : ℕ) : ZMod r)⁻¹) • (0 : TruncN N k) ^ (j + 1) = 0 :=
    sum_eq_zero fun j _ => by rw [zero_pow (by omega), smul_zero]
  rw [hz, zero_add]

theorem expTruncN_pow {N : ℕ} (hN1 : 1 ≤ N) (hNr : N ≤ r) (u₀ : TruncN N k) (c : ℕ) :
    expTruncN r N (piN N k * u₀) ^ c = expTruncN r N (piN N k * ((c : ZMod r) • u₀)) := by
  induction c with
  | zero => rw [pow_zero, Nat.cast_zero, zero_smul, mul_zero, expTruncN_zero r hN1]
  | succ c ih =>
    rw [pow_succ, ih, ← expTruncN_add r hNr]
    congr 1
    push_cast
    rw [add_smul, one_smul, mul_add]

theorem invTrunc_mul (_h3 : 3 ≤ r) {q₀ : ZMod r} (hq₀ : q₀ ≠ 0) (u₀ : TruncR r k) :
    (algebraMap (ZMod r) (TruncR r k) q₀ + piT r k * u₀) * invTrunc r q₀ (piT r k * u₀) = 1 := by
  unfold invTrunc piT
  set z : TruncR r k := (-q₀⁻¹) • (piN (r - 1) k * u₀)
  have hz_pow : z ^ (r - 1) = 0 := by
    show ((-q₀⁻¹) • (piN (r - 1) k * u₀)) ^ (r - 1) = 0
    rw [smul_pow, mul_pow, piN_pow, zero_mul, smul_zero]
  have hgeom : (1 - z) * ∑ j ∈ range (r - 1), z ^ j = 1 := by
    have := mul_neg_geom_sum z (r - 1)
    rw [hz_pow, sub_zero] at this
    exact this
  have hfactor : algebraMap (ZMod r) (TruncR r k) q₀ + piN (r - 1) k * u₀ = q₀ • (1 - z) := by
    rw [smul_sub, Algebra.smul_def, mul_one, show z = (-q₀⁻¹) • (piN (r - 1) k * u₀) from rfl,
      smul_smul, mul_neg, mul_inv_cancel₀ hq₀, neg_one_smul, sub_neg_eq_add]
  rw [hfactor, smul_mul_smul_comm, mul_inv_cancel₀ hq₀, one_smul, hgeom]

theorem invSqrtTrunc_spec (h3 : 3 ≤ r) (u₀ : TruncR r k) :
    invSqrtTrunc r (piT r k * u₀) ^ 2 * (1 + piT r k * u₀) = 1 ∧
      ∃ z : TruncR r k, invSqrtTrunc r (piT r k * u₀) = 1 + piT r k * z := by
  set u := piT r k * u₀
  let step : TruncR r k → TruncR r k :=
    fun w => w * (1 - (2 : ZMod r)⁻¹ • (w ^ 2 * (1 + u) - 1))
  have h2 : (2 : ZMod r) * (2 : ZMod r)⁻¹ = 1 :=
    mul_inv_cancel₀ (two_ne_zero' (by omega))
  set i2 : TruncR r k := algebraMap (ZMod r) (TruncR r k) 2⁻¹
  have h2a : (2 : TruncR r k) * i2 = 1 := by
    rw [← map_ofNat (algebraMap (ZMod r) (TruncR r k)) 2, ← map_mul, h2, map_one]
  have hiter : ∀ n : ℕ,
      (∃ g : TruncR r k, (step^[n] 1) ^ 2 * (1 + u) - 1 = (piT r k) ^ (n + 1) * g) ∧
      (∃ z : TruncR r k, step^[n] 1 = 1 + piT r k * z) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, one_pow, one_mul, add_sub_cancel_left]
      exact ⟨⟨u₀, by rw [pow_one]⟩, ⟨0, by simp⟩⟩
    | succ n ih =>
      obtain ⟨⟨g, hg⟩, ⟨z, hz⟩⟩ := ih
      rw [Function.iterate_succ_apply']
      set wn := step^[n] 1
      set E := wn ^ 2 * (1 + u) - 1
      have hwn2 : wn ^ 2 * (1 + u) = 1 + E := by simp [E]
      have hstep_wn : step wn = wn * (1 - i2 * E) := by
        dsimp only [step]; rw [Algebra.smul_def]
      have hsq : (step wn) ^ 2 * (1 + u) - 1 = E ^ 2 * (i2 ^ 2 * (E - 3)) := by
        rw [hstep_wn, mul_pow, mul_right_comm, hwn2]
        linear_combination (2 * i2 * E ^ 2 - E) * h2a
      refine ⟨⟨(piT r k) ^ n * g ^ 2 * (i2 ^ 2 * (E - 3)), ?_⟩,
        ⟨z - wn * i2 * ((piT r k) ^ n * g), ?_⟩⟩
      · rw [hsq, hg]
        have hpow : (piT r k ^ (n + 1)) ^ 2 = piT r k ^ (n + 1 + 1) * piT r k ^ n := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        linear_combination g ^ 2 * (i2 ^ 2 * (E - 3)) * hpow
      · rw [hstep_wn, hg]
        conv_lhs =>
          rw [mul_sub, mul_one]
          arg 1
          rw [hz]
        rw [pow_succ' (piT r k) n]
        ring
  obtain ⟨⟨g, hg⟩, hz⟩ := hiter r
  refine ⟨?_, hz⟩
  have hzero : (piT r k) ^ (r + 1) = 0 := by
    rw [show r + 1 = (r - 1) + 2 by omega, pow_add, piT, piN_pow, zero_mul]
  rw [hzero, zero_mul, sub_eq_zero] at hg
  exact hg

theorem invSqrtTrunc_unique (h3 : 3 ≤ r) (u₀ w : TruncR r k)
    (hw : w ^ 2 * (1 + piT r k * u₀) = 1) (hz : ∃ z, w = 1 + piT r k * z) :
    w = invSqrtTrunc r (piT r k * u₀) := by
  obtain ⟨hw₀, ⟨z₀, hz₀⟩⟩ := invSqrtTrunc_spec r h3 u₀
  obtain ⟨z, rfl⟩ := hz
  set w₀ := invSqrtTrunc r (piT r k * u₀)
  have hdiff : (1 + piT r k * z - w₀) * (1 + piT r k * z + w₀) * (1 + piT r k * u₀) = 0 := by
    calc _ = ((1 + piT r k * z) ^ 2 - w₀ ^ 2) * (1 + piT r k * u₀) := by ring
      _ = (1 + piT r k * z) ^ 2 * (1 + piT r k * u₀) - w₀ ^ 2 * (1 + piT r k * u₀) := by ring
      _ = 0 := by rw [hw, hw₀, sub_self]
  have h1 : (1 + piT r k * z - w₀) * (1 + piT r k * z + w₀) = 0 := by
    calc (1 + piT r k * z - w₀) * (1 + piT r k * z + w₀)
        = (1 + piT r k * z - w₀) * (1 + piT r k * z + w₀) *
            ((1 + piT r k * u₀) * w₀ ^ 2) := by rw [mul_comm _ (w₀ ^ 2), hw₀, mul_one]
      _ = ((1 + piT r k * z - w₀) * (1 + piT r k * z + w₀) *
            (1 + piT r k * u₀)) * w₀ ^ 2 := by ring
      _ = 0 := by rw [hdiff, zero_mul]
  have hsum : 1 + piT r k * z + w₀ =
      algebraMap (ZMod r) (TruncR r k) 2 + piT r k * (z + z₀) := by
    rw [hz₀, map_ofNat]; ring
  have hinv := invTrunc_mul r h3 (two_ne_zero' (by omega)) (z + z₀)
  have h2 : 1 + piT r k * z - w₀ = 0 := by
    calc 1 + piT r k * z - w₀
        = (1 + piT r k * z - w₀) *
            ((algebraMap (ZMod r) (TruncR r k) 2 + piT r k * (z + z₀)) *
              invTrunc r 2 (piT r k * (z + z₀))) := by rw [hinv, mul_one]
      _ = ((1 + piT r k * z - w₀) * (1 + piT r k * z + w₀)) *
            invTrunc r 2 (piT r k * (z + z₀)) := by rw [hsum]; ring
      _ = 0 := by rw [h1, zero_mul]
  exact sub_eq_zero.mp h2

theorem deriv_expTrunc (h3 : 3 ≤ r) (f₀ : TruncR r k) :
    derivTruncR r h3 (expTrunc r (piT r k * f₀)) =
      derivTruncR r h3 (piT r k * f₀) * redTruncR r h3 (expTrunc r (piT r k * f₀)) := by
  set f := piT r k * f₀
  unfold expTrunc expTruncN
  have hrange : range (r - 1) = range ((r - 2) + 1) := by congr 1; omega
  conv_lhs =>
    rw [hrange, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  rw [map_add, derivTruncR_one r h3, add_zero, map_sum]
  have hlhs : ∀ i ∈ range (r - 2),
      derivTruncR r h3 (((((i + 1)! : ℕ) : ZMod r)⁻¹) • f ^ (i + 1)) =
        (((i ! : ℕ) : ZMod r)⁻¹) • (redTruncR r h3 f ^ i * derivTruncR r h3 f) := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [LinearMap.map_smul_of_tower, derivTruncR_pow r h3, Nat.add_sub_cancel]
    have hkc : ((i + 1 : ℕ) : k) • (redTruncR r h3 f ^ i * derivTruncR r h3 f) =
        ((i + 1 : ℕ) : ZMod r) • (redTruncR r h3 f ^ i * derivTruncR r h3 f) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_natCast, map_natCast]
    rw [hkc, smul_smul]
    congr 1
    have hi_lt : i + 1 < r := by omega
    have h1 : ((i + 1 : ℕ) : ZMod r) ≠ 0 := natCast_ne_zero' (by omega) hi_lt
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ h1, one_mul]
  rw [sum_congr rfl hlhs]
  conv_rhs => rw [hrange, sum_range_succ]
  rw [map_add, map_sum]
  have htop : redTruncR r h3 ((((r - 2)! : ℕ) : ZMod r)⁻¹ • f ^ (r - 2)) = 0 := by
    rw [AlgHom.map_smul_of_tower, map_pow, show f = piT r k * f₀ from rfl,
      map_mul, redTruncR_piT, mul_pow, piN_pow, zero_mul, smul_zero]
  rw [htop, add_zero, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [AlgHom.map_smul_of_tower, map_pow, mul_smul_comm, mul_comm]

theorem expTrunc_logTrunc (h3 : 3 ≤ r) (u₀ : TruncR r k) :
    expTrunc r (logTrunc r (piT r k * u₀)) = 1 + piT r k * u₀ := by
  set u : TruncR r k := piT r k * u₀
  set L : TruncR r k := logTrunc r u
  have hL_pi : ∃ L₀, L = piT r k * L₀ := by
    dsimp only [L, logTrunc]
    refine ⟨∑ j ∈ Icc 1 (r - 2), ((-1 : ZMod r) ^ (j - 1) * (j : ZMod r)⁻¹) •
      (u₀ * u ^ (j - 1)), ?_⟩
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 := (mem_Icc.1 hj).1
    rw [mul_smul_comm, ← mul_assoc, show piT r k * u₀ = u from rfl, ← pow_succ',
      Nat.sub_add_cancel hj1]
  obtain ⟨L₀, hL₀⟩ := hL_pi
  have hdL : (1 + redTruncR r h3 u) * derivTruncR r h3 L = derivTruncR r h3 u := by
    have hL_sum : L = ∑ i ∈ range (r - 2),
        ((-1 : ZMod r) ^ i * ((i + 1 : ℕ) : ZMod r)⁻¹) • u ^ (i + 1) := by
      dsimp only [L, logTrunc]
      rw [sum_Icc_one_eq_sum_range']
      exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel]
    rw [hL_sum, map_sum]
    have hterm : ∀ i ∈ range (r - 2),
        derivTruncR r h3 (((-1 : ZMod r) ^ i * ((i + 1 : ℕ) : ZMod r)⁻¹) • u ^ (i + 1)) =
          ((-1 : ZMod r) • redTruncR r h3 u) ^ i * derivTruncR r h3 u := by
      intro i hi
      have hi' := mem_range.1 hi
      rw [LinearMap.map_smul_of_tower, derivTruncR_pow r h3, Nat.add_sub_cancel]
      have hkc : ((i + 1 : ℕ) : k) • (redTruncR r h3 u ^ i * derivTruncR r h3 u) =
          ((i + 1 : ℕ) : ZMod r) • (redTruncR r h3 u ^ i * derivTruncR r h3 u) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_natCast, map_natCast]
      have hi_lt : i + 1 < r := by omega
      have h1 : ((i + 1 : ℕ) : ZMod r) ≠ 0 := natCast_ne_zero' (by omega) hi_lt
      rw [hkc, smul_smul, mul_assoc, inv_mul_cancel₀ h1,
        mul_one, smul_pow, smul_mul_assoc]
    rw [sum_congr rfl hterm, ← sum_mul, ← mul_assoc]
    set z := (-1 : ZMod r) • redTruncR r h3 u
    have h1u : 1 + redTruncR r h3 u = 1 - z := by simp [z]
    have hzM : z ^ (r - 2) = 0 := by
      simp only [z, u, map_mul, redTruncR_piT, smul_pow, mul_pow, piN_pow, zero_mul, smul_zero]
    have hg := mul_neg_geom_sum z (r - 2)
    rw [hzM, sub_zero] at hg
    rw [h1u, hg, one_mul]
  set E := expTrunc r L
  have hdE : derivTruncR r h3 E = derivTruncR r h3 L * redTruncR r h3 E := by
    dsimp only [E]; rw [hL₀]; exact deriv_expTrunc r h3 L₀
  set V := invTrunc r 1 u
  have hV : (1 + u) * V = 1 := by
    have := invTrunc_mul r h3 one_ne_zero u₀
    rwa [map_one] at this
  have hd_prod := congrArg (derivTruncR r h3) hV
  rw [derivTruncR_mul r h3, derivTruncR_one r h3, map_add, derivTruncR_one r h3, zero_add,
    map_add, map_one] at hd_prod
  have hredV : (1 + redTruncR r h3 u) * redTruncR r h3 V = 1 := by
    have := congrArg (redTruncR r h3) hV
    simpa using this
  have hdEV_mul : (1 + redTruncR r h3 u) * derivTruncR r h3 (E * V) = 0 := by
    rw [derivTruncR_mul r h3, hdE]
    calc (1 + redTruncR r h3 u) * (derivTruncR r h3 L * redTruncR r h3 E * redTruncR r h3 V +
            redTruncR r h3 E * derivTruncR r h3 V)
        = ((1 + redTruncR r h3 u) * derivTruncR r h3 L) * redTruncR r h3 E * redTruncR r h3 V +
            redTruncR r h3 E * ((1 + redTruncR r h3 u) * derivTruncR r h3 V) := by ring
      _ = derivTruncR r h3 u * redTruncR r h3 E * redTruncR r h3 V +
            redTruncR r h3 E * ((1 + redTruncR r h3 u) * derivTruncR r h3 V) := by rw [hdL]
      _ = redTruncR r h3 E * (derivTruncR r h3 u * redTruncR r h3 V +
            (1 + redTruncR r h3 u) * derivTruncR r h3 V) := by ring
      _ = 0 := by rw [hd_prod, mul_zero]
  have hdEV : derivTruncR r h3 (E * V) = 0 := by
    calc derivTruncR r h3 (E * V)
        = (redTruncR r h3 V * (1 + redTruncR r h3 u)) * derivTruncR r h3 (E * V) := by
            rw [mul_comm (redTruncR r h3 V), hredV, one_mul]
      _ = redTruncR r h3 V * ((1 + redTruncR r h3 u) * derivTruncR r h3 (E * V)) := by ring
      _ = 0 := by rw [hdEV_mul, mul_zero]
  have hEV1 : E * V = 1 := by
    apply ext_coeffN (r - 1)
    intro d hd
    cases d with
    | zero =>
      have hpos : 0 < r - 1 := by omega
      rw [coeffN_zero_mul (r - 1) hpos, coeffN_one (r - 1) hd]
      simp only [↓reduceIte]
      have hrange : range (r - 1) = range ((r - 2) + 1) := by congr 1; omega
      have hcE : coeffN (r - 1) 0 E = 1 := by
        dsimp only [E, expTrunc, expTruncN]
        rw [hL₀, hrange, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
          one_smul, map_add, coeffN_one (r - 1) hd]
        have hz : ∑ j ∈ range (r - 2), coeffN (r - 1) 0
            (((((j + 1)! : ℕ) : ZMod r)⁻¹) • (piT r k * L₀) ^ (j + 1)) = 0 :=
          sum_eq_zero fun j _ => by
            rw [LinearMap.map_smul_of_tower, mul_pow, coeffN_zero_mul (r - 1) hpos,
              piT, coeffN_piN_pow (r - 1) hd]
            simp
        rw [map_sum, hz, zero_add]
        simp
      have hcV : coeffN (r - 1) 0 V = 1 := by
        dsimp only [V, invTrunc]
        rw [inv_one, one_smul, hrange, sum_range_succ', pow_zero, map_add, coeffN_one (r - 1) hd]
        have hz : ∑ j ∈ range (r - 2), coeffN (r - 1) 0 (((-1 : ZMod r) • u) ^ (j + 1)) = 0 :=
          sum_eq_zero fun j _ => by
            dsimp only [u]
            rw [smul_pow, mul_pow, LinearMap.map_smul_of_tower, coeffN_zero_mul (r - 1) hpos,
              piT, coeffN_piN_pow (r - 1) hd]
            simp
        rw [map_sum, hz, zero_add]
        simp
      rw [hcE, hcV, mul_one]
    | succ d' =>
      have hd' : d' < r - 2 := by omega
      have hc0 := congrArg (coeffN (r - 2) d') hdEV
      rw [map_zero, coeffN_derivTruncR r h3 hd'] at hc0
      have hkc : ((d' + 1 : ℕ) : k) * coeffPi r (d' + 1) (E * V) =
          ((d' + 1 : ℕ) : ZMod r) • coeffN (r - 1) (d' + 1) (E * V) := by
        rw [coeffPi, Algebra.smul_def, map_natCast]
      rw [hkc] at hc0
      have hd1_lt : d' + 1 < r := by omega
      have hd1_ne : ((d' + 1 : ℕ) : ZMod r) ≠ 0 := natCast_ne_zero' (by omega) hd1_lt
      have hkill := congrArg (((d' + 1 : ℕ) : ZMod r)⁻¹ • ·) hc0
      rw [smul_smul, inv_mul_cancel₀ hd1_ne, one_smul, smul_zero] at hkill
      rw [hkill, coeffN_one (r - 1) hd]
      simp
  calc E = E * (V * (1 + u)) := by rw [mul_comm V, hV, mul_one]
    _ = (E * V) * (1 + u) := by ring
    _ = 1 + u := by rw [hEV1, one_mul]

end FormalModelCharP

/-!
### 3. Formal-model reduction `modR` and Lemma 9.8(a,b,c)
-/

section Lemma98

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

theorem cyclotomic_zmod_eq_sub_one_pow :
    cyclotomic r (ZMod r) = (X - 1 : (ZMod r)[X]) ^ (r - 1) := by
  have h1 : cyclotomic r (ZMod r) * (X - 1) = X ^ r - 1 :=
    cyclotomic_prime_mul_X_sub_one (ZMod r) r
  have h2 : (X - 1 : (ZMod r)[X]) ^ (r - 1) * (X - 1) = X ^ r - 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hr.out.one_le, sub_pow_char, one_pow]
  have hne : (X - 1 : (ZMod r)[X]) ≠ 0 := by
    rw [show (X - 1 : (ZMod r)[X]) = X - C 1 by simp]
    exact X_sub_C_ne_zero 1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- The unit series `ψ(π) = (e(π) - 1) / π = ∑_{j < r - 1} π^j / (j + 1)!` in `TruncR r (ZMod r)`. -/
noncomputable def psiTrunc : TruncR r (ZMod r) :=
  ∑ j ∈ range (r - 1), ((((j + 1)! : ℕ) : ZMod r)⁻¹) • (piT r (ZMod r)) ^ j

theorem expTrunc_pi_sub_one (h3 : 3 ≤ r) :
    expTrunc r (piT r (ZMod r)) - 1 = piT r (ZMod r) * psiTrunc r := by
  unfold expTrunc expTruncN psiTrunc piT
  obtain ⟨m, hm⟩ : ∃ m, r - 1 = m + 1 := ⟨r - 2, by omega⟩
  have hrange : range (r - 1) = range (m + 1) := by rw [hm]
  conv_lhs =>
    rw [hrange, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  rw [add_sub_cancel_right]
  have htop : ((((m + 1)! : ℕ) : ZMod r)⁻¹) •
      (piN (r - 1) (ZMod r) * (piN (r - 1) (ZMod r)) ^ m) = 0 := by
    rw [← pow_succ', ← hm, piN_pow, smul_zero]
  conv_rhs => rw [hrange]
  rw [sum_range_succ (fun j => ((((j + 1)! : ℕ) : ZMod r)⁻¹) • (piN (r - 1) (ZMod r)) ^ j) m,
    mul_add, mul_smul_comm, htop, add_zero, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, ← pow_succ']

/-- Lemma 9.8(a): The formal-model reduction `OR r →+* 𝔽_r[π] / (π ^ (r - 1))`, `ζ ↦ e(π)`. -/
noncomputable def modR (h3 : 3 ≤ r) : OR r →+* TruncR r (ZMod r) :=
  AdjoinRoot.lift ((algebraMap (ZMod r) (TruncR r (ZMod r))).comp PadicInt.toZMod)
    (expTrunc r (piT r (ZMod r))) (by
      rw [← eval_map]
      have hmap : (cyclotomic r ℤ_[r]).map
          ((algebraMap (ZMod r) (TruncR r (ZMod r))).comp PadicInt.toZMod) =
          (cyclotomic r (ZMod r)).map (algebraMap (ZMod r) (TruncR r (ZMod r))) := by
        rw [← Polynomial.map_map, map_cyclotomic]
      rw [hmap, cyclotomic_zmod_eq_sub_one_pow, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_one, eval_pow, eval_sub, eval_X, eval_one,
        expTrunc_pi_sub_one r h3, mul_pow, piT, piN_pow, zero_mul])

@[simp] theorem modR_zetaO (h3 : 3 ≤ r) :
    modR r h3 (zetaO r) = expTrunc r (piT r (ZMod r)) :=
  AdjoinRoot.lift_root _

@[simp] theorem modR_of (h3 : 3 ≤ r) (c : ℤ_[r]) :
    modR r h3 (AdjoinRoot.of _ c) = algebraMap (ZMod r) _ (PadicInt.toZMod c) :=
  AdjoinRoot.lift_of _

theorem modR_natCast_r (h3 : 3 ≤ r) : modR r h3 (r : OR r) = 0 := by
  rw [← map_natCast (AdjoinRoot.of (cyclotomic r ℤ_[r])) r, modR_of, map_natCast,
    ZMod.natCast_self, map_zero]

theorem modR_zetaO_pow (h3 : 3 ≤ r) (c : ℕ) :
    modR r h3 (zetaO r ^ c) = expTrunc r ((c : ZMod r) • piT r (ZMod r)) := by
  rw [map_pow, modR_zetaO, expTrunc, piT,
    show piN (r - 1) (ZMod r) = piN (r - 1) (ZMod r) * 1 by rw [mul_one],
    expTruncN_pow r (by omega) (by omega) 1 c]
  simp [expTrunc]

theorem modR_sOR (h3 : 3 ≤ r) (σ : (ZMod r)ˣ) (f : OR r) :
    modR r h3 (sOR r h3 σ f) = scalePiN (r - 1) (σ : ZMod r) (modR r h3 f) := by
  have hext : (modR r h3).comp (sOR r h3 σ) =
      (scalePiN (r - 1) (σ : ZMod r)).toRingHom.comp (modR r h3) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun c => ?_) ?_
    · simp only [RingHom.comp_apply, sOR_of, modR_of, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.commutes]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change modR r h3 (sOR r h3 σ (zetaO r)) = scalePiN (r - 1) (σ : ZMod r) (modR r h3 (zetaO r))
      rw [sOR_zeta, modR_zetaO_pow, modR_zetaO]
      unfold expTrunc expTruncN piT
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [AlgHom.map_smul_of_tower, map_pow, scalePiN_piN, ZMod.natCast_zmod_val]
  exact RingHom.congr_fun hext f

theorem modR_lamO (h3 : 3 ≤ r) :
    modR r h3 (lamO r) = -(piT r (ZMod r) * psiTrunc r) := by
  rw [lamO, map_sub, map_one, modR_zetaO, ← neg_sub, expTrunc_pi_sub_one r h3]

/-- Lemma 9.8(b): `Tr_{K_λ / ℚ_r}(o / 𝔤)` lies in `ℤ_r` and reduces mod `r` to
`g! * [π^g] modR(o)`. -/
theorem trace_div_gaussSum_mod (h3 : 3 ≤ r) (o : OR r) :
    ∃ z : ℤ_[r],
      (z : ℚ_[r]) = Algebra.trace ℚ_[r] (Kl r) (embOR r o * (embOR r (gaussSumOR r))⁻¹) ∧
      PadicInt.toZMod z = (((r - 1) / 2)! : ZMod r) * coeffPi r ((r - 1) / 2) (modR r h3 o) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective o
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨z₁, hz₁, hm₁⟩ := ih₁
    obtain ⟨z₂, hz₂, hm₂⟩ := ih₂
    refine ⟨z₁ + z₂, ?_, ?_⟩
    · rw [map_add, map_add, add_mul, map_add, ← hz₁, ← hz₂]; push_cast; rfl
    · rw [map_add, hm₁, hm₂, map_add, map_add, map_add, mul_add]
  | monomial n c =>
    refine ⟨c * (legendreSym r n : ℤ_[r]), ?_, ?_⟩
    · have hmk : AdjoinRoot.mk (cyclotomic r ℤ_[r]) (monomial n c) =
          AdjoinRoot.of _ c * zetaO r ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, zetaO]
      rw [hmk, map_mul (embOR r), embOR_of, map_pow, embOR_zetaO, mul_assoc, ← Algebra.smul_def,
        LinearMap.map_smul, trace_zetaL_div_gaussSum r h3 n, smul_eq_mul]
      push_cast; rfl
    · have hmk : AdjoinRoot.mk (cyclotomic r ℤ_[r]) (monomial n c) =
          AdjoinRoot.of _ c * zetaO r ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, zetaO]
      have hg_lt : (r - 1) / 2 < r - 1 := by omega
      have hg_div : r / 2 = (r - 1) / 2 := by
        have hodd : Odd r := Fact.out
        obtain ⟨k, hk⟩ := hodd; omega
      have hleg : (legendreSym r n : ZMod r) = (n : ZMod r) ^ ((r - 1) / 2) := by
        have := legendreSym.eq_pow r (n : ℤ)
        rw [hg_div, Int.cast_natCast] at this
        exact this
      rw [map_mul, map_intCast, hleg, hmk, map_mul, modR_of, modR_zetaO_pow r h3 n,
        ← Algebra.smul_def, LinearMap.map_smul]
      set g := (r - 1) / 2
      have hcoeff : coeffPi r g (expTrunc r ((n : ZMod r) • piT r (ZMod r))) =
          ((g ! : ℕ) : ZMod r)⁻¹ * (n : ZMod r) ^ g := by
        unfold expTrunc expTruncN coeffPi piT
        rw [map_sum]
        simp_rw [LinearMap.map_smul, smul_pow, LinearMap.map_smul, coeffN_piN_pow (r - 1) hg_lt,
          smul_eq_mul]
        rw [sum_eq_single g (fun j _ hj => by simp [hj.symm])
          (fun h => absurd (mem_range.2 hg_lt) h)]
        simp
      rw [hcoeff, smul_eq_mul]
      have hg_fac : ((g ! : ℕ) : ZMod r) ≠ 0 := factorial_ne_zero' (by omega)
      calc PadicInt.toZMod c * (n : ZMod r) ^ g
          = (((g ! : ℕ) : ZMod r) * ((g ! : ℕ) : ZMod r)⁻¹) *
              (PadicInt.toZMod c * (n : ZMod r) ^ g) := by rw [mul_inv_cancel₀ hg_fac, one_mul]
        _ = ((g ! : ℕ) : ZMod r) *
              (PadicInt.toZMod c * (((g ! : ℕ) : ZMod r)⁻¹ * (n : ZMod r) ^ g)) := by ring

/-- Lemma 9.8(c): `modR (λ^r / r) = π` in `TruncR r (ZMod r)`. -/
theorem modR_lamPowDivR (h3 : 3 ≤ r) :
    modR r h3 (lamPowDivR r h3) = piT r (ZMod r) := by
  let psiPoly : (ZMod r)[X] :=
    ∑ j ∈ range (r - 1), C ((((j + 1)! : ℕ) : ZMod r)⁻¹) * X ^ j
  have hpsi_mk : AdjoinRoot.mk (X ^ (r - 1) : (ZMod r)[X]) psiPoly = psiTrunc r := by
    unfold psiTrunc piT piN
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def,
      AdjoinRoot.algebraMap_eq]
  have hexp_poly : ∀ c : ZMod r,
      expTruncN r r (piN r (ZMod r) * algebraMap (ZMod r) _ c) =
        1 + AdjoinRoot.mk (X ^ r : (ZMod r)[X]) (C c * X * psiPoly.comp (C c * X)) := by
    intro c
    unfold expTruncN
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hm1 : r - 1 = m := by omega
    conv_lhs => rw [show range r = range (m + 1) by rw [hm], sum_range_succ', pow_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_comm]
    congr 1
    change _ = AdjoinRoot.mk (X ^ r : (ZMod r)[X])
      (C c * X * (∑ j ∈ range (r - 1), C ((((j + 1)! : ℕ) : ZMod r)⁻¹) * X ^ j).comp (C c * X))
    rw [show range (r - 1) = range m by rw [hm1], Polynomial.sum_comp, Finset.mul_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, ← mul_assoc,
      show C c * X * C ((((j + 1)! : ℕ) : ZMod r)⁻¹) * (C c * X) ^ j =
        C ((((j + 1)! : ℕ) : ZMod r)⁻¹) * (C c * X) ^ (j + 1) by rw [pow_succ']; ring,
      map_mul, map_pow, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      Algebra.smul_def, AdjoinRoot.algebraMap_eq, piN, mul_comm (AdjoinRoot.root _)]
  have cancel_X : ∀ P Q : (ZMod r)[X],
      AdjoinRoot.mk (X ^ r : (ZMod r)[X]) (X * P) =
        AdjoinRoot.mk (X ^ r : (ZMod r)[X]) (X * Q) →
      AdjoinRoot.mk (X ^ (r - 1) : (ZMod r)[X]) P =
        AdjoinRoot.mk (X ^ (r - 1) : (ZMod r)[X]) Q := by
    intro P Q h
    rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero] at h ⊢
    rw [← mul_sub] at h
    have hXr : (X ^ r : (ZMod r)[X]) = X * X ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr.out.one_le]
    rw [hXr] at h
    exact (mul_dvd_mul_iff_left (X_ne_zero : (X : (ZMod r)[X]) ≠ 0)).mp h
  have hstep_a : ∀ a : (ZMod r)ˣ,
      (∑ j ∈ range (a : ZMod r).val, expTrunc r (piT r (ZMod r)) ^ j) * psiTrunc r =
        (a : ZMod r) • scalePiN (r - 1) (a : ZMod r) (psiTrunc r) := by
    intro a
    set Er : TruncN r (ZMod r) := expTruncN r r (piN r (ZMod r))
    have hEr1 : Er = expTruncN r r (piN r (ZMod r) * algebraMap (ZMod r) _ 1) := by
      rw [map_one, mul_one]
    have hgeom : (∑ j ∈ range (a : ZMod r).val, Er ^ j) * (1 - Er) = 1 - Er ^ (a : ZMod r).val :=
      geom_sum_mul_neg Er (a : ZMod r).val
    have h1Er : 1 - Er = -AdjoinRoot.mk (X ^ r : (ZMod r)[X]) (X * psiPoly) := by
      rw [hEr1, hexp_poly 1, C_1, one_mul, comp_X]; ring
    have h1Era : 1 - Er ^ (a : ZMod r).val =
        -AdjoinRoot.mk (X ^ r : (ZMod r)[X])
          (X * (C (a : ZMod r) * psiPoly.comp (C (a : ZMod r) * X))) := by
      rw [hEr1, expTruncN_pow r (by omega) le_rfl, Algebra.smul_def, map_one, mul_one,
        ZMod.natCast_zmod_val, hexp_poly (a : ZMod r)]
      rw [show C (a : ZMod r) * X * psiPoly.comp (C (a : ZMod r) * X) =
        X * (C (a : ZMod r) * psiPoly.comp (C (a : ZMod r) * X)) by ring]; ring
    rw [h1Er, h1Era, mul_neg] at hgeom
    have hgeom' := neg_inj.mp hgeom
    let Epoly : (ZMod r)[X] := ∑ i ∈ range r, C (((i ! : ℕ) : ZMod r)⁻¹) * X ^ i
    have hEr_mk : AdjoinRoot.mk (X ^ r : (ZMod r)[X]) Epoly = Er := by
      dsimp only [Er, expTruncN, Epoly, piN]
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def,
        AdjoinRoot.algebraMap_eq]
    have hRed_Epoly : AdjoinRoot.mk (X ^ (r - 1) : (ZMod r)[X]) Epoly =
        expTrunc r (piT r (ZMod r)) := by
      obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      have hm1 : r - 1 = m := by omega
      dsimp only [Epoly]
      rw [show range r = range (m + 1) by rw [hm], sum_range_succ, map_add, map_mul,
        show (X ^ m : (ZMod r)[X]) = X ^ (r - 1) by rw [hm1],
        AdjoinRoot.mk_self, mul_zero, add_zero, map_sum]
      unfold expTrunc expTruncN piT piN
      rw [show range (r - 1) = range m by rw [hm1]]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def,
        AdjoinRoot.algebraMap_eq]
    rw [← hEr_mk] at hgeom'
    simp_rw [← map_pow] at hgeom'
    rw [← map_sum] at hgeom'
    have hmul_eq : AdjoinRoot.mk (X ^ r : (ZMod r)[X])
        (X * ((∑ j ∈ range (a : ZMod r).val, Epoly ^ j) * psiPoly)) =
        AdjoinRoot.mk (X ^ r : (ZMod r)[X])
          (X * (C (a : ZMod r) * psiPoly.comp (C (a : ZMod r) * X))) := by
      rw [show X * ((∑ j ∈ range (a : ZMod r).val, Epoly ^ j) * psiPoly) =
        (∑ j ∈ range (a : ZMod r).val, Epoly ^ j) * (X * psiPoly) by ring, map_mul]
      exact hgeom'
    have hred := cancel_X _ _ hmul_eq
    rw [map_mul, map_sum, hpsi_mk] at hred
    simp only [map_pow, hRed_Epoly] at hred
    rw [hred, map_mul, AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    congr 1
    rw [← hpsi_mk]
    change AdjoinRoot.mk (X ^ (r - 1) : (ZMod r)[X])
        ((∑ j ∈ range (r - 1), C ((((j + 1)! : ℕ) : ZMod r)⁻¹) * X ^ j).comp (C (a : ZMod r) * X)) =
      scalePiN (r - 1) (a : ZMod r)
        (AdjoinRoot.mk (X ^ (r - 1) : (ZMod r)[X])
          (∑ j ∈ range (r - 1), C ((((j + 1)! : ℕ) : ZMod r)⁻¹) * X ^ j))
    rw [Polynomial.sum_comp, map_sum, map_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, map_mul, map_pow, map_mul, AdjoinRoot.mk_C,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      ← piN, map_mul, map_pow, scalePiN_piN, ← AdjoinRoot.algebraMap_eq, AlgHom.commutes,
      Algebra.smul_def]
  have hratio : ∀ a : (ZMod r)ˣ,
      (ratioUnit r h3 (zetaO r ^ (a : ZMod r).val) : OR r) =
        ∑ j ∈ range (a : ZMod r).val, zetaO r ^ j := by
    intro a
    have hspec := ratioUnit_spec r h3 (pow_val_prim r h3 a)
    have hgeom := one_sub_pow_eq r (zetaO r) (a : ZMod r).val
    exact mul_right_cancel₀ (lamO_ne_zero r h3) (hspec.symm.trans hgeom)
  have hvO_eq : (vO r h3 : OR r) =
      ∏ a : (ZMod r)ˣ, ∑ j ∈ range (a : ZMod r).val, zetaO r ^ j := by
    unfold vO
    rw [Units.coe_prod]
    symm
    refine Finset.prod_bij (fun a _ => zetaO r ^ (a : ZMod r).val)
      (fun a _ => (mem_primitiveRoots hr.out.pos).2 (pow_val_prim r h3 a))
      (fun a₁ _ a₂ _ h => by
        have hinj := (zetaO_prim r h3).pow_inj (ZMod.val_lt (a₁ : ZMod r))
          (ZMod.val_lt (a₂ : ZMod r)) h
        exact Units.ext (by rw [← ZMod.natCast_zmod_val (a₁ : ZMod r),
          ← ZMod.natCast_zmod_val (a₂ : ZMod r), hinj]))
      (fun μ hμ => by
        have hprim := (mem_primitiveRoots hr.out.pos).1 hμ
        obtain ⟨k, hk_lt, rfl⟩ := (zetaO_prim r h3).eq_pow_of_pow_eq_one hprim.pow_eq_one
        have hk0 : k ≠ 0 := by
          rintro rfl; rw [pow_zero] at hprim; exact hprim.ne_one hr.out.one_lt rfl
        have hku : (k : ZMod r) ≠ 0 := natCast_ne_zero_of_lt' (by omega) hk_lt
        refine ⟨Units.mk0 (k : ZMod r) hku, mem_univ _, ?_⟩
        show zetaO r ^ (k : ZMod r).val = zetaO r ^ k
        rw [ZMod.val_natCast_of_lt hk_lt])
      (fun a _ => (hratio a).symm)
  have hprod_eq : modR r h3 (vO r h3) * psiTrunc r ^ (r - 1) =
      (∏ a : (ZMod r)ˣ, algebraMap (ZMod r) (TruncR r (ZMod r)) (a : ZMod r)) *
        ∏ a : (ZMod r)ˣ, scalePiN (r - 1) (a : ZMod r) (psiTrunc r) := by
    have hcard : Fintype.card (ZMod r)ˣ = r - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
    have hpow_psi : psiTrunc r ^ (r - 1) = ∏ _a : (ZMod r)ˣ, psiTrunc r := by
      rw [Finset.prod_const, card_univ, hcard]
    rw [hvO_eq, map_prod, hpow_psi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sum]
    simp_rw [map_pow, modR_zetaO]
    rw [hstep_a a, Algebra.smul_def]
  have hwilson : ∏ a : (ZMod r)ˣ, algebraMap (ZMod r) (TruncR r (ZMod r)) (a : ZMod r) = -1 := by
    rw [← map_prod]
    have hw := congrArg (fun u : (ZMod r)ˣ => (u : ZMod r))
      (FiniteField.prod_univ_units_id_eq_neg_one (K := ZMod r))
    rw [Units.coe_prod, Units.val_neg, Units.val_one] at hw
    rw [hw, map_neg, map_one]
  have hprod_psi : ∏ a : (ZMod r)ˣ, scalePiN (r - 1) (a : ZMod r) (psiTrunc r) = 1 := by
    set P := ∏ a : (ZMod r)ˣ, scalePiN (r - 1) (a : ZMod r) (psiTrunc r)
    obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_monoid_generator (α := (ZMod r)ˣ)
    have hinv_g₀ : scalePiN (r - 1) (g₀ : ZMod r) P = P := by
      dsimp only [P]
      rw [map_prod]
      have hcomp : ∀ a : (ZMod r)ˣ,
          scalePiN (r - 1) (g₀ : ZMod r) (scalePiN (r - 1) (a : ZMod r) (psiTrunc r)) =
            scalePiN (r - 1) ((g₀ * a : (ZMod r)ˣ) : ZMod r) (psiTrunc r) := by
        intro a
        have hext : (scalePiN (r - 1) (g₀ : ZMod r)).comp (scalePiN (r - 1) (a : ZMod r)) =
            scalePiN (r - 1) ((g₀ * a : (ZMod r)ˣ) : ZMod r) := by
          apply AdjoinRoot.algHom_ext
          change scalePiN (r - 1) (g₀ : ZMod r) (scalePiN (r - 1) (a : ZMod r) (piN (r - 1) (ZMod r))) =
            scalePiN (r - 1) ((g₀ * a : (ZMod r)ˣ) : ZMod r) (piN (r - 1) (ZMod r))
          simp only [scalePiN_piN, AlgHom.map_smul_of_tower, Units.val_mul, mul_smul]
          exact smul_comm _ _ _
        exact AlgHom.congr_fun hext _
      simp_rw [hcomp]
      exact Equiv.prod_comp (Equiv.mulLeft g₀)
        (fun a : (ZMod r)ˣ => scalePiN (r - 1) (a : ZMod r) (psiTrunc r))
    apply ext_coeffN (r - 1)
    intro d hd
    cases d with
    | zero =>
      have hpos : 0 < r - 1 := by omega
      rw [coeffN_one (r - 1) hd]
      simp only [↓reduceIte]
      have hpsi0 : coeffN (r - 1) 0 (psiTrunc r) = 1 := by
        unfold psiTrunc piT
        rw [map_sum]
        simp_rw [LinearMap.map_smul, coeffN_piN_pow (r - 1) hpos, smul_eq_mul]
        rw [sum_eq_single 0 (fun j _ hj => by simp [hj.symm])
          (fun h => absurd (mem_range.2 hpos) h)]
        simp
      dsimp only [P]
      rw [coeffN_zero_prod (r - 1) hpos]
      refine Finset.prod_eq_one fun a _ => ?_
      rw [coeffN_scalePiN (r - 1) hpos, pow_zero, one_mul, hpsi0]
    | succ d' =>
      rw [coeffN_one (r - 1) hd]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hc := congrArg (coeffN (r - 1) (d' + 1)) hinv_g₀
      rw [coeffN_scalePiN (r - 1) hd] at hc
      have hsub : ((g₀ : ZMod r) ^ (d' + 1) - 1) * coeffN (r - 1) (d' + 1) P = 0 := by
        linear_combination hc
      have hne : (g₀ : ZMod r) ^ (d' + 1) - 1 ≠ 0 := by
        intro h0
        have hp1 : (g₀ : ZMod r) ^ (d' + 1) = 1 := sub_eq_zero.mp h0
        have hu1 : g₀ ^ (d' + 1) = 1 := Units.ext (by simpa using hp1)
        have hcard : Nat.card (ZMod r)ˣ = r - 1 := by
          rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
        have hord : orderOf g₀ = Nat.card (ZMod r)ˣ :=
          orderOf_eq_card_of_forall_mem_zpowers fun y => by
            obtain ⟨n, rfl⟩ := hg₀ y; exact ⟨n, zpow_natCast g₀ n⟩
        have hdvd : r - 1 ∣ d' + 1 := by
          rw [← hcard, ← hord]; exact orderOf_dvd_of_pow_eq_one hu1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (mul_eq_zero.mp hsub).resolve_left hne
  have hpsi_pow_r : psiTrunc r ^ r = 1 := by
    obtain ⟨t, ht⟩ : ∃ t, psiTrunc r = 1 + piT r (ZMod r) * t := by
      unfold psiTrunc piT
      obtain ⟨m, hm⟩ : ∃ m, r - 1 = m + 1 := ⟨r - 2, by omega⟩
      rw [show range (r - 1) = range (m + 1) by rw [hm], sum_range_succ', pow_zero, zero_add,
        Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
      refine ⟨∑ j ∈ range m, ((((j + 1 + 1)! : ℕ) : ZMod r)⁻¹) • (piN (r - 1) (ZMod r)) ^ j, ?_⟩
      rw [add_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, ← pow_succ']
    rw [ht, add_comm, add_pow]
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [show range (r + 1) = range (m + 1 + 1) by rw [hm], sum_range_succ', pow_zero,
      one_mul, Nat.choose_zero_right, Nat.cast_one, sum_range_succ]
    have hpi_r : piT r (ZMod r) ^ r = 0 := by
      calc piT r (ZMod r) ^ r
          = piT r (ZMod r) ^ (r - 1) * piT r (ZMod r) := by
              rw [← pow_succ, Nat.sub_add_cancel hr.out.one_le]
        _ = 0 := by rw [piT, piN_pow, zero_mul]
    have htop : (piT r (ZMod r) * t) ^ (m + 1) * 1 ^ (r - (m + 1)) *
        ((r.choose (m + 1) : ℕ) : TruncR r (ZMod r)) = 0 := by
      rw [← hm, mul_pow, hpi_r, zero_mul, zero_mul, zero_mul]
    rw [htop, add_zero]
    have hmid : ∑ k ∈ range m, (piT r (ZMod r) * t) ^ (k + 1) * 1 ^ (r - (k + 1)) *
        ((r.choose (k + 1) : ℕ) : TruncR r (ZMod r)) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hk_lt : k + 1 < r := by have := mem_range.1 hk; omega
      have hch : (r.choose (k + 1) : ZMod r) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact hr.out.dvd_choose_self (by omega) hk_lt
      rw [← map_natCast (algebraMap (ZMod r) (TruncR r (ZMod r))) (r.choose (k + 1)),
        hch, map_zero, mul_zero]
    rw [hmid, zero_add]
    simp
  have hvO_mod : modR r h3 (vO r h3) = -psiTrunc r := by
    rw [hwilson, hprod_psi, mul_one] at hprod_eq
    calc modR r h3 (vO r h3)
        = modR r h3 (vO r h3) * (psiTrunc r ^ (r - 1) * psiTrunc r) := by
            rw [← pow_succ, Nat.sub_add_cancel hr.out.one_le, hpsi_pow_r, mul_one]
      _ = (modR r h3 (vO r h3) * psiTrunc r ^ (r - 1)) * psiTrunc r := by ring
      _ = -psiTrunc r := by rw [hprod_eq, neg_one_mul]
  have hvO_inv : (-psiTrunc r) * modR r h3 (↑(vO r h3)⁻¹ : OR r) = 1 := by
    rw [← hvO_mod, ← map_mul, Units.mul_inv, map_one]
  unfold lamPowDivR
  rw [map_mul, modR_lamO r h3]
  calc modR r h3 (↑(vO r h3)⁻¹ : OR r) * -(piT r (ZMod r) * psiTrunc r)
      = ((-psiTrunc r) * modR r h3 (↑(vO r h3)⁻¹ : OR r)) * piT r (ZMod r) := by ring
    _ = piT r (ZMod r) := by rw [hvO_inv, one_mul]

end Lemma98

/-! ### 4. Quadratic extensions `UAbar` and `OL`, `modRL`, and `r`-adic inverse square roots -/

section QuadAndInvSqrt

section QuadGen

variable {R : Type*} [CommRing R] (c : R)

theorem quadMonic : (X ^ 2 - C c : R[X]).Monic :=
  monic_X_pow_sub_C c (by norm_num)

/-- First coordinate (`1`-coefficient) of `R[s] / (s^2 - c)`. -/
noncomputable def quadRe : AdjoinRoot (X ^ 2 - C c : R[X]) →ₗ[R] R :=
  (lcoeff R 0).comp (AdjoinRoot.modByMonicHom (quadMonic c))

/-- Second coordinate (`s`-coefficient) of `R[s] / (s^2 - c)`. -/
noncomputable def quadIm : AdjoinRoot (X ^ 2 - C c : R[X]) →ₗ[R] R :=
  (lcoeff R 1).comp (AdjoinRoot.modByMonicHom (quadMonic c))

theorem quad_mk_modByMonic (z : AdjoinRoot (X ^ 2 - C c : R[X])) :
    AdjoinRoot.mk (X ^ 2 - C c : R[X]) (AdjoinRoot.modByMonicHom (quadMonic c) z) = z := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [AdjoinRoot.modByMonicHom_mk]
  conv_rhs => rw [← modByMonic_add_div P (X ^ 2 - C c : R[X])]
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

theorem quad_decomp (z : AdjoinRoot (X ^ 2 - C c : R[X])) :
    z = AdjoinRoot.of _ (quadRe c z) + AdjoinRoot.of _ (quadIm c z) * AdjoinRoot.root _ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have h10 : (1 : AdjoinRoot (X ^ 2 - C c : R[X])) = 0 := by
      rw [← map_one (AdjoinRoot.of _), Subsingleton.elim (1 : R) 0, map_zero]
    calc z = z * 1 := (mul_one z).symm
      _ = (AdjoinRoot.of _ (quadRe c z) + AdjoinRoot.of _ (quadIm c z) * AdjoinRoot.root _) * 1 := by
            rw [h10, mul_zero, mul_zero]
      _ = _ := mul_one _
  · conv_lhs => rw [← quad_mk_modByMonic c z]
    set Q := AdjoinRoot.modByMonicHom (quadMonic c) z
    have hQ_eq : Q = C (Q.coeff 0) + C (Q.coeff 1) * X := by
      ext i
      cases i with
      | zero => simp
      | succ i' =>
        cases i' with
        | zero => simp
        | succ j =>
          have hrhs : (C (Q.coeff 0) + C (Q.coeff 1) * X).coeff (j + 2) = 0 := by
            rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]
            simp
          rw [hrhs]
          by_cases hQ0 : Q = 0
          · simp [hQ0]
          · obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
            have hQdef : Q = P %ₘ (X ^ 2 - C c : R[X]) := AdjoinRoot.modByMonicHom_mk _ P
            have hlt := degree_modByMonic_lt P (quadMonic c)
            rw [← hQdef, degree_eq_natDegree hQ0, degree_eq_natDegree (quadMonic c).ne_zero,
              natDegree_X_pow_sub_C] at hlt
            have hlt' : Q.natDegree < 2 := WithBot.coe_lt_coe.mp hlt
            exact coeff_eq_zero_of_natDegree_lt (by omega)
    conv_lhs => rw [hQ_eq]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl

private theorem quad_modByMonic_C [Nontrivial R] (x : R) :
    (C x : R[X]) %ₘ (X ^ 2 - C c) = C x := by
  rw [modByMonic_eq_self_iff (quadMonic c), degree_eq_natDegree (quadMonic c).ne_zero,
    natDegree_X_pow_sub_C]
  exact lt_of_le_of_lt degree_C_le (by decide)

private theorem quad_modByMonic_X [Nontrivial R] :
    (X : R[X]) %ₘ (X ^ 2 - C c) = X := by
  rw [modByMonic_eq_self_iff (quadMonic c), degree_eq_natDegree (quadMonic c).ne_zero,
    natDegree_X_pow_sub_C, degree_X]
  decide

@[simp] theorem quadRe_of (x : R) : quadRe c (AdjoinRoot.of _ x) = x := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · show ((AdjoinRoot.modByMonicHom (quadMonic c)) (AdjoinRoot.mk _ (C x))).coeff 0 = x
    rw [AdjoinRoot.modByMonicHom_mk, quad_modByMonic_C, coeff_C_zero]

@[simp] theorem quadIm_of (x : R) : quadIm c (AdjoinRoot.of _ x) = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · show ((AdjoinRoot.modByMonicHom (quadMonic c)) (AdjoinRoot.mk _ (C x))).coeff 1 = 0
    rw [AdjoinRoot.modByMonicHom_mk, quad_modByMonic_C, coeff_C]
    simp

@[simp] theorem quadRe_root : quadRe c (AdjoinRoot.root _) = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · show ((AdjoinRoot.modByMonicHom (quadMonic c)) (AdjoinRoot.mk _ X)).coeff 0 = 0
    rw [AdjoinRoot.modByMonicHom_mk, quad_modByMonic_X, coeff_X_zero]

@[simp] theorem quadIm_root : quadIm c (AdjoinRoot.root _) = 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · show ((AdjoinRoot.modByMonicHom (quadMonic c)) (AdjoinRoot.mk _ X)).coeff 1 = 1
    rw [AdjoinRoot.modByMonicHom_mk, quad_modByMonic_X, coeff_X_one]

theorem quad_root_sq :
    (AdjoinRoot.root (X ^ 2 - C c : R[X])) ^ 2 = AdjoinRoot.of _ c := by
  have h : AdjoinRoot.mk (X ^ 2 - C c : R[X]) (X ^ 2 - C c) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

end QuadGen

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

theorem isUnit_padic_of_toZMod_ne {z : ℤ_[r]} (hz : PadicInt.toZMod z ≠ 0) : IsUnit z :=
  (padic_isUnit_iff_toZMod z).mpr hz

/-- Multiplicative inverse in `ℤ_r` of an element with nonzero reduction mod `r`. -/
noncomputable def padicInv (z : ℤ_[r]) (hz : PadicInt.toZMod z ≠ 0) : ℤ_[r] :=
  ↑(isUnit_padic_of_toZMod_ne r hz).unit⁻¹

theorem mul_padicInv (z : ℤ_[r]) (hz : PadicInt.toZMod z ≠ 0) :
    z * padicInv r z hz = 1 :=
  IsUnit.mul_val_inv (isUnit_padic_of_toZMod_ne r hz)

theorem padicInv_mul (z : ℤ_[r]) (hz : PadicInt.toZMod z ≠ 0) :
    padicInv r z hz * z = 1 := by
  rw [mul_comm, mul_padicInv]

theorem toZMod_padicInv (z : ℤ_[r]) (hz : PadicInt.toZMod z ≠ 0) :
    PadicInt.toZMod (padicInv r z hz) = (PadicInt.toZMod z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, mul_padicInv, map_one]

theorem two_toZMod_ne_zero : PadicInt.toZMod (2 : ℤ_[r]) ≠ 0 := by
  rw [map_ofNat]
  exact two_ne_zero' (by obtain ⟨k, hk⟩ := (Fact.out : Odd r); omega)

/-- `2⁻¹` in `ℤ_r` for odd `r`. -/
noncomputable def invTwoPadic : ℤ_[r] :=
  padicInv r 2 (two_toZMod_ne_zero r)

theorem two_mul_invTwoPadic : (2 : ℤ_[r]) * invTwoPadic r = 1 :=
  mul_padicInv r 2 (two_toZMod_ne_zero r)

theorem toZMod_invTwoPadic : PadicInt.toZMod (invTwoPadic r) = (2 : ZMod r)⁻¹ := by
  rw [invTwoPadic, toZMod_padicInv, map_ofNat]

/-- `(1/2)_k = ∏_{i=1}^k (i - 1/2)` in `ℤ_r`. -/
noncomputable def pochHalfPadic (k : ℕ) : ℤ_[r] :=
  ∏ i ∈ Icc 1 k, ((i : ℤ_[r]) - invTwoPadic r)

theorem toZMod_pochHalfPadic (k : ℕ) :
    PadicInt.toZMod (pochHalfPadic r k) = pochHalf r k := by
  unfold pochHalfPadic pochHalf
  rw [map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_sub, map_natCast, toZMod_invTwoPadic]

/-- The generator `s̄ = √A` of `UAbar r A = 𝔽_r[X] / (X^2 - A)`. -/
noncomputable def sBar (A : ℤ) : UAbar r A :=
  AdjoinRoot.root (X ^ 2 - C (A : ZMod r))

/-- `1`-coefficient on `UAbar r A`. -/
noncomputable def UAbar.re (A : ℤ) : UAbar r A →ₗ[ZMod r] ZMod r :=
  quadRe (A : ZMod r)

/-- `s̄`-coefficient on `UAbar r A` (the linear form `T` of `TubeDatum` when `δ = +1`). -/
noncomputable def UAbar.im (A : ℤ) : UAbar r A →ₗ[ZMod r] ZMod r :=
  quadIm (A : ZMod r)

/-- Conjugation `s̄ ↦ -s̄` on `UAbar r A`. -/
noncomputable def conjUAbar (A : ℤ) : UAbar r A →ₐ[ZMod r] UAbar r A :=
  AdjoinRoot.liftAlgHom (X ^ 2 - C (A : ZMod r)) (Algebra.ofId (ZMod r) (UAbar r A))
    (-sBar r A) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, sBar, quad_root_sq]
      exact sub_self _)

theorem conjUAbar_of (A : ℤ) (x : ZMod r) :
    conjUAbar r A (AdjoinRoot.of _ x) = AdjoinRoot.of _ x := by
  rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes]

theorem conjUAbar_root (A : ℤ) :
    conjUAbar r A (AdjoinRoot.root _) = -AdjoinRoot.root _ := by
  simp [conjUAbar, sBar]

theorem UAbar_im_conj (A : ℤ) (z : UAbar r A) :
    UAbar.im r A (conjUAbar r A z) = -UAbar.im r A z := by
  conv_lhs => rw [quad_decomp (A : ZMod r) z]
  rw [map_add, map_mul, conjUAbar_of, conjUAbar_of, conjUAbar_root, mul_neg,
    ← sub_eq_add_neg, map_sub, UAbar.im, quadIm_of, zero_sub]
  congr 1
  rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, LinearMap.map_smul, quadIm_root,
    smul_eq_mul, mul_one]

theorem UAbar_pow_r (A : ℤ) (hA : legendreSym r A = -1) (z : UAbar r A) :
    z ^ r = conjUAbar r A z := by
  conv_lhs => rw [quad_decomp (A : ZMod r) z]
  conv_rhs => rw [quad_decomp (A : ZMod r) z]
  set c₀ := quadRe (A : ZMod r) z
  set c₁ := quadIm (A : ZMod r) z
  set s := AdjoinRoot.root (X ^ 2 - C (A : ZMod r))
  have hadd_r : (AdjoinRoot.of _ c₀ + AdjoinRoot.of _ c₁ * s) ^ r =
      (AdjoinRoot.of _ c₀) ^ r + (AdjoinRoot.of _ c₁ * s) ^ r := by
    rw [add_pow]
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := hr.out.one_le; omega⟩
    rw [show range (r + 1) = range (m + 1 + 1) by rw [hm], sum_range_succ', pow_zero, one_mul,
      Nat.choose_zero_right, Nat.cast_one, sum_range_succ, ← hm, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one]
    have hmid : ∑ k ∈ range m, (AdjoinRoot.of _ c₀) ^ (k + 1) *
        (AdjoinRoot.of _ c₁ * s) ^ (r - (k + 1)) * ((r.choose (k + 1) : ℕ) : UAbar r A) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hk_lt : k + 1 < r := by have := mem_range.1 hk; omega
      have hch : (r.choose (k + 1) : ZMod r) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact hr.out.dvd_choose_self (by omega) hk_lt
      rw [← map_natCast (algebraMap (ZMod r) (UAbar r A)) (r.choose (k + 1)), hch, map_zero,
        mul_zero]
    rw [hmid, zero_add]
    simp
  have hs_pow : s ^ r = -s := by
    obtain ⟨g, hg⟩ : ∃ g, r = 2 * g + 1 := (Fact.out : Odd r)
    have hg_div : r / 2 = g := by omega
    have hleg := legendreSym.eq_pow r A
    rw [hA, Int.cast_neg, Int.cast_one, hg_div] at hleg
    calc s ^ r = s ^ (2 * g + 1) := by congr 1
      _ = (s ^ 2) ^ g * s := by rw [pow_add, pow_mul, pow_one]
      _ = (AdjoinRoot.of _ ((A : ZMod r) ^ g)) * s := by rw [quad_root_sq, map_pow]
      _ = (AdjoinRoot.of _ (-1 : ZMod r)) * s := by rw [← hleg]
      _ = -s := by rw [map_neg, map_one, neg_one_mul]
  rw [hadd_r, ← map_pow, ZMod.pow_card, mul_pow, ← map_pow, ZMod.pow_card, hs_pow,
    map_add, map_mul, conjUAbar_of, conjUAbar_of]
  have hroot : conjUAbar r A s = -s := conjUAbar_root r A
  rw [hroot]

theorem UAbar_im_pow_eq (A : ℤ) (hA : legendreSym r A = -1) (e₁ : UAbar r A) (d : ℕ) :
    UAbar.im r A (e₁ ^ d) = -(1 : ZMod r) * UAbar.im r A ((e₁ ^ r) ^ d) := by
  rw [UAbar_pow_r r A hA, ← map_pow, UAbar_im_conj]
  ring

/-- The unramified quadratic ring `OL r A = OR r[s] / (s^2 - A)` (§9). -/
abbrev OL (A : ℤ) : Type :=
  AdjoinRoot (X ^ 2 - C (A : OR r) : (OR r)[X])

/-- The generator `s = √A` of `OL r A`. -/
noncomputable def OL.s (A : ℤ) : OL r A :=
  AdjoinRoot.root (X ^ 2 - C (A : OR r) : (OR r)[X])

/-- `1`-coefficient `OL r A →ₗ[OR r] OR r`. -/
noncomputable def OL.re (A : ℤ) : OL r A →ₗ[OR r] OR r :=
  quadRe (A : OR r)

/-- `s`-coefficient `OL r A →ₗ[OR r] OR r`. -/
noncomputable def OL.im (A : ℤ) : OL r A →ₗ[OR r] OR r :=
  quadIm (A : OR r)

/-- Inclusion `TruncR r (ZMod r) →+* TruncR r (UAbar r A)` induced by `𝔽_r → UAbar r A`. -/
noncomputable def incTruncR (A : ℤ) : TruncR r (ZMod r) →+* TruncR r (UAbar r A) :=
  AdjoinRoot.map (algebraMap (ZMod r) (UAbar r A)) (X ^ (r - 1)) (X ^ (r - 1)) (by simp)

@[simp] theorem incTruncR_piT (A : ℤ) :
    incTruncR r A (piT r (ZMod r)) = piT r (UAbar r A) := by
  simp [incTruncR, piT, piN]

@[simp] theorem incTruncR_of (A : ℤ) (c : ZMod r) :
    incTruncR r A (algebraMap (ZMod r) (TruncR r (ZMod r)) c) =
      algebraMap (ZMod r) (TruncR r (UAbar r A)) c := by
  conv_lhs => arg 2; rw [AdjoinRoot.algebraMap_eq]
  unfold incTruncR
  rw [AdjoinRoot.map_of]
  rfl

theorem coeffPi_incTruncR (A : ℤ) {d : ℕ} (hd : d < r - 1) (f : TruncR r (ZMod r)) :
    coeffPi r d (incTruncR r A f) = algebraMap (ZMod r) (UAbar r A) (coeffPi r d f) := by
  conv_lhs => rw [← sum_coeffN_piN_pow (r - 1) f]
  rw [map_sum, map_sum]
  have hterm : ∀ i ∈ range (r - 1),
      coeffPi r d (incTruncR r A (coeffN (r - 1) i f • piN (r - 1) (ZMod r) ^ i)) =
        if d = i then algebraMap (ZMod r) (UAbar r A) (coeffN (r - 1) i f) else 0 := by
    intro i _
    rw [Algebra.smul_def, map_mul, incTruncR_of, map_pow, ← piT, incTruncR_piT, piT,
      ← Algebra.smul_def, LinearMap.map_smul_of_tower, coeffPi, coeffN_piN_pow (r - 1) hd,
      Algebra.smul_def]
    split_ifs <;> simp
  rw [sum_congr rfl hterm, sum_eq_single d (fun j _ hj => by simp [hj.symm])
    (fun h => absurd (mem_range.2 hd) h)]
  simp [coeffPi]

/-- Formal-model reduction `OL r A →+* (UAbar r A)[π] / (π ^ (r - 1))` (Lemma 9.8(a)). -/
noncomputable def modRL (h3 : 3 ≤ r) (A : ℤ) : OL r A →+* TruncR r (UAbar r A) :=
  AdjoinRoot.lift ((incTruncR r A).comp (modR r h3))
    (algebraMap (UAbar r A) (TruncR r (UAbar r A)) (sBar r A)) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, ← map_pow, sBar, quad_root_sq]
      simp only [map_intCast, sub_self])

@[simp] theorem modRL_ofOR (h3 : 3 ≤ r) (A : ℤ) (x : OR r) :
    modRL r h3 A (AdjoinRoot.of _ x) = incTruncR r A (modR r h3 x) :=
  AdjoinRoot.lift_of _

@[simp] theorem modRL_s (h3 : 3 ≤ r) (A : ℤ) :
    modRL r h3 A (OL.s r A) = algebraMap (UAbar r A) (TruncR r (UAbar r A)) (sBar r A) :=
  AdjoinRoot.lift_root _

theorem UAbar_im_coeffPi_modRL (h3 : 3 ≤ r) (A : ℤ) {d : ℕ} (hd : d < r - 1) (z : OL r A) :
    UAbar.im r A (coeffPi r d (modRL r h3 A z)) = coeffPi r d (modR r h3 (OL.im r A z)) := by
  conv_lhs => rw [quad_decomp (A : OR r) z]
  change UAbar.im r A (coeffPi r d (modRL r h3 A
      (AdjoinRoot.of _ (quadRe (A : OR r) z) +
        AdjoinRoot.of _ (quadIm (A : OR r) z) * OL.s r A))) = _
  rw [map_add, map_mul, modRL_ofOR, modRL_ofOR, modRL_s, map_add, map_add,
    coeffPi_incTruncR r A hd]
  have h1 : UAbar.im r A (algebraMap (ZMod r) (UAbar r A) (coeffPi r d (modR r h3 (quadRe _ z)))) =
      0 := by
    rw [AdjoinRoot.algebraMap_eq, UAbar.im, quadIm_of]
  rw [h1, zero_add]
  have hmul_s : coeffPi r d (incTruncR r A (modR r h3 (quadIm (A : OR r) z)) *
      algebraMap (UAbar r A) (TruncR r (UAbar r A)) (sBar r A)) =
      coeffPi r d (incTruncR r A (modR r h3 (quadIm (A : OR r) z))) * sBar r A := by
    rw [mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]
  rw [hmul_s, coeffPi_incTruncR r A hd, ← Algebra.smul_def, LinearMap.map_smul,
    UAbar.im, sBar, quadIm_root, smul_eq_mul, mul_one]
  rfl

/-- `r`-adic completeness of `OR r`. -/
theorem or_lim (u : ℕ → OR r) (hu : ∀ n, (r : OR r) ^ n ∣ u (n + 1) - u n) :
    ∃ L : OR r, ∀ n, (r : OR r) ^ n ∣ u n - L :=
  InvPow.basis_lim (AdjoinRoot.powerBasis' (cyclotomic.monic r ℤ_[r])).basis u hu

/-- `r`-adic Hausdorffness of `OR r`. -/
theorem or_haus (x : OR r) (hx : ∀ n, (r : OR r) ^ n ∣ x) : x = 0 :=
  InvPow.basis_haus (AdjoinRoot.powerBasis' (cyclotomic.monic r ℤ_[r])).basis x hx

/-- `r`-adic completeness of `OL r A`. -/
theorem ol_lim (A : ℤ) (u : ℕ → OL r A) (hu : ∀ n, (r : OL r A) ^ n ∣ u (n + 1) - u n) :
    ∃ L : OL r A, ∀ n, (r : OL r A) ^ n ∣ u n - L := by
  have hre : ∀ n, (r : OR r) ^ n ∣ OL.re r A (u (n + 1)) - OL.re r A (u n) := by
    intro n
    obtain ⟨c, hc⟩ := hu n
    have hsm : (r : OL r A) ^ n * c = ((r : OR r) ^ n) • c := by
      rw [Algebra.smul_def, map_pow, map_natCast]
    rw [← LinearMap.map_sub, hc, hsm, LinearMap.map_smul, smul_eq_mul]
    exact dvd_mul_right _ _
  have him : ∀ n, (r : OR r) ^ n ∣ OL.im r A (u (n + 1)) - OL.im r A (u n) := by
    intro n
    obtain ⟨c, hc⟩ := hu n
    have hsm : (r : OL r A) ^ n * c = ((r : OR r) ^ n) • c := by
      rw [Algebra.smul_def, map_pow, map_natCast]
    rw [← LinearMap.map_sub, hc, hsm, LinearMap.map_smul, smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨L₀, hL₀⟩ := or_lim r _ hre
  obtain ⟨L₁, hL₁⟩ := or_lim r _ him
  refine ⟨AdjoinRoot.of _ L₀ + AdjoinRoot.of _ L₁ * OL.s r A, fun n => ?_⟩
  obtain ⟨d₀, hd₀⟩ := hL₀ n
  obtain ⟨d₁, hd₁⟩ := hL₁ n
  refine ⟨AdjoinRoot.of _ d₀ + AdjoinRoot.of _ d₁ * OL.s r A, ?_⟩
  conv_lhs => rw [quad_decomp (A : OR r) (u n)]
  have heq0 : AdjoinRoot.of _ (quadRe (A : OR r) (u n)) - AdjoinRoot.of _ L₀ =
      (r : OL r A) ^ n * AdjoinRoot.of _ d₀ := by
    rw [← map_sub, show quadRe (A : OR r) (u n) = OL.re r A (u n) from rfl, hd₀, map_mul,
      map_pow, map_natCast]
  have heq1 : AdjoinRoot.of _ (quadIm (A : OR r) (u n)) - AdjoinRoot.of _ L₁ =
      (r : OL r A) ^ n * AdjoinRoot.of _ d₁ := by
    rw [← map_sub, show quadIm (A : OR r) (u n) = OL.im r A (u n) from rfl, hd₁, map_mul,
      map_pow, map_natCast]
  calc (AdjoinRoot.of _ (quadRe (A : OR r) (u n)) +
          AdjoinRoot.of _ (quadIm (A : OR r) (u n)) * AdjoinRoot.root _) -
        (AdjoinRoot.of _ L₀ + AdjoinRoot.of _ L₁ * OL.s r A)
      = (AdjoinRoot.of _ (quadRe (A : OR r) (u n)) - AdjoinRoot.of _ L₀) +
          (AdjoinRoot.of _ (quadIm (A : OR r) (u n)) - AdjoinRoot.of _ L₁) * OL.s r A := by
            unfold OL.s; ring
    _ = (r : OL r A) ^ n * (AdjoinRoot.of _ d₀ + AdjoinRoot.of _ d₁ * OL.s r A) := by
          rw [heq0, heq1]; ring

/-- `r`-adic Hausdorffness of `OL r A`. -/
theorem ol_haus (A : ℤ) (x : OL r A) (hx : ∀ n, (r : OL r A) ^ n ∣ x) : x = 0 := by
  rw [quad_decomp (A : OR r) x]
  have h0 : quadRe (A : OR r) x = 0 := by
    refine or_haus r _ fun n => ?_
    obtain ⟨c, hc⟩ := hx n
    have hsm : (r : OL r A) ^ n * c = ((r : OR r) ^ n) • c := by
      rw [Algebra.smul_def, map_pow, map_natCast]
    rw [hc, hsm, LinearMap.map_smul, smul_eq_mul]
    exact dvd_mul_right _ _
  have h1 : quadIm (A : OR r) x = 0 := by
    refine or_haus r _ fun n => ?_
    obtain ⟨c, hc⟩ := hx n
    have hsm : (r : OL r A) ^ n * c = ((r : OR r) ^ n) • c := by
      rw [Algebra.smul_def, map_pow, map_natCast]
    rw [hc, hsm, LinearMap.map_smul, smul_eq_mul]
    exact dvd_mul_right _ _
  rw [h0, h1, map_zero, zero_mul, add_zero]

/-- Newton existence and uniqueness of `(1 + λ u₀)^(-1/2)` in a complete Hausdorff `ℤ_r`-algebra
in which `r = v * λ^(r-1)`. -/
theorem invSqrtLam_exists_unique {M : Type*} [CommRing M] [Algebra ℤ_[r] M] (h3 : 3 ≤ r)
    (lam : M) (v : Mˣ) (hlam : (r : M) = ↑v * lam ^ (r - 1))
    (hlim : ∀ u : ℕ → M, (∀ n, (r : M) ^ n ∣ u (n + 1) - u n) → ∃ L, ∀ n, (r : M) ^ n ∣ u n - L)
    (hhaus : ∀ x : M, (∀ n, (r : M) ^ n ∣ x) → x = 0) (u₀ : M) :
    ∃ w : M, (w ^ 2 * (1 + lam * u₀) = 1 ∧ ∃ z, w = 1 + lam * z) ∧
      ∀ w' : M, w' ^ 2 * (1 + lam * u₀) = 1 → (∃ z', w' = 1 + lam * z') → w' = w := by
  have hex : ∀ b : M, ∃ w : M, w ^ 2 * (1 + lam * b) = 1 ∧ ∃ z, w = 1 + lam * z := by
    intro b
    set u := lam * b
    set i2 : M := algebraMap ℤ_[r] M (invTwoPadic r)
    have h2a : (2 : M) * i2 = 1 := by
      rw [← map_ofNat (algebraMap ℤ_[r] M) 2, ← map_mul, two_mul_invTwoPadic, map_one]
    let step : M → M := fun w => w * (1 - i2 * (w ^ 2 * (1 + u) - 1))
    have hiter : ∀ n : ℕ,
        (∃ g : M, (step^[n] 1) ^ 2 * (1 + u) - 1 = lam ^ (n + 1) * g) ∧
        (∃ z : M, step^[n] 1 = 1 + lam * z) := by
      intro n
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id_eq, one_pow, one_mul, add_sub_cancel_left]
        exact ⟨⟨b, by rw [pow_one]⟩, ⟨0, by simp⟩⟩
      | succ n ih =>
        obtain ⟨⟨g, hg⟩, ⟨z, hz⟩⟩ := ih
        rw [Function.iterate_succ_apply']
        set wn := step^[n] 1
        set E := wn ^ 2 * (1 + u) - 1
        have hwn2 : wn ^ 2 * (1 + u) = 1 + E := by simp [E]
        have hstep_wn : step wn = wn * (1 - i2 * E) := rfl
        have hsq : (step wn) ^ 2 * (1 + u) - 1 = E ^ 2 * (i2 ^ 2 * (E - 3)) := by
          rw [hstep_wn, mul_pow, mul_right_comm, hwn2]
          linear_combination (2 * i2 * E ^ 2 - E) * h2a
        refine ⟨⟨lam ^ n * g ^ 2 * (i2 ^ 2 * (E - 3)), ?_⟩,
          ⟨z - wn * i2 * (lam ^ n * g), ?_⟩⟩
        · rw [hsq, hg]
          have hpow : (lam ^ (n + 1)) ^ 2 = lam ^ (n + 1 + 1) * lam ^ n := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          linear_combination g ^ 2 * (i2 ^ 2 * (E - 3)) * hpow
        · rw [hstep_wn, hg]
          conv_lhs =>
            rw [mul_sub, mul_one]
            arg 1
            rw [hz]
          rw [pow_succ' lam n]
          ring
    have hstep_dvd : ∀ n : ℕ, lam ^ (n + 1) ∣ step^[n + 1] 1 - step^[n] 1 := by
      intro n
      obtain ⟨⟨g, hg⟩, -⟩ := hiter n
      rw [Function.iterate_succ_apply']
      refine ⟨-((step^[n] 1) * i2 * g), ?_⟩
      change (step^[n] 1) * (1 - i2 * ((step^[n] 1) ^ 2 * (1 + u) - 1)) - step^[n] 1 = _
      rw [hg]; ring
    have hshift_dvd : ∀ (m d : ℕ), lam ^ m ∣ step^[m + d] 1 - step^[m] 1 := by
      intro m d
      induction d with
      | zero => simp
      | succ d ih =>
        have hsplit : step^[m + (d + 1)] 1 - step^[m] 1 =
            (step^[m + d + 1] 1 - step^[m + d] 1) + (step^[m + d] 1 - step^[m] 1) := by
          rw [Nat.add_assoc]; ring
        rw [hsplit]
        exact dvd_add ((pow_dvd_pow lam (by omega : m ≤ m + d + 1)).trans (hstep_dvd (m + d))) ih
    have hr_dvd_lam : ∀ k : ℕ, (r : M) ^ k ∣ lam ^ (k * (r - 1)) := by
      intro k
      have h1 : lam ^ (r - 1) = (r : M) * ↑v⁻¹ := by
        rw [hlam, mul_comm (↑v : M) _, mul_assoc, Units.mul_inv, mul_one]
      rw [mul_comm k (r - 1), pow_mul, h1, mul_pow]
      exact ⟨(↑v⁻¹) ^ k, rfl⟩
    let a : ℕ → M := fun k => step^[k * (r - 1)] 1
    have ha_cauchy : ∀ k : ℕ, (r : M) ^ k ∣ a (k + 1) - a k := by
      intro k
      dsimp only [a]
      rw [Nat.succ_mul]
      exact (hr_dvd_lam k).trans (hshift_dvd (k * (r - 1)) (r - 1))
    obtain ⟨W, hW⟩ := hlim a ha_cauchy
    refine ⟨W, ?_, ?_⟩
    · rw [← sub_eq_zero]
      refine hhaus _ fun k => ?_
      obtain ⟨⟨g, hg⟩, -⟩ := hiter (k * (r - 1))
      have hd1 : (r : M) ^ k ∣ W - a k := dvd_sub_comm.mp (hW k)
      have hd2 : (r : M) ^ k ∣ (W ^ 2 - a k ^ 2) * (1 + u) :=
        ((hd1.trans (sub_dvd_pow_sub_pow W (a k) 2)).mul_right (1 + u))
      have hd3 : (r : M) ^ k ∣ a k ^ 2 * (1 + u) - 1 := by
        dsimp only [a]
        rw [hg, pow_succ]
        exact ((hr_dvd_lam k).mul_right lam).mul_right g
      have heq : W ^ 2 * (1 + u) - 1 =
          (W ^ 2 - a k ^ 2) * (1 + u) + (a k ^ 2 * (1 + u) - 1) := by ring
      rw [heq]
      exact dvd_add hd2 hd3
    · obtain ⟨c, hc⟩ := hW 1
      obtain ⟨-, ⟨z₁, hz₁⟩⟩ := hiter (1 * (r - 1))
      have hlam_r : ∃ l : M, (r : M) = lam * l := by
        refine ⟨↑v * lam ^ (r - 2), ?_⟩
        rw [hlam, mul_left_comm, ← pow_succ', show r - 2 + 1 = r - 1 by omega]
      obtain ⟨l, hl⟩ := hlam_r
      refine ⟨z₁ - l * c, ?_⟩
      dsimp only [a] at hc
      rw [pow_one, hl, hz₁] at hc
      linear_combination -hc
  obtain ⟨w, hw, ⟨z, hz⟩⟩ := hex u₀
  refine ⟨w, ⟨hw, ⟨z, hz⟩⟩, fun w' hw' ⟨z', hz'⟩ => ?_⟩
  set i2 : M := algebraMap ℤ_[r] M (invTwoPadic r)
  have h2a : (2 : M) * i2 = 1 := by
    rw [← map_ofNat (algebraMap ℤ_[r] M) 2, ← map_mul, two_mul_invTwoPadic, map_one]
  obtain ⟨U, hU, -⟩ := hex (i2 * (z' + z))
  have hdiff : (w' - w) * (w' + w) * (1 + lam * u₀) = 0 := by
    calc (w' - w) * (w' + w) * (1 + lam * u₀)
        = w' ^ 2 * (1 + lam * u₀) - w ^ 2 * (1 + lam * u₀) := by ring
      _ = 0 := by rw [hw', hw, sub_self]
  have h1 : (w' - w) * (w' + w) = 0 := by
    calc (w' - w) * (w' + w)
        = (w' - w) * (w' + w) * ((1 + lam * u₀) * w ^ 2) := by
            rw [mul_comm _ (w ^ 2), hw, mul_one]
      _ = ((w' - w) * (w' + w) * (1 + lam * u₀)) * w ^ 2 := by ring
      _ = 0 := by rw [hdiff, zero_mul]
  have hsum_inv : (w' + w) * (i2 * U ^ 2) = 1 := by
    have hww : w' + w = 2 + lam * (z' + z) := by rw [hz', hz]; ring
    have htwo : (2 + lam * (z' + z)) * i2 = 1 + lam * (i2 * (z' + z)) := by
      rw [add_mul, h2a]; ring
    calc (w' + w) * (i2 * U ^ 2)
        = U ^ 2 * ((2 + lam * (z' + z)) * i2) := by rw [hww]; ring
      _ = U ^ 2 * (1 + lam * (i2 * (z' + z))) := by rw [htwo]
      _ = 1 := hU
  have hsub0 : w' - w = 0 := by
    calc w' - w = (w' - w) * ((w' + w) * (i2 * U ^ 2)) := by rw [hsum_inv, mul_one]
      _ = ((w' - w) * (w' + w)) * (i2 * U ^ 2) := by ring
      _ = 0 := by rw [h1, zero_mul]
  exact sub_eq_zero.mp hsub0

/-- `(1 + λ u₀)^(-1/2)` in `OR r`. -/
noncomputable def invSqrtOR (h3 : 3 ≤ r) (u₀ : OR r) : OR r :=
  Classical.choose (invSqrtLam_exists_unique r h3 (lamO r) (vO r h3) (natCast_eq_vO r h3)
    (or_lim r) (or_haus r) u₀)

theorem invSqrtOR_spec (h3 : 3 ≤ r) (u₀ : OR r) :
    invSqrtOR r h3 u₀ ^ 2 * (1 + lamO r * u₀) = 1 ∧
      ∃ z : OR r, invSqrtOR r h3 u₀ = 1 + lamO r * z :=
  (Classical.choose_spec (invSqrtLam_exists_unique r h3 (lamO r) (vO r h3) (natCast_eq_vO r h3)
    (or_lim r) (or_haus r) u₀)).1

theorem r_eq_vOL (h3 : 3 ≤ r) (A : ℤ) :
    (r : OL r A) =
      ((Units.map (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])).toMonoidHom (vO r h3) :
          (OL r A)ˣ) : OL r A) *
        (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r)) ^ (r - 1) := by
  rw [← map_natCast (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])) r, natCast_eq_vO r h3,
    map_mul, map_pow]
  rfl

/-- `(1 + λ u₀)^(-1/2)` in `OL r A`. -/
noncomputable def invSqrtOL (h3 : 3 ≤ r) (A : ℤ) (u₀ : OL r A) : OL r A :=
  Classical.choose (invSqrtLam_exists_unique r h3
    (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r))
    (Units.map (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])).toMonoidHom (vO r h3))
    (r_eq_vOL r h3 A) (ol_lim r A) (ol_haus r A) u₀)

theorem invSqrtOL_spec (h3 : 3 ≤ r) (A : ℤ) (u₀ : OL r A) :
    invSqrtOL r h3 A u₀ ^ 2 *
        (1 + AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) * u₀) = 1 ∧
      ∃ z : OL r A, invSqrtOL r h3 A u₀ =
        1 + AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) * z :=
  (Classical.choose_spec (invSqrtLam_exists_unique r h3
    (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r))
    (Units.map (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])).toMonoidHom (vO r h3))
    (r_eq_vOL r h3 A) (ol_lim r A) (ol_haus r A) u₀)).1

theorem invSqrtOL_unique (h3 : 3 ≤ r) (A : ℤ) (u₀ w : OL r A)
    (hw : w ^ 2 * (1 + AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) * u₀) = 1)
    (hz : ∃ z, w = 1 + AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r) * z) :
    w = invSqrtOL r h3 A u₀ :=
  (Classical.choose_spec (invSqrtLam_exists_unique r h3
    (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r))
    (Units.map (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])).toMonoidHom (vO r h3))
    (r_eq_vOL r h3 A) (ol_lim r A) (ol_haus r A) u₀)).2 w hw hz

theorem ofOR_invSqrtOR (h3 : 3 ≤ r) (A : ℤ) (u₀ : OR r) :
    AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (invSqrtOR r h3 u₀) =
      invSqrtOL r h3 A (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) u₀) := by
  obtain ⟨hw, ⟨z, hz⟩⟩ := invSqrtOR_spec r h3 u₀
  apply invSqrtOL_unique r h3 A
  · have h := congrArg (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])) hw
    simpa [map_mul, map_pow, map_add, map_one] using h
  · exact ⟨AdjoinRoot.of _ z, by rw [hz, map_add, map_one, map_mul]⟩

theorem modR_invSqrtOR (h3 : 3 ≤ r) (u₀ : OR r) :
    modR r h3 (invSqrtOR r h3 u₀) =
      invSqrtTrunc r (piT r (ZMod r) * (-psiTrunc r * modR r h3 u₀)) := by
  obtain ⟨hw, ⟨z, hz⟩⟩ := invSqrtOR_spec r h3 u₀
  apply invSqrtTrunc_unique r h3
  · have h := congrArg (modR r h3) hw
    rw [map_mul, map_pow, map_add, map_one, map_mul, modR_lamO r h3] at h
    calc modR r h3 (invSqrtOR r h3 u₀) ^ 2 *
            (1 + piT r (ZMod r) * (-psiTrunc r * modR r h3 u₀))
        = modR r h3 (invSqrtOR r h3 u₀) ^ 2 *
            (1 + -(piT r (ZMod r) * psiTrunc r) * modR r h3 u₀) := by ring
      _ = 1 := h
  · refine ⟨-psiTrunc r * modR r h3 z, ?_⟩
    have h := congrArg (modR r h3) hz
    rw [map_add, map_one, map_mul, modR_lamO r h3] at h
    linear_combination h

theorem modRL_invSqrtOL (h3 : 3 ≤ r) (A : ℤ) (u₀ : OL r A) :
    modRL r h3 A (invSqrtOL r h3 A u₀) =
      invSqrtTrunc r (piT r (UAbar r A) * (-incTruncR r A (psiTrunc r) * modRL r h3 A u₀)) := by
  obtain ⟨hw, ⟨z, hz⟩⟩ := invSqrtOL_spec r h3 A u₀
  apply invSqrtTrunc_unique r h3
  · have h := congrArg (modRL r h3 A) hw
    rw [map_mul, map_pow, map_add, map_one, map_mul, modRL_ofOR, modR_lamO r h3,
      map_neg, map_mul, incTruncR_piT] at h
    calc modRL r h3 A (invSqrtOL r h3 A u₀) ^ 2 *
            (1 + piT r (UAbar r A) * (-incTruncR r A (psiTrunc r) * modRL r h3 A u₀))
        = modRL r h3 A (invSqrtOL r h3 A u₀) ^ 2 *
            (1 + -(piT r (UAbar r A) * incTruncR r A (psiTrunc r)) * modRL r h3 A u₀) := by ring
      _ = 1 := h
  · refine ⟨-incTruncR r A (psiTrunc r) * modRL r h3 A z, ?_⟩
    have h := congrArg (modRL r h3 A) hz
    rw [map_add, map_one, map_mul, modRL_ofOR, modR_lamO r h3, map_neg, map_mul,
      incTruncR_piT] at h
    linear_combination h

end QuadAndInvSqrt

/-! ### 5. Cusp series, Lemma 9.9, Lemma 9.10 (`k5`), and cusp generator classes -/

section CuspAndK5

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

theorem intCast_zmod_ne_zero_of_legendre_neg_one {A : ℤ} (hA : legendreSym r A = -1) :
    (A : ZMod r) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  rw [legendreSym.eq_zero_iff r A |>.mpr (by rwa [ZMod.intCast_zmod_eq_zero_iff_dvd])] at hA
  norm_num at hA

theorem ne_zero_of_zmod_ne_zero {A : ℤ} (hA : (A : ZMod r) ≠ 0) : A ≠ 0 := by
  rintro rfl; simp at hA

theorem not_dvd_int_of_zmod_ne_zero {A : ℤ} (hA : (A : ZMod r) ≠ 0) : ¬(r : ℤ) ∣ A := by
  rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem deltaA_eq_legendre_fermatQuotient {A : ℤ} (hA : legendreSym r A = -1) :
    deltaA r A = legendreSym r (fermatQuotient r A) := by
  unfold deltaA
  rw [legendreSym.mul, hA]
  ring

theorem deltaA_cases {A : ℤ} (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) :
    deltaA r A = -1 ∨ deltaA r A = 1 := by
  rw [deltaA_eq_legendre_fermatQuotient r hA]
  rcases legendreSym.eq_one_or_neg_one r hq with h1 | hm1
  · exact Or.inr h1
  · exact Or.inl hm1

theorem legendre_neg_legendre_neg_one :
    legendreSym r (-legendreSym r (-1)) = 1 := by
  have hne : ((-1 : ℤ) : ZMod r) ≠ 0 := by simp
  rcases legendreSym.eq_one_or_neg_one r hne with h1 | hm1
  · rw [h1]; exact h1
  · rw [hm1, neg_neg]; simp

/-- Lemma 9.4(a), negative sign: when `deltaA r A = -1`, `-(-1/r) A q_r(A)` has a unit square root
in `ℤ_r`. -/
theorem exists_rho_neg {A : ℤ} (_hA : legendreSym r A = -1)
    (_hq : (fermatQuotient r A : ZMod r) ≠ 0) (hδ : deltaA r A = -1) :
    ∃ ρ : ℤ_[r]ˣ, (ρ : ℤ_[r]) ^ 2 =
      -(legendreSym r (-1) : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) := by
  set c_int : ℤ := -legendreSym r (-1) * (A * fermatQuotient r A)
  have hc_leg : legendreSym r c_int = 1 := by
    dsimp only [c_int]
    rw [legendreSym.mul, legendre_neg_legendre_neg_one r, one_mul]
    unfold deltaA at hδ
    omega
  have hc_ne : (c_int : ZMod r) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff r c_int).mpr h0] at hc_leg
    norm_num at hc_leg
  obtain ⟨k, hk⟩ := (legendreSym.eq_one_iff r hc_ne).mp hc_leg
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [mul_zero] at hk; exact hc_ne hk
  have h2 : (2 : ZMod r) ≠ 0 :=
    two_ne_zero' (by obtain ⟨m, hm⟩ := (Fact.out : Odd r); omega)
  obtain ⟨y, hy_sq, hy_mod⟩ := exists_padic_sqrt h2 (c_int : ℤ_[r]) k hk0 (by
    rw [map_intCast, hk, sq])
  have hy_unit : IsUnit y := (padic_isUnit_iff_toZMod y).mpr (by rw [hy_mod]; exact hk0)
  refine ⟨hy_unit.unit, ?_⟩
  rw [IsUnit.unit_spec, hy_sq]
  dsimp only [c_int]
  push_cast; ring

/-- Lemma 9.4(a), positive sign: when `deltaA r A = 1`, `-(-1/r) q_r(A)` has a unit square root
in `ℤ_r`. -/
theorem exists_rho_pos {A : ℤ} (hA : legendreSym r A = -1)
    (_hq : (fermatQuotient r A : ZMod r) ≠ 0) (hδ : deltaA r A = 1) :
    ∃ ρ' : ℤ_[r]ˣ, (ρ' : ℤ_[r]) ^ 2 =
      -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) := by
  set c_int : ℤ := -legendreSym r (-1) * fermatQuotient r A
  have hc_leg : legendreSym r c_int = 1 := by
    dsimp only [c_int]
    rw [legendreSym.mul, legendre_neg_legendre_neg_one r, one_mul,
      ← deltaA_eq_legendre_fermatQuotient r hA, hδ]
  have hc_ne : (c_int : ZMod r) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff r c_int).mpr h0] at hc_leg
    norm_num at hc_leg
  obtain ⟨k, hk⟩ := (legendreSym.eq_one_iff r hc_ne).mp hc_leg
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [mul_zero] at hk; exact hc_ne hk
  have h2 : (2 : ZMod r) ≠ 0 :=
    two_ne_zero' (by obtain ⟨m, hm⟩ := (Fact.out : Odd r); omega)
  obtain ⟨y, hy_sq, hy_mod⟩ := exists_padic_sqrt h2 (c_int : ℤ_[r]) k hk0 (by
    rw [map_intCast, hk, sq])
  have hy_unit : IsUnit y := (padic_isUnit_iff_toZMod y).mpr (by rw [hy_mod]; exact hk0)
  refine ⟨hy_unit.unit, ?_⟩
  rw [IsUnit.unit_spec, hy_sq]
  dsimp only [c_int]
  push_cast; ring

/-- `m⁻¹` in `ℤ_r` when `r ∤ m`, and `0` otherwise. -/
noncomputable def padicInvNat (m : ℕ) : ℤ_[r] :=
  if hm : PadicInt.toZMod (m : ℤ_[r]) ≠ 0 then padicInv r (m : ℤ_[r]) hm else 0

theorem toZMod_padicInvNat {m : ℕ} (hm : (m : ZMod r) ≠ 0) :
    PadicInt.toZMod (padicInvNat r m) = (m : ZMod r)⁻¹ := by
  have hm' : PadicInt.toZMod (m : ℤ_[r]) ≠ 0 := by rwa [map_natCast]
  unfold padicInvNat
  split_ifs
  rw [toZMod_padicInv, map_natCast]

/-- The function `Y = -((-A + λ t₀)^r + A) / (r A)` in `OR r` (Lemma 9.4, (9.1)). -/
noncomputable def cuspYOR (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t₀ : OR r) : OR r :=
  let iA : OR r := algebraMap ℤ_[r] (OR r)
    (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))
  (fermatQuotient r A : OR r) -
    (∑ j ∈ Icc 1 (r - 1),
      (((r.choose j / r : ℕ) : OR r) * (-(A : OR r)) ^ (r - j) * iA) * (lamO r * t₀) ^ j) -
    iA * lamPowDivR r h3 * t₀ ^ r

/-- The remainder `(Y - q) / λ` in `OR r`. -/
noncomputable def cuspYORRem (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t₀ : OR r) : OR r :=
  let iA : OR r := algebraMap ℤ_[r] (OR r)
    (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]));
  0 - (∑ j ∈ Icc 1 (r - 1),
      (((r.choose j / r : ℕ) : OR r) * (-(A : OR r)) ^ (r - j) * iA) *
        (t₀ * (lamO r * t₀) ^ (j - 1))) -
    iA * ↑(vO r h3)⁻¹ * t₀ ^ r

theorem cuspYOR_eq_add_lam (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t₀ : OR r) :
    cuspYOR r h3 A hA0 t₀ = (fermatQuotient r A : OR r) + lamO r * cuspYORRem r h3 A hA0 t₀ := by
  unfold cuspYOR cuspYORRem lamPowDivR
  set iA : OR r := algebraMap ℤ_[r] (OR r) (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))
  have hsum : ∑ j ∈ Icc 1 (r - 1),
      (((r.choose j / r : ℕ) : OR r) * (-(A : OR r)) ^ (r - j) * iA) * (lamO r * t₀) ^ j =
      lamO r * ∑ j ∈ Icc 1 (r - 1),
        (((r.choose j / r : ℕ) : OR r) * (-(A : OR r)) ^ (r - j) * iA) *
          (t₀ * (lamO r * t₀) ^ (j - 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 := (mem_Icc.1 hj).1
    have hpow : (lamO r * t₀) ^ j = (lamO r * t₀) * (lamO r * t₀) ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
    rw [hpow]; ring
  dsimp only
  rw [hsum]; ring

/-- The function `Y = -((-A + λ t)^r + A) / (r A)` in `OL r A` (Lemma 9.4, (9.1)). -/
noncomputable def cuspY (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t : OL r A) : OL r A :=
  let iA : OL r A := algebraMap ℤ_[r] (OL r A)
    (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))
  let lamL : OL r A := AdjoinRoot.of _ (lamO r)
  (fermatQuotient r A : OL r A) -
    (∑ j ∈ Icc 1 (r - 1),
      (((r.choose j / r : ℕ) : OL r A) * (-(A : OL r A)) ^ (r - j) * iA) * (lamL * t) ^ j) -
    iA * AdjoinRoot.of _ (lamPowDivR r h3) * t ^ r

/-- The remainder `(Y - q) / λ` in `OL r A`. -/
noncomputable def cuspYRem (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t : OL r A) : OL r A :=
  let iA : OL r A := algebraMap ℤ_[r] (OL r A)
    (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]));
  let lamL : OL r A := AdjoinRoot.of _ (lamO r);
  0 - (∑ j ∈ Icc 1 (r - 1),
      (((r.choose j / r : ℕ) : OL r A) * (-(A : OL r A)) ^ (r - j) * iA) *
        (t * (lamL * t) ^ (j - 1))) -
    iA * AdjoinRoot.of _ (↑(vO r h3)⁻¹ : OR r) * t ^ r

theorem cuspY_eq_add_lam (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t : OL r A) :
    cuspY r h3 A hA0 t =
      (fermatQuotient r A : OL r A) + AdjoinRoot.of _ (lamO r) * cuspYRem r h3 A hA0 t := by
  unfold cuspY cuspYRem lamPowDivR
  set iA : OL r A := algebraMap ℤ_[r] (OL r A) (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))
  set lamL : OL r A := AdjoinRoot.of _ (lamO r)
  have hsum : ∑ j ∈ Icc 1 (r - 1),
      (((r.choose j / r : ℕ) : OL r A) * (-(A : OL r A)) ^ (r - j) * iA) * (lamL * t) ^ j =
      lamL * ∑ j ∈ Icc 1 (r - 1),
        (((r.choose j / r : ℕ) : OL r A) * (-(A : OL r A)) ^ (r - j) * iA) *
          (t * (lamL * t) ^ (j - 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 := (mem_Icc.1 hj).1
    have hpow : (lamL * t) ^ j = (lamL * t) * (lamL * t) ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
    rw [hpow]; ring
  dsimp only
  rw [map_mul, hsum]; ring

theorem ofOR_cuspYOR (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t₀ : OR r) :
    AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (cuspYOR r h3 A hA0 t₀) =
      cuspY r h3 A hA0 (AdjoinRoot.of _ t₀) := by
  unfold cuspYOR cuspY
  have hiA : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])
      (algebraMap ℤ_[r] (OR r) (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))) =
      algebraMap ℤ_[r] (OL r A) (padicInv r (A : ℤ_[r]) (by rwa [map_intCast])) := rfl
  simp only [map_sub, map_intCast, map_sum, map_mul, map_pow, map_natCast, map_neg, hiA]

theorem ofOR_cuspYORRem (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t₀ : OR r) :
    AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (cuspYORRem r h3 A hA0 t₀) =
      cuspYRem r h3 A hA0 (AdjoinRoot.of _ t₀) := by
  unfold cuspYORRem cuspYRem
  have hiA : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])
      (algebraMap ℤ_[r] (OR r) (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))) =
      algebraMap ℤ_[r] (OL r A) (padicInv r (A : ℤ_[r]) (by rwa [map_intCast])) := rfl
  simp only [map_sub, map_zero, map_neg, map_sum, map_mul, map_pow, map_natCast, map_intCast, hiA]

/-- Exact curve identity `-(r A) Y(t) = (-A + λ t)^r + A` in `OL r A`. -/
theorem neg_r_A_mul_cuspY (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t : OL r A) :
    -(r : OL r A) * (A : OL r A) * cuspY r h3 A hA0 t =
      (-(A : OL r A) + AdjoinRoot.of _ (lamO r) * t) ^ r + (A : OL r A) := by
  unfold cuspY
  set iA : OL r A := algebraMap ℤ_[r] (OL r A) (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))
  set lamL : OL r A := AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (lamO r)
  have hAiA : (A : OL r A) * iA = 1 := by
    dsimp only [iA]
    rw [← map_intCast (algebraMap ℤ_[r] (OL r A)) A, ← map_mul,
      mul_padicInv r (A : ℤ_[r]) (by rwa [map_intCast]), map_one]
  have hfq := congrArg (Int.cast : ℤ → OL r A)
    (fermatQuotient_spec (ℓ := r) (not_dvd_int_of_zmod_ne_zero r hA0))
  push_cast at hfq
  have hodd : Odd r := Fact.out
  have hnegA : (-(A : OL r A)) ^ r = -(A : OL r A) ^ r := hodd.neg_pow (A : OL r A)
  have h0_term : -(r : OL r A) * (A : OL r A) * (fermatQuotient r A : OL r A) =
      (-(A : OL r A)) ^ r + (A : OL r A) := by
    have hAr : (A : OL r A) ^ (r - 1) * (A : OL r A) = (A : OL r A) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel hr.out.one_le]
    rw [hnegA]
    linear_combination -(A : OL r A) * hfq - hAr
  have hr_lam : (r : OL r A) * AdjoinRoot.of _ (lamPowDivR r h3) = lamL ^ r := by
    rw [← map_natCast (AdjoinRoot.of _) r, ← map_mul, r_mul_lamPowDivR r h3, map_pow]
  have hr_term : (r : OL r A) * (A : OL r A) * (iA * AdjoinRoot.of _ (lamPowDivR r h3) * t ^ r) =
      (lamL * t) ^ r := by
    calc (r : OL r A) * (A : OL r A) * (iA * AdjoinRoot.of _ (lamPowDivR r h3) * t ^ r)
        = ((A : OL r A) * iA) * ((r : OL r A) * AdjoinRoot.of _ (lamPowDivR r h3)) * t ^ r := by
            ring
      _ = (lamL * t) ^ r := by rw [hAiA, hr_lam, one_mul, mul_pow]
  have hmid_term : (r : OL r A) * (A : OL r A) *
      (∑ j ∈ Icc 1 (r - 1),
        (((r.choose j / r : ℕ) : OL r A) * (-(A : OL r A)) ^ (r - j) * iA) * (lamL * t) ^ j) =
      ∑ j ∈ Icc 1 (r - 1),
        (lamL * t) ^ j * (-(A : OL r A)) ^ (r - j) * (r.choose j : OL r A) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    have hdvd : r ∣ r.choose j := hr.out.dvd_choose_self (by omega) (by omega)
    have hmul_div : (r : OL r A) * ((r.choose j / r : ℕ) : OL r A) = (r.choose j : OL r A) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    calc (r : OL r A) * (A : OL r A) *
            ((((r.choose j / r : ℕ) : OL r A) * (-(A : OL r A)) ^ (r - j) * iA) * (lamL * t) ^ j)
        = ((A : OL r A) * iA) * ((r : OL r A) * ((r.choose j / r : ℕ) : OL r A)) *
            ((lamL * t) ^ j * (-(A : OL r A)) ^ (r - j)) := by ring
      _ = (lamL * t) ^ j * (-(A : OL r A)) ^ (r - j) * (r.choose j : OL r A) := by
            rw [hAiA, hmul_div, one_mul]; ring
  have hbinom : (-(A : OL r A) + lamL * t) ^ r =
      (-(A : OL r A)) ^ r +
        (∑ j ∈ Icc 1 (r - 1),
          (lamL * t) ^ j * (-(A : OL r A)) ^ (r - j) * (r.choose j : OL r A)) +
        (lamL * t) ^ r := by
    rw [add_comm (-(A : OL r A)) (lamL * t), add_pow]
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [show range (r + 1) = range (m + 1 + 1) by rw [hm], sum_range_succ', pow_zero, one_mul,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sum_range_succ, ← hm,
      Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
      show Icc 1 (r - 1) = Icc 1 m by congr 1; omega, sum_Icc_one_eq_sum_range']
    ring
  rw [hbinom]
  linear_combination h0_term + hmid_term + hr_term

/-- Exact curve identity `-(r A) Y(t₀) = (-A + λ t₀)^r + A` in `OR r`. -/
theorem neg_r_A_mul_cuspYOR (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t₀ : OR r) :
    -(r : OR r) * (A : OR r) * cuspYOR r h3 A hA0 t₀ =
      (-(A : OR r) + lamO r * t₀) ^ r + (A : OR r) := by
  have hinj : Function.Injective (AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])) :=
    fun x y h => by simpa using congrArg (quadRe (A : OR r)) h
  apply hinj
  have h := neg_r_A_mul_cuspY r h3 A hA0 (AdjoinRoot.of _ t₀)
  rw [← ofOR_cuspYOR] at h
  simpa only [map_mul, map_neg, map_natCast, map_intCast, map_add, map_pow] using h

/-- `(Y / q)^(-1/2)` in `OR r`. -/
noncomputable def cuspInvSqrtOR (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (t₀ : OR r) : OR r :=
  let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  invSqrtOR r h3 (iq • cuspYORRem r h3 A hA0 t₀)

/-- `(Y / q)^(-1/2)` in `OL r A`. -/
noncomputable def cuspInvSqrtOL (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (t : OL r A) : OL r A :=
  let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  invSqrtOL r h3 A (iq • cuspYRem r h3 A hA0 t)

theorem cuspInvSqrtOR_sq_mul (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (t₀ : OR r) :
    let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
    cuspInvSqrtOR r h3 A hA0 hq t₀ ^ 2 * (iq • cuspYOR r h3 A hA0 t₀) = 1 := by
  intro iq
  have h1 : iq • cuspYOR r h3 A hA0 t₀ = 1 + lamO r * (iq • cuspYORRem r h3 A hA0 t₀) := by
    rw [cuspYOR_eq_add_lam, smul_add, mul_smul_comm]
    congr 1
    rw [Algebra.smul_def, ← map_intCast (algebraMap ℤ_[r] (OR r)) (fermatQuotient r A),
      ← map_mul, padicInv_mul r _ (by rwa [map_intCast]), map_one]
  rw [h1]
  exact (invSqrtOR_spec r h3 (iq • cuspYORRem r h3 A hA0 t₀)).1

theorem cuspInvSqrtOL_sq_mul (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (t : OL r A) :
    let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
    cuspInvSqrtOL r h3 A hA0 hq t ^ 2 * (iq • cuspY r h3 A hA0 t) = 1 := by
  intro iq
  have h1 : iq • cuspY r h3 A hA0 t =
      1 + AdjoinRoot.of _ (lamO r) * (iq • cuspYRem r h3 A hA0 t) := by
    rw [cuspY_eq_add_lam, smul_add, mul_smul_comm]
    congr 1
    rw [Algebra.smul_def, ← map_intCast (algebraMap ℤ_[r] (OL r A)) (fermatQuotient r A),
      ← map_mul, padicInv_mul r _ (by rwa [map_intCast]), map_one]
  rw [h1]
  exact (invSqrtOL_spec r h3 A (iq • cuspYRem r h3 A hA0 t)).1

theorem ofOR_cuspInvSqrtOR (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (t₀ : OR r) :
    AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (cuspInvSqrtOR r h3 A hA0 hq t₀) =
      cuspInvSqrtOL r h3 A hA0 hq (AdjoinRoot.of _ t₀) := by
  unfold cuspInvSqrtOR cuspInvSqrtOL
  rw [ofOR_invSqrtOR r h3 A]
  congr 1
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ofOR_cuspYORRem]
  rfl

/-- Truncated series `x^m R_m(Y)` in `OR r` (Lemma 9.7, (9.2)). -/
noncomputable def cuspSeriesOR (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (t₀ : OR r) (m : ℕ) : OR r :=
  let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  let x := -(A : OR r) + lamO r * t₀
  let w := cuspInvSqrtOR r h3 A hA0 hq t₀
  let v := iq • w ^ 2
  x ^ m * w * ∑ k ∈ range ((r - 1) / 2 + 1),
    (pochHalfPadic r k * padicInvNat r m ^ (k + 1)) • v ^ k

/-- Truncated series `x^m R_m(Y)` in `OL r A` (Lemma 9.7, (9.2)). -/
noncomputable def cuspSeriesOL (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (t : OL r A) (m : ℕ) : OL r A :=
  let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  let x := -(A : OL r A) + AdjoinRoot.of _ (lamO r) * t
  let w := cuspInvSqrtOL r h3 A hA0 hq t
  let v := iq • w ^ 2
  x ^ m * w * ∑ k ∈ range ((r - 1) / 2 + 1),
    (pochHalfPadic r k * padicInvNat r m ^ (k + 1)) • v ^ k

/-- Lemma 9.9, first half (§9.4): `modRL(-A + λ t) = -A * exp(h)`. -/
theorem modRL_cuspX (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t : OL r A) :
    let ξ_bar := modRL r h3 A (AdjoinRoot.of _ (lamO r) * t)
    let η := logTrunc r ((-((A : ZMod r)⁻¹)) • ξ_bar)
    modRL r h3 A (-(A : OL r A) + AdjoinRoot.of _ (lamO r) * t) =
      (-(A : ZMod r)) • expTrunc r η := by
  intro ξ_bar η
  have hξ : (-((A : ZMod r)⁻¹)) • ξ_bar =
      piT r (UAbar r A) * ((-((A : ZMod r)⁻¹)) • (-incTruncR r A (psiTrunc r) * modRL r h3 A t)) := by
    dsimp only [ξ_bar]
    rw [map_mul, modRL_ofOR, modR_lamO r h3, map_neg, map_mul, incTruncR_piT, mul_smul_comm]
    congr 1; ring
  have hexp : expTrunc r η = 1 + (-((A : ZMod r)⁻¹)) • ξ_bar := by
    dsimp only [η]
    rw [hξ, expTrunc_logTrunc r h3]
  have hmA : modRL r h3 A (A : OL r A) =
      algebraMap (ZMod r) (TruncR r (UAbar r A)) (A : ZMod r) := map_intCast (modRL r h3 A) A
  have halgA : algebraMap (ZMod r) (TruncR r (UAbar r A)) (-(A : ZMod r)) =
      -algebraMap (ZMod r) (TruncR r (UAbar r A)) (A : ZMod r) := map_neg _ _
  rw [hexp, smul_add, smul_smul, neg_mul_neg, mul_inv_cancel₀ hA0, one_smul, map_add, map_neg,
    hmA, Algebra.smul_def (-(A : ZMod r)), halgA, mul_one]

private theorem choose_r_div_zmod {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < r) :
    ((r.choose j / r : ℕ) : ZMod r) = (-1 : ZMod r) ^ (j - 1) * (j : ZMod r)⁻¹ := by
  have hpred : ∀ k < r, (((r - 1).choose k : ℕ) : ZMod r) = (-1) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : r - 1 + 1 = r := Nat.sub_add_cancel hr.out.one_le
      have h0 : ((r.choose (k + 1) : ℕ) : ZMod r) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact hr.out.dvd_choose_self (by omega) hk
      have hstep := Nat.choose_succ_succ' (r - 1) k
      rw [hp] at hstep
      rw [hstep] at h0; push_cast at h0
      rw [ih (by omega)] at h0
      rw [pow_succ]; linear_combination h0
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hdvd : r ∣ r.choose (k + 1) := hr.out.dvd_choose_self (by omega) hj2
  have h1 := Nat.add_one_mul_choose_eq (r - 1) k
  rw [Nat.sub_add_cancel hr.out.one_le] at h1
  have h2 : r * ((r.choose (k + 1) / r) * (k + 1)) = r * (r - 1).choose k := by
    calc r * ((r.choose (k + 1) / r) * (k + 1))
        = (r * (r.choose (k + 1) / r)) * (k + 1) := by ring
      _ = r.choose (k + 1) * (k + 1) := by rw [Nat.mul_div_cancel' hdvd]
      _ = r * (r - 1).choose k := h1.symm
  have h3 := Nat.eq_of_mul_eq_mul_left hr.out.pos h2
  have h4 := congrArg (Nat.cast : ℕ → ZMod r) h3
  rw [Nat.cast_mul, hpred k (by omega)] at h4
  have hj_ne : (((k + 1 : ℕ) : ZMod r)) ≠ 0 := natCast_ne_zero' (by omega) hj2
  exact (eq_mul_inv_iff_mul_eq₀ hj_ne).mpr h4

/-- Lemma 9.9, second half (§9.4): `modRL(Y(t)) = q + h - h₁^r π`. -/
theorem modRL_cuspY (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t : OL r A) :
    let ξ_bar := modRL r h3 A (AdjoinRoot.of _ (lamO r) * t)
    let η := logTrunc r ((-((A : ZMod r)⁻¹)) • ξ_bar)
    modRL r h3 A (cuspY r h3 A hA0 t) =
      algebraMap (ZMod r) _ (fermatQuotient r A : ZMod r) + η -
        algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A) := by
  intro ξ_bar η
  have hpos : 0 < r - 1 := by omega
  have hξ_pi : ξ_bar = piT r (UAbar r A) * (-incTruncR r A (psiTrunc r) * modRL r h3 A t) := by
    dsimp only [ξ_bar]
    rw [map_mul, modRL_ofOR, modR_lamO r h3, map_neg, map_mul, incTruncR_piT]
    ring
  unfold cuspY
  have hfq : modRL r h3 A (fermatQuotient r A : OL r A) =
      algebraMap (ZMod r) (TruncR r (UAbar r A)) (fermatQuotient r A : ZMod r) :=
    map_intCast (modRL r h3 A) (fermatQuotient r A)
  rw [map_sub, map_sub, hfq]
  have hiA_mod : modRL r h3 A (algebraMap ℤ_[r] (OL r A)
      (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))) =
      algebraMap (ZMod r) (TruncR r (UAbar r A)) ((A : ZMod r)⁻¹) := by
    change modRL r h3 A (AdjoinRoot.of _ (AdjoinRoot.of _ _)) = _
    rw [modRL_ofOR, modR_of, toZMod_padicInv, map_intCast PadicInt.toZMod A, incTruncR_of]
  -- Part 1: middle sum equals -η
  have hmid : modRL r h3 A (∑ j ∈ Icc 1 (r - 1),
      (((r.choose j / r : ℕ) : OL r A) * (-(A : OL r A)) ^ (r - j) *
        algebraMap ℤ_[r] (OL r A) (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))) *
          (AdjoinRoot.of _ (lamO r) * t) ^ j) = -η := by
    rw [map_sum]
    have hsplit : Icc 1 (r - 1) = insert (r - 1) (Icc 1 (r - 2)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp; omega)]
    have htop : modRL r h3 A ((((r.choose (r - 1) / r : ℕ) : OL r A) *
        (-(A : OL r A)) ^ (r - (r - 1)) *
          algebraMap ℤ_[r] (OL r A) (padicInv r (A : ℤ_[r]) (by rwa [map_intCast]))) *
            (AdjoinRoot.of _ (lamO r) * t) ^ (r - 1)) = 0 := by
      rw [map_mul, map_pow, show modRL r h3 A (AdjoinRoot.of _ (lamO r) * t) = ξ_bar from rfl,
        hξ_pi, mul_pow, piT, piN_pow, zero_mul, mul_zero]
    rw [htop, zero_add]
    dsimp only [η, logTrunc]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    rw [map_mul, map_mul, map_mul, hiA_mod, map_pow, map_pow,
      show modRL r h3 A (AdjoinRoot.of _ (lamO r) * t) = ξ_bar from rfl,
      map_natCast (modRL r h3 A) (r.choose j / r),
      ← map_natCast (algebraMap (ZMod r) (TruncR r (UAbar r A))) (r.choose j / r),
      choose_r_div_zmod r hj1 (by omega), map_neg,
      map_intCast (modRL r h3 A) A,
      ← map_intCast (algebraMap (ZMod r) (TruncR r (UAbar r A))) A]
    have hpowA : (-(A : ZMod r)) ^ (r - j) * (A : ZMod r)⁻¹ = -((-((A : ZMod r)⁻¹)) ^ j) := by
      have hodd : Odd r := Fact.out
      have hnegAr : (-(A : ZMod r)) ^ r = -(A : ZMod r) := by
        rw [hodd.neg_pow, ZMod.pow_card]
      have h1 : (-(A : ZMod r)) ^ (r - j) * (-(A : ZMod r)) ^ j = -(A : ZMod r) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega), hnegAr]
      have hne : (-(A : ZMod r)) ≠ 0 := neg_ne_zero.mpr hA0
      have h2 : (-(A : ZMod r)) ^ (r - j) = -(A : ZMod r) * ((-((A : ZMod r)⁻¹)) ^ j) := by
        apply mul_right_cancel₀ (pow_ne_zero j hne)
        rw [h1, mul_assoc, ← mul_pow, neg_mul_neg, inv_mul_cancel₀ hA0, one_pow, mul_one]
      rw [h2, mul_right_comm, neg_mul, mul_inv_cancel₀ hA0, neg_one_mul]
    rw [← map_neg, ← map_pow, ← map_mul, ← map_mul, mul_assoc (_ * _), hpowA, smul_pow,
      Algebra.smul_def, Algebra.smul_def, map_mul, map_neg]
    ring
  -- Part 2: last term equals h₁^r * π
  have hlast : modRL r h3 A (algebraMap ℤ_[r] (OL r A)
      (padicInv r (A : ℤ_[r]) (by rwa [map_intCast])) *
        AdjoinRoot.of _ (lamPowDivR r h3) * t ^ r) =
      algebraMap (UAbar r A) _ ((coeffPi r 1 η) ^ r) * piT r (UAbar r A) := by
    rw [map_mul, map_mul, hiA_mod, modRL_ofOR, modR_lamPowDivR r h3, incTruncR_piT, map_pow]
    set T_bar := modRL r h3 A t
    set t₀ := coeffPi r 0 T_bar
    have hT_decomp : ∃ T_rest, T_bar = algebraMap (UAbar r A) _ t₀ + piT r (UAbar r A) * T_rest := by
      have hsum := (sum_coeffN_piN_pow (r - 1) T_bar).symm
      obtain ⟨m, hm⟩ : ∃ m, r - 1 = m + 1 := ⟨r - 2, by omega⟩
      rw [show range (r - 1) = range (m + 1) by rw [hm], sum_range_succ', pow_zero,
        Algebra.smul_def, mul_one] at hsum
      refine ⟨∑ k ∈ range m, coeffN (r - 1) (k + 1) T_bar • piN (r - 1) (UAbar r A) ^ k, ?_⟩
      conv_lhs => rw [hsum]
      rw [add_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [piT, mul_smul_comm, ← pow_succ']
    obtain ⟨T_rest, hT_rest⟩ := hT_decomp
    have hTr_pow : T_bar ^ r = algebraMap (UAbar r A) _ (t₀ ^ r) := by
      rw [hT_rest, add_comm, add_pow]
      obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      rw [show range (r + 1) = range (m + 1 + 1) by rw [hm], sum_range_succ', pow_zero, one_mul,
        Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sum_range_succ]
      have hpi_r : piT r (UAbar r A) ^ r = 0 := by
        calc piT r (UAbar r A) ^ r
            = piT r (UAbar r A) ^ (r - 1) * piT r (UAbar r A) := by
                rw [← pow_succ, Nat.sub_add_cancel hr.out.one_le]
          _ = 0 := by rw [piT, piN_pow, zero_mul]
      have htop : (piT r (UAbar r A) * T_rest) ^ (m + 1) *
          (algebraMap (UAbar r A) _ t₀) ^ (r - (m + 1)) *
            ((r.choose (m + 1) : ℕ) : TruncR r (UAbar r A)) = 0 := by
        rw [← hm, mul_pow, hpi_r, zero_mul, zero_mul, zero_mul]
      rw [htop, add_zero]
      have hmid0 : ∑ k ∈ range m, (piT r (UAbar r A) * T_rest) ^ (k + 1) *
          (algebraMap (UAbar r A) _ t₀) ^ (r - (k + 1)) *
            ((r.choose (k + 1) : ℕ) : TruncR r (UAbar r A)) = 0 := by
        refine sum_eq_zero fun k hk => ?_
        have hk_lt : k + 1 < r := by have := mem_range.1 hk; omega
        have hch : (r.choose (k + 1) : ZMod r) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact hr.out.dvd_choose_self (by omega) hk_lt
        rw [← map_natCast (algebraMap (ZMod r) (TruncR r (UAbar r A))) (r.choose (k + 1)),
          hch, map_zero, mul_zero]
      rw [hmid0, zero_add, ← map_pow]
    have h1_lt : 1 < r - 1 := by omega
    have hcoeff1 : coeffPi r 1 η = ((A : ZMod r)⁻¹) • t₀ := by
      dsimp only [η, logTrunc]
      rw [map_sum]
      have hsplit1 : Icc 1 (r - 2) = insert 1 (Icc 2 (r - 2)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      by_cases hr3 : r = 3
      · subst hr3
        norm_num
        rw [hξ_pi]
        have hc1 : coeffPi 3 1 (piT 3 (UAbar 3 A) * (-incTruncR 3 A (psiTrunc 3) * T_bar)) =
            coeffPi 3 0 (-incTruncR 3 A (psiTrunc 3) * T_bar) := by
          rw [coeffPi, coeffN_mul 2 (by omega), Finset.sum_range_succ, Finset.sum_range_one,
            piT, ← pow_one (piN 2 (UAbar 3 A)), coeffN_piN_pow 2 (by omega),
            coeffN_piN_pow 2 (by omega)]
          simp [coeffPi]
        have hpsi0 : coeffPi 3 0 (incTruncR 3 A (psiTrunc 3)) = 1 := by
          rw [coeffPi_incTruncR 3 A (by omega)]
          unfold psiTrunc coeffPi piT
          rw [map_sum]
          have h1 : (∑ x ∈ range (3 - 1),
              coeffN (3 - 1) 0 ((((x + 1)! : ℕ) : ZMod 3)⁻¹ • piN (3 - 1) (ZMod 3) ^ x)) = 1 := by
            rw [sum_eq_single 0
              (fun j _ hj => by
                rw [LinearMap.map_smul, coeffN_piN_pow (3 - 1) hpos,
                  ite_eq_right_iff.mpr (fun h => absurd h.symm hj), smul_zero])
              (fun h => absurd (mem_range.2 hpos) h)]
            rw [LinearMap.map_smul, coeffN_piN_pow (3 - 1) hpos]
            simp
          rw [h1, map_one]
        rw [hc1, coeffPi, coeffN_zero_mul 2 (by omega), map_neg]
        change -(((A : ZMod 3)⁻¹) • (-(coeffPi 3 0 (incTruncR 3 A (psiTrunc 3))) * t₀)) = _
        rw [hpsi0, neg_one_mul, smul_neg, neg_neg]
      · have hr4 : 4 ≤ r := by
          have hodd : Odd r := Fact.out
          obtain ⟨k, hk⟩ := hodd; omega
        rw [hsplit1, sum_insert (by simp)]
        have htail : ∑ x ∈ Icc 2 (r - 2), coeffPi r 1
            (((-1 : ZMod r) ^ (x - 1) * (x : ZMod r)⁻¹) •
              ((-((A : ZMod r)⁻¹)) • ξ_bar) ^ x) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hj2 := (mem_Icc.1 hj).1
          rw [LinearMap.map_smul_of_tower, smul_pow, LinearMap.map_smul_of_tower, hξ_pi, mul_pow,
            coeffPi, coeffN_mul (r - 1) h1_lt]
          have hz : ∑ i ∈ range 2, coeffN (r - 1) i (piT r (UAbar r A) ^ j) *
              coeffN (r - 1) (1 - i) ((-incTruncR r A (psiTrunc r) * T_bar) ^ j) = 0 :=
            sum_eq_zero fun i hi => by
              have hi' := mem_range.1 hi
              rw [piT, coeffN_piN_pow (r - 1) (by omega), if_neg (by omega), zero_mul]
          rw [hz, smul_zero, smul_zero]
        rw [htail, add_zero]
        simp only [Nat.sub_self, pow_zero, Nat.cast_one, inv_one, one_mul, one_smul, pow_one]
        rw [LinearMap.map_smul_of_tower, hξ_pi]
        have hc1 : coeffPi r 1 (piT r (UAbar r A) * (-incTruncR r A (psiTrunc r) * T_bar)) =
            coeffPi r 0 (-incTruncR r A (psiTrunc r) * T_bar) := by
          rw [coeffPi, coeffN_mul (r - 1) h1_lt, Finset.sum_range_succ, Finset.sum_range_one,
            piT, ← pow_one (piN (r - 1) (UAbar r A)), coeffN_piN_pow (r - 1) (by omega),
            coeffN_piN_pow (r - 1) h1_lt]
          simp [coeffPi]
        have hpsi0 : coeffPi r 0 (incTruncR r A (psiTrunc r)) = 1 := by
          rw [coeffPi_incTruncR r A hpos]
          unfold psiTrunc coeffPi piT
          rw [map_sum]
          simp_rw [LinearMap.map_smul, coeffN_piN_pow (r - 1) hpos, smul_eq_mul]
          rw [sum_eq_single 0 (fun j _ hj => by simp [hj.symm])
            (fun h => absurd (mem_range.2 hpos) h)]
          simp
        rw [hc1, coeffPi, coeffN_zero_mul (r - 1) hpos, map_neg]
        change (-((A : ZMod r)⁻¹)) • (-(coeffPi r 0 (incTruncR r A (psiTrunc r))) * t₀) = _
        rw [hpsi0, neg_one_mul, smul_neg, neg_smul, neg_neg]
    have hcoeff1_pow : (coeffPi r 1 η) ^ r = ((A : ZMod r)⁻¹) • t₀ ^ r := by
      rw [hcoeff1, smul_pow, inv_pow, ZMod.pow_card]
    rw [hTr_pow, hcoeff1_pow, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    ring
  rw [hmid, hlast]
  ring

theorem incTruncR_injective (A : ℤ) : Function.Injective (incTruncR r A) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  apply ext_coeffN (r - 1)
  intro d hd
  rw [map_zero]
  have hc := congrArg (fun g => UAbar.re r A (coeffPi r d g)) hf
  rw [map_zero, map_zero, coeffPi_incTruncR r A hd, AdjoinRoot.algebraMap_eq,
    UAbar.re, quadRe_of] at hc
  exact hc

theorem incTruncR_expTrunc (A : ℤ) (u : TruncR r (ZMod r)) :
    incTruncR r A (expTrunc r u) = expTrunc r (incTruncR r A u) := by
  unfold expTrunc expTruncN
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, incTruncR_of, map_pow, ← Algebra.smul_def]

theorem incTruncR_logTrunc (A : ℤ) (u : TruncR r (ZMod r)) :
    incTruncR r A (logTrunc r u) = logTrunc r (incTruncR r A u) := by
  unfold logTrunc
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, incTruncR_of, map_pow, ← Algebra.smul_def]

theorem incTruncR_invSqrtTrunc (h3 : 3 ≤ r) (A : ℤ) (u₀ : TruncR r (ZMod r)) :
    incTruncR r A (invSqrtTrunc r (piT r (ZMod r) * u₀)) =
      invSqrtTrunc r (piT r (UAbar r A) * incTruncR r A u₀) := by
  obtain ⟨hw, ⟨z, hz⟩⟩ := invSqrtTrunc_spec r h3 u₀
  apply invSqrtTrunc_unique r h3
  · have h := congrArg (incTruncR r A) hw
    simpa only [map_mul, map_pow, map_add, map_one, incTruncR_piT] using h
  · exact ⟨incTruncR r A z, by
      have h := congrArg (incTruncR r A) hz
      simpa only [map_add, map_one, map_mul, incTruncR_piT] using h⟩

/-- Lemma 9.9 over `OR r` (`modR`). -/
theorem modR_cuspX_and_Y (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0) (t₀ : OR r) :
    let ξ_bar := modR r h3 (lamO r * t₀)
    let η := logTrunc r ((-((A : ZMod r)⁻¹)) • ξ_bar)
    modR r h3 (-(A : OR r) + lamO r * t₀) = (-(A : ZMod r)) • expTrunc r η ∧
      modR r h3 (cuspYOR r h3 A hA0 t₀) =
        algebraMap (ZMod r) _ (fermatQuotient r A : ZMod r) + η -
          algebraMap (ZMod r) _ ((coeffPi r 1 η) ^ r) * piT r (ZMod r) := by
  intro ξ_bar η
  have hη : incTruncR r A η =
      logTrunc r ((-((A : ZMod r)⁻¹)) •
        modRL r h3 A (AdjoinRoot.of _ (lamO r) * AdjoinRoot.of _ t₀)) := by
    dsimp only [η, ξ_bar]
    rw [incTruncR_logTrunc, Algebra.smul_def, map_mul, incTruncR_of, ← Algebra.smul_def,
      ← map_mul (AdjoinRoot.of _), modRL_ofOR]
  constructor
  · apply incTruncR_injective r A
    have hx := modRL_cuspX r h3 A hA0 (AdjoinRoot.of _ t₀)
    dsimp only at hx
    rw [← hη] at hx
    have hlhs : incTruncR r A (modR r h3 (-(A : OR r) + lamO r * t₀)) =
        modRL r h3 A (-(A : OL r A) + AdjoinRoot.of _ (lamO r) * AdjoinRoot.of _ t₀) := by
      have hofA : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (A : OR r) = (A : OL r A) :=
        map_intCast _ A
      rw [← modRL_ofOR, map_add, map_neg, hofA, map_mul]
    rw [hlhs, hx, Algebra.smul_def, Algebra.smul_def, map_mul, incTruncR_of, incTruncR_expTrunc]
  · apply incTruncR_injective r A
    have hy := modRL_cuspY r h3 A hA0 (AdjoinRoot.of _ t₀)
    dsimp only at hy
    rw [← hη, ← ofOR_cuspYOR, modRL_ofOR] at hy
    rw [hy, map_sub, map_add, incTruncR_of, map_mul, incTruncR_of, incTruncR_piT]
    congr 2
    have hc1 : coeffPi r 1 (incTruncR r A η) = algebraMap (ZMod r) (UAbar r A) (coeffPi r 1 η) :=
      coeffPi_incTruncR r A (by omega) η
    rw [hc1, ← map_pow, IsScalarTower.algebraMap_apply (ZMod r) (UAbar r A) (TruncR r (UAbar r A))]

/-- General formal-model `TubeDatum` constructor from Lemma 9 (`lemma9_differential`). -/
noncomputable def formalTubeDatum (h7 : 7 ≤ r) {k_alg : Type} [CommRing k_alg]
    [Algebra (ZMod r) k_alg] (q₀ : ZMod r) (hq₀ : q₀ ≠ 0) (δ : ZMod r)
    (T : k_alg →ₗ[ZMod r] ZMod r) (η₀ : TruncR r k_alg) (a : k_alg)
    (hT : ∀ d, T ((coeffPi r 1 (piT r k_alg * η₀)) ^ d) = -δ * T (a ^ d))
    (n : ℕ) (c : ℕ → ZMod r) (hc : ∀ j < n, c j = 0) :
    TubeDatum r q₀ δ n := by
  have h3 : 3 ≤ r := by omega
  let η : TruncR r k_alg := piT r k_alg * η₀
  let e₁ : k_alg := coeffPi r 1 η
  let y_tail : TruncR r k_alg := η₀ - algebraMap k_alg (TruncR r k_alg) a
  let W_ser : TruncR r k_alg := invSqrtTrunc r (piT r k_alg * (q₀⁻¹ • y_tail))
  let V_ser : TruncR r k_alg := q₀⁻¹ • W_ser ^ 2
  let Φ_ser : ℕ → TruncR r k_alg := fun m =>
    expTrunc r ((m : ZMod r) • η) * W_ser *
      ∑ k ∈ range ((r - 1) / 2 + 1), algebraMap (ZMod r) (TruncR r k_alg) (sCoeff r m k) * V_ser ^ k
  let red := redTruncR r h3 (k := k_alg)
  let der := derivTruncR r h3 (k := k_alg)
  let Q_B : TruncN (r - 2) k_alg :=
    red W_ser * (der η - algebraMap k_alg (TruncN (r - 2) k_alg) a)
  let U : ℕ → k_alg[X] := fun d =>
    ∑ j ∈ range (d + 1),
      C (coeffN (r - 2) d (red ((((j ! : ℕ) : ZMod r)⁻¹) • η ^ j) * Q_B)) * X ^ j
  refine
    { k := k_alg
      T := T
      a := a
      e₁ := e₁
      c := c
      Φ := fun m d => coeffPi r d (Φ_ser m)
      U := U
      T_pow := hT
      c_zero := hc
      U_natDegree := ?_
      U_coeff := ?_
      Φ_zero := ?_
      Φ_succ := ?_ }
  · intro d _
    dsimp only [U]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun j hj => ?_⟩
    exact natDegree_C_mul_X_pow_le _ _ |>.trans (Nat.lt_succ_iff.mp (mem_range.mp hj))
  · intro d hd
    have hd_lt : d < r - 2 := by omega
    have hpos2 : 0 < r - 2 := by omega
    dsimp only [U]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    simp only [mem_range, Nat.lt_succ_self, ↓reduceIte]
    have hdfac : ((d ! : ℕ) : ZMod r) ≠ 0 := factorial_ne_zero' (by omega)
    have hmul_fac : (d ! : k_alg) *
        coeffN (r - 2) d (red ((((d ! : ℕ) : ZMod r)⁻¹) • η ^ d) * Q_B) =
        coeffN (r - 2) d (red (η ^ d) * Q_B) := by
      have h1 : (d ! : k_alg) = algebraMap (ZMod r) k_alg (d ! : ZMod r) := by rw [map_natCast]
      rw [h1, ← Algebra.smul_def, ← LinearMap.map_smul_of_tower, ← smul_mul_assoc,
        ← AlgHom.map_smul_of_tower, smul_smul, mul_inv_cancel₀ hdfac, one_smul]
    rw [hmul_fac]
    have hred_η : red η = piN (r - 2) k_alg * red η₀ := by
      dsimp only [η, red]; rw [map_mul, redTruncR_piT]
    have hpow_η : red (η ^ d) * Q_B = piN (r - 2) k_alg ^ d * (red η₀ ^ d * Q_B) := by
      rw [map_pow, hred_η, mul_pow, mul_assoc]
    have hlead : coeffN (r - 2) d (piN (r - 2) k_alg ^ d * (red η₀ ^ d * Q_B)) =
        coeffN (r - 2) 0 (red η₀ ^ d * Q_B) := by
      rw [coeffN_mul (r - 2) hd_lt]
      rw [sum_eq_single d (fun i hi_mem hi => by
        have hi_lt : i < r - 2 := by have := mem_range.mp hi_mem; omega
        rw [coeffN_piN_pow (r - 2) hi_lt, if_neg hi, zero_mul])
        (fun h => absurd (mem_range.mpr (Nat.lt_succ_self d)) h)]
      rw [coeffN_piN_pow (r - 2) hd_lt]
      simp only [↓reduceIte, Nat.sub_self, one_mul]
    rw [hpow_η, hlead, coeffN_zero_mul (r - 2) hpos2]
    have hη0_0 : coeffN (r - 2) 0 (red η₀) = e₁ := by
      rw [coeffN_redTruncR r h3 hpos2]
      dsimp only [e₁, η, coeffPi, piT]
      rw [coeffN_mul (r - 1) (by omega), Finset.sum_range_succ, Finset.sum_range_one,
        ← pow_one (piN (r - 1) k_alg),
        coeffN_piN_pow (r - 1) (by omega), coeffN_piN_pow (r - 1) (by omega)]
      simp
    have hpow0_all : ∀ k : ℕ, coeffN (r - 2) 0 (red η₀ ^ k) = e₁ ^ k := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, coeffN_one (r - 2) hpos2]
        simp only [↓reduceIte]
      | succ k ih =>
        rw [pow_succ, pow_succ, coeffN_zero_mul (r - 2) hpos2, ih, hη0_0]
    have hpow0 : coeffN (r - 2) 0 (red η₀ ^ d) = e₁ ^ d := hpow0_all d
    have hQ0 : coeffN (r - 2) 0 Q_B = e₁ - a := by
      dsimp only [Q_B]
      rw [coeffN_zero_mul (r - 2) hpos2]
      obtain ⟨-, ⟨z_W, hz_W⟩⟩ := invSqrtTrunc_spec r h3 (q₀⁻¹ • y_tail)
      have hW0 : coeffN (r - 2) 0 (red W_ser) = 1 := by
        rw [coeffN_redTruncR r h3 hpos2]
        dsimp only [W_ser]
        rw [hz_W, coeffPi, map_add, coeffN_one (r - 1) (by omega),
          coeffN_zero_mul (r - 1) (by omega), piT, ← pow_one (piN (r - 1) k_alg),
          coeffN_piN_pow (r - 1) (by omega)]
        simp
      have hdη0 : coeffN (r - 2) 0 (der η - algebraMap k_alg _ a) = e₁ - a := by
        rw [map_sub, coeffN_derivTruncR r h3 hpos2, coeffN_of (r - 2) hpos2]
        simp [e₁]
      rw [hW0, hdη0, one_mul]
    rw [hpow0, hQ0]
  · intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
    have hm0 : (m : ZMod r) ≠ 0 := natCast_ne_zero' hm1 (by omega)
    have hpos : 0 < r - 1 := by omega
    dsimp only [Φ_ser]
    rw [coeffPi, coeffN_zero_mul (r - 1) hpos, coeffN_zero_mul (r - 1) hpos]
    have hE0 : coeffN (r - 1) 0 (expTrunc r ((m : ZMod r) • η)) = 1 := by
      dsimp only [η]
      rw [← mul_smul_comm]
      unfold expTrunc expTruncN
      obtain ⟨M, hM⟩ : ∃ M, r - 1 = M + 1 := ⟨r - 2, by omega⟩
      rw [show range (r - 1) = range (M + 1) by rw [hM], sum_range_succ', pow_zero,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, coeffN_one (r - 1) hpos,
        map_sum]
      simp only [↓reduceIte]
      have hz : ∑ k ∈ range M, coeffN (r - 1) 0 (((((k + 1)! : ℕ) : ZMod r)⁻¹) •
          (piT r k_alg * ((m : ZMod r) • η₀)) ^ (k + 1)) = 0 :=
        sum_eq_zero fun k _ => by
          rw [LinearMap.map_smul_of_tower, mul_pow, coeffN_zero_mul (r - 1) hpos, piT,
            coeffN_piN_pow (r - 1) hpos]
          simp
      rw [hz, zero_add]
    obtain ⟨-, ⟨z_W, hz_W⟩⟩ := invSqrtTrunc_spec r h3 (q₀⁻¹ • y_tail)
    have hW0 : coeffN (r - 1) 0 W_ser = 1 := by
      dsimp only [W_ser]
      rw [hz_W, map_add, coeffN_one (r - 1) hpos, coeffN_zero_mul (r - 1) hpos, piT,
        ← pow_one (piN (r - 1) k_alg), coeffN_piN_pow (r - 1) hpos]
      simp
    have hV0 : ∀ k : ℕ, coeffN (r - 1) 0 (V_ser ^ k) =
        algebraMap (ZMod r) k_alg ((q₀⁻¹) ^ k) := by
      intro k
      induction k with
      | zero => simp [coeffN_one (r - 1) hpos]
      | succ k ih =>
        rw [pow_succ, pow_succ, coeffN_zero_mul (r - 1) hpos, ih,
          map_mul (algebraMap (ZMod r) k_alg)]
        congr 1
        dsimp only [V_ser]
        rw [LinearMap.map_smul_of_tower, sq, coeffN_zero_mul (r - 1) hpos, hW0, mul_one,
          Algebra.smul_def, mul_one]
    rw [hE0, hW0, mul_one, one_mul, map_sum]
    have hsum_eq : ∑ k ∈ range ((r - 1) / 2 + 1),
        coeffN (r - 1) 0 (algebraMap (ZMod r) (TruncR r k_alg) (sCoeff r m k) * V_ser ^ k) =
        algebraMap (ZMod r) k_alg (∑ k ∈ range ((r - 1) / 2 + 1), sCoeff r m k * (q₀⁻¹) ^ k) := by
      rw [map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeffN_zero_mul (r - 1) hpos, hV0 k,
        IsScalarTower.algebraMap_apply (ZMod r) k_alg (TruncR r k_alg),
        coeffN_of (r - 1) hpos]
      simp only [↓reduceIte, map_mul]
    rw [hsum_eq]
    congr 1
    rw [sum_range_succ', sCoeff, pochHalf, Icc_eq_empty_of_lt Nat.zero_lt_one, prod_empty,
      one_mul, zero_add, pow_one, pow_zero, mul_one, add_comm,
      ← sum_Icc_one_eq_sum_range' (fun k => sCoeff r m k * q₀⁻¹ ^ k), Rq]
    have hsum_Icc : ∑ k ∈ Icc 1 ((r - 1) / 2), sCoeff r m k * (q₀⁻¹) ^ k =
        (m : ZMod r)⁻¹ * ∑ k ∈ Icc 1 ((r - 1) / 2), pochHalf r k * ((q₀ * (m : ZMod r))⁻¹) ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      unfold sCoeff
      rw [pow_succ', mul_inv, mul_pow]
      ring
    rw [hsum_Icc]; ring
  · intro m hm d hd
    obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
    have hm0 : (m : ZMod r) ≠ 0 := natCast_ne_zero' hm1 (by omega)
    have hd_lt : d < r - 2 := by omega
    let Y_ser : TruncR r k_alg := algebraMap (ZMod r) _ q₀ + piT r k_alg * y_tail
    have hY_q : q₀⁻¹ • Y_ser = 1 + piT r k_alg * (q₀⁻¹ • y_tail) := by
      dsimp only [Y_ser]
      rw [smul_add, mul_smul_comm, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hq₀, map_one]
    obtain ⟨hW_sq, -⟩ := invSqrtTrunc_spec r h3 (q₀⁻¹ • y_tail)
    have hWY : W_ser ^ 2 * Y_ser = algebraMap (ZMod r) _ q₀ := by
      dsimp only [W_ser]
      rw [← hY_q] at hW_sq
      calc invSqrtTrunc r (piT r k_alg * (q₀⁻¹ • y_tail)) ^ 2 * Y_ser
          = q₀ • (invSqrtTrunc r (piT r k_alg * (q₀⁻¹ • y_tail)) ^ 2 * (q₀⁻¹ • Y_ser)) := by
              rw [mul_smul_comm q₀⁻¹ _ Y_ser, smul_smul, mul_inv_cancel₀ hq₀, one_smul]
        _ = algebraMap (ZMod r) _ q₀ := by rw [hW_sq, Algebra.smul_def, mul_one]
    have hVY : V_ser * Y_ser = 1 := by
      dsimp only [V_ser]
      rw [smul_mul_assoc, hWY, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hq₀, map_one]
    let Wi_ser : TruncR r k_alg := (q₀⁻¹ • Y_ser) * W_ser
    have hWWi : W_ser * Wi_ser = 1 := by
      dsimp only [Wi_ser, W_ser]
      rw [← hY_q] at hW_sq
      calc invSqrtTrunc r (piT r k_alg * (q₀⁻¹ • y_tail)) *
              ((q₀⁻¹ • Y_ser) * invSqrtTrunc r (piT r k_alg * (q₀⁻¹ • y_tail)))
          = invSqrtTrunc r (piT r k_alg * (q₀⁻¹ • y_tail)) ^ 2 * (q₀⁻¹ • Y_ser) := by ring
        _ = 1 := hW_sq
    have hY_eq : Y_ser = algebraMap (ZMod r) _ q₀ + η -
        algebraMap k_alg _ a * piT r k_alg := by
      dsimp only [Y_ser, y_tail, η]; ring
    have hdY : der Y_ser = der η - algebraMap k_alg _ a := by
      dsimp only [der]
      rw [hY_eq, map_sub, map_add,
        IsScalarTower.algebraMap_apply (ZMod r) k_alg (TruncR r k_alg),
        derivTruncR_of r h3, zero_add]
      congr 1
      rw [derivTruncR_mul r h3, derivTruncR_of r h3, zero_mul, zero_add,
        derivTruncR_piT r h3, mul_one]
      simp [redTruncR]
    have r1 : red V_ser * red Y_ser = 1 := by
      rw [← map_mul, hVY, map_one]
    have r3 : der V_ser * red Y_ser + red V_ser * (der η - algebraMap k_alg _ a) = 0 := by
      have h := congrArg der hVY
      dsimp only [der] at h
      rw [derivTruncR_mul r h3, derivTruncR_one r h3] at h
      dsimp only [der, red] at hdY ⊢
      rw [← hdY]; exact h
    have r4 : 2 * red W_ser * der W_ser * red Y_ser +
        red W_ser * red W_ser * (der η - algebraMap k_alg _ a) = 0 := by
      have h := congrArg der hWY
      dsimp only [der] at h
      rw [derivTruncR_mul r h3, derivTruncR_pow r h3,
        IsScalarTower.algebraMap_apply (ZMod r) k_alg (TruncR r k_alg),
        derivTruncR_of r h3] at h
      dsimp only [der, red] at hdY ⊢
      rw [← hdY]
      simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Algebra.smul_def, map_ofNat,
        sq, map_mul, mul_assoc] using h
    have r5 : red W_ser * red Wi_ser = 1 := by
      rw [← map_mul, hWWi, map_one]
    have r6 : der (expTrunc r ((m : ZMod r) • η)) =
        (m : TruncN (r - 2) k_alg) * der η * red (expTrunc r ((m : ZMod r) • η)) := by
      dsimp only [der, red, η]
      rw [← mul_smul_comm, deriv_expTrunc r h3, mul_smul_comm, LinearMap.map_smul_of_tower,
        Algebra.smul_def,
        IsScalarTower.algebraMap_apply (ZMod r) k_alg (TruncN (r - 2) k_alg),
        map_natCast, map_natCast]
    have hdiff := lemma9_differential (ℓ := r) (B := TruncN (r - 2) k_alg) (by omega) hm0
      (red (expTrunc r ((m : ZMod r) • η))) (der (expTrunc r ((m : ZMod r) • η)))
      (red W_ser) (der W_ser) (red Wi_ser) (red V_ser) (der V_ser) (red Y_ser)
      (der η) (algebraMap k_alg _ a) r1 r3 r4 r5 r6
    have hsum_red : ∀ k : ℕ,
        redTruncR r h3 (algebraMap (ZMod r) (TruncR r k_alg) (sCoeff r m k) * V_ser ^ k) =
          algebraMap (ZMod r) (TruncN (r - 2) k_alg) (sCoeff r m k) *
            redTruncR r h3 V_ser ^ k := fun k => by
      rw [map_mul, map_pow, IsScalarTower.algebraMap_apply (ZMod r) k_alg (TruncR r k_alg),
        AlgHom.commutes, ← IsScalarTower.algebraMap_apply (ZMod r) k_alg (TruncN (r - 2) k_alg)]
    have hredΦ : red (Φ_ser m) =
        red (expTrunc r ((m : ZMod r) • η)) * red W_ser *
          ∑ k ∈ range ((r - 1) / 2 + 1),
            algebraMap (ZMod r) (TruncN (r - 2) k_alg) (sCoeff r m k) * red V_ser ^ k := by
      dsimp only [Φ_ser, red]
      rw [map_mul, map_mul, map_sum]
      simp_rw [hsum_red]
    have hdΦ : der (Φ_ser m) =
        der (expTrunc r ((m : ZMod r) • η)) * red W_ser *
          (∑ k ∈ range ((r - 1) / 2 + 1),
            algebraMap (ZMod r) (TruncN (r - 2) k_alg) (sCoeff r m k) * red V_ser ^ k)
        + red (expTrunc r ((m : ZMod r) • η)) * der W_ser *
          (∑ k ∈ range ((r - 1) / 2 + 1),
            algebraMap (ZMod r) (TruncN (r - 2) k_alg) (sCoeff r m k) * red V_ser ^ k)
        + red (expTrunc r ((m : ZMod r) • η)) * red W_ser *
          ((∑ k ∈ range ((r - 1) / 2 + 1),
            algebraMap (ZMod r) (TruncN (r - 2) k_alg) (sCoeff r m k) *
              ((k : TruncN (r - 2) k_alg) * red V_ser ^ (k - 1))) * der V_ser) := by
      dsimp only [Φ_ser, der, red]
      rw [derivTruncR_mul r h3, derivTruncR_mul r h3, add_mul, map_mul, map_sum, map_sum,
        Finset.sum_mul]
      simp_rw [hsum_red]
      congr 1
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [← Algebra.smul_def, LinearMap.map_smul_of_tower, derivTruncR_pow r h3,
        Algebra.smul_def, Algebra.smul_def, map_natCast]
      ring
    rw [← hdΦ, ← hredΦ, mul_assoc (red (expTrunc r ((m : ZMod r) • η))),
      show red W_ser * (der η - algebraMap k_alg _ a) = Q_B from rfl] at hdiff
    have hc_diff := congrArg (coeffN (r - 2) d) hdiff
    rw [map_add] at hc_diff
    have hlhs_c : coeffN (r - 2) d (der (Φ_ser m)) =
        ((d + 1 : ℕ) : k_alg) * coeffPi r (d + 1) (Φ_ser m) :=
      coeffN_derivTruncR r h3 hd_lt (Φ_ser m)
    have hrhs1 : coeffN (r - 2) d ((m : TruncN (r - 2) k_alg) * algebraMap k_alg _ a *
        red (Φ_ser m)) = (m : k_alg) * a * coeffPi r d (Φ_ser m) := by
      have hsm : (m : TruncN (r - 2) k_alg) * algebraMap k_alg _ a * red (Φ_ser m) =
          ((m : k_alg) * a) • red (Φ_ser m) := by
        rw [Algebra.smul_def ((m : k_alg) * a),
          map_mul (algebraMap k_alg (TruncN (r - 2) k_alg)),
          map_natCast (algebraMap k_alg (TruncN (r - 2) k_alg))]
      rw [hsm, LinearMap.map_smul, coeffN_redTruncR r h3 hd_lt, smul_eq_mul]
    have hrhs2 : coeffN (r - 2) d (red (expTrunc r ((m : ZMod r) • η)) * Q_B) =
        (U d).eval (m : k_alg) := by
      dsimp only [U]
      rw [eval_finsetSum]
      unfold expTrunc expTruncN
      rw [map_sum, Finset.sum_mul, map_sum]
      have hsplit_sum : range (r - 1) = range (d + 1) ∪ Ico (d + 1) (r - 1) := by
        ext j; simp only [mem_range, mem_union, mem_Ico]; omega
      rw [hsplit_sum, sum_union (disjoint_iff_ne.mpr fun i hi j hj => by
        simp only [mem_range, mem_Ico] at hi hj; omega)]
      have htail0 : ∑ j ∈ Ico (d + 1) (r - 1),
          coeffN (r - 2) d (red ((((j ! : ℕ) : ZMod r)⁻¹) • ((m : ZMod r) • η) ^ j) * Q_B) = 0 :=
        sum_eq_zero fun j hj => by
          have hj_gt : d + 1 ≤ j := (mem_Ico.mp hj).1
          dsimp only [η, red]
          rw [smul_pow, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower,
            smul_mul_assoc, smul_mul_assoc,
            LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
            map_pow (redTruncR r h3), map_mul (redTruncR r h3), redTruncR_piT,
            mul_pow, mul_assoc, coeffN_mul (r - 2) hd_lt]
          have hz : ∑ i ∈ range (d + 1), coeffN (r - 2) i (piN (r - 2) k_alg ^ j) *
              coeffN (r - 2) (d - i) (redTruncR r h3 η₀ ^ j * Q_B) = 0 :=
            sum_eq_zero fun i hi => by
              have hi' := mem_range.mp hi
              have hi_lt : i < r - 2 := by omega
              rw [coeffN_piN_pow (r - 2) hi_lt, if_neg (by omega), zero_mul]
          rw [hz, smul_zero, smul_zero]
      rw [htail0, add_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, smul_pow, smul_comm (((j ! : ℕ) : ZMod r)⁻¹),
        AlgHom.map_smul_of_tower, smul_mul_assoc]
      have hmj : (((m : ZMod r) ^ j) •
          (red ((((j ! : ℕ) : ZMod r)⁻¹) • η ^ j) * Q_B)) =
          ((m : k_alg) ^ j) • (red ((((j ! : ℕ) : ZMod r)⁻¹) • η ^ j) * Q_B) := by
        have hm_eq : algebraMap (ZMod r) (TruncN (r - 2) k_alg) ((m : ZMod r) ^ j) =
            algebraMap k_alg (TruncN (r - 2) k_alg) ((m : k_alg) ^ j) := by
          rw [IsScalarTower.algebraMap_apply (ZMod r) k_alg (TruncN (r - 2) k_alg),
            map_pow, map_natCast, map_pow, map_natCast]
        rw [Algebra.smul_def ((m : ZMod r) ^ j), Algebra.smul_def ((m : k_alg) ^ j), hm_eq]
      rw [hmj, LinearMap.map_smul, smul_eq_mul, mul_comm]
    rw [hlhs_c, hrhs1, hrhs2] at hc_diff
    exact hc_diff

/-- Unit in `(ZMod r)ˣ` attached to `m ∈ Icc 1 ((r - 1) / 2)`. -/
def unitOfMemHalf {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) : (ZMod r)ˣ :=
  Units.mk0 (m : ZMod r) (by
    obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
    have := hr.out.two_le
    exact natCast_ne_zero' hm1 (by omega))

@[simp] theorem coe_unitOfMemHalf {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) :
    ((unitOfMemHalf r hm : (ZMod r)ˣ) : ZMod r) = (m : ZMod r) := rfl

/-- Explicit `TubeDatum` for a cusp series in `OR r` (`δ = -1`). -/
theorem cuspTubeDatumNeg (h7 : 7 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (t₀ : OR r) (n : ℕ) (p : OR r) (κ : ZMod r) :
    ∃ td : TubeDatum r (fermatQuotient r A : ZMod r) (-1) n,
      ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
        κ * coeffPi r ((r - 1) / 2)
          (modR r (by omega) (sOR r (by omega) (unitOfMemHalf r hm) (lamO r ^ n * p) *
            cuspSeriesOR r (by omega) A hA0 hq t₀ m)) =
          td.vec (A : ZMod r) m := by
  have h3 : 3 ≤ r := by omega
  set q₀ : ZMod r := (fermatQuotient r A : ZMod r)
  set f : OR r := lamO r ^ n * p
  set c : ℕ → ZMod r := fun j => κ * coeffPi r j (modR r h3 f)
  have hc_zero : ∀ j < n, c j = 0 := by
    intro j hj
    dsimp only [c, f]
    rw [map_mul, map_pow, modR_lamO r h3]
    by_cases hj_lt : j < r - 1
    · have hpow : (-(piT r (ZMod r) * psiTrunc r)) ^ n * modR r h3 p =
          piT r (ZMod r) ^ n * ((-psiTrunc r) ^ n * modR r h3 p) := by ring
      rw [hpow, coeffPi, coeffN_mul (r - 1) hj_lt]
      have hz : ∑ i ∈ range (j + 1), coeffN (r - 1) i (piT r (ZMod r) ^ n) *
          coeffN (r - 1) (j - i) ((-psiTrunc r) ^ n * modR r h3 p) = 0 :=
        sum_eq_zero fun i hi => by
          have hi' := mem_range.mp hi
          have hi_lt : i < r - 1 := by omega
          rw [piT, coeffN_piN_pow (r - 1) hi_lt, if_neg (by omega), zero_mul]
      rw [hz, mul_zero]
    · rw [coeffPi, coeffN_of_ge (r - 1) (by omega) (by omega), mul_zero]
  set ξ_bar := modR r h3 (lamO r * t₀)
  set η := logTrunc r ((-((A : ZMod r)⁻¹)) • ξ_bar)
  have hη_pi : ∃ η₀ : TruncR r (ZMod r), η = piT r (ZMod r) * η₀ := by
    dsimp only [η, logTrunc, ξ_bar]
    have hξ : (-((A : ZMod r)⁻¹)) • modR r h3 (lamO r * t₀) =
        piT r (ZMod r) * ((-((A : ZMod r)⁻¹)) • (-psiTrunc r * modR r h3 t₀)) := by
      rw [map_mul, modR_lamO r h3, mul_smul_comm]
      congr 1; ring
    refine ⟨∑ j ∈ Icc 1 (r - 2), ((-1 : ZMod r) ^ (j - 1) * (j : ZMod r)⁻¹) •
      (((-((A : ZMod r)⁻¹)) • (-psiTrunc r * modR r h3 t₀)) *
        ((-((A : ZMod r)⁻¹)) • modR r h3 (lamO r * t₀)) ^ (j - 1)), ?_⟩
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 := (mem_Icc.1 hj).1
    rw [mul_smul_comm, ← mul_assoc, ← hξ, ← pow_succ', Nat.sub_add_cancel hj1]
  obtain ⟨η₀, hη₀⟩ := hη_pi
  set e₁ : ZMod r := coeffPi r 1 (piT r (ZMod r) * η₀)
  have hT_pow : ∀ d, (LinearMap.id : ZMod r →ₗ[ZMod r] ZMod r) (e₁ ^ d) =
      -(-1 : ZMod r) * (LinearMap.id : ZMod r →ₗ[ZMod r] ZMod r) ((e₁ ^ r) ^ d) := by
    intro d
    rw [ZMod.pow_card]; simp
  let td := formalTubeDatum r h7 q₀ hq (-1) (LinearMap.id : ZMod r →ₗ[ZMod r] ZMod r)
    η₀ (e₁ ^ r) hT_pow n c hc_zero
  refine ⟨td, fun m hm => ?_⟩
  obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
  have hm0 : (m : ZMod r) ≠ 0 := natCast_ne_zero' hm1 (by omega)
  obtain ⟨hx_mod, hy_mod⟩ := modR_cuspX_and_Y r h3 A hA0 t₀
  rw [← show η = logTrunc r ((-((A : ZMod r)⁻¹)) • modR r h3 (lamO r * t₀)) from rfl] at hx_mod hy_mod
  -- Match modR(cuspInvSqrtOR) with W_ser in formalTubeDatum
  set iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  have hY_arg : piT r (ZMod r) * (-psiTrunc r * modR r h3 (iq • cuspYORRem r h3 A hA0 t₀)) =
      piT r (ZMod r) * (q₀⁻¹ • (η₀ - algebraMap (ZMod r) _ (e₁ ^ r))) := by
    have h1 : 1 + piT r (ZMod r) * (-psiTrunc r * modR r h3 (iq • cuspYORRem r h3 A hA0 t₀)) =
        q₀⁻¹ • modR r h3 (cuspYOR r h3 A hA0 t₀) := by
      have hY := congrArg (modR r h3) (cuspYOR_eq_add_lam r h3 A hA0 t₀)
      rw [map_add, map_intCast, map_mul, modR_lamO r h3] at hY
      have hiq : modR r h3 (iq • cuspYORRem r h3 A hA0 t₀) =
          q₀⁻¹ • modR r h3 (cuspYORRem r h3 A hA0 t₀) := by
        rw [Algebra.smul_def, map_mul]
        change modR r h3 (AdjoinRoot.of _ iq) * _ = _
        rw [modR_of, toZMod_padicInv, map_intCast PadicInt.toZMod (fermatQuotient r A),
          Algebra.smul_def]
      rw [hiq, hY, smul_add]
      have hfq1 : q₀⁻¹ • (fermatQuotient r A : TruncR r (ZMod r)) = 1 := by
        rw [← map_intCast (algebraMap (ZMod r) (TruncR r (ZMod r))) (fermatQuotient r A),
          Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hq, map_one]
      rw [hfq1]
      simp only [Algebra.smul_def]
      ring
    have h2 : 1 + piT r (ZMod r) * (q₀⁻¹ • (η₀ - algebraMap (ZMod r) _ (e₁ ^ r))) =
        q₀⁻¹ • modR r h3 (cuspYOR r h3 A hA0 t₀) := by
      rw [hy_mod]
      have he1 : coeffPi r 1 η = e₁ := by dsimp only [e₁]; rw [← hη₀]
      rw [he1, hη₀]
      simp only [smul_sub, smul_add]
      have hfq1 : q₀⁻¹ • algebraMap (ZMod r) (TruncR r (ZMod r)) (fermatQuotient r A : ZMod r) = 1 := by
        rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hq, map_one]
      rw [hfq1]
      simp only [Algebra.smul_def]
      ring
    exact add_left_cancel (h1.trans h2.symm)
  have hW_mod : modR r h3 (cuspInvSqrtOR r h3 A hA0 hq t₀) =
      invSqrtTrunc r (piT r (ZMod r) * (q₀⁻¹ • (η₀ - algebraMap (ZMod r) _ (e₁ ^ r)))) := by
    unfold cuspInvSqrtOR
    rw [modR_invSqrtOR r h3, hY_arg]
  have hser_mod : modR r h3 (cuspSeriesOR r h3 A hA0 hq t₀ m) =
      (-(A : ZMod r)) ^ m • (expTrunc r ((m : ZMod r) • (piT r (ZMod r) * η₀)) *
        invSqrtTrunc r (piT r (ZMod r) * (q₀⁻¹ • (η₀ - algebraMap (ZMod r) _ (e₁ ^ r)))) *
        ∑ k ∈ range ((r - 1) / 2 + 1),
          algebraMap (ZMod r) _ (sCoeff r m k) *
            (q₀⁻¹ • invSqrtTrunc r
              (piT r (ZMod r) * (q₀⁻¹ • (η₀ - algebraMap (ZMod r) _ (e₁ ^ r)))) ^ 2) ^ k) := by
    unfold cuspSeriesOR
    have hexp_pow : expTrunc r (piT r (ZMod r) * η₀) ^ m =
        expTrunc r ((m : ZMod r) • (piT r (ZMod r) * η₀)) := by
      unfold expTrunc piT
      rw [expTruncN_pow r (by omega) (by omega) η₀ m, mul_smul_comm]
    rw [map_mul, map_mul, map_pow, hx_mod, hW_mod, hη₀, smul_pow,
      hexp_pow, ← mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    congr 2
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    have hc_of : ∀ z : ℤ_[r], modR r h3 (algebraMap ℤ_[r] (OR r) z) =
        algebraMap (ZMod r) (TruncR r (ZMod r)) (PadicInt.toZMod z) := fun z => by
      change modR r h3 (AdjoinRoot.of _ z) = _
      rw [modR_of]
    rw [Algebra.smul_def, map_mul, hc_of, map_mul, toZMod_pochHalfPadic, map_pow,
      toZMod_padicInvNat r hm0, map_pow, Algebra.smul_def, map_mul (modR r h3), hc_of,
      toZMod_padicInv, map_intCast PadicInt.toZMod (fermatQuotient r A), map_pow, hW_mod]
    simp only [Algebra.smul_def, sCoeff, q₀]
  have hg_lt : (r - 1) / 2 < r - 1 := by omega
  rw [map_mul, modR_sOR r h3, coe_unitOfMemHalf, hser_mod, mul_smul_comm, LinearMap.map_smul,
    coeffPi, coeffN_mul (r - 1) hg_lt]
  dsimp only [TubeDatum.vec, tubeVec, td, formalTubeDatum]
  simp only [LinearMap.id_apply, smul_eq_mul]
  calc κ * ((-(A : ZMod r)) ^ m * ∑ i ∈ range ((r - 1) / 2 + 1),
          coeffN (r - 1) i (scalePiN (r - 1) (m : ZMod r) (modR r h3 f)) *
            coeffN (r - 1) ((r - 1) / 2 - i) _)
      = (-(A : ZMod r)) ^ m * ∑ i ∈ range ((r - 1) / 2 + 1),
          κ * (coeffN (r - 1) i (scalePiN (r - 1) (m : ZMod r) (modR r h3 f)) *
            coeffN (r - 1) ((r - 1) / 2 - i) _) := by rw [← mul_sum]; ring
    _ = _ := by
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi_lt : i < r - 1 := by have := mem_range.mp hi; omega
      rw [coeffN_scalePiN (r - 1) hi_lt]
      dsimp only [c, coeffPi]
      ring

/-- Explicit `TubeDatum` for the `s`-part of a cusp series in `OL r A` (`δ = +1`). -/
theorem cuspTubeDatumPos (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (t : OL r A) (n : ℕ) (p : OR r) (κ : ZMod r) :
    let hA0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
    ∃ td : TubeDatum r (fermatQuotient r A : ZMod r) 1 n,
      ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
        κ * coeffPi r ((r - 1) / 2)
          (modR r (by omega) (sOR r (by omega) (unitOfMemHalf r hm) (lamO r ^ n * p) *
            OL.im r A (cuspSeriesOL r (by omega) A hA0 hq t m))) =
          td.vec (A : ZMod r) m := by
  intro hA0
  have h3 : 3 ≤ r := by omega
  set q₀ : ZMod r := (fermatQuotient r A : ZMod r)
  set f : OR r := lamO r ^ n * p
  set c : ℕ → ZMod r := fun j => κ * coeffPi r j (modR r h3 f)
  have hc_zero : ∀ j < n, c j = 0 := by
    intro j hj
    dsimp only [c, f]
    rw [map_mul, map_pow, modR_lamO r h3]
    by_cases hj_lt : j < r - 1
    · have hpow : (-(piT r (ZMod r) * psiTrunc r)) ^ n * modR r h3 p =
          piT r (ZMod r) ^ n * ((-psiTrunc r) ^ n * modR r h3 p) := by ring
      rw [hpow, coeffPi, coeffN_mul (r - 1) hj_lt]
      have hz : ∑ i ∈ range (j + 1), coeffN (r - 1) i (piT r (ZMod r) ^ n) *
          coeffN (r - 1) (j - i) ((-psiTrunc r) ^ n * modR r h3 p) = 0 :=
        sum_eq_zero fun i hi => by
          have hi' := mem_range.mp hi
          have hi_lt : i < r - 1 := by omega
          rw [piT, coeffN_piN_pow (r - 1) hi_lt, if_neg (by omega), zero_mul]
      rw [hz, mul_zero]
    · rw [coeffPi, coeffN_of_ge (r - 1) (by omega) (by omega), mul_zero]
  set ξ_bar := modRL r h3 A (AdjoinRoot.of _ (lamO r) * t)
  set η := logTrunc r ((-((A : ZMod r)⁻¹)) • ξ_bar)
  have hη_pi : ∃ η₀ : TruncR r (UAbar r A), η = piT r (UAbar r A) * η₀ := by
    dsimp only [η, logTrunc, ξ_bar]
    have hξ : (-((A : ZMod r)⁻¹)) • modRL r h3 A (AdjoinRoot.of _ (lamO r) * t) =
        piT r (UAbar r A) * ((-((A : ZMod r)⁻¹)) • (-incTruncR r A (psiTrunc r) * modRL r h3 A t)) := by
      rw [map_mul, modRL_ofOR, modR_lamO r h3, map_neg, map_mul, incTruncR_piT, mul_smul_comm]
      congr 1; ring
    refine ⟨∑ j ∈ Icc 1 (r - 2), ((-1 : ZMod r) ^ (j - 1) * (j : ZMod r)⁻¹) •
      (((-((A : ZMod r)⁻¹)) • (-incTruncR r A (psiTrunc r) * modRL r h3 A t)) *
        ((-((A : ZMod r)⁻¹)) • modRL r h3 A (AdjoinRoot.of _ (lamO r) * t)) ^ (j - 1)), ?_⟩
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 := (mem_Icc.1 hj).1
    rw [mul_smul_comm, ← mul_assoc, ← hξ, ← pow_succ', Nat.sub_add_cancel hj1]
  obtain ⟨η₀, hη₀⟩ := hη_pi
  set e₁ : UAbar r A := coeffPi r 1 (piT r (UAbar r A) * η₀)
  let td := formalTubeDatum r h7 q₀ hq 1 (UAbar.im r A)
    η₀ (e₁ ^ r) (UAbar_im_pow_eq r A hA e₁) n c hc_zero
  refine ⟨td, fun m hm => ?_⟩
  obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
  have hm0 : (m : ZMod r) ≠ 0 := natCast_ne_zero' hm1 (by omega)
  have hx_mod := modRL_cuspX r h3 A hA0 t
  have hy_mod := modRL_cuspY r h3 A hA0 t
  dsimp only at hx_mod hy_mod
  rw [← show η = logTrunc r ((-((A : ZMod r)⁻¹)) •
      modRL r h3 A (AdjoinRoot.of _ (lamO r) * t)) from rfl] at hx_mod hy_mod
  set iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  have hY_arg : piT r (UAbar r A) *
      (-incTruncR r A (psiTrunc r) * modRL r h3 A (iq • cuspYRem r h3 A hA0 t)) =
      piT r (UAbar r A) * (q₀⁻¹ • (η₀ - algebraMap (UAbar r A) _ (e₁ ^ r))) := by
    have h1 : 1 + piT r (UAbar r A) *
        (-incTruncR r A (psiTrunc r) * modRL r h3 A (iq • cuspYRem r h3 A hA0 t)) =
        q₀⁻¹ • modRL r h3 A (cuspY r h3 A hA0 t) := by
      have hY := congrArg (modRL r h3 A) (cuspY_eq_add_lam r h3 A hA0 t)
      have hfq : modRL r h3 A (fermatQuotient r A : OL r A) =
          algebraMap (ZMod r) (TruncR r (UAbar r A)) q₀ :=
        map_intCast (modRL r h3 A) (fermatQuotient r A)
      rw [map_add, hfq, map_mul, modRL_ofOR, modR_lamO r h3, map_neg, map_mul,
        incTruncR_piT] at hY
      have hiq : modRL r h3 A (iq • cuspYRem r h3 A hA0 t) =
          q₀⁻¹ • modRL r h3 A (cuspYRem r h3 A hA0 t) := by
        rw [Algebra.smul_def, map_mul, show algebraMap ℤ_[r] (OL r A) iq =
          AdjoinRoot.of _ (AdjoinRoot.of _ iq) from rfl, modRL_ofOR, modR_of, toZMod_padicInv,
          map_intCast PadicInt.toZMod (fermatQuotient r A), incTruncR_of, Algebra.smul_def]
      rw [hiq, hY, smul_add]
      have hfq1 : q₀⁻¹ • algebraMap (ZMod r) (TruncR r (UAbar r A)) q₀ = 1 := by
        rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hq, map_one]
      rw [hfq1]
      simp only [Algebra.smul_def]
      ring
    have h2 : 1 + piT r (UAbar r A) * (q₀⁻¹ • (η₀ - algebraMap (UAbar r A) _ (e₁ ^ r))) =
        q₀⁻¹ • modRL r h3 A (cuspY r h3 A hA0 t) := by
      rw [hy_mod]
      have he1 : coeffPi r 1 η = e₁ := by dsimp only [e₁]; rw [← hη₀]
      rw [he1, hη₀]
      simp only [smul_sub, smul_add]
      have hfq1 : q₀⁻¹ • algebraMap (ZMod r) (TruncR r (UAbar r A)) (fermatQuotient r A : ZMod r) = 1 := by
        rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hq, map_one]
      rw [hfq1]
      simp only [Algebra.smul_def]
      ring
    exact add_left_cancel (h1.trans h2.symm)
  have hW_mod : modRL r h3 A (cuspInvSqrtOL r h3 A hA0 hq t) =
      invSqrtTrunc r (piT r (UAbar r A) * (q₀⁻¹ • (η₀ - algebraMap (UAbar r A) _ (e₁ ^ r)))) := by
    unfold cuspInvSqrtOL
    rw [modRL_invSqrtOL r h3 A, hY_arg]
  have hser_mod : modRL r h3 A (cuspSeriesOL r h3 A hA0 hq t m) =
      (-(A : ZMod r)) ^ m • (expTrunc r ((m : ZMod r) • (piT r (UAbar r A) * η₀)) *
        invSqrtTrunc r (piT r (UAbar r A) * (q₀⁻¹ • (η₀ - algebraMap (UAbar r A) _ (e₁ ^ r)))) *
        ∑ k ∈ range ((r - 1) / 2 + 1),
          algebraMap (ZMod r) _ (sCoeff r m k) *
            (q₀⁻¹ • invSqrtTrunc r
              (piT r (UAbar r A) * (q₀⁻¹ • (η₀ - algebraMap (UAbar r A) _ (e₁ ^ r)))) ^ 2) ^ k) := by
    unfold cuspSeriesOL
    have hexp_pow : expTrunc r (piT r (UAbar r A) * η₀) ^ m =
        expTrunc r ((m : ZMod r) • (piT r (UAbar r A) * η₀)) := by
      unfold expTrunc piT
      rw [expTruncN_pow r (by omega) (by omega) η₀ m, mul_smul_comm]
    rw [map_mul, map_mul, map_pow, hx_mod, hW_mod, hη₀, smul_pow,
      hexp_pow, ← mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    congr 2
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    have hc_of : ∀ z : ℤ_[r], modRL r h3 A (algebraMap ℤ_[r] (OL r A) z) =
        algebraMap (ZMod r) (TruncR r (UAbar r A)) (PadicInt.toZMod z) := fun z => by
      change modRL r h3 A (AdjoinRoot.of _ (AdjoinRoot.of _ z)) = _
      rw [modRL_ofOR, modR_of, incTruncR_of]
    rw [Algebra.smul_def, map_mul, hc_of, map_mul, toZMod_pochHalfPadic, map_pow,
      toZMod_padicInvNat r hm0, map_pow, Algebra.smul_def, map_mul (modRL r h3 A), hc_of,
      toZMod_padicInv, map_intCast PadicInt.toZMod (fermatQuotient r A), map_pow, hW_mod]
    simp only [Algebra.smul_def, sCoeff, q₀]
  have hg_lt : (r - 1) / 2 < r - 1 := by omega
  have him_prod : sOR r h3 (unitOfMemHalf r hm) f * OL.im r A (cuspSeriesOL r h3 A hA0 hq t m) =
      OL.im r A (AdjoinRoot.of _ (sOR r h3 (unitOfMemHalf r hm) f) *
        cuspSeriesOL r h3 A hA0 hq t m) := by
    rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  rw [him_prod, ← UAbar_im_coeffPi_modRL r h3 A hg_lt, map_mul, modRL_ofOR, modR_sOR r h3,
    coe_unitOfMemHalf, hser_mod, mul_smul_comm, LinearMap.map_smul_of_tower,
    LinearMap.map_smul, smul_eq_mul, coeffPi, coeffN_mul (r - 1) hg_lt]
  dsimp only [TubeDatum.vec, tubeVec, td, formalTubeDatum]
  rw [mul_left_comm κ ((-(A : ZMod r)) ^ m), ← smul_eq_mul κ, ← LinearMap.map_smul,
    Finset.smul_sum]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  have hi_lt : i < r - 1 := by have := mem_range.mp hi; omega
  change κ • (coeffPi r i (incTruncR r A (scalePiN (r - 1) (m : ZMod r) (modR r h3 f))) *
      coeffPi r ((r - 1) / 2 - i) _) =
    c i • ((m : UAbar r A) ^ i * coeffPi r ((r - 1) / 2 - i) _)
  rw [coeffPi_incTruncR r A hi_lt, coeffPi, coeffN_scalePiN (r - 1) hi_lt, ← coeffPi]
  rw [Algebra.smul_def κ, Algebra.smul_def (c i)]
  dsimp only [c]
  rw [map_mul (algebraMap (ZMod r) (UAbar r A)), map_mul (algebraMap (ZMod r) (UAbar r A)),
    map_pow (algebraMap (ZMod r) (UAbar r A)), map_natCast (algebraMap (ZMod r) (UAbar r A))]
  ring

/-- **Sub-statement `k5`:**
The formal model in `𝔽_r[π] / (π ^ (r - 1))` and `(𝔽_r[s]/(s^2 - A))[π] / (π ^ (r - 1))`:
(1) `Tr_{K_λ/ℚ_r}(λ o) ∈ r ℤ_r`, (2) `Tr_{K_λ/ℚ_r}(o / 𝔤) ∈ ℤ_r` with residue `g! [π^g] modR(o)`,
and (3) the formal-model reduction of `(1 - ζ^m)^n p(ζ^m)` times any cusp series in `OR r` (for
`δ = -1`) or the `s`-part of any cusp series in `OL r A` (for `δ = +1`) is given by a `TubeDatum`
of level `n`. -/
def LOGk5_prop (h7 : 7 ≤ r) (A : ℤ) : Prop :=
  legendreSym r A = -1 → (fermatQuotient r A : ZMod r) ≠ 0 →
    (∀ o : OR r, ∃ z : ℤ_[r],
      (z : ℚ_[r]) = Algebra.trace ℚ_[r] (Kl r) (embOR r (lamO r * o)) ∧
        PadicInt.toZMod z = 0) ∧
    (∀ o : OR r, ∃ z : ℤ_[r],
      (z : ℚ_[r]) = Algebra.trace ℚ_[r] (Kl r) (embOR r o * (embOR r (gaussSumOR r))⁻¹) ∧
        PadicInt.toZMod z =
          (((r - 1) / 2)! : ZMod r) * coeffPi r ((r - 1) / 2) (modR r (by omega) o)) ∧
    (∀ (hA0 : (A : ZMod r) ≠ 0) (hq : (fermatQuotient r A : ZMod r) ≠ 0)
        (t₀ : OR r) (n : ℕ) (p : OR r) (κ : ZMod r),
      ∃ td : TubeDatum r (fermatQuotient r A : ZMod r) (-1) n,
        ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
          κ * coeffPi r ((r - 1) / 2)
            (modR r (by omega) (sOR r (by omega) (unitOfMemHalf r hm) (lamO r ^ n * p) *
              cuspSeriesOR r (by omega) A hA0 hq t₀ m)) =
            td.vec (A : ZMod r) m) ∧
    (∀ (hA : legendreSym r A = -1) (hq : (fermatQuotient r A : ZMod r) ≠ 0)
        (t : OL r A) (n : ℕ) (p : OR r) (κ : ZMod r),
      let hA0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
      ∃ td : TubeDatum r (fermatQuotient r A : ZMod r) 1 n,
        ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
          κ * coeffPi r ((r - 1) / 2)
            (modR r (by omega) (sOR r (by omega) (unitOfMemHalf r hm) (lamO r ^ n * p) *
              OL.im r A (cuspSeriesOL r (by omega) A hA0 hq t m))) =
            td.vec (A : ZMod r) m)

/-- **Proof of `k5` (§9.4, Lemmas 9.8, 9.9, 9.10).** -/
theorem LOGk5_formalModel (h7 : 7 ≤ r) (A : ℤ) : LOGk5_prop r h7 A := by
  intro _ _
  exact ⟨trace_lamO_mul r, trace_div_gaussSum_mod r (by omega),
    fun hA0 hq t₀ n p κ => cuspTubeDatumNeg r h7 A hA0 hq t₀ n p κ,
    fun hA hq t n p κ => cuspTubeDatumPos r h7 A hA hq t n p κ⟩

/-- The `g` cusp parameters `t_i ∈ OR r` (`ξ_i = λ t_i ∈ {0, λ^2, ..., λ^g}`) of Lemma 9.5 when
`δ = -1`. -/
noncomputable def cuspParamNeg (i : Fin ((r - 1) / 2)) : OR r :=
  if (i : ℕ) = 0 then 0 else lamO r ^ (i : ℕ)

/-- The `g` cusp parameters `t_i = λ^i s ∈ OL r A` (`ξ_i = λ t_i ∈ {λ s, λ^2 s, ..., λ^g s}`) of
Lemma 9.5 when `δ = +1`. -/
noncomputable def cuspParamPos (A : ℤ) (i : Fin ((r - 1) / 2)) : OL r A :=
  AdjoinRoot.of _ (lamO r ^ (i : ℕ)) * OL.s r A

/-- The `y`-coordinate `y_ξ = (ρ 𝔤) (Y / q)^(1/2)` in `OR r` for `δ = -1` (Lemma 9.4). -/
noncomputable def cuspPtYNeg (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ : ℤ_[r]ˣ) (t₀ : OR r) : OR r :=
  let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  ((ρ : ℤ_[r]) • gaussSumOR r) *
    ((iq • cuspYOR r h3 A hA0 t₀) * cuspInvSqrtOR r h3 A hA0 hq t₀)

theorem cuspPtYNeg_sq (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ : ℤ_[r]ˣ)
    (hρ : (ρ : ℤ_[r]) ^ 2 =
      -(legendreSym r (-1) : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]))
    (t₀ : OR r) :
    cuspPtYNeg r h3 A hA0 hq ρ t₀ ^ 2 = (-(A : OR r) + lamO r * t₀) ^ r + (A : OR r) := by
  unfold cuspPtYNeg
  set iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  have hw := cuspInvSqrtOR_sq_mul r h3 A hA0 hq t₀
  dsimp only at hw
  have hsY_sq : ((iq • cuspYOR r h3 A hA0 t₀) * cuspInvSqrtOR r h3 A hA0 hq t₀) ^ 2 =
      iq • cuspYOR r h3 A hA0 t₀ := by
    calc ((iq • cuspYOR r h3 A hA0 t₀) * cuspInvSqrtOR r h3 A hA0 hq t₀) ^ 2
        = (iq • cuspYOR r h3 A hA0 t₀) *
            (cuspInvSqrtOR r h3 A hA0 hq t₀ ^ 2 * (iq • cuspYOR r h3 A hA0 t₀)) := by ring
      _ = iq • cuspYOR r h3 A hA0 t₀ := by rw [hw, mul_one]
  have hρg_sq : ((ρ : ℤ_[r]) • gaussSumOR r) ^ 2 =
      -(r : OR r) * (A : OR r) * (fermatQuotient r A : OR r) := by
    have hpm_int : legendreSym r (-1) * legendreSym r (-1) = 1 := by
      rw [← legendreSym.mul, neg_one_mul, neg_neg]; simp
    have hpm : (legendreSym r (-1) : OR r) * (legendreSym r (-1) : OR r) = 1 := by
      rw [← Int.cast_mul, hpm_int, Int.cast_one]
    rw [smul_pow, hρ, gaussSumOR_sq r h3, Algebra.smul_def, map_mul, map_mul, map_neg,
      map_intCast, map_intCast, map_intCast]
    calc -(legendreSym r (-1) : OR r) * (A : OR r) * (fermatQuotient r A : OR r) *
            ((legendreSym r (-1) : OR r) * (r : OR r))
        = -(((legendreSym r (-1) : OR r) * (legendreSym r (-1) : OR r)) *
            (r : OR r) * (A : OR r) * (fermatQuotient r A : OR r)) := by ring
      _ = -(r : OR r) * (A : OR r) * (fermatQuotient r A : OR r) := by rw [hpm]; ring
  have hqiq : (fermatQuotient r A : OR r) * algebraMap ℤ_[r] (OR r) iq = 1 := by
    rw [← map_intCast (algebraMap ℤ_[r] (OR r)) (fermatQuotient r A), ← map_mul,
      mul_padicInv r _ (by rwa [map_intCast]), map_one]
  rw [mul_pow, hρg_sq, hsY_sq, Algebra.smul_def, ← neg_r_A_mul_cuspYOR r h3 A hA0 t₀]
  calc -(r : OR r) * (A : OR r) * (fermatQuotient r A : OR r) *
          (algebraMap ℤ_[r] (OR r) iq * cuspYOR r h3 A hA0 t₀)
      = ((fermatQuotient r A : OR r) * algebraMap ℤ_[r] (OR r) iq) *
          (-(r : OR r) * (A : OR r) * cuspYOR r h3 A hA0 t₀) := by ring
    _ = -(r : OR r) * (A : OR r) * cuspYOR r h3 A hA0 t₀ := by rw [hqiq, one_mul]

/-- The `i`-th cusp generator class `[P_ξ - ∞] ∈ JLs r A` when `δ = -1` (Lemma 9.5). -/
noncomputable def cuspGenNeg (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ : ℤ_[r]ˣ) (i : Fin ((r - 1) / 2)) : JLs r A :=
  haveI : IsSmooth (Kl r) r (A : Kl r) :=
    isSmooth_intCast (Kl r) (NeZero.ne r) (ne_zero_of_zmod_ne_zero r hA0)
  let t₀ := cuspParamNeg r i
  let x := -(A : OR r) + lamO r * t₀
  let y := cuspPtYNeg r h3 A hA0 hq ρ t₀
  Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kl r)) (embOR r x) (embOR r y))

/-- The `y`-coordinate `y_ξ = (ρ' 𝔤 s) (Y / q)^(1/2)` in `OL r A` for `δ = +1` (Lemma 9.4). -/
noncomputable def cuspPtYPos (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ' : ℤ_[r]ˣ) (t : OL r A) : OL r A :=
  let iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  (AdjoinRoot.of _ ((ρ' : ℤ_[r]) • gaussSumOR r) * OL.s r A) *
    ((iq • cuspY r h3 A hA0 t) * cuspInvSqrtOL r h3 A hA0 hq t)

theorem cuspPtYPos_sq (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ' : ℤ_[r]ˣ)
    (hρ' : (ρ' : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]))
    (t : OL r A) :
    cuspPtYPos r h3 A hA0 hq ρ' t ^ 2 =
      (-(A : OL r A) + AdjoinRoot.of _ (lamO r) * t) ^ r + (A : OL r A) := by
  unfold cuspPtYPos
  set iq := padicInv r (fermatQuotient r A : ℤ_[r]) (by rwa [map_intCast])
  have hw := cuspInvSqrtOL_sq_mul r h3 A hA0 hq t
  dsimp only at hw
  have hsY_sq : ((iq • cuspY r h3 A hA0 t) * cuspInvSqrtOL r h3 A hA0 hq t) ^ 2 =
      iq • cuspY r h3 A hA0 t := by
    calc ((iq • cuspY r h3 A hA0 t) * cuspInvSqrtOL r h3 A hA0 hq t) ^ 2
        = (iq • cuspY r h3 A hA0 t) *
            (cuspInvSqrtOL r h3 A hA0 hq t ^ 2 * (iq • cuspY r h3 A hA0 t)) := by ring
      _ = iq • cuspY r h3 A hA0 t := by rw [hw, mul_one]
  have hρgs_sq : (AdjoinRoot.of _ ((ρ' : ℤ_[r]) • gaussSumOR r) * OL.s r A) ^ 2 =
      -(r : OL r A) * (A : OL r A) * (fermatQuotient r A : OL r A) := by
    have hpm_int : legendreSym r (-1) * legendreSym r (-1) = 1 := by
      rw [← legendreSym.mul, neg_one_mul, neg_neg]; simp
    have hpm : (legendreSym r (-1) : OL r A) * (legendreSym r (-1) : OL r A) = 1 := by
      rw [← Int.cast_mul, hpm_int, Int.cast_one]
    have hg_or : ((ρ' : ℤ_[r]) • gaussSumOR r) ^ 2 =
        -(r : OR r) * (fermatQuotient r A : OR r) := by
      have hpm_or : (legendreSym r (-1) : OR r) * (legendreSym r (-1) : OR r) = 1 := by
        rw [← Int.cast_mul, hpm_int, Int.cast_one]
      rw [smul_pow, hρ', gaussSumOR_sq r h3, Algebra.smul_def, map_mul, map_neg,
        map_intCast, map_intCast]
      calc -(legendreSym r (-1) : OR r) * (fermatQuotient r A : OR r) *
              ((legendreSym r (-1) : OR r) * (r : OR r))
          = -(((legendreSym r (-1) : OR r) * (legendreSym r (-1) : OR r)) *
              (r : OR r) * (fermatQuotient r A : OR r)) := by ring
        _ = -(r : OR r) * (fermatQuotient r A : OR r) := by rw [hpm_or]; ring
    rw [mul_pow, OL.s, quad_root_sq, ← map_pow, hg_or]
    have hcast : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])
        (-(r : OR r) * (fermatQuotient r A : OR r)) *
        AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (A : OR r) =
        -(r : OL r A) * (A : OL r A) * (fermatQuotient r A : OL r A) := by
      have hofA : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X]) (A : OR r) = (A : OL r A) :=
        map_intCast _ A
      have hofQ : AdjoinRoot.of (X ^ 2 - C (A : OR r) : (OR r)[X])
          (fermatQuotient r A : OR r) = (fermatQuotient r A : OL r A) :=
        map_intCast _ (fermatQuotient r A)
      rw [map_mul, map_neg, map_natCast, hofQ, hofA]
      ring
    exact hcast
  have hqiq : (fermatQuotient r A : OL r A) * algebraMap ℤ_[r] (OL r A) iq = 1 := by
    rw [← map_intCast (algebraMap ℤ_[r] (OL r A)) (fermatQuotient r A), ← map_mul,
      mul_padicInv r _ (by rwa [map_intCast]), map_one]
  rw [mul_pow, hρgs_sq, hsY_sq, Algebra.smul_def, ← neg_r_A_mul_cuspY r h3 A hA0 t]
  calc -(r : OL r A) * (A : OL r A) * (fermatQuotient r A : OL r A) *
          (algebraMap ℤ_[r] (OL r A) iq * cuspY r h3 A hA0 t)
      = ((fermatQuotient r A : OL r A) * algebraMap ℤ_[r] (OL r A) iq) *
          (-(r : OL r A) * (A : OL r A) * cuspY r h3 A hA0 t) := by ring
    _ = -(r : OL r A) * (A : OL r A) * cuspY r h3 A hA0 t := by rw [hqiq, one_mul]

/-- The Mumford ideal `((x + A)^2 - A x₁^2, y - (y₀ + y₁ x₁⁻¹ (x + A)))` of a conjugate pair
`(-A ± x₁ √A, y₀ ± y₁ √A)` in `CoordRing (Kl r) r (A : Kl r)`. -/
noncomputable def cuspPairIdeal (A : ℤ) (x₁ y₀ y₁ : Kl r) :
    Ideal (CoordRing (Kl r) r (A : Kl r)) :=
  Ideal.span (insert
    (AdjoinRoot.of (poly (Kl r) r (A : Kl r))
      ((X + C (A : Kl r)) ^ 2 - C ((A : Kl r) * x₁ ^ 2)))
    {CoordRing.y (Kl r) r (A : Kl r) - AdjoinRoot.of (poly (Kl r) r (A : Kl r))
      (C y₀ + C (y₁ * x₁⁻¹) * (X + C (A : Kl r)))} :
    Set (CoordRing (Kl r) r (A : Kl r)))

theorem cuspPairIdeal_ne_bot (A : ℤ) (x₁ y₀ y₁ : Kl r) :
    cuspPairIdeal r A x₁ y₀ y₁ ≠ ⊥ := by
  intro hbot
  have hmem : AdjoinRoot.of (poly (Kl r) r (A : Kl r))
      ((X + C (A : Kl r)) ^ 2 - C ((A : Kl r) * x₁ ^ 2)) ∈ cuspPairIdeal r A x₁ y₀ y₁ :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [hbot, Ideal.mem_bot] at hmem
  have hp0 : ((X + C (A : Kl r)) ^ 2 - C ((A : Kl r) * x₁ ^ 2) : (Kl r)[X]) = 0 :=
    GenFermat.OddHyperelliptic.of_injective (by rw [hmem, map_zero])
  have hc2 := congrArg (fun p : (Kl r)[X] => p.coeff 2) hp0
  have hcalc : (((X + C (A : Kl r)) ^ 2 - C ((A : Kl r) * x₁ ^ 2) : (Kl r)[X])).coeff 2 = 1 := by
    have hexp : ((X + C (A : Kl r)) ^ 2 - C ((A : Kl r) * x₁ ^ 2) : (Kl r)[X]) =
        X ^ 2 + C (2 * (A : Kl r)) * X + C ((A : Kl r) ^ 2 - (A : Kl r) * x₁ ^ 2) := by
      simp only [C_sub, C_pow, C_mul, C_ofNat]; ring
    rw [hexp, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    simp
  rw [hcalc, coeff_zero] at hc2
  exact one_ne_zero hc2

/-- The `i`-th cusp generator class `[P_ξ + P̄_ξ - 2∞] ∈ JLs r A` when `δ = +1` (Lemma 9.5). -/
noncomputable def cuspGenPos (h3 : 3 ≤ r) (A : ℤ) (hA0 : (A : ZMod r) ≠ 0)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (ρ' : ℤ_[r]ˣ) (i : Fin ((r - 1) / 2)) : JLs r A :=
  haveI : IsSmooth (Kl r) r (A : Kl r) :=
    isSmooth_intCast (Kl r) (NeZero.ne r) (ne_zero_of_zmod_ne_zero r hA0)
  let t := cuspParamPos r A i
  let y := cuspPtYPos r h3 A hA0 hq ρ' t
  let x₁ : Kl r := embOR r (lamO r ^ ((i : ℕ) + 1))
  let y₀ : Kl r := embOR r (OL.re r A y)
  let y₁ : Kl r := embOR r (OL.im r A y)
  Compl.of r _ (Additive.ofMul (ClassGroup.mk0
    ⟨cuspPairIdeal r A x₁ y₀ y₁,
      mem_nonZeroDivisors_iff_ne_zero.mpr (cuspPairIdeal_ne_bot r A x₁ y₀ y₁)⟩))

end CuspAndK5

/-! ### 7. Lemma 9.4 (`ρ`, `ρ'`), `OR r`-action, sub-statements `k1`–`k6`, proved `k2`/`k6`, and reduction of `LOGk_levelTwo` -/

section LevelTwoReduction

variable (r : ℕ) [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- Hensel square root in `ℤ_[r]ˣ`: if `u ∈ ℤ_[r]` reduces modulo `r` to a nonzero square
`a₀ ^ 2` in `ZMod r`, then `u = ρ ^ 2` for a unit `ρ : ℤ_[r]ˣ`. -/
theorem exists_padicInt_sqrt (u : ℤ_[r]) {a₀ : ZMod r} (ha₀ : a₀ ≠ 0)
    (hsq : a₀ ^ 2 = PadicInt.toZMod u) :
    ∃ ρ : ℤ_[r]ˣ, (ρ : ℤ_[r]) ^ 2 = u := by
  let a : ℤ_[r] := (a₀.val : ℤ_[r])
  have ha_mod : PadicInt.toZMod a = a₀ := by
    simp [a]
  let F : ℤ_[r][X] := X ^ 2 - C u
  have hFa_mod : PadicInt.toZMod (F.aeval a) = 0 := by
    simp only [F, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      ha_mod, hsq, sub_self]
  have h2_ne : (2 : ZMod r) ≠ 0 := by
    have hodd : Odd r := Fact.out
    have h2lt : 2 < r := by
      have hp := hr.out.two_le
      obtain ⟨k, hk⟩ := hodd
      omega
    exact natCast_ne_zero' (by norm_num) h2lt
  have hF'a_mod : PadicInt.toZMod (F.derivative.aeval a) ≠ 0 := by
    have hder : F.derivative = C 2 * X := by
      simp [F, derivative_sub, derivative_pow, derivative_X, derivative_C]
    rw [hder]
    simp only [map_mul, aeval_X, RingHom.id_apply, map_ofNat, ha_mod]
    exact mul_ne_zero h2_ne ha₀
  have hnorm_lt_one_iff : ∀ x : ℤ_[r], ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
    intro x
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, PadicInt.isUnit_iff]
    exact ⟨fun h => ne_of_lt h, fun h => lt_of_le_of_ne (PadicInt.norm_le_one x) h⟩
  have hnorm_Fa : ‖F.aeval a‖ < 1 := (hnorm_lt_one_iff _).mpr hFa_mod
  have hnorm_F'a : ‖F.derivative.aeval a‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp (mt (hnorm_lt_one_iff _).mp hF'a_mod))
  have hnorm : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hnorm_F'a, one_pow]
    exact hnorm_Fa
  obtain ⟨z, hz_root, hz_dist, _, _⟩ := hensels_lemma (F := F) (a := a) hnorm
  have hz_sq : z ^ 2 = u := by
    simp only [F, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at hz_root
    exact sub_eq_zero.mp hz_root
  have hz_unit : IsUnit z := by
    rw [PadicInt.isUnit_iff]
    have hnorm_a : ‖a‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _)
        (not_lt.mp (mt (hnorm_lt_one_iff _).mp (by rwa [ha_mod])))
    rw [hnorm_F'a] at hz_dist
    have heq : ‖z‖ = ‖a‖ := by
      have h1 : z = a + (z - a) := by ring
      rw [h1]
      exact PadicInt.norm_add_eq_max_of_ne (by rw [hnorm_a]; exact ne_of_gt hz_dist) |>.trans
        (max_eq_left (by rw [hnorm_a]; exact hz_dist.le))
    rw [heq, hnorm_a]
  exact ⟨hz_unit.unit, hz_sq⟩

/-- For `legendreSym r A = -1` and `q_r(A) ≠ 0 (mod r)`, `deltaA r A` is `-1` or `1`. -/
theorem deltaA_eq_neg_one_or_one (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) :
    deltaA r A = -1 ∨ deltaA r A = 1 := by
  have hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
  have hAq0 : ((A * fermatQuotient r A : ℤ) : ZMod r) ≠ 0 := by
    push_cast; exact mul_ne_zero hA0 hq
  unfold deltaA
  rcases legendreSym.eq_one_or_neg_one (p := r) hAq0 with h | h
  · left; rw [h]
  · right; rw [h]; norm_num

private theorem legendreSym_neg_legendre_neg_one :
    legendreSym r (-legendreSym r (-1)) = 1 := by
  have hm1 : ((-1 : ℤ) : ZMod r) ≠ 0 := by push_cast; exact neg_ne_zero.mpr one_ne_zero
  rcases legendreSym.eq_one_or_neg_one (p := r) hm1 with h | h
  · rw [h]; exact h
  · rw [h]; norm_num

/-- **Lemma 9.4 (existence of `ρ` when `δ = -1`):** there exists `ρ : ℤ_[r]ˣ` with
`ρ ^ 2 = -(legendreSym r (-1)) * A * fermatQuotient r A`. -/
theorem exists_rhoNeg (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (hδ : deltaA r A = -1) :
    ∃ ρ : ℤ_[r]ˣ, (ρ : ℤ_[r]) ^ 2 =
      -(legendreSym r (-1) : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) := by
  have hleg_Aq : legendreSym r (A * fermatQuotient r A) = 1 := by
    unfold deltaA at hδ; linarith
  let uZ : ℤ := (-legendreSym r (-1)) * (A * fermatQuotient r A)
  have hleg_u : legendreSym r uZ = 1 := by
    dsimp only [uZ]
    rw [legendreSym.mul, legendreSym_neg_legendre_neg_one r, hleg_Aq, one_mul]
  have hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
  have hpm_ne : -(legendreSym r (-1) : ZMod r) ≠ 0 := by
    have hm1 : ((-1 : ℤ) : ZMod r) ≠ 0 := by push_cast; exact neg_ne_zero.mpr one_ne_zero
    rcases legendreSym.eq_one_or_neg_one (p := r) hm1 with h | h
    · rw [h]; push_cast; exact neg_ne_zero.mpr one_ne_zero
    · rw [h]; simp
  have hu_ne : (uZ : ZMod r) ≠ 0 := by
    dsimp only [uZ]; push_cast; exact mul_ne_zero hpm_ne (mul_ne_zero hA0 hq)
  obtain ⟨a₀, ha₀_sq⟩ := (legendreSym.eq_one_iff (p := r) hu_ne).mp hleg_u
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ha₀_sq; exact hu_ne ha₀_sq
  have hcast : (uZ : ℤ_[r]) =
      -(legendreSym r (-1) : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) := by
    dsimp only [uZ]; push_cast; ring
  have hsq : a₀ ^ 2 = PadicInt.toZMod (uZ : ℤ_[r]) := by
    rw [map_intCast, sq, ha₀_sq]
  obtain ⟨ρ, hρ⟩ := exists_padicInt_sqrt r (uZ : ℤ_[r]) ha₀_ne hsq
  exact ⟨ρ, hρ.trans hcast⟩

/-- **Lemma 9.4 (existence of `ρ'` when `δ = +1`):** there exists `ρ' : ℤ_[r]ˣ` with
`ρ' ^ 2 = -(legendreSym r (-1)) * fermatQuotient r A`. -/
theorem exists_rhoPos (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (hδ : deltaA r A = 1) :
    ∃ ρ' : ℤ_[r]ˣ, (ρ' : ℤ_[r]) ^ 2 =
      -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) := by
  have hleg_Aq : legendreSym r (A * fermatQuotient r A) = -1 := by
    unfold deltaA at hδ; linarith
  have hleg_q : legendreSym r (fermatQuotient r A) = 1 := by
    rw [legendreSym.mul, hA] at hleg_Aq
    linarith
  let uZ : ℤ := (-legendreSym r (-1)) * fermatQuotient r A
  have hleg_u : legendreSym r uZ = 1 := by
    dsimp only [uZ]
    rw [legendreSym.mul, legendreSym_neg_legendre_neg_one r, hleg_q, one_mul]
  have hpm_ne : -(legendreSym r (-1) : ZMod r) ≠ 0 := by
    have hm1 : ((-1 : ℤ) : ZMod r) ≠ 0 := by push_cast; exact neg_ne_zero.mpr one_ne_zero
    rcases legendreSym.eq_one_or_neg_one (p := r) hm1 with h | h
    · rw [h]; push_cast; exact neg_ne_zero.mpr one_ne_zero
    · rw [h]; simp
  have hu_ne : (uZ : ZMod r) ≠ 0 := by
    dsimp only [uZ]; push_cast; exact mul_ne_zero hpm_ne hq
  obtain ⟨a₀, ha₀_sq⟩ := (legendreSym.eq_one_iff (p := r) hu_ne).mp hleg_u
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ha₀_sq; exact hu_ne ha₀_sq
  have hcast : (uZ : ℤ_[r]) =
      -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) := by
    dsimp only [uZ]; push_cast; ring
  have hsq : a₀ ^ 2 = PadicInt.toZMod (uZ : ℤ_[r]) := by
    rw [map_intCast, sq, ha₀_sq]
  obtain ⟨ρ', hρ'⟩ := exists_padicInt_sqrt r (uZ : ℤ_[r]) ha₀_ne hsq
  exact ⟨ρ', hρ'.trans hcast⟩

/-- The `OR r`-action on `JLs r A` induced by `scalZ` and `zLs` (`GenFermat.Bridge.rhoO`). -/
noncomputable def actOR (A : ℤ) (hA0 : A ≠ 0) : OR r →+* AddMonoid.End (JLs r A) :=
  rhoO r (TL r A) (sum_TL r hA0)

theorem actOR_of (A : ℤ) (hA0 : A ≠ 0) (c : ℤ_[r]) (x : JLs r A) :
    actOR r A hA0 (AdjoinRoot.of _ c) x = scalZ r c x := by
  unfold actOR
  rw [rhoO_of]

theorem actOR_zetaO (A : ℤ) (hA0 : A ≠ 0) (x : JLs r A) :
    actOR r A hA0 (zetaO r) x = zLs r A x := by
  unfold actOR zetaO zLs
  rw [rhoO_root]
  rfl

theorem actOR_lamO (A : ℤ) (hA0 : A ≠ 0) (x : JLs r A) :
    actOR r A hA0 (lamO r) x = x - zLs r A x := by
  rw [lamO, map_sub, map_one]
  change x - actOR r A hA0 (zetaO r) x = x - zLs r A x
  rw [actOR_zetaO]

theorem actOR_lamO_sq (A : ℤ) (hA0 : A ≠ 0) (y : JLs r A) :
    actOR r A hA0 (lamO r ^ 2) y = y - (2 : ℤ) • zLs r A y + zLs r A (zLs r A y) := by
  rw [sq, map_mul]
  change actOR r A hA0 (lamO r) (actOR r A hA0 (lamO r) y) = _
  rw [actOR_lamO, actOR_lamO, map_sub, two_zsmul]
  abel

/-- **Sub-statement `k1`:** an extension of `D.L` to a
`ℤ_[r]`-linear, `ζ`-semilinear, `Gal(K_λ/ℚ_r)`-equivariant logarithm `L : JLs r A → ℕ → Kl r`
on all of `JLs r A`. -/
structure ExtLogData (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) where
  L : JLs r A → ℕ → Kl r
  map_add : ∀ x y m, L (x + y) m = L x m + L y m
  map_scalZ : ∀ (c : ℤ_[r]) (x : JLs r A) m,
    L (scalZ r c x) m = algebraMap ℚ_[r] (Kl r) (c : ℚ_[r]) * L x m
  map_zLs : ∀ (x : JLs r A) m,
    L (zLs r A x) m = (zetaL r) ^ m * L x m
  map_sLs : ∀ (σ : (ZMod r)ˣ) (x : JLs r A) m,
    L (sLs r A σ x) m = autL r σ (L x m)
  agree_fixed : ∀ (x : JLs r A), FixedL r A x →
    ∀ m ∈ Icc 1 ((r - 1) / 2), L x m = algebraMap ℚ_[r] (Kl r) (D.L x m)

/-- Proposition form of sub-statement `k1`. -/
def LOGk1_prop (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A) : Prop :=
  Nonempty (ExtLogData r h7 A hA0 D)

/-- Semilinearity of `ExtLogData` under the full `OR r`-action `actOR`:
`ext.L (actOR c x) m = embOR (sOR (unitOfMemHalf m) c) * ext.L x m`. -/
theorem ExtLogData.map_actOR {h7 : 7 ≤ r} {A : ℤ} {hA0 : A ≠ 0} {D : LogData r A}
    (ext : ExtLogData r h7 A hA0 D) (c : OR r) (x : JLs r A)
    {m : ℕ} (hm : m ∈ Icc 1 ((r - 1) / 2)) :
    ext.L (actOR r A hA0 c x) m =
      embOR r (sOR r (by omega) (unitOfMemHalf r hm) c) * ext.L x m := by
  have h3 : 3 ≤ r := by omega
  have hzero : ext.L 0 m = 0 := by
    have h := ext.map_add 0 0 m
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [_root_.map_add (AdjoinRoot.mk _), _root_.map_add (actOR r A hA0)]
    change ext.L (actOR r A hA0 (AdjoinRoot.mk _ p₁) x + actOR r A hA0 (AdjoinRoot.mk _ p₂) x) m = _
    rw [ext.map_add, ih₁, ih₂, _root_.map_add, _root_.map_add, add_mul]
  | monomial n a =>
    have hmk : AdjoinRoot.mk (cyclotomic r ℤ_[r]) (monomial n a) =
        AdjoinRoot.of _ a * zetaO r ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, zetaO]
    rw [hmk, map_mul (actOR r A hA0), map_pow (actOR r A hA0)]
    change ext.L (actOR r A hA0 (AdjoinRoot.of _ a) ((actOR r A hA0 (zetaO r) ^ n) x)) m = _
    rw [actOR_of, ext.map_scalZ, map_mul (sOR r h3 _), sOR_of, map_pow (sOR r h3 _), sOR_zeta,
      map_mul (embOR r), embOR_of, map_pow (embOR r), map_pow (embOR r), embOR_zetaO]
    have hval : ((unitOfMemHalf r hm : (ZMod r)ˣ) : ZMod r).val = m := by
      have hm2 := (mem_Icc.1 hm).2
      rw [coe_unitOfMemHalf]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hval, mul_assoc]
    congr 1
    clear hmk
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      rfl
    | succ k ih =>
      rw [pow_succ']
      change ext.L (actOR r A hA0 (zetaO r) ((actOR r A hA0 (zetaO r) ^ k) x)) m = _
      rw [actOR_zetaO, ext.map_zLs, ih, pow_succ', mul_assoc]

/-- **Sub-statement `k2`:** traces of `(1 - zLs)^n y`. -/
def LOGk2_prop (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A)
    (ext : ExtLogData r h7 A hA0 D) : Prop :=
  ∀ (n : ℕ) (E y : JLs r A), FixedL r A E → E = actOR r A hA0 (lamO r ^ n) y →
    ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
      ((r - 1 : ℕ) : ℚ_[r]) * (D.L E m : ℚ_[r]) =
        Algebra.trace ℚ_[r] (Kl r)
          (embOR r (sOR r (by omega) (unitOfMemHalf r hm) (lamO r ^ n)) * ext.L y m)

/-- **Proof of `k2` (Lemma 9.2) unconditionally from `k1` (`ExtLogData`).** -/
theorem LOGk2_traces (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (D : LogData r A)
    (ext : ExtLogData r h7 A hA0 D) : LOGk2_prop r h7 A hA0 D ext := by
  intro n E y hE_fix hEy m hm
  have htr : Algebra.trace ℚ_[r] (Kl r) (algebraMap ℚ_[r] (Kl r) (D.L E m : ℚ_[r])) =
      ((r - 1 : ℕ) : ℚ_[r]) * (D.L E m : ℚ_[r]) := by
    rw [Algebra.trace_algebraMap, finrank_Kl, nsmul_eq_mul]
  rw [← htr, ← ext.agree_fixed E hE_fix m hm, hEy, ext.map_actOR]

/-- **Sub-statement `k3`:** the `g` cusp classes
`cuspGenNeg` (when `δ = -1`) or `cuspGenPos` (when `δ = +1`) generate `JLs r A` over `OR r`. -/
def LOGk3_prop (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) : Prop :=
  let hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
  let hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  (deltaA r A = -1 → ∀ (ρ : ℤ_[r]ˣ),
      (ρ : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) →
      ∀ y : JLs r A, ∃ c : Fin ((r - 1) / 2) → OR r,
        y = ∑ i : Fin ((r - 1) / 2), actOR r A hA_ne (c i) (cuspGenNeg r (by omega) A hA0 hq ρ i)) ∧
  (deltaA r A = 1 → ∀ (ρ' : ℤ_[r]ˣ),
      (ρ' : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) →
      ∀ y : JLs r A, ∃ c : Fin ((r - 1) / 2) → OR r,
        y = ∑ i : Fin ((r - 1) / 2), actOR r A hA_ne (c i) (cuspGenPos r (by omega) A hA0 hq ρ' i))

/-- Auxiliary declaration. -/
def LOGk4_prop (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A)
    (ext : ExtLogData r h7 A (ne_zero_of_legendre hA) D) : Prop :=
  let hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
  (deltaA r A = -1 → ∀ (ρ : ℤ_[r]ˣ),
      (ρ : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (A : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) →
      ∀ (i : Fin ((r - 1) / 2)) (m : ℕ), m ∈ Icc 1 ((r - 1) / 2) →
        ∃ rem : OR r,
          ext.L (cuspGenNeg r (by omega) A hA0 hq ρ i) m =
            (embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ *
              embOR r (cuspSeriesOR r (by omega) A hA0 hq (cuspParamNeg r i) m) +
            embOR r (lamO r ^ ((r - 1) / 2) * rem)) ∧
  (deltaA r A = 1 → ∀ (ρ' : ℤ_[r]ˣ),
      (ρ' : ℤ_[r]) ^ 2 = -(legendreSym r (-1) : ℤ_[r]) * (fermatQuotient r A : ℤ_[r]) →
      ∀ (i : Fin ((r - 1) / 2)) (m : ℕ), m ∈ Icc 1 ((r - 1) / 2) →
        ∃ rem : OR r,
          ext.L (cuspGenPos r (by omega) A hA0 hq ρ' i) m =
            (embOR r ((ρ' : ℤ_[r]) • gaussSumOR r))⁻¹ *
              (2 * embOR r (OL.im r A (cuspSeriesOL r (by omega) A hA0 hq (cuspParamPos r A i) m))) +
            embOR r (lamO r ^ ((r - 1) / 2) * rem))

/-- **Sub-statement `k6`:** assembly into `TubeDatum`s
of level `n ≥ 1` for every Galois-fixed `E = actOR (lamO ^ n) y`. -/
def LOGk6_prop (_h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (_hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (E : JLs r A), FixedL r A E →
    (∃ y : JLs r A, E = actOR r A (ne_zero_of_legendre hA) (lamO r ^ n) y) →
    ∃ Ds : List (TubeDatum r (fermatQuotient r A : ZMod r) (deltaA r A : ZMod r) n),
      ∀ m ∈ Icc 1 ((r - 1) / 2),
        PadicInt.toZMod (D.L E m) = (Ds.map fun td => td.vec (A : ZMod r) m).sum

/-- **Proof of `k6` (Theorem 9.11) unconditionally from `k1` (`ext`), `k2` (proved),
`k3`, `k4`, and `k5` (proved).** -/
theorem LOGk6_assembly (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A)
    (ext : ExtLogData r h7 A (ne_zero_of_legendre hA) D)
    (hk3 : LOGk3_prop r h7 A hA hq) (hk4 : LOGk4_prop r h7 A hA hq D ext) :
    LOGk6_prop r h7 A hA hq D := by
  have h3 : 3 ≤ r := by omega
  have hA0 : (A : ZMod r) ≠ 0 := intCast_zmod_ne_zero_of_legendre_neg_one r hA
  have hA_ne : A ≠ 0 := ne_zero_of_legendre hA
  have hk2 := LOGk2_traces r h7 A hA_ne D ext
  obtain ⟨htr_lam, htr_gauss, htd_neg, htd_pos⟩ := LOGk5_formalModel r h7 A hA hq
  have hg_pos : 1 ≤ (r - 1) / 2 := by omega
  have hrm1_zmod : PadicInt.toZMod ((r - 1 : ℕ) : ℤ_[r]) = (-1 : ZMod r) := by
    rw [map_natCast, Nat.cast_sub hr.out.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  intro n hn E hE_fix ⟨y, hEy⟩
  rcases deltaA_eq_neg_one_or_one r A hA hq with hδ | hδ
  · -- Case `δ = -1`:
    obtain ⟨ρ, hρ⟩ := exists_rhoNeg r A hA hq hδ
    obtain ⟨c, hy_sum⟩ := hk3.1 hδ ρ hρ y
    let κ : ZMod r := -(PadicInt.toZMod ((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) * (((r - 1) / 2)! : ZMod r))
    have htd_each : ∀ i : Fin ((r - 1) / 2),
        ∃ td : TubeDatum r (fermatQuotient r A : ZMod r) (-1) n,
          ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
            κ * coeffPi r ((r - 1) / 2)
              (modR r h3 (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n * c i) *
                cuspSeriesOR r h3 A hA0 hq (cuspParamNeg r i) m)) =
              td.vec (A : ZMod r) m :=
      fun i => htd_neg hA0 hq (cuspParamNeg r i) n (c i) κ
    choose td_neg htd_neg_eq using htd_each
    have hδ_cast : (deltaA r A : ZMod r) = -1 := by rw [hδ]; push_cast; rfl
    rw [hδ_cast]
    refine ⟨(List.finRange ((r - 1) / 2)).map td_neg, fun m hm => ?_⟩
    have htrace := hk2 n E y hE_fix hEy m hm
    have hy_L : ext.L y m = ∑ i : Fin ((r - 1) / 2),
        embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) *
          ext.L (cuspGenNeg r h3 A hA0 hq ρ i) m := by
      rw [hy_sum]
      clear htrace hy_sum hEy
      induction (Finset.univ : Finset (Fin ((r - 1) / 2))) using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        have h := ext.map_add 0 0 m
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      | insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha, ext.map_add, ih, ext.map_actOR]
    rw [hy_L, Finset.mul_sum, map_sum] at htrace
    have hterm_z : ∀ i : Fin ((r - 1) / 2), ∃ z : ℤ_[r],
        (z : ℚ_[r]) = Algebra.trace ℚ_[r] (Kl r)
          (embOR r (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n)) *
            (embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) *
              ext.L (cuspGenNeg r h3 A hA0 hq ρ i) m)) ∧
        PadicInt.toZMod z = -(td_neg i).vec (A : ZMod r) m := by
      intro i
      obtain ⟨rem, hrem⟩ := hk4.1 hδ ρ hρ i m hm
      rw [hrem, mul_add]
      set s_i : OR r := sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n * c i)
      have hs_eq : embOR r (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n)) *
          embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) = embOR r s_i := by
        dsimp only [s_i]; rw [map_mul (sOR r h3 _), map_mul (embOR r)]
      have hrho_inv : (embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ =
          (((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) : ℚ_[r]) • (embOR r (gaussSumOR r))⁻¹ := by
        have hsc : embOR r ((ρ : ℤ_[r]) • gaussSumOR r) =
            algebraMap ℚ_[r] (Kl r) ((ρ : ℤ_[r]) : ℚ_[r]) * embOR r (gaussSumOR r) := by
          rw [Algebra.smul_def, map_mul (embOR r)]
          change embOR r (AdjoinRoot.of _ (ρ : ℤ_[r])) * _ = _
          rw [embOR_of]
        rw [hsc, mul_inv, Algebra.smul_def]
        congr 1
        have hmul1 : (((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) : ℚ_[r]) * ((ρ : ℤ_[r]) : ℚ_[r]) = 1 := by
          rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
        exact inv_eq_of_mul_eq_one_left (by rw [← map_mul, hmul1, map_one])
      have hmain_eq : embOR r (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n)) *
          (embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) *
            ((embOR r ((ρ : ℤ_[r]) • gaussSumOR r))⁻¹ *
              embOR r (cuspSeriesOR r h3 A hA0 hq (cuspParamNeg r i) m))) =
          (((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) : ℚ_[r]) •
            (embOR r (s_i * cuspSeriesOR r h3 A hA0 hq (cuspParamNeg r i) m) *
              (embOR r (gaussSumOR r))⁻¹) := by
        rw [← mul_assoc, hs_eq, hrho_inv, map_mul (embOR r)]
        simp only [Algebra.smul_def]
        ring
      have hrem_eq : embOR r (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n)) *
          (embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) *
            embOR r (lamO r ^ ((r - 1) / 2) * rem)) =
          embOR r (lamO r * (s_i * (lamO r ^ ((r - 1) / 2 - 1) * rem))) := by
        rw [← mul_assoc, hs_eq, ← map_mul (embOR r)]
        congr 1
        have hpow : lamO r ^ ((r - 1) / 2) = lamO r * lamO r ^ ((r - 1) / 2 - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hg_pos, pow_succ']
        rw [hpow]; ring
      obtain ⟨z_m, hz_m_tr, hz_m_mod⟩ :=
        htr_gauss (s_i * cuspSeriesOR r h3 A hA0 hq (cuspParamNeg r i) m)
      obtain ⟨z_r, hz_r_tr, hz_r_mod⟩ :=
        htr_lam (s_i * (lamO r ^ ((r - 1) / 2 - 1) * rem))
      refine ⟨((ρ⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) * z_m + z_r, ?_, ?_⟩
      · rw [mul_add, map_add, hmain_eq, hrem_eq, LinearMap.map_smul, smul_eq_mul,
          ← hz_m_tr, ← hz_r_tr]
        push_cast; rfl
      · rw [map_add, map_mul, hz_m_mod, hz_r_mod, add_zero, ← htd_neg_eq i m hm]
        dsimp only [κ, s_i]
        ring
    choose zs hzs_tr hzs_mod using hterm_z
    have hsum_Q : (((r - 1 : ℕ) : ℤ_[r]) * D.L E m : ℚ_[r]) =
        ((∑ i : Fin ((r - 1) / 2), zs i : ℤ_[r]) : ℚ_[r]) := by
      have hcoe_sum : ((∑ i : Fin ((r - 1) / 2), zs i : ℤ_[r]) : ℚ_[r]) =
          ∑ i : Fin ((r - 1) / 2), (zs i : ℚ_[r]) :=
        map_sum (algebraMap ℤ_[r] ℚ_[r]) zs Finset.univ
      rw [hcoe_sum]
      push_cast
      rw [htrace]
      exact (sum_congr rfl fun i _ => hzs_tr i).symm
    have hsum_Z : ((r - 1 : ℕ) : ℤ_[r]) * D.L E m = ∑ i : Fin ((r - 1) / 2), zs i :=
      PadicInt.coe_inj.mp hsum_Q
    have hmod := congrArg PadicInt.toZMod hsum_Z
    rw [map_mul, hrm1_zmod, neg_one_mul, map_sum,
      sum_congr rfl fun i _ => hzs_mod i, sum_neg_distrib] at hmod
    have hpos_eq : PadicInt.toZMod (D.L E m) =
        ∑ i : Fin ((r - 1) / 2), (td_neg i).vec (A : ZMod r) m := neg_inj.mp hmod
    rw [hpos_eq, List.map_map]
    exact (Fin.sum_univ_def (fun i => (td_neg i).vec (A : ZMod r) m)).symm
  · -- Case `δ = +1`:
    obtain ⟨ρ', hρ'⟩ := exists_rhoPos r A hA hq hδ
    obtain ⟨c, hy_sum⟩ := hk3.2 hδ ρ' hρ' y
    let κ : ZMod r := -(2 * PadicInt.toZMod ((ρ'⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) * (((r - 1) / 2)! : ZMod r))
    have htd_each : ∀ i : Fin ((r - 1) / 2),
        ∃ td : TubeDatum r (fermatQuotient r A : ZMod r) 1 n,
          ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
            κ * coeffPi r ((r - 1) / 2)
              (modR r h3 (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n * c i) *
                OL.im r A (cuspSeriesOL r h3 A hA0 hq (cuspParamPos r A i) m))) =
              td.vec (A : ZMod r) m :=
      fun i => htd_pos hA hq (cuspParamPos r A i) n (c i) κ
    choose td_pos htd_pos_eq using htd_each
    have hδ_cast : (deltaA r A : ZMod r) = 1 := by rw [hδ]; push_cast; rfl
    rw [hδ_cast]
    refine ⟨(List.finRange ((r - 1) / 2)).map td_pos, fun m hm => ?_⟩
    have htrace := hk2 n E y hE_fix hEy m hm
    have hy_L : ext.L y m = ∑ i : Fin ((r - 1) / 2),
        embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) *
          ext.L (cuspGenPos r h3 A hA0 hq ρ' i) m := by
      rw [hy_sum]
      clear htrace hy_sum hEy
      induction (Finset.univ : Finset (Fin ((r - 1) / 2))) using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        have h := ext.map_add 0 0 m
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      | insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha, ext.map_add, ih, ext.map_actOR]
    rw [hy_L, Finset.mul_sum, map_sum] at htrace
    have hterm_z : ∀ i : Fin ((r - 1) / 2), ∃ z : ℤ_[r],
        (z : ℚ_[r]) = Algebra.trace ℚ_[r] (Kl r)
          (embOR r (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n)) *
            (embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) *
              ext.L (cuspGenPos r h3 A hA0 hq ρ' i) m)) ∧
        PadicInt.toZMod z = -(td_pos i).vec (A : ZMod r) m := by
      intro i
      obtain ⟨rem, hrem⟩ := hk4.2 hδ ρ' hρ' i m hm
      rw [hrem, mul_add]
      set s_i : OR r := sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n * c i)
      have hs_eq : embOR r (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n)) *
          embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) = embOR r s_i := by
        dsimp only [s_i]; rw [map_mul (sOR r h3 _), map_mul (embOR r)]
      have hrho_inv : (embOR r ((ρ' : ℤ_[r]) • gaussSumOR r))⁻¹ =
          (((ρ'⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) : ℚ_[r]) • (embOR r (gaussSumOR r))⁻¹ := by
        have hsc : embOR r ((ρ' : ℤ_[r]) • gaussSumOR r) =
            algebraMap ℚ_[r] (Kl r) ((ρ' : ℤ_[r]) : ℚ_[r]) * embOR r (gaussSumOR r) := by
          rw [Algebra.smul_def, map_mul (embOR r)]
          change embOR r (AdjoinRoot.of _ (ρ' : ℤ_[r])) * _ = _
          rw [embOR_of]
        rw [hsc, mul_inv, Algebra.smul_def]
        congr 1
        have hmul1 : (((ρ'⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) : ℚ_[r]) * ((ρ' : ℤ_[r]) : ℚ_[r]) = 1 := by
          rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
        exact inv_eq_of_mul_eq_one_left (by rw [← map_mul, hmul1, map_one])
      have hmain_eq : embOR r (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n)) *
          (embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) *
            ((embOR r ((ρ' : ℤ_[r]) • gaussSumOR r))⁻¹ *
              (2 * embOR r (OL.im r A (cuspSeriesOL r h3 A hA0 hq (cuspParamPos r A i) m))))) =
          ((2 * ((ρ'⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) : ℤ_[r]) : ℚ_[r]) •
            (embOR r (s_i * OL.im r A (cuspSeriesOL r h3 A hA0 hq (cuspParamPos r A i) m)) *
              (embOR r (gaussSumOR r))⁻¹) := by
        have h2c : ((2 : ℤ_[r]) : ℚ_[r]) = 2 := map_ofNat (algebraMap ℤ_[r] ℚ_[r]) 2
        rw [← mul_assoc, hs_eq, hrho_inv, map_mul (embOR r)]
        simp only [Algebra.smul_def, PadicInt.coe_mul, h2c, map_mul, map_ofNat]
        ring
      have hrem_eq : embOR r (sOR r h3 (unitOfMemHalf r hm) (lamO r ^ n)) *
          (embOR r (sOR r h3 (unitOfMemHalf r hm) (c i)) *
            embOR r (lamO r ^ ((r - 1) / 2) * rem)) =
          embOR r (lamO r * (s_i * (lamO r ^ ((r - 1) / 2 - 1) * rem))) := by
        rw [← mul_assoc, hs_eq, ← map_mul (embOR r)]
        congr 1
        have hpow : lamO r ^ ((r - 1) / 2) = lamO r * lamO r ^ ((r - 1) / 2 - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hg_pos, pow_succ']
        rw [hpow]; ring
      obtain ⟨z_m, hz_m_tr, hz_m_mod⟩ :=
        htr_gauss (s_i * OL.im r A (cuspSeriesOL r h3 A hA0 hq (cuspParamPos r A i) m))
      obtain ⟨z_r, hz_r_tr, hz_r_mod⟩ :=
        htr_lam (s_i * (lamO r ^ ((r - 1) / 2 - 1) * rem))
      refine ⟨(2 * ((ρ'⁻¹ : ℤ_[r]ˣ) : ℤ_[r])) * z_m + z_r, ?_, ?_⟩
      · rw [mul_add, map_add, hmain_eq, hrem_eq, LinearMap.map_smul, smul_eq_mul,
          ← hz_m_tr, ← hz_r_tr]
        push_cast; rfl
      · rw [map_add, map_mul, map_mul, map_ofNat, hz_m_mod, hz_r_mod, add_zero,
          ← htd_pos_eq i m hm]
        dsimp only [κ, s_i]
        ring
    choose zs hzs_tr hzs_mod using hterm_z
    have hsum_Q : (((r - 1 : ℕ) : ℤ_[r]) * D.L E m : ℚ_[r]) =
        ((∑ i : Fin ((r - 1) / 2), zs i : ℤ_[r]) : ℚ_[r]) := by
      have hcoe_sum : ((∑ i : Fin ((r - 1) / 2), zs i : ℤ_[r]) : ℚ_[r]) =
          ∑ i : Fin ((r - 1) / 2), (zs i : ℚ_[r]) :=
        map_sum (algebraMap ℤ_[r] ℚ_[r]) zs Finset.univ
      rw [hcoe_sum]
      push_cast
      rw [htrace]
      exact (sum_congr rfl fun i _ => hzs_tr i).symm
    have hsum_Z : ((r - 1 : ℕ) : ℤ_[r]) * D.L E m = ∑ i : Fin ((r - 1) / 2), zs i :=
      PadicInt.coe_inj.mp hsum_Q
    have hmod := congrArg PadicInt.toZMod hsum_Z
    rw [map_mul, hrm1_zmod, neg_one_mul, map_sum,
      sum_congr rfl fun i _ => hzs_mod i, sum_neg_distrib] at hmod
    have hpos_eq : PadicInt.toZMod (D.L E m) =
        ∑ i : Fin ((r - 1) / 2), (td_pos i).vec (A : ZMod r) m := neg_inj.mp hmod
    rw [hpos_eq, List.map_map]
    exact (Fin.sum_univ_def (fun i => (td_pos i).vec (A : ZMod r) m)).symm

/-- **Reduction of `LOGk_levelTwo` to `k1`, `k3`, `k4` (with `k2`, `k5`, `k6`, and Lemma 9.4
proved unconditionally).** Matches the binders and conclusion of `LOGk_levelTwo` in
the bridge specification word for word. -/
theorem LOGk_levelTwo_of_k1_k3_k4 (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (D : LogData r A)
    (hk1 : LOGk1_prop r h7 A (ne_zero_of_legendre hA) D)
    (hk3 : LOGk3_prop r h7 A hA hq)
    (hk4 : ∀ ext : ExtLogData r h7 A (ne_zero_of_legendre hA) D,
      LOGk4_prop r h7 A hA hq D ext) :
    LevelTwoStd r A D := by
  obtain ⟨ext⟩ := hk1
  have hk6 := LOGk6_assembly r h7 A hA hq D ext hk3 (hk4 ext)
  refine ⟨⟨fun n => {v : ℕ → ZMod r |
      ∃ Ds : List (TubeDatum r (fermatQuotient r A : ZMod r) (deltaA r A : ZMod r) n),
        ∀ m ∈ Icc 1 ((r - 1) / 2), v m = (Ds.map fun td => td.vec (A : ZMod r) m).sum},
    fun _ _ _ h => h⟩, ?_⟩
  intro E hE_fix ⟨y, hEy⟩
  apply hk6 2 (by norm_num) E hE_fix
  refine ⟨y, ?_⟩
  rw [actOR_lamO_sq, hEy]

end LevelTwoReduction

end GenFermat.Bridge

end
