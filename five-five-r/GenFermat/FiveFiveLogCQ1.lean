/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstruct
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Tactic

/-!
# Density of `J(ℚ_r)` in the Galois-fixed completion

Skeleton the logarithm specification, statement `LOGq1_dense` (section 2);

Complete proof of `GenFermat.Bridge.LOGq1_dense_proved` (`LOGq1_dense` of
the logarithm specification word for word); nothing here constructs a logarithm or proves
any case of `GenFermat.Conjecture`.

The argument:
1. By Stacks 05GG (`AdicCompletion.pow_smul_top_eq_ker_eval` for the principal ideal `(r)` of `ℤ`),
   lifting `x.val n` to `y₀ ∈ J(K_λ)` writes `x = Compl.of y₀ + r ^ n • z₀` in `JLs r A`.
2. Applying `sLs σ` (`σ ∈ (ℤ/r)ˣ`) and summing over the Galois group of order `r - 1` gives
   `(r - 1) • x = Compl.of S + r ^ n • Z`, where `S = ∑_τ gL τ y₀` is Galois-fixed in `J(K_λ)` and
   `Z = ∑_τ sLs τ z₀` satisfies `FixedL r A Z`.
3. Choosing Bézout coefficients `m * (r - 1) + k * r ^ n = 1` in `ℤ` and descending `m • S` via
   `hp2` (`LOG-p2`) to `D ∈ J(ℚ_r)` yields `x = Compl.of (bcQ D) + r ^ n • (m • Z + k • x)` with
   `FixedL r A (m • Z + k • x)`.
-/

namespace GenFermat.Bridge

open Finset GenFermat.OddHyperelliptic

section Private

private theorem exists_of_add_zsmul {r : ℕ} {M : Type} [AddCommGroup M]
    (x : Compl r M) (n : ℕ) :
    ∃ (y₀ : M) (z₀ : Compl r M), x = Compl.of r M y₀ + ((r : ℤ) ^ n) • z₀ := by
  let I : Ideal ℤ := Ideal.span {(r : ℤ)}
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective (I ^ n • ⊤ : Submodule ℤ M) (x.val n)
  have hker : x - Compl.of r M y₀ ∈ LinearMap.ker (AdicCompletion.eval I M n) := by
    rw [LinearMap.mem_ker, AdicCompletion.eval_apply, AdicCompletion.val_sub_apply]
    change x.val n - Submodule.Quotient.mk y₀ = 0
    rw [hy₀, sub_self]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval ⟨{(r : ℤ)}, by simp [I]⟩,
    Ideal.span_singleton_pow] at hker
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Compl r M, x - Compl.of r M y₀ = ((r : ℤ) ^ n) • z₀ := by
    refine Submodule.smul_induction_on hker
      (fun a ha u _ => ?_) (fun u₁ u₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ?_)
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨c • u, mul_smul _ _ _⟩
    · exact ⟨z₁ + z₂, by rw [hz₁, hz₂, ← smul_add]⟩
  exact ⟨y₀, z₀, by rw [← hz₀, add_sub_cancel]⟩

private theorem autL_comp {r : ℕ} [Fact r.Prime] [NeZero r] (σ τ : (ZMod r)ˣ) :
    ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r).comp
      ((autL r τ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r) =
    ((autL r (σ * τ) : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r) := by
  ext z
  change autL r σ (autL r τ z) = autL r (σ * τ) z
  unfold autL
  rw [map_mul, AlgEquiv.mul_apply]

private theorem gL_comp {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (A : ℤ) (σ τ : (ZMod r)ˣ) :
    (gL r A σ).comp (gL r A τ) = gL r A (σ * τ) := by
  refine AddMonoidHom.ext fun y => ?_
  rw [AddMonoidHom.comp_apply]
  simp only [gL, JmapInt_eq]
  rw [JmapEq_comp]
  exact DFunLike.congr_fun (JmapEq_congr (autL_comp σ τ) _ _ _ _) y

private theorem gL_mul_apply {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (A : ℤ) (σ τ : (ZMod r)ˣ) (y : J (Kl r) r (A : Kl r)) :
    gL r A σ (gL r A τ y) = gL r A (σ * τ) y :=
  DFunLike.congr_fun (gL_comp A σ τ) y

private theorem sLs_mul_apply {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (A : ℤ) (σ τ : (ZMod r)ˣ) (z : JLs r A) :
    sLs r A σ (sLs r A τ z) = sLs r A (σ * τ) z := by
  unfold sLs
  rw [← AddMonoidHom.comp_apply, ← Compl.map_comp', gL_comp]

private theorem sLs_of {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (A : ℤ) (σ : (ZMod r)ˣ) (y : J (Kl r) r (A : Kl r)) :
    sLs r A σ (Compl.of r _ y) = Compl.of r _ (gL r A σ y) :=
  Compl.map_of_apply r _ _

private theorem gL_sum_univ {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (A : ℤ) (y₀ : J (Kl r) r (A : Kl r)) (σ : (ZMod r)ˣ) :
    gL r A σ (∑ τ : (ZMod r)ˣ, gL r A τ y₀) = ∑ τ : (ZMod r)ˣ, gL r A τ y₀ := by
  rw [map_sum]
  simp_rw [gL_mul_apply]
  exact Fintype.sum_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ) _ _ fun _ => rfl

private theorem fixedL_sum_sLs {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]
    (A : ℤ) (z₀ : JLs r A) :
    FixedL r A (∑ τ : (ZMod r)ˣ, sLs r A τ z₀) := fun σ => by
  rw [map_sum]
  simp_rw [sLs_mul_apply]
  exact Fintype.sum_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ) _ _ fun _ => rfl

end Private

@[expose] public section

section Construct

set_option linter.unusedVariables false

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **LOG-q1, proved (`LOGq1_dense` of the logarithm specification, word for word).**
`J(ℚ_r)` is dense in the Galois-fixed part of the completion of `J(K_λ)`: every fixed element is,
to any precision `r ^ n`, the image of a class of `J(ℚ_r)` plus `r ^ n` times a fixed element,
given `LOG-p2` (`hp2`). -/
theorem LOGq1_dense_proved (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0)
    (hp2 : ∀ x : J (Kl r) r (A : Kl r), (∀ σ : (ZMod r)ˣ, gL r A σ x = x) →
      ∃ D, bcQ r A D = x)
    (x : JLs r A) (hx : FixedL r A x) (n : ℕ) :
    ∃ (D : J ℚ_[r] r (A : ℚ_[r])) (z : JLs r A),
      FixedL r A z ∧ x = Compl.of r _ (bcQ r A D) + ((r : ℤ) ^ n) • z := by
  obtain ⟨y₀, z₀, hx0⟩ := exists_of_add_zsmul x n
  set S : J (Kl r) r (A : Kl r) := ∑ τ : (ZMod r)ˣ, gL r A τ y₀
  set Z : JLs r A := ∑ τ : (ZMod r)ˣ, sLs r A τ z₀
  set q : ℤ := (r : ℤ) - 1
  have hcard : ((Fintype.card (ZMod r)ˣ : ℕ) : ℤ) = q := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : r.Prime)]
    omega
  have hstep : ∀ σ : (ZMod r)ˣ,
      x = Compl.of r _ (gL r A σ y₀) + ((r : ℤ) ^ n) • sLs r A σ z₀ := fun σ => by
    have := congrArg (sLs r A σ) hx0
    rwa [hx σ, map_add, map_zsmul, sLs_of] at this
  have hsum := Finset.sum_congr rfl fun σ (_ : σ ∈ (Finset.univ : Finset (ZMod r)ˣ)) => hstep σ
  rw [Finset.sum_const, Finset.card_univ, ← natCast_zsmul, hcard,
    Finset.sum_add_distrib, ← map_sum, ← Finset.smul_sum] at hsum
  have hcop : IsCoprime q ((r : ℤ) ^ n) :=
    (show IsCoprime q (r : ℤ) from ⟨-1, 1, by simp [q]⟩).pow_right
  obtain ⟨m, k, hmk⟩ := hcop
  obtain ⟨D, hD⟩ := hp2 (m • S) fun σ => by rw [map_zsmul, gL_sum_univ]
  refine ⟨D, m • Z + k • x, ((fixedL_sum_sLs A z₀).zsmul m).add (hx.zsmul k), ?_⟩
  rw [hD, map_zsmul, smul_add, ← add_assoc, smul_comm ((r : ℤ) ^ n) m Z, ← smul_add, ← hsum,
    ← mul_smul, ← mul_smul, ← add_smul, mul_comm ((r : ℤ) ^ n) k, hmk, one_smul]

end Construct

end

end GenFermat.Bridge
