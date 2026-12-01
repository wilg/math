/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstruct
import Mathlib.Tactic

/-!
# Strictness of `J(ℚ_r) → JLs` for the logarithm of the fifth-powers bridge

skeleton the logarithm specification, section 2;

Every proof in this file is complete. Nothing here proves any case of `GenFermat.Conjecture` or constructs a logarithm.

* `Compl.exists_eq_pow_smul_of_of_eq`: if the image of `x : M` in the `r`-adic completion is
  `r ^ n` times an element of the completion, then `x` is already `r ^ n` times an element of `M`
  (evaluating at level `n`, where `r ^ n` kills `M ⧸ (r ^ n) M`).
* `gL_mul`: the Galois action `gL r A` on `J(K_λ)` respects multiplication in `(ZMod r)ˣ`.
* `gL_bcQ`: every class in the image of `bcQ r A : J(ℚ_r) → J(K_λ)` is fixed by `gL r A`.
* `LOGq2_strict_proved`: the statement `LOGq2_strict` of the logarithm specification,
  word for word, proved by evaluating in `J(K_λ) ⧸ r ^ n`, summing over `Gal(K_λ / ℚ_r) ≃ (ZMod r)ˣ`
  of order `r - 1` (prime to `r`), descending via `hp2`, and injecting via `hp1`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

/-- If the image of `x : M` in `Compl r M` is `((r : ℤ) ^ n) • z`, then `x = ((r : ℤ) ^ n) • y`
for some `y : M`. -/
theorem Compl.exists_eq_pow_smul_of_of_eq (r : ℕ) {M : Type} [AddCommGroup M]
    (x : M) (n : ℕ) (z : Compl r M)
    (h : Compl.of r M x = ((r : ℤ) ^ n) • z) :
    ∃ y : M, x = ((r : ℤ) ^ n) • y := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {(r : ℤ)}) M n z)
  have hev := congrArg (AdicCompletion.eval (Ideal.span {(r : ℤ)}) M n) h
  rw [show AdicCompletion.eval (Ideal.span {(r : ℤ)}) M n (Compl.of r M x) =
      Submodule.Quotient.mk x from rfl, map_zsmul, ← hw, ← Submodule.Quotient.mk_smul] at hev
  have hzero :
      (Submodule.Quotient.mk (((r : ℤ) ^ n) • w) :
        M ⧸ (Ideal.span {(r : ℤ)} ^ n • ⊤ : Submodule ℤ M)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_smul
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (r : ℤ)) n) Submodule.mem_top)
  have hmem : x ∈ (Ideal.span {(r : ℤ)} ^ n • ⊤ : Submodule ℤ M) :=
    (Submodule.Quotient.mk_eq_zero _).mp (hev.trans hzero)
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  exact ⟨y, hy.symm⟩

section Strict

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- The Galois action `gL r A` on `J(K_λ)` composes according to multiplication in `(ZMod r)ˣ`. -/
theorem gL_mul (A : ℤ) (τ σ : (ZMod r)ˣ) (y : J (Kl r) r (A : Kl r)) :
    gL r A τ (gL r A σ y) = gL r A (τ * σ) y := by
  simp only [gL, JmapInt_eq]
  rw [JmapEq_comp]
  have hcomp :
      ((autL r τ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r).comp
        ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r) =
      ((autL r (τ * σ) : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r) := by
    ext c
    show autL r τ (autL r σ c) = autL r (τ * σ) c
    unfold autL
    rw [map_mul, AlgEquiv.mul_apply]
  exact DFunLike.congr_fun (JmapEq_congr hcomp _ _ _ _) y

/-- Every class in `J(K_λ)` coming from `J(ℚ_r)` via `bcQ r A` is fixed by `gL r A`. -/
theorem gL_bcQ (A : ℤ) (σ : (ZMod r)ˣ) (D : J ℚ_[r] r (A : ℚ_[r])) :
    gL r A σ (bcQ r A D) = bcQ r A D := by
  have hf : ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r).comp (algebraMap ℚ_[r] (Kl r))
      = algebraMap ℚ_[r] (Kl r) := RingHom.ext fun z => (autL r σ).commutes z
  simp only [gL, bcQ, JmapInt_eq]
  rw [JmapEq_comp]
  exact DFunLike.congr_fun (JmapEq_congr hf _ _ _ _) D

/-- **LOG-q2 (kind: assembly, pure algebra, given LOG-p1 and LOG-p2).** The map is strict: if
the image of `D ∈ J(ℚ_r)` in the completion is divisible by `r ^ n`, then a multiple of `D`
prime to `r` is `r ^ n` times a class of `J(ℚ_r)`. Statement word for word from
the logarithm specification (`LOGq2_strict`). -/
theorem LOGq2_strict_proved (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0)
    (hp1 : Function.Injective (bcQ r A))
    (hp2 : ∀ x : J (Kl r) r (A : Kl r), (∀ σ : (ZMod r)ˣ, gL r A σ x = x) →
      ∃ D, bcQ r A D = x)
    (D : J ℚ_[r] r (A : ℚ_[r])) (n : ℕ) (z : JLs r A)
    (h : Compl.of r _ (bcQ r A D) = ((r : ℤ) ^ n) • z) :
    ∃ (D' : J ℚ_[r] r (A : ℚ_[r])) (u : ℤ), ¬(r : ℤ) ∣ u ∧ u • D = ((r : ℤ) ^ n) • D' := by
  let _ := hA0
  obtain ⟨E, hE⟩ := Compl.exists_eq_pow_smul_of_of_eq r (bcQ r A D) n z h
  set N : J (Kl r) r (A : Kl r) := ∑ σ : (ZMod r)ˣ, gL r A σ E
  have hN_fix : ∀ τ : (ZMod r)ˣ, gL r A τ N = N := fun τ => by
    rw [map_sum]
    simp_rw [gL_mul]
    exact Fintype.sum_bijective (fun σ => τ * σ) (Group.mulLeft_bijective τ) _ _ fun _ => rfl
  obtain ⟨D', hD'⟩ := hp2 N hN_fix
  have hsum : bcQ r A (((r - 1 : ℕ) : ℤ) • D) = bcQ r A (((r : ℤ) ^ n) • D') := by
    have hcard : Fintype.card (ZMod r)ˣ = r - 1 := by rw [Fintype.card_units, ZMod.card]
    calc bcQ r A (((r - 1 : ℕ) : ℤ) • D)
        = ((r - 1 : ℕ) : ℤ) • bcQ r A D := map_zsmul _ _ _
      _ = (Fintype.card (ZMod r)ˣ) • bcQ r A D := by rw [natCast_zsmul, hcard]
      _ = ∑ _σ : (ZMod r)ˣ, bcQ r A D := by rw [Finset.sum_const, Finset.card_univ]
      _ = ∑ σ : (ZMod r)ˣ, gL r A σ (bcQ r A D) :=
          Finset.sum_congr rfl fun σ _ => (gL_bcQ A σ D).symm
      _ = ∑ σ : (ZMod r)ˣ, ((r : ℤ) ^ n) • gL r A σ E :=
          Finset.sum_congr rfl fun σ _ => by rw [hE, map_zsmul]
      _ = ((r : ℤ) ^ n) • N := (Finset.smul_sum).symm
      _ = ((r : ℤ) ^ n) • bcQ r A D' := by rw [hD']
      _ = bcQ r A (((r : ℤ) ^ n) • D') := (map_zsmul _ _ _).symm
  refine ⟨D', ((r - 1 : ℕ) : ℤ), ?_, hp1 hsum⟩
  intro hdvd
  exact absurd (Int.le_of_dvd (by omega) hdvd) (by omega)

end Strict

end GenFermat.Bridge

end
