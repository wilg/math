/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveLogConstruct
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

/-!
# The count for the logarithm's construction: statement LOG-s1

Skeleton the logarithm specification, section 3 (`LOGs1_count`);

Every proof in this file is complete. Nothing here proves any case of `GenFermat.Conjecture`, nor does it construct `LogData` on its own (`MattuckQp` and the other pieces of
the logarithm specification enter as explicit hypotheses).

* `exists_mod_r_gen`: an abelian group with no `r`-torsion that contains a finite-index subgroup
  isomorphic to `ℤ_r ^ g` satisfies `|G / r G| = r ^ g`, hence is generated modulo `r` by `g`
  elements.
* `LOGs1_count_proved`: word-for-word proof of `LOGs1_count` from `MattuckQp`, absence of
  `r`-torsion in `J(ℚ_r)`, and modulo-`r` density of `J(ℚ_r)` in the Galois-fixed part of the
  standard local module.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

section Construct

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- In an abelian group quotient `G ⧸ N` that carries a `ℤ / r ℤ`-vector space structure of
cardinality `r ^ g`, choosing lifts of a basis gives `g` elements spanning `G` modulo `N`. -/
theorem exists_lift_of_card_quot {G : Type*} [AddCommGroup G] {N : AddSubgroup G}
    [Module (ZMod r) (G ⧸ N)] [Finite (G ⧸ N)] (g : ℕ) (hcard : Nat.card (G ⧸ N) = r ^ g) :
    ∃ d : Fin g → G, ∀ D : G, ∃ n : Fin g → ℤ, D - ∑ i, n i • d i ∈ N := by
  have : Module.Finite (ZMod r) (G ⧸ N) := Module.Finite.of_finite
  have hfinrank : Module.finrank (ZMod r) (G ⧸ N) = g := by
    have hpow : r ^ Module.finrank (ZMod r) (G ⧸ N) = r ^ g := by
      have hc := Module.natCard_eq_pow_finrank (K := ZMod r) (V := G ⧸ N)
      rw [hcard, Nat.card_zmod] at hc
      exact hc.symm
    exact Nat.pow_right_injective (Fact.out : r.Prime).two_le hpow
  let B : Module.Basis (Fin g) (ZMod r) (G ⧸ N) :=
    Module.finBasisOfFinrankEq (ZMod r) (G ⧸ N) hfinrank
  let mkQ : G →+ G ⧸ N := QuotientAddGroup.mk' N
  choose d hd using fun i : Fin g => QuotientAddGroup.mk'_surjective N (B i)
  refine ⟨d, fun D => ?_⟩
  let c : Fin g → ZMod r := B.equivFun (mkQ D)
  let n : Fin g → ℤ := fun i => (c i).val
  refine ⟨n, ?_⟩
  rw [← QuotientAddGroup.ker_mk' N, AddMonoidHom.mem_ker, map_sub, map_sum, sub_eq_zero]
  symm
  calc ∑ i, mkQ (n i • d i)
    _ = ∑ i, c i • B i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, hd i]
        show ((c i).val : ℤ) • B i = c i • B i
        rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_zmod_val]
    _ = mkQ D := B.sum_equivFun (mkQ D)

/-- If an abelian group `G` has no `r`-torsion and contains a finite-index subgroup isomorphic to
`ℤ_r ^ g`, then `G / r G` has cardinality `r ^ g`, hence dimension `g` over `ℤ / r ℤ`, so `G` is
generated modulo `r` by `g` elements. -/
theorem exists_mod_r_gen {G : Type*} [AddCommGroup G] (g : ℕ)
    (hT : ∀ D : G, (r : ℤ) • D = 0 → D = 0)
    (H : AddSubgroup G) (hHfin : H.FiniteIndex) (e : H ≃+ (Fin g → ℤ_[r])) :
    ∃ d : Fin g → G, ∀ D : G, ∃ (n : Fin g → ℤ) (D' : G),
      D = ∑ i, n i • d i + (r : ℤ) • D' := by
  have : H.FiniteIndex := hHfin
  let φ : G →+ G :=
    { toFun := fun x => (r : ℤ) • x
      map_zero' := smul_zero (r : ℤ)
      map_add' := fun x y => smul_add (r : ℤ) x y }
  have hφ_inj : Function.Injective φ :=
    (injective_iff_map_eq_zero φ).2 fun D hD => hT D hD
  have hle : H.map φ ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    exact H.zsmul_mem hx r
  let ψ : H →+ (Fin g → ZMod r) :=
    { toFun := fun x i => PadicInt.toZMod (e x i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  have hψ_surj : Function.Surjective ψ := by
    intro v
    refine ⟨e.symm (fun i => ((v i).val : ℤ_[r])), ?_⟩
    ext i
    simp [ψ]
  have hcomap : (H.map φ).comap H.subtype = ψ.ker := by
    ext x
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_map, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hx_eq : (r : ℤ) • (⟨y, hy⟩ : H) = x := Subtype.ext (by simpa [φ] using hyx)
      rw [← hx_eq, map_zsmul]
      ext i
      simp [zsmul_eq_mul]
    · intro hx
      have hdvd : ∀ i : Fin g, ∃ u : ℤ_[r], e x i = (r : ℤ_[r]) * u := fun i =>
        (padic_dvd_iff_toZMod (e x i)).2 (congrFun hx i)
      choose u hu using hdvd
      let y : H := e.symm u
      refine ⟨y, y.2, ?_⟩
      have hyx : (r : ℤ) • y = x := by
        apply e.injective
        rw [map_zsmul]
        ext i
        rw [Pi.smul_apply, e.apply_symm_apply, zsmul_eq_mul, Int.cast_natCast, hu i]
      simpa [φ] using congrArg Subtype.val hyx
  have hrel : (H.map φ).relIndex H = r ^ g := calc
    (H.map φ).relIndex H = (H.map φ).relIndex H.subtype.range := by rw [H.range_subtype]
    _ = ((H.map φ).comap H.subtype).index := (AddSubgroup.index_comap (H.map φ) H.subtype).symm
    _ = r ^ g := by
      rw [hcomap, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hψ_surj,
        AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
        Fintype.card_fin]
  have hidx_eq : φ.range.index * H.index = r ^ g * H.index := by
    rw [mul_comm, ← H.index_map_of_injective hφ_inj, ← AddSubgroup.relIndex_mul_index hle, hrel]
  have hcardQ : Nat.card (G ⧸ φ.range) = r ^ g :=
    Nat.mul_right_cancel AddSubgroup.index_pos hidx_eq
  have hQ_ne : Nat.card (G ⧸ φ.range) ≠ 0 := by
    rw [hcardQ]
    exact pow_ne_zero g (NeZero.ne r)
  obtain ⟨d, hd⟩ := @exists_lift_of_card_quot r _ _ _ G _ φ.range
    (QuotientAddGroup.zmodModule fun x => ⟨x, natCast_zsmul x r⟩)
    (Nat.finite_of_card_ne_zero hQ_ne) g hcardQ
  refine ⟨d, fun D => ?_⟩
  obtain ⟨n, D', hD'⟩ := hd D
  refine ⟨n, D', ?_⟩
  change (r : ℤ) • D' = D - ∑ i, n i • d i at hD'
  rw [hD', add_sub_cancel]

/-- **LOG-s1 (proved).** The count: the fixed part of the standard local module is generated modulo
`r` by `g = (r - 1) / 2` elements, given Mattuck's theorem (`MattuckQp`), the absence of
`r`-torsion in `J(ℚ_r)` (LOG-s0), and modulo-`r` density of `J(ℚ_r)` in the fixed part
(LOG-q1 at `n = 1`). Matches `LOGs1_count` in the logarithm specification word for word. -/
theorem LOGs1_count_proved (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0) (hM : MattuckQp)
    (hT : ∀ D : J ℚ_[r] r (A : ℚ_[r]), (r : ℤ) • D = 0 → D = 0)
    (hQ1 : ∀ x : JLs r A, FixedL r A x → ∃ (D : J ℚ_[r] r (A : ℚ_[r])) (z : JLs r A),
      FixedL r A z ∧ x = Compl.of r _ (bcQ r A D) + (r : ℤ) • z) :
    FixedGen r A := by
  obtain ⟨H, hHfin, ⟨e⟩⟩ := hM r A hA0
  obtain ⟨d, hd⟩ := exists_mod_r_gen ((r - 1) / 2) hT H hHfin e
  let β : J ℚ_[r] r (A : ℚ_[r]) →+ JLs r A := (Compl.of r _).comp (bcQ r A)
  refine ⟨fun i => β (d i), fun i => fixedL_bcQ r A (d i), fun x hx => ?_⟩
  obtain ⟨D, z₀, hz₀, rfl⟩ := hQ1 x hx
  obtain ⟨n, D', rfl⟩ := hd D
  refine ⟨n, β D' + z₀, (fixedL_bcQ r A D').add hz₀, ?_⟩
  show β (∑ i, n i • d i + (r : ℤ) • D') + (r : ℤ) • z₀
    = ∑ i, n i • β (d i) + (r : ℤ) • (β D' + z₀)
  rw [map_add, map_sum, map_zsmul, smul_add, add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => map_zsmul β (n i) (d i)

end Construct

end GenFermat.Bridge
