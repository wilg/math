/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeAnchor
public import GenFermat.FiveFiveBridgeModules
import Mathlib.Tactic

/-!
# Gap G01 of the bridge from C03: `(1 - ζ)`-torsion-freeness passes to the completion

skeleton the bridge specification;

Every proof in this file is complete, with no new definitions. Nothing here proves
any case of `GenFermat.Conjecture`.

* `Compl.one_sub_injective`: if an endomorphism `T` of an abelian group `M` satisfies
  `1 + T + … + T ^ (r - 1) = 0` and `1 - T` kills nothing in `M`, then `Compl.map r (1 - T)` kills
  nothing in the `r`-adic completion `Compl r M`. Proof: `Q = ∑_{k < r} ∑_{j < k} T ^ j` satisfies
  `(1 - T) ∘ Q = r` on `M`; if `(1 - T) z = 0` in the completion and `x` lifts `z` modulo
  `r ^ (n + 1)`, then `(1 - T) x = r ^ (n + 1) m = (1 - T) (Q (r ^ n m))`, so injectivity of
  `1 - T` gives `x = r ^ n (Q m)`, killing `z` modulo `r ^ n` for every `n`.
* `Setting.Anchor.tfk_of_lam_injective`: for any non-zero integer `A` and any anchored `Setting r A`,
  if `J.lam a.ζK _ D = 0 → D = 0` on `J(ℚ(ζ_r))`, then `S.TFK` holds.
* `G01_of_C03`: Gap G01 (`S.TFK` for `A = A_r`) proved from `C03_torsionFree_global`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset
open GenFermat.FiveFive GenFermat.OddHyperelliptic

/-- **Completion preserves `(1 - T)`-torsion-freeness** when `1 + T + … + T ^ (r - 1) = 0`. -/
theorem Compl.one_sub_injective (r : ℕ) {M : Type} [AddCommGroup M] (T : AddMonoid.End M)
    (hT : ∑ k ∈ Finset.range r, T ^ k = 0) (hL : ∀ m : M, (1 - T) m = 0 → m = 0)
    (z : Compl r M) (hz : Compl.map r (1 - T) z = 0) : z = 0 := by
  have hgeom : ∀ k : ℕ, (1 - T) * (∑ j ∈ Finset.range k, T ^ j) = 1 - T ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  let Q : AddMonoid.End M := ∑ k ∈ Finset.range r, ∑ j ∈ Finset.range k, T ^ j
  have hLQ : (1 - T) * Q = r • (1 : AddMonoid.End M) := by
    change (1 - T) * (∑ k ∈ Finset.range r, ∑ j ∈ Finset.range k, T ^ j) = _
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => hgeom k, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, hT, sub_zero]
  have hLQ_apply : ∀ y : M, (1 - T) (Q y) = (r : ℤ) • y := fun y => by
    have := congrArg (fun f : AddMonoid.End M => f y) hLQ
    simpa [natCast_zsmul] using this
  let I : Ideal ℤ := Ideal.span {(r : ℤ)}
  ext n
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective
    (I ^ (n + 1) • ⊤ : Submodule ℤ M) (z.val (n + 1))
  have hLx_zero :
      Submodule.Quotient.mk (p := (I ^ (n + 1) • ⊤ : Submodule ℤ M)) ((1 - T) x) = 0 := by
    have hval : (AdicCompletion.map I (1 - T).toIntLinearMap z).val (n + 1) = 0 := by
      change (Compl.map r (1 - T) z).val (n + 1) = 0
      rw [hz]
      rfl
    rw [AdicCompletion.map_val_apply, ← hx, LinearMap.reduceModIdeal_apply] at hval
    exact hval
  rw [Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hLx_zero
  obtain ⟨m, -, hm⟩ := hLx_zero
  have hker : (1 - T) (x - Q (((r : ℤ) ^ n) • m)) = 0 := by
    rw [map_sub, hLQ_apply, ← mul_smul, ← pow_succ', hm, sub_self]
  have hx_eq : x = ((r : ℤ) ^ n) • Q m := by
    rw [sub_eq_zero.mp (hL _ hker), map_zsmul]
  have hmem_n : x ∈ (I ^ n • ⊤ : Submodule ℤ M) := by
    rw [hx_eq, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_pointwise_smul (Q m) ((r : ℤ) ^ n) ⊤ Submodule.mem_top
  rw [← z.property (Nat.le_succ n), ← hx]
  change Submodule.factor _ (Submodule.mkQ _ x) = 0
  rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hmem_n

section Global

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **Global torsion-freeness (`TFK`) for any anchored `Setting`**, given `(1 - ζK)`-torsion-freeness
of `J(K)`. -/
theorem Setting.Anchor.tfk_of_lam_injective {A : ℤ} (hA0 : A ≠ 0) (S : Setting r A)
    (a : S.Anchor)
    (hJ : ∀ D : J (Kg r) r (A : Kg r), J.lam a.ζK a.ζK_prim.pow_eq_one D = 0 → D = 0) :
    S.TFK := by
  have : IsSmooth (Kg r) r (A : Kg r) := isSmooth_intCast (Kg r) (NeZero.ne r) hA0
  set T : AddMonoid.End (J (Kg r) r (A : Kg r)) := zetaEnd a.ζK a.ζK_prim.pow_eq_one
  intro y hy
  apply a.eK.injective
  rw [map_zero]
  refine Compl.one_sub_injective r T (sum_zetaEnd a.ζK_prim) hJ (a.eK y) ?_
  have hmap : Compl.map r (1 - T) (a.eK y) = a.eK y - Compl.map r T (a.eK y) := by
    have h1 := congrArg (fun f : Compl r _ →+ Compl r _ => f (a.eK y))
      (map_sub (complMapHom r) (1 : AddMonoid.End _) T)
    change Compl.map r (1 - T) (a.eK y) =
      Compl.map r (AddMonoidHom.id _) (a.eK y) - Compl.map r T (a.eK y) at h1
    rw [Compl.map_id'] at h1
    exact h1
  have heK : a.eK y - Compl.map r T (a.eK y) = a.eK (S.lam • y) := by
    rw [a.lam_eq, sub_smul, one_smul, map_sub, a.eK_ζ]
    rfl
  rw [hmap, heK, hy, map_zero]

/-- **G01 from C03.** For `r ≥ 7`, if `J.lam ζ` kills nothing on `J(ℚ(ζ_r))` for every non-trivial
`r`-th root of unity `ζ` (`C03`), then `lam` kills nothing in `S.JK` (`S.TFK`) for every anchored
`Setting r (Ar r)`. -/
theorem G01_of_C03 (h7 : 7 ≤ r)
    (hC03 : ∀ (ζ : Kg r) (hζ : ζ ^ r = 1), ζ ≠ 1 →
      ∀ D : J (Kg r) r ((Ar r : ℤ) : Kg r), J.lam ζ hζ D = 0 → D = 0)
    (S : Setting r (Ar r)) (a : S.Anchor) : S.TFK :=
  a.tfk_of_lam_injective (Ar_ne_zero r) S
    (hC03 a.ζK a.ζK_prim.pow_eq_one (a.ζK_prim.ne_one (by omega)))

end Global

end GenFermat.Bridge

end
