/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeAnchor
public import GenFermat.FiveFiveBridgeDescent
public import GenFermat.OddHyperellipticDescentMap
import Mathlib.Tactic

/-!
# The bridge of the fifth-powers theorem: G03 reduced to the class group

Gap G03 of the bridge specification (`G03_descent_injective_global`: for every anchored instance
the global descent map is injective on `JK / lam JK`) is **not** proved here. What is proved:

* `G03_descent_injective_global_of_west`: G03, with the skeleton's arguments and conclusion, from
  one hypothesis about the class group `J(K)` of `y ^ 2 = x ^ r + A` over `K = ℚ(ζ_r)` itself
  (no completion, no interface, no anchor): a class of `J(K)` with trivial descent value
  (`GenFermat.OddHyperelliptic.J.descent`) is `(1 - ζ)` times a class. That hypothesis is
  H3(b) for `k = K` (the injectivity of the Kummer map of the isogeny `1 - ζ`) on the
  west's group.
* `Compl.of_lam`: `1 - ζ` on the completion, on the image of the group.

The argument: every element of the completion is the image of a class plus `r` times an element, and `r = v * lam ^ (r - 1)` in `O`, so modulo
`lam JK` every element is the image of a class; the descent map kills `lam JK` (the target is
killed by `lam`, `T_lam`) and is `J.descent` on the image of the group.

Scaffolding. Nothing here proves any case of `GenFermat.Conjecture`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag
open Polynomial GenFermat.OddHyperelliptic
open scoped nonZeroDivisors

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- In the anchored global module, the image of `(1 - ζ_K) D` is `lam` times the image of `D`. -/
theorem Compl.of_lam {A : ℤ} {S : Setting r A} (a : S.Anchor) (D : J (Kg r) r (A : Kg r)) :
    a.eK.symm (Compl.of r _ (J.lam a.ζK a.ζK_prim.pow_eq_one D)) =
      S.lam • a.eK.symm (Compl.of r _ D) := by
  apply a.eK.injective
  rw [AddEquiv.apply_symm_apply, a.lam_eq, sub_smul, one_smul, map_sub, a.eK_ζ,
    AddEquiv.apply_symm_apply, J.lam_apply, map_sub, Compl.map_of]
  rfl

/-- In an anchored `Setting`, every element of `JK` is the image of a class of `J(K)` plus `lam`
times an element. -/
theorem Setting.Anchor.exists_eq_of_add_lam {A : ℤ} {S : Setting r A} (a : S.Anchor)
    (D : S.JK) : ∃ (m : J (Kg r) r (A : Kg r)) (D' : S.JK),
      D = a.eK.symm (Compl.of r _ m) + S.lam • D' := by
  obtain ⟨m, y, hy⟩ := Compl.exists_eq_of_add_smul r (a.eK D)
  have hr : 1 ≤ r - 1 := by
    have := (Fact.out : r.Prime).two_le
    omega
  refine ⟨m, ((S.v : S.O) * S.lam ^ (r - 1 - 1)) • a.eK.symm y, ?_⟩
  have h1 : D = a.eK.symm (Compl.of r _ m) + (r : ℤ) • a.eK.symm y := by
    apply a.eK.injective
    rw [map_add, map_zsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hy]
  rw [h1, smul_smul]
  congr 1
  rw [← Int.cast_smul_eq_zsmul S.O, Int.cast_natCast, S.natCast_eq]
  congr 1
  rw [mul_comm S.lam, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]

/-- **G03 reduced to the class group**. The skeleton's G03, with its arguments and its
conclusion word for word, from one hypothesis `hwest` about the class group `J(K)` of
`y ^ 2 = x ^ r + A` over `K = ℚ(ζ_r)`: for every root of unity `ζ ≠ 1` of order dividing `r`, a
class with trivial descent value is `(1 - ζ)` times a class. H3(b) for `k = K` on the
west's group; it is the injectivity of the Kummer map of the isogeny `1 - ζ`, not proved here. -/
theorem G03_descent_injective_global_of_west (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0)
    (hwest : ∀ (ζ : Kg r) (hζ : ζ ^ r = 1), ζ ≠ 1 → ∀ [IsSmooth (Kg r) r (A : Kg r)]
      (D : J (Kg r) r (A : Kg r)), J.descent D = 0 → ∃ D₁, D = J.lam ζ hζ D₁)
    (S : Setting r A) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.PhiInj := by
  have : IsSmooth (Kg r) r (A : Kg r) := isSmooth_intCast (Kg r) (NeZero.ne r) hA0
  intro D hD
  obtain ⟨m, D', rfl⟩ := a.exists_eq_of_add_lam D
  have hm : J.descent m = 0 := by
    rw [← b.Φ_J m]
    rw [map_add, LinearMap.map_smul, b.T_lam, add_zero] at hD
    rw [hD, map_zero]
  have hζ1 : a.ζK ≠ 1 := a.ζK_prim.ne_one (Fact.out : r.Prime).one_lt
  obtain ⟨m₁, rfl⟩ := hwest a.ζK a.ζK_prim.pow_eq_one hζ1 m hm
  refine ⟨a.eK.symm (Compl.of r _ m₁) + D', ?_⟩
  rw [Compl.of_lam, smul_add]

end GenFermat.Bridge

end
