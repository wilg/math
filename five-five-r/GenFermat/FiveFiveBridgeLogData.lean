/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeModules
import Mathlib.Tactic

/-!
# The logarithm of the fifth-powers bridge as one object on the standard local module

Skeleton the bridge specification (the statement `D01L` and the statements `LOG-a0` to `LOG-k`);

**Scaffolding: definitions only.** Nothing here constructs a logarithm or proves any property of
one.

* `JLs r A`: the standard local module, the `r`-adic completion of `J(K_λ)`, `K_λ = ℚ_r(ζ_r)`.
  Every anchored `Setting` has `JL ≃+ JLs r A` through `Setting.Anchor.eL`.
* `sLs`, `FixedL`, `ptLs`, `zLs`: the Galois action, "fixed by the Galois group", the class of a
  `ℤ_r`-point minus `∞`, the action of `ζ`, all on `JLs r A`.
* `LogAdd`, `LogSurj`, `LogInj`, `LogTieStd`, `LogPts`, `IsLog`: the five properties of a
  logarithm of the standard object (section 7), read on fixed elements and, except
  additivity, in the coordinates `1, …, g`, `g = (r - 1) / 2`.
* `LogData r A`: a function with the five properties. Ours; not a published theorem.
* `LevelTwoStd`, `LogPackage`: level two for the logarithm of the standard object (Theorem 9.1, in the form of `Setting.LevelTwoModel`), and the data together with level two.
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

section Defs

variable (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- The standard local module: the `r`-adic completion of `J(K_λ)`, `K_λ = ℚ_r(ζ_r)`. Every
anchored `Setting` has `JL ≃+` this, through `Setting.Anchor.eL`. -/
abbrev JLs (A : ℤ) : Type := Compl r (J (Kl r) r (A : Kl r))

/-- The action of `σ ∈ (ℤ/r)ˣ = Gal(K_λ/ℚ_r)` on the standard local module. -/
noncomputable def sLs (A : ℤ) (σ : (ZMod r)ˣ) : JLs r A →+ JLs r A := Compl.map r (gL r A σ)

/-- Fixed by the Galois group: the completion of `J(ℚ_r)`. -/
def FixedL (A : ℤ) (x : JLs r A) : Prop := ∀ σ, sLs r A σ x = x

/-- The class of `(x, y) - ∞`, `x, y ∈ ℤ_r`, in the standard local module. -/
noncomputable def ptLs (A : ℤ) [IsSmooth (Kl r) r (A : Kl r)] (x y : ℤ_[r]) : JLs r A :=
  Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kl r))
    (algebraMap ℚ_[r] (Kl r) x) (algebraMap ℚ_[r] (Kl r) y))

/-- The action of `ζ` (the automorphism `(x, y) ↦ (ζ x, y)`) on the standard local module. -/
noncomputable def zLs (A : ℤ) : JLs r A →+ JLs r A :=
  Compl.map r (TL r A : J (Kl r) r (A : Kl r) →+ J (Kl r) r (A : Kl r))

/-!
**What the logarithm has to be** (section 7, on the standard object): a function
`L` on the standard local module which, on the Galois-fixed part and in the coordinates
`1, …, g`, is additive (`LogAdd`), a bijection onto `ℤ_r ^ g` (`LogSurj`, `LogInj`: Lemma 7.3), has
the first-order behaviour of `Setting.Anchor.LogTie` on residue discs (`LogTieStd`: proof of
Lemma 7.5), and takes the value `x₀ ^ m / (m y₀)` modulo `r` at the class of a `ℤ_r`-point
(`LogPts`: Corollary 7.4).
-/

/-- Additive on fixed elements, in every coordinate. -/
def LogAdd (A : ℤ) (L : JLs r A → ℕ → ℤ_[r]) : Prop :=
  ∀ x y : JLs r A, FixedL r A x → FixedL r A y → ∀ m, L (x + y) m = L x m + L y m

/-- Onto `ℤ_r ^ g` from the fixed elements, in the coordinates `1, …, g`. -/
def LogSurj (A : ℤ) (L : JLs r A → ℕ → ℤ_[r]) : Prop :=
  ∀ w : ℕ → ℤ_[r], ∃ Q : JLs r A, FixedL r A Q ∧ ∀ m ∈ Icc 1 ((r - 1) / 2), L Q m = w m

/-- Injective on the fixed elements, read in the coordinates `1, …, g`. -/
def LogInj (A : ℤ) (L : JLs r A → ℕ → ℤ_[r]) : Prop :=
  ∀ x y : JLs r A, FixedL r A x → FixedL r A y →
    (∀ m ∈ Icc 1 ((r - 1) / 2), L x m = L y m) → x = y

/-- The tie of `Setting.Anchor.LogTie`, on the standard object: for `ℤ_r`-points `P₀ = (x₀, y₀)`
(`y₀` a unit) and `P = (x, y)` congruent to it modulo `r`, and `1 ≤ m ≤ g`,
`L([P] - [P₀])_m · y₀ = (x - x₀)(x₀ ^ (m - 1) + (x - x₀) c)` for some `c ∈ ℤ_r`. -/
def LogTieStd (A : ℤ) (L : JLs r A → ℕ → ℤ_[r]) : Prop :=
  ∀ [IsSmooth (Kl r) r (A : Kl r)] (x₀ y₀ x y : ℤ_[r]),
    y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) → IsUnit y₀ →
    (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
    ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
      L (ptLs r A x y - ptLs r A x₀ y₀) m * y₀ = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c)

/-- The values at points: `L([P₀] - ∞)_m · m y₀ ≡ x₀ ^ m (mod r)` for a `ℤ_r`-point with `y₀` a
unit and `1 ≤ m ≤ g` (Corollary 7.4). -/
def LogPts (A : ℤ) (L : JLs r A → ℕ → ℤ_[r]) : Prop :=
  ∀ [IsSmooth (Kl r) r (A : Kl r)] (x₀ y₀ : ℤ_[r]),
    y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → IsUnit y₀ →
    ∀ m ∈ Icc 1 ((r - 1) / 2),
      (r : ℤ_[r]) ∣ L (ptLs r A x₀ y₀) m * ((m : ℤ_[r]) * y₀) - x₀ ^ m

/-- The five properties together. -/
def IsLog (A : ℤ) (L : JLs r A → ℕ → ℤ_[r]) : Prop :=
  LogAdd r A L ∧ LogSurj r A L ∧ LogInj r A L ∧ LogTieStd r A L ∧ LogPts r A L

/-- A logarithm of the standard object: the function with its five properties. The existence of
one is the open statement `D01L` of the skeleton (ours, not a published theorem). -/
def LogData (A : ℤ) : Type := {L : JLs r A → ℕ → ℤ_[r] // IsLog r A L}

/-- The underlying function. -/
def LogData.L {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)] {A : ℤ} (D : LogData r A) :
    JLs r A → ℕ → ℤ_[r] := D.1

/-- Level two for the logarithm of the standard object (Theorem 9.1, in the form
`Setting.LevelTwoModel`): `E = (1 - ζ) ^ 2 y` is written with the `ζ`-action `zLs`. -/
def LevelTwoStd (A : ℤ) (D : LogData r A) : Prop :=
  ∃ Λ : LogLatticeModel r (A : ZMod r) (fermatQuotient r A : ZMod r) (deltaA r A : ZMod r),
    ∀ E : JLs r A, FixedL r A E →
      (∃ y : JLs r A, E = y - (2 : ℤ) • zLs r A y + zLs r A (zLs r A y)) →
      (fun m => PadicInt.toZMod (D.L E m)) ∈ Λ.Fil 2

/-- The data with level two: the one hypothesis that would suffice for D01, G14, G15, G16 and
D03. Not a textbook statement in this form. -/
def LogPackage (A : ℤ) : Prop := ∃ D : LogData r A, LevelTwoStd r A D

end Defs

/-- A non-residue is not zero: `(A / r) = -1` gives `A ≠ 0`. Used to pass from the hypotheses of
the skeleton's statements to those of `LOG-b` to `LOG-f`. -/
theorem ne_zero_of_legendre {r : ℕ} [Fact r.Prime] {A : ℤ} (hA : legendreSym r A = -1) :
    A ≠ 0 := by
  rintro rfl
  rw [legendreSym.at_zero] at hA
  exact absurd hA (by norm_num)

end GenFermat.Bridge
