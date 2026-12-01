/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveDisc
public import GenFermat.FiveFiveTests
public import GenFermat.FiveFiveSkeleton
public import GenFermat.FiveFiveFlag
public import GenFermat.FiveFiveBridgeArith
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# The bridge of the fifth-powers theorem: interfaces, properties, assembly

Section 4 of the skeleton (the standard objects and the anchors) is
`GenFermat/FiveFiveBridgeAnchor.lean`. The open statements (section 5) and the east end (section 6)
stay in the bridge specification.

Nothing here proves any case of `GenFermat.Conjecture`. The theorem
`GenFermat.Bridge.discOne_of_bridge` derives `GenFermat.FiveFive.DiscOne r` from an explicit list of
properties of two interfaces; every property is a hypothesis. The interfaces alone allow
degenerate instances.

* Section 0: `Ar_ne_zero` (the constants are in `GenFermat/FiveFiveBridgeArith.lean`).
* Section 1: the two interfaces `Setting r A` and `DescentData S`.
* Section 2: the properties, each a `def … : Prop` on an interface.
* Section 3: the assembly: `sat_of_descent`, `eig_of_descent`, `levelOne_of`,
  `Setting.levelTwo_of`, `Setting.exists_root`, `discOne_of_bridge`,
  `no_solution_of_covered_of_discOne`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

/-! ## 0. Constants -/

/-! The constants `Ar`, `cr`, `eStar`, `IStar` are defined in `GenFermat/FiveFiveBridgeArith.lean`
(same names, namespace `GenFermat.Bridge`), where gaps G18, G19, G21, G22 are proved. -/

theorem Ar_ne_zero (r : ℕ) : Ar r ≠ 0 := by unfold Ar; positivity

/-! ## 1. The interfaces -/

/-- **Interface 1: the two modules, the Galois action, the points and the logarithm.**

Intended instance, for the curve `C : y ^ 2 = x ^ r + A` (sections 2, 7, 8.1):
`O = ℤ_r[ζ_r]`, `lam = 1 - ζ_r`, `G = Gal(ℚ(ζ_r)/ℚ)`, `u σ = σ(lam) / lam`;
`JK = J(K) ⊗ ℤ_r` (`K = ℚ(ζ_r)`), `JL` the pro-`r` part of `J(K_λ)` (`K_λ = ℚ_r(ζ_r)`), `ι` the
localisation; `cls x y` the class of `(x, y) - ∞` (`0` if `(x, y)` is not on `C`); `logZ E m`,
for `E` fixed by `G` (that is `E ∈ J(ℚ_r)`) and `1 ≤ m ≤ (r - 1) / 2`, the integral of
`x ^ (m - 1) dx / y` over `E`; elsewhere its value is not used.

The fields are data and formal laws only: exactly the non-arithmetic arguments of
`GenFermat.TwoLevel.det_eq_zero_of_maps`, plus `cls`, `logZ` and their formal laws. Everything with
content is a property in section 2. `A` occurs in no field: it records which curve is meant. -/
structure Setting (r : ℕ) [Fact r.Prime] (A : ℤ) where
  /-- `ℤ_r[ζ_r]` -/
  O : Type
  [commRing : CommRing O]
  /-- `1 - ζ_r` -/
  lam : O
  /-- `r / lam ^ (r - 1)` (Lemma 8.1) -/
  v : Oˣ
  natCast_eq : (r : O) = v * lam ^ (r - 1)
  /-- `Gal(ℚ(ζ_r)/ℚ)` -/
  G : Type
  sO : G → O →+* O
  u : G → Oˣ
  sO_lam : ∀ σ, sO σ lam = u σ * lam
  /-- `J(K) ⊗ ℤ_r` -/
  JK : Type
  [addCommGroupK : AddCommGroup JK]
  [moduleK : Module O JK]
  /-- the pro-`r` part of `J(K_λ)` -/
  JL : Type
  [addCommGroupL : AddCommGroup JL]
  [moduleL : Module O JL]
  ι : JK →ₗ[O] JL
  sK : G → JK →+ JK
  sK_smul : ∀ (σ : G) (c : O) (x : JK), sK σ (c • x) = sO σ c • sK σ x
  sL : G → JL →+ JL
  ι_sK : ∀ (σ : G) (x : JK), ι (sK σ x) = sL σ (ι x)
  /-- the class of `(x, y) - ∞` for rational `x`, `y` -/
  cls : ℚ → ℚ → JK
  cls_fixed : ∀ (x y : ℚ) (σ : G), sK σ (cls x y) = cls x y
  /-- the logarithm on the fixed part of `JL` -/
  logZ : JL → ℕ → ℤ_[r]
  logZ_add : ∀ x y : JL, (∀ σ, sL σ x = x) → (∀ σ, sL σ y = y) →
    ∀ m, logZ (x + y) m = logZ x m + logZ y m
  logZ_natCast_smul : ∀ (n : ℕ) (x : JL), (∀ σ, sL σ x = x) →
    ∀ m, logZ ((n : O) • x) m = (n : ℤ_[r]) * logZ x m

attribute [instance] Setting.commRing Setting.addCommGroupK Setting.moduleK
  Setting.addCommGroupL Setting.moduleL

/-- **Interface 2: the descent map and its target.**

Intended instance (section 8.2, 8.3), with `F = K(√A)` and `𝔩` the prime of `F` above
`r`: `T = Fˣ / (Fˣ) ^ r`, an `O`-module through `O / lam = 𝔽_r`; `Tloc = F_𝔩ˣ / (F_𝔩ˣ) ^ r`; `Φ`
the map `[P - ∞] ↦ y(P) - √A` on `JK / lam = J(K) / lam J(K)`; `Φloc` the same map on
`JL / lam = J(K_λ) / lam J(K_λ)`; `res` the localisation; `sT σ` the action of the lift of `σ` to
`Gal(F / ℚ(√A))`; `inQ` membership in the group `𝒬`; `ClNonzero ν` the statement
`(Cl(F) ⊗ ℤ_r)^(χ ω ^ ν) ≠ 0` (`χ` the character of `F / K`). Data only; every law is a property
in section 2. -/
structure DescentData {r : ℕ} [Fact r.Prime] {A : ℤ} (S : Setting r A) where
  T : Type
  [addCommGroupT : AddCommGroup T]
  [moduleT : Module S.O T]
  Tloc : Type
  [addCommGroupTloc : AddCommGroup Tloc]
  Φ : S.JK →ₗ[S.O] T
  Φloc : S.JL →+ Tloc
  res : T →+ Tloc
  sT : S.G → T →+ T
  inQ : T → Prop
  ClNonzero : ℤ → Prop

attribute [instance] DescentData.addCommGroupT DescentData.moduleT DescentData.addCommGroupTloc

/-! ## 2. The properties -/

namespace Setting

variable {r : ℕ} [Fact r.Prime] {A : ℤ} (S : Setting r A)

/-- The logarithm modulo `r`. -/
noncomputable def logmod (x : S.JL) : ℕ → ZMod r := fun m => PadicInt.toZMod (S.logZ x m)

/-- `Ω₁ ∘ log mod r`, with `Ω₁` of `GenFermat.FiveFiveLocal` for the curve `y ^ 2 = x ^ r + A`. -/
noncomputable def phi1 (x : S.JL) : ZMod r := Omega1 r (A : ZMod r) (gammaA r A) (S.logmod x)

/-- `Ω₂ ∘ log mod r`. -/
noncomputable def phi2 (x : S.JL) : ZMod r := Omega2 r (A : ZMod r) (gammaA r A) (S.logmod x)

/-- The class of `P - ∞` for the point `P = (X, Y)` of `5 Y ^ 2 = 4 X ^ r + 1`, that is
`(x, y) = (20 X, c_r Y)`. Meant for `A = A_r`. -/
def pt (X Y : ℚ) : S.JK := S.cls (20 * X) ((cr r : ℚ) * Y)

/-- (TF), global: `lam` kills nothing in `J(K) ⊗ ℤ_r`. -/
def TFK : Prop := ∀ x : S.JK, S.lam • x = 0 → x = 0

/-- (TF), local: `lam` kills nothing in the pro-`r` part of `J(K_λ)`. -/
def TFL : Prop := ∀ x : S.JL, S.lam • x = 0 → x = 0

/-- (L0): the logarithm is a bijection from the fixed part of `JL` onto `ℤ_r ^ g`. -/
def LogIso : Prop :=
  (∀ w : ℕ → ℤ_[r], ∃ Q : S.JL, (∀ σ, S.sL σ Q = Q) ∧
      ∀ m ∈ Icc 1 ((r - 1) / 2), S.logZ Q m = w m) ∧
    ∀ x y : S.JL, (∀ σ, S.sL σ x = x) → (∀ σ, S.sL σ y = y) →
      (∀ m ∈ Icc 1 ((r - 1) / 2), S.logZ x m = S.logZ y m) → x = y

/-- (L1) at `P_⋆`: `log [P_⋆ - ∞] ≡ I_⋆ (mod r)`. -/
def LogStar : Prop := ∀ m ∈ Icc 1 ((r - 1) / 2), S.logmod (S.ι (S.pt 1 1)) m = IStar r m

/-- The congruence of Lemma 7.5 at `P_⋆`: for a rational point `P = (X, Y) ≠ P_⋆` in the residue
disc of `P_⋆`, `log [P - P_⋆] ≡ r ^ k * u * e_⋆ (mod r ^ (k + 1))` with `u` a unit. -/
def LogTangent : Prop :=
  ∀ X Y : ℚ, 5 * Y ^ 2 = 4 * X ^ r + 1 → X ≠ 1 → 1 ≤ padicValRat r (X - 1) →
    1 ≤ padicValRat r (Y - 1) →
    ∃ (k : ℕ) (u : ℤ_[r]) (t : ℕ → ℤ_[r]), IsUnit u ∧ ∀ m ∈ Icc 1 ((r - 1) / 2),
      S.logZ (S.ι (S.pt X Y - S.pt 1 1)) m
        = (r : ℤ_[r]) ^ k * (u * 20 ^ (m - 1) + (r : ℤ_[r]) * t m)

/-- The unmet hypothesis of `GenFermat.FiveFiveFlag.LogLatticeModel.fil_two_killed`: a
`LogLatticeModel` whose second step contains the logarithm modulo `r` of every fixed element of
`JL` divisible by `lam ^ 2`. -/
def LevelTwoModel : Prop :=
  ∃ Λ : LogLatticeModel r (A : ZMod r) (fermatQuotient r A : ZMod r) (deltaA r A : ZMod r),
    ∀ E : S.JL, (∀ σ, S.sL σ E = E) → (∃ y : S.JL, E = S.lam ^ 2 • y) → S.logmod E ∈ Λ.Fil 2

end Setting

namespace DescentData

variable {r : ℕ} [Fact r.Prime] {A : ℤ} {S : Setting r A} (𝔇 : DescentData S)

/-- `a` lies in the eigenspace on which `σ` acts by `ω(σ) ^ ν` (`u σ ≡ ω(σ)` modulo `lam`). -/
def IsEig (ν : ℤ) (a : 𝔇.T) : Prop := ∀ σ, 𝔇.sT σ a = ((S.u σ ^ ν : S.Oˣ) : S.O) • a

/-- H3(b) over `K`: the descent map is injective on `JK / lam`. -/
def PhiInj : Prop := ∀ D : S.JK, 𝔇.Φ D = 0 → ∃ D₁ : S.JK, D = S.lam • D₁

/-- The local descent map of a global class is the localisation of the global one. -/
def PhiRes : Prop := ∀ D : S.JK, 𝔇.Φloc (S.ι D) = 𝔇.res (𝔇.Φ D)

/-- The easy half, local: the local descent map kills `lam JL`. -/
def PhilocLam : Prop := ∀ y : S.JL, 𝔇.Φloc (S.lam • y) = 0

/-- Lemma 8.3(b). -/
def PhiEquivariant : Prop := ∀ (σ : S.G) (D : S.JK), 𝔇.Φ (S.sK σ D) = 𝔇.sT σ (𝔇.Φ D)

/-- Lemma 8.3(a). -/
def PhiInQ : Prop := ∀ D : S.JK, 𝔇.inQ (𝔇.Φ D)

/-- A non-zero element of `𝒬` that is locally an `r`-th power has a non-zero eigencomponent
with the same two properties. -/
def EigDecomp : Prop :=
  ∀ a : 𝔇.T, 𝔇.inQ a → a ≠ 0 → 𝔇.res a = 0 →
    ∃ (ν : ℤ) (b : 𝔇.T), 𝔇.inQ b ∧ b ≠ 0 ∧ 𝔇.res b = 0 ∧ 𝔇.IsEig ν b

/-- Lemma 8.5. -/
def Kummer : Prop :=
  ∀ (ν : ℤ) (a : 𝔇.T), 𝔇.inQ a → a ≠ 0 → 𝔇.IsEig ν a → 𝔇.res a = 0 → 𝔇.ClNonzero (1 - ν)

/-- Lemma 8.4. -/
def UnitsOdd : Prop :=
  ∀ (ν : ℤ) (a : 𝔇.T), Odd ν → ¬𝔇.ClNonzero ν → 𝔇.inQ a → 𝔇.IsEig ν a → a = 0

/-- Lemma 8.6(a): the `χ₅ ω⁻¹`-part of the class group is zero. -/
def ClMinusOne : Prop := ¬𝔇.ClNonzero (-1)

/-- Lemma 8.6(b): every `χ₅ ω ^ ν`-part of the class group is zero. -/
def ClAll : Prop := ∀ ν : ℤ, ¬𝔇.ClNonzero ν

/-- H3(b) over `K_λ`: the local descent map is injective on `JL / lam`. -/
def PhilocInj : Prop := ∀ E : S.JL, 𝔇.Φloc E = 0 → ∃ y : S.JL, E = S.lam • y

/-- Lemma 7.6 without H3(b): on `J(ℚ_r)`, `Ω₁(log E) ≡ 0` forces the local descent value of `E`
to be trivial. -/
def XiOmega : Prop := ∀ E : S.JL, (∀ σ, S.sL σ E = E) → S.phi1 E = 0 → 𝔇.Φloc E = 0

end DescentData

/-! ## 3. The assembly (complete proofs) -/

section Assembly

variable {r : ℕ} [Fact r.Prime] {A : ℤ}

/-- **(SAT)** (Proposition 8.7, `k = 1`) from the descent properties. -/
theorem sat_of_descent {S : Setting r A} (𝔇 : DescentData S) (h1 : 𝔇.PhiInj) (h2 : 𝔇.PhiRes)
    (h3 : 𝔇.PhilocLam) (h4 : 𝔇.PhiInQ) (h5 : 𝔇.EigDecomp) (h6 : 𝔇.Kummer) (h7 : 𝔇.ClAll) :
    ∀ D : S.JK, (∃ y : S.JL, S.ι D = S.lam • y) → ∃ D₁ : S.JK, D = S.lam • D₁ := by
  rintro D ⟨y, hy⟩
  refine h1 D ?_
  by_contra hne
  have hres : 𝔇.res (𝔇.Φ D) = 0 := by
    have e2 : 𝔇.Φloc (S.ι D) = 𝔇.res (𝔇.Φ D) := h2 D
    have e3 : 𝔇.Φloc (S.lam • y) = 0 := h3 y
    rw [← e2, hy, e3]
  obtain ⟨ν, b, hb, hb0, hbres, hbe⟩ := h5 _ (h4 D) hne hres
  exact h7 _ (h6 ν b hb hb0 hbe hbres)

/-- **(EIG)** (the core of Proposition 8.10) from the descent properties. -/
theorem eig_of_descent {S : Setting r A} (𝔇 : DescentData S) (h1 : 𝔇.PhiInj)
    (h2 : 𝔇.PhiEquivariant) (h3 : 𝔇.PhiInQ) (h4 : 𝔇.UnitsOdd) (h5 : 𝔇.ClMinusOne) :
    ∀ E₁ : S.JK, (∀ σ, S.sK σ E₁ = (↑(S.u σ)⁻¹ : S.O) • E₁) → ∃ y : S.JK, E₁ = S.lam • y := by
  intro E₁ hE
  refine h1 E₁ (h4 (-1) (𝔇.Φ E₁) ⟨-1, by norm_num⟩ h5 (h3 E₁) ?_)
  intro σ
  have e2 : 𝔇.Φ (S.sK σ E₁) = 𝔇.sT σ (𝔇.Φ E₁) := h2 σ E₁
  rw [← e2, hE σ, map_smul, zpow_neg_one]

/-- **Level one** (Lemma 7.6, the direction used). -/
theorem levelOne_of {S : Setting r A} (𝔇 : DescentData S) (h1 : 𝔇.XiOmega)
    (h2 : 𝔇.PhilocInj) :
    ∀ E : S.JL, (∀ σ, S.sL σ E = E) → S.phi1 E = 0 → ∃ y : S.JL, E = S.lam • y :=
  fun E hE h => h2 E (h1 E hE h)

namespace Setting

variable (S : Setting r A)

/-- **Level two** (Theorem 9.1) from the west: `LogLatticeModel.fil_two_killed`. -/
theorem levelTwo_of (h7 : 7 ≤ r) (hA : legendreSym r A = -1)
    (hq : (fermatQuotient r A : ZMod r) ≠ 0) (h : S.LevelTwoModel) :
    ∀ E : S.JL, (∀ σ, S.sL σ E = E) → (∃ y : S.JL, E = S.lam ^ 2 • y) → S.phi2 E = 0 := by
  obtain ⟨Λ, hΛ⟩ := h
  intro E hE hy
  exact (LogLatticeModel.fil_two_killed h7 A hA hq Λ (hΛ E hE hy)).2

theorem logmod_add (x y : S.JL) (hx : ∀ σ, S.sL σ x = x) (hy : ∀ σ, S.sL σ y = y) :
    S.logmod (x + y) = fun m => S.logmod x m + 1 * S.logmod y m := by
  funext m
  simp only [logmod, S.logZ_add x y hx hy m, map_add, one_mul]

theorem phi1_add (x y : S.JL) (hx : ∀ σ, S.sL σ x = x) (hy : ∀ σ, S.sL σ y = y) :
    S.phi1 (x + y) = S.phi1 x + S.phi1 y := by
  unfold phi1
  rw [S.logmod_add x y hx hy, Omega1_add_mul, one_mul]

theorem phi2_add (x y : S.JL) (hx : ∀ σ, S.sL σ x = x) (hy : ∀ σ, S.sL σ y = y) :
    S.phi2 (x + y) = S.phi2 x + S.phi2 y := by
  unfold phi2
  rw [S.logmod_add x y hx hy, Omega2_add_mul, one_mul]

/-- **The root `Q`** (Lemma 7.5, given (L0)): a fixed global `D` whose logarithm is `r ^ k`
times an integral vector `w` is `r ^ k` times a local element with logarithm `w`. -/
theorem exists_root (hiso : S.LogIso) (D : S.JK) (hD : ∀ σ, S.sK σ D = D) (k : ℕ)
    (w : ℕ → ℤ_[r])
    (hw : ∀ m ∈ Icc 1 ((r - 1) / 2), S.logZ (S.ι D) m = (r : ℤ_[r]) ^ k * w m) :
    ∃ Q : S.JL, S.ι D = (r : S.O) ^ k • Q ∧ ∀ m ∈ Icc 1 ((r - 1) / 2), S.logZ Q m = w m := by
  obtain ⟨Q, hQf, hQ⟩ := hiso.1 w
  refine ⟨Q, ?_, hQ⟩
  have hfix : ∀ σ, S.sL σ (S.ι D) = S.ι D := fun σ => by rw [← S.ι_sK, hD σ]
  have hcast : (r : S.O) ^ k = ((r ^ k : ℕ) : S.O) := (Nat.cast_pow r k).symm
  have hfix2 : ∀ σ, S.sL σ ((r : S.O) ^ k • Q) = (r : S.O) ^ k • Q := fun σ => by
    rw [hcast, Nat.cast_smul_eq_nsmul S.O, map_nsmul, hQf σ]
  refine hiso.2 _ _ hfix hfix2 fun m hm => ?_
  rw [hw m hm, hcast, S.logZ_natCast_smul _ Q hQf m, hQ m hm, Nat.cast_pow]

end Setting

theorem Omega1_smul (A' γ c : ZMod r) (v : ℕ → ZMod r) :
    Omega1 r A' γ (fun m => c * v m) = c * Omega1 r A' γ v := by
  unfold Omega1
  rw [mul_sum]
  exact sum_congr rfl fun m _ => by ring

theorem Omega2_smul (A' γ c : ZMod r) (v : ℕ → ZMod r) :
    Omega2 r A' γ (fun m => c * v m) = c * Omega2 r A' γ v := by
  unfold Omega2
  rw [mul_sum]
  exact sum_congr rfl fun m _ => by ring

/-- **East meets west, with every step proved.** For a prime `r ≥ 7`, any instance of the two
interfaces for the curve `y ^ 2 = x ^ r + A_r` that has the listed properties gives `DiscOne r`. The
properties are the gaps of section 5 of the bridge specification, one for one. The proof is section 10, steps 3
to 6, through `GenFermat.TwoLevel.det_eq_zero_of_maps`. -/
theorem discOne_of_bridge (h7 : 7 ≤ r) (S : Setting r (Ar r)) (𝔇 : DescentData S)
    (hA : legendreSym r (Ar r) = -1) (hq : (fermatQuotient r (Ar r) : ZMod r) ≠ 0)
    (hA5 : ((Ar r : ℤ) : ZMod r) = 5) (hγ : gammaA r (Ar r) = 0)
    (hΔ : ∃ c : ZMod r, c ≠ 0 ∧
      Omega1 r 5 0 (IStar r) * Omega2 r 5 0 (eStar r)
        - Omega1 r 5 0 (eStar r) * Omega2 r 5 0 (IStar r) = c * Delta r)
    (hC5 : Delta r ≠ 0)
    (hTK : S.TFK) (hTL : S.TFL)
    (hΦinj : 𝔇.PhiInj) (hΦres : 𝔇.PhiRes) (hΦlam : 𝔇.PhilocLam) (hΦeq : 𝔇.PhiEquivariant)
    (hΦQ : 𝔇.PhiInQ) (hdec : 𝔇.EigDecomp) (hkum : 𝔇.Kummer) (hun : 𝔇.UnitsOdd)
    (hcl1 : 𝔇.ClMinusOne) (hcl : 𝔇.ClAll) (hΦlinj : 𝔇.PhilocInj) (hΞ : 𝔇.XiOmega)
    (hiso : S.LogIso) (hstar : S.LogStar) (htan : S.LogTangent) (hL2 : S.LevelTwoModel) :
    DiscOne r := by
  intro X Y hc hX hvX hvY
  obtain ⟨k, u, t, hu, hlog⟩ := htan X Y hc hX hvX hvY
  have hfix : ∀ (X Y : ℚ) (σ : S.G), S.sK σ (S.pt X Y) = S.pt X Y :=
    fun X Y σ => S.cls_fixed _ _ σ
  have hD : ∀ σ, S.sK σ (S.pt X Y - S.pt 1 1) = S.pt X Y - S.pt 1 1 := fun σ => by
    rw [map_sub, hfix, hfix]
  obtain ⟨Q, hQ, hQlog⟩ := S.exists_root hiso (S.pt X Y - S.pt 1 1) hD k
    (fun m => u * 20 ^ (m - 1) + (r : ℤ_[r]) * t m) hlog
  have key := GenFermat.TwoLevel.det_eq_zero_of_maps (G := S.G) S.lam r (r - 1) S.v S.natCast_eq
    S.sO S.u S.sO_lam S.sK S.sK_smul S.sL S.ι S.ι_sK hTK hTL
    (sat_of_descent 𝔇 hΦinj hΦres hΦlam hΦQ hdec hkum hcl)
    (eig_of_descent 𝔇 hΦinj hΦeq hΦQ hun hcl1)
    S.phi1 S.phi2 S.phi1_add S.phi2_add
    (levelOne_of 𝔇 hΞ hΦlinj) (S.levelTwo_of h7 hA hq hL2)
    k (S.pt X Y - S.pt 1 1) (S.pt 1 1) hD (hfix 1 1) Q hQ
  have hQmod : ∀ m ∈ Icc 1 ((r - 1) / 2), S.logmod Q m = PadicInt.toZMod u * eStar r m := by
    intro m hm
    have h1 : S.logmod Q m = PadicInt.toZMod (u * 20 ^ (m - 1) + (r : ℤ_[r]) * t m) := by
      show PadicInt.toZMod (S.logZ Q m) = _
      rw [hQlog m hm]
    have h20 : PadicInt.toZMod (20 : ℤ_[r]) = 20 := by
      have h := map_natCast (PadicInt.toZMod (p := r)) 20
      exact_mod_cast h
    rw [h1]
    simp [eStar, h20]
  have e1 : S.phi1 (S.ι (S.pt 1 1)) = Omega1 r 5 0 (IStar r) := by
    unfold Setting.phi1
    rw [hA5, hγ]
    exact Omega1_congr _ _ hstar
  have e2 : S.phi2 (S.ι (S.pt 1 1)) = Omega2 r 5 0 (IStar r) := by
    unfold Setting.phi2
    rw [hA5, hγ]
    exact Omega2_congr _ _ hstar
  have e3 : S.phi1 Q = PadicInt.toZMod u * Omega1 r 5 0 (eStar r) := by
    unfold Setting.phi1
    rw [hA5, hγ, ← Omega1_smul]
    exact Omega1_congr _ _ hQmod
  have e4 : S.phi2 Q = PadicInt.toZMod u * Omega2 r 5 0 (eStar r) := by
    unfold Setting.phi2
    rw [hA5, hγ, ← Omega2_smul]
    exact Omega2_congr _ _ hQmod
  rw [e1, e2, e3, e4] at key
  obtain ⟨c, hc0, hcΔ⟩ := hΔ
  have hu0 : PadicInt.toZMod u ≠ 0 := (hu.map PadicInt.toZMod).ne_zero
  have h0 : PadicInt.toZMod u * (c * Delta r) = 0 := by
    rw [← hcΔ]
    linear_combination key
  exact mul_ne_zero hu0 (mul_ne_zero hc0 hC5) h0

/-- **How the east end is used**: with `DiscOne r`, a covered prime `r` and the two published
inputs of `GenFermat/` at `r`, no primitive solution of signature `(5, 5; r)`, `(5, r; 5)`,
`(r, 5; 5)`. Complete proof, from `GenFermat.not_isPrimitiveSolution_five_five_of_testMul`. -/
theorem no_solution_of_covered_of_discOne {r : ℕ} (hc : Covered r)
    (hK1 : Known.DahmenSiksekFiveDvdAt r) (hK2 : Known.BCDFSecondCaseAt r) (hD : DiscOne r) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 r A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 r 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution r 5 5 A B C := by
  obtain ⟨hr, h7, hT, -⟩ := hc
  have hr5 : ¬5 ∣ r := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hr).mp hd
    omega
  exact not_isPrimitiveSolution_five_five_of_testMul hr (by omega) (by omega)
    ((test_iff_testMul hr hr5).mp hT) hK1 hK2 hD

end Assembly

end GenFermat.Bridge

end
