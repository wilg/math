/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeSetting
public import GenFermat.OddHyperellipticDescent
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Tactic

/-!
# The bridge of the fifth-powers theorem: the standard objects and the anchors

The interfaces are in `GenFermat/FiveFiveBridgeSetting.lean`.

Definitions and one complete proof (`isSmooth_intCast`); nothing here proves any
case of `GenFermat.Conjecture`. No anchored instance is constructed in `GenFermat/`.
-/

@[expose] public section

namespace GenFermat.Bridge

open Finset
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag

/-!
## 4. The standard objects and the anchors

The interfaces of section 1 allow degenerate instances. An **anchor** is the extra data and the
laws that tie an instance to objects Lean already has: the cyclotomic fields `ℚ(ζ_r)` and
`ℚ_r(ζ_r)`, the class groups `GenFermat.OddHyperelliptic.J` of the curve `y ^ 2 = x ^ r + A` over
them, their `r`-adic completions (Mathlib's `AdicCompletion`), the descent target and the
descent map of `GenFermat/OddHyperellipticDescent.lean`, the class group of the ring of integers of
`F = ℚ(ζ_r, √A)`. Every gap of section 5 is a statement about **every** anchored instance, or
says that an anchored instance exists.
-/

section Standard

open Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain
open scoped nonZeroDivisors

/-- `K = ℚ(ζ_r)`. -/
abbrev Kg (r : ℕ) [NeZero r] : Type := CyclotomicField r ℚ

/-- `K_λ = ℚ_r(ζ_r)`. -/
abbrev Kl (r : ℕ) [NeZero r] [Fact r.Prime] : Type := CyclotomicField r ℚ_[r]

/-- `F = K(√A)`, as the algebra `K[y] / (y ^ 2 - A)` of the west. A field when `A` is not a
square in `K`. -/
abbrev Fg (r : ℕ) [NeZero r] (A : ℤ) : Type := DescentAlg (Kg r) (A : Kg r)

/-- `F_𝔩 = K_λ(√A)`, as the algebra `K_λ[y] / (y ^ 2 - A)`. -/
abbrev Fl (r : ℕ) [NeZero r] [Fact r.Prime] (A : ℤ) : Type := DescentAlg (Kl r) (A : Kl r)

/-- The curve `y ^ 2 = x ^ ℓ + A`, `A` a non-zero integer, `ℓ ≠ 0`, is smooth over a field of
characteristic zero. So the instance arguments `IsSmooth` inside the anchors can be met.
Complete proof. -/
theorem isSmooth_intCast (K : Type) [Field K] [CharZero K] {ℓ : ℕ} (hℓ : ℓ ≠ 0) {A : ℤ}
    (hA : A ≠ 0) : IsSmooth K ℓ (A : K) :=
  ⟨mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓ)) (Int.cast_ne_zero.mpr hA)⟩

/-- The map of class groups induced by a homomorphism of fields `f`, for the curve
`y ^ 2 = x ^ ℓ + A` with `A` an integer: `GenFermat.OddHyperelliptic.J.map f`, with its target
`J K' ℓ (f A)` rewritten as `J K' ℓ A`. The class of an ideal goes to the class of the ideal it
generates. -/
noncomputable def JmapInt {K K' : Type} [Field K] [Field K'] (ℓ : ℕ) [Fact (Odd ℓ)] (A : ℤ)
    (f : K →+* K') : J K ℓ (A : K) →+ J K' ℓ (A : K') :=
  (map_intCast f A) ▸ (J.map f : J K ℓ (A : K) →+ J K' ℓ (f (A : K)))

/-- The `r`-adic completion of an abelian group: Mathlib's `AdicCompletion` for the ideal `(r)`
of `ℤ`. -/
abbrev Compl (r : ℕ) (M : Type) [AddCommGroup M] : Type :=
  AdicCompletion (Ideal.span {(r : ℤ)}) M

/-- The map from a group to its `r`-adic completion. -/
noncomputable def Compl.of (r : ℕ) (M : Type) [AddCommGroup M] : M →+ Compl r M :=
  (AdicCompletion.of (Ideal.span {(r : ℤ)}) M).toAddMonoidHom

/-- The map of completions induced by a homomorphism of groups. -/
noncomputable def Compl.map (r : ℕ) {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    Compl r M →+ Compl r N :=
  (AdicCompletion.map (Ideal.span {(r : ℤ)}) f.toIntLinearMap).toAddMonoidHom

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **The anchor of a `Setting`**: the data and laws that tie it to the objects Lean has.

* Ring: `O` is a domain generated over the image of `ℤ_r` by a primitive `r`-th root of unity
  `ζ`, and `lam = 1 - ζ`. So `O ≅ ℤ_r[X] / Φ_r`, and `v`, `u` are determined by the fields
  `natCast_eq`, `sO_lam` of `Setting`.
* Galois: `G` is `(ℤ/r)ˣ`, and `σ` acts on `O` by `ζ ↦ ζ ^ σ`, trivially on `ℤ_r`.
* Global module: `JK` is the `r`-adic completion of the class group `J(K)` of
  `y ^ 2 = x ^ r + A` over `K = ℚ(ζ_r)` (`eK`); `ζ` acts as `J.zeta ζK`; `σ` acts as the map
  induced by the automorphism `ζK ↦ ζK ^ σ` of `K`; `cls x y` is the class of the ideal of the
  point `(x, y)`.
* Local module: the same over `K_λ = ℚ_r(ζ_r)` (`eL`), and `ι` is induced by an embedding
  `K → K_λ` with `ζK ↦ ζL`.

The completion replaces `J(K) ⊗ ℤ_r` and "the pro-`r` part of `J(K_λ)`" of the written proof; they
agree with it by Mordell-Weil [S3] and by H8 (the bridge specification), and the argument needs
only what holds for the completions. The `ℤ_r`-module structures are not tied separately: a
`ℤ_r`-module structure on an `r`-adically separated group is unique. The logarithm is tied by
`Setting.Anchor.LogTie`, stated apart because it is the one object Lean lacks. -/
structure Setting.Anchor {A : ℤ} (S : Setting r A) where
  /-- `ℤ_r → O` -/
  algZ : ℤ_[r] →+* S.O
  /-- `ζ_r` in `O` -/
  ζ : S.O
  ζ_prim : IsPrimitiveRoot ζ r
  lam_eq : S.lam = 1 - ζ
  O_gen : ∀ x : S.O, ∃ p : ℤ_[r][X], p.eval₂ algZ ζ = x
  O_dom : IsDomain S.O
  /-- `Gal(ℚ(ζ_r)/ℚ) = (ℤ/r)ˣ` -/
  gal : S.G ≃ (ZMod r)ˣ
  sO_ζ : ∀ σ, S.sO σ ζ = ζ ^ ((gal σ : (ZMod r)ˣ) : ZMod r).val
  sO_algZ : ∀ σ c, S.sO σ (algZ c) = algZ c
  /-- a primitive `r`-th root of unity of `K` -/
  ζK : Kg r
  ζK_prim : IsPrimitiveRoot ζK r
  /-- a primitive `r`-th root of unity of `K_λ` -/
  ζL : Kl r
  ζL_prim : IsPrimitiveRoot ζL r
  /-- the embedding `K → K_λ` -/
  emb : Kg r →+* Kl r
  emb_ζ : emb ζK = ζL
  /-- `JK` is the `r`-adic completion of `J(K)` -/
  eK : S.JK ≃+ Compl r (J (Kg r) r (A : Kg r))
  eK_ζ : ∀ x : S.JK, eK (ζ • x)
    = Compl.map r (J.zeta (A := (A : Kg r)) ζK ζK_prim.pow_eq_one).toAddMonoidHom (eK x)
  eK_sK : ∀ (σ : S.G) (f : Kg r →+* Kg r),
    f ζK = ζK ^ ((gal σ : (ZMod r)ˣ) : ZMod r).val →
    ∀ x : S.JK, eK (S.sK σ x) = Compl.map r (JmapInt r A f) (eK x)
  eK_cls : ∀ [IsSmooth (Kg r) r (A : Kg r)] (x y : ℚ),
    eK (S.cls x y) = Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kg r)) (x : Kg r) (y : Kg r))
  /-- `JL` is the `r`-adic completion of `J(K_λ)` -/
  eL : S.JL ≃+ Compl r (J (Kl r) r (A : Kl r))
  eL_ζ : ∀ x : S.JL, eL (ζ • x)
    = Compl.map r (J.zeta (A := (A : Kl r)) ζL ζL_prim.pow_eq_one).toAddMonoidHom (eL x)
  eL_sL : ∀ (σ : S.G) (f : Kl r →ₐ[ℚ_[r]] Kl r),
    f ζL = ζL ^ ((gal σ : (ZMod r)ˣ) : ZMod r).val →
    ∀ x : S.JL, eL (S.sL σ x) = Compl.map r (JmapInt r A (f : Kl r →+* Kl r)) (eL x)
  eL_ι : ∀ x : S.JK, eL (S.ι x) = Compl.map r (JmapInt r A emb) (eK x)

/-- The class in `JL` of `(x, y) - ∞` for `x`, `y` in `ℤ_r` (`0` if `(x, y)` is not on the
curve). -/
noncomputable def Setting.Anchor.ptL {A : ℤ} {S : Setting r A} (a : S.Anchor)
    [IsSmooth (Kl r) r (A : Kl r)] (x y : ℤ_[r]) : S.JL :=
  a.eL.symm (Compl.of r _ (ofPoint (ℓ := r) (A := (A : Kl r))
    (algebraMap ℚ_[r] (Kl r) x) (algebraMap ℚ_[r] (Kl r) y)))

/-- **The tie of the logarithm** (the object Lean lacks; Lemma 7.2 and the proof of
Lemma 7.5). For two `ℤ_r`-points `P = (x, y)`, `P₀ = (x₀, y₀)` of `y ^ 2 = x ^ r + A` in one
residue disc, with `y₀` a unit: `log [P - P₀]_m = ((x - x₀) / y₀) (x₀ ^ (m - 1) + (x - x₀) c)`
with `c` in `ℤ_r`, for `1 ≤ m ≤ g`: the first-order term of the integral of `x ^ (m - 1) dx / y`
from `P₀` to `P`.

With the additivity of `logZ` on fixed elements (a field of `Setting`) this determines `logZ` on
the fixed part of `JL` in the coordinates `1, …, g`, which is all the properties of section 2
read: a second such function is `M ∘ log` with `M` a `ℤ_r`-linear map fixing every vector
`(x₀ ^ (m - 1))_m`, and these span. -/
def Setting.Anchor.LogTie {A : ℤ} {S : Setting r A} (a : S.Anchor) : Prop :=
  ∀ [IsSmooth (Kl r) r (A : Kl r)] (x₀ y₀ x y : ℤ_[r]),
    y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) → IsUnit y₀ →
    (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
    ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
      S.logZ (a.ptL x y - a.ptL x₀ y₀) m * y₀ = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c)

/-- **The group `𝒬`** of section 8.2, on the west's descent target
`Fˣ / (Fˣ) ^ r`: the classes whose norm to `K` is an `r`-th power and whose valuation at every
prime of `F` is divisible by `r`. -/
def inQStd (r : ℕ) [NeZero r] (A : ℤ) [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))]
    [NumberField (Fg r A)] (t : DescentTarget (Kg r) (A : Kg r) r) : Prop :=
  (∃ (u : (Fg r A)ˣ) (c : Kg r), unitClass r u = t ∧ Algebra.norm (Kg r) (u : Fg r A) = c ^ r) ∧
    ∀ 𝔔 : HeightOneSpectrum (𝓞 (Fg r A)), 𝔔.valuationOfNeZeroMod r (Additive.toMul t) = 1

/-- **`(Cl(F) ⊗ ℤ_r)^(χ ω ^ ν) ≠ 0`**, `χ` the character of `F / K` (section 8.3),
written on the `r`-torsion of the class group: there is a class `c ≠ 1` with `c ^ r = 1` on which
every automorphism `f` of `F` with `f ζ = ζ ^ k` acts by `c ↦ c ^ (k ^ ν)` if `f √A = √A` and by
`c ↦ c ^ (-k ^ ν)` if `f √A = -√A`. (The eigenspace of a finite `ℤ_r`-module for a character of
a group of order prime to `r` is non-zero exactly when its `r`-torsion is.) -/
def ClNonzeroStd (r : ℕ) [NeZero r] (A : ℤ)
    [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)] (ν : ℤ) :
    Prop :=
  ∃ c : ClassGroup (𝓞 (Fg r A)), c ≠ 1 ∧ c ^ r = 1 ∧
    ∀ (f : Fg r A ≃+* Fg r A) (k : (ZMod r)ˣ) (ζ : Kg r), IsPrimitiveRoot ζ r →
      f (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^ (k : ZMod r).val →
      (f (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kg r) (A : Kg r) →
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
            = c ^ ((k ^ ν : (ZMod r)ˣ) : ZMod r).val) ∧
        (f (sqrtA (Kg r) (A : Kg r)) = -sqrtA (Kg r) (A : Kg r) →
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
            = (c ^ ((k ^ ν : (ZMod r)ˣ) : ZMod r).val)⁻¹)

/-- **The anchor of a `DescentData`**, over an anchored `Setting`.

`T` is the west's `Fˣ / (Fˣ) ^ r` (`eT`), on which `lam` acts by `0`; `Φ` on the class of an
ideal prime to `(x)` is the west's `deltaClass`; the same over `K_λ`; `res` and `sT σ` are
induced by the embedding `F → F_𝔩` over `emb` and by the automorphism of `F` over
`ζK ↦ ζK ^ σ`, both fixing `√A`; `inQ` is `inQStd` and `ClNonzero` is `ClNonzeroStd`. The last
two ties are stated under the instances "`F` is a field" and "`F` is a number field", which hold
for `A = A_r` (`√5 ∉ ℚ(ζ_r)`). -/
structure DescentData.Anchor {A : ℤ} {S : Setting r A} (𝔇 : DescentData S) (a : S.Anchor) where
  /-- `T = Fˣ / (Fˣ) ^ r` -/
  eT : 𝔇.T ≃+ DescentTarget (Kg r) (A : Kg r) r
  T_lam : ∀ t : 𝔇.T, S.lam • t = 0
  Φ_tie : ∀ [IsSmooth (Kg r) r (A : Kg r)] (I : (Ideal (CoordRing (Kg r) r (A : Kg r)))⁰)
    (hI : (I : Ideal (CoordRing (Kg r) r (A : Kg r)))
      ⊔ Ideal.span {CoordRing.x (Kg r) r (A : Kg r)} = ⊤),
    eT (𝔇.Φ (a.eK.symm (Compl.of r _ (Additive.ofMul (ClassGroup.mk0 I)))))
      = deltaClass (I : Ideal (CoordRing (Kg r) r (A : Kg r))) hI
  /-- `Tloc = F_𝔩ˣ / (F_𝔩ˣ) ^ r` -/
  eTloc : 𝔇.Tloc ≃+ DescentTarget (Kl r) (A : Kl r) r
  Φloc_tie : ∀ [IsSmooth (Kl r) r (A : Kl r)] (I : (Ideal (CoordRing (Kl r) r (A : Kl r)))⁰)
    (hI : (I : Ideal (CoordRing (Kl r) r (A : Kl r)))
      ⊔ Ideal.span {CoordRing.x (Kl r) r (A : Kl r)} = ⊤),
    eTloc (𝔇.Φloc (a.eL.symm (Compl.of r _ (Additive.ofMul (ClassGroup.mk0 I)))))
      = deltaClass (I : Ideal (CoordRing (Kl r) r (A : Kl r))) hI
  res_tie : ∀ g : Fg r A →+* Fl r A, (∀ c : Kg r, g (AdjoinRoot.of _ c) = AdjoinRoot.of _ (a.emb c)) →
    g (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kl r) (A : Kl r) →
    ∀ u : (Fg r A)ˣ, eTloc (𝔇.res (eT.symm (unitClass r u)))
      = unitClass r (Units.map (g : Fg r A →* Fl r A) u)
  sT_tie : ∀ (σ : S.G) (f : Fg r A →+* Fg r A),
    f (AdjoinRoot.of _ a.ζK) = AdjoinRoot.of _ a.ζK ^ ((a.gal σ : (ZMod r)ˣ) : ZMod r).val →
    f (sqrtA (Kg r) (A : Kg r)) = sqrtA (Kg r) (A : Kg r) →
    ∀ u : (Fg r A)ˣ, eT (𝔇.sT σ (eT.symm (unitClass r u)))
      = unitClass r (Units.map (f : Fg r A →* Fg r A) u)
  inQ_tie : ∀ [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)]
    (t : 𝔇.T), 𝔇.inQ t ↔ inQStd r A (eT t)
  Cl_tie : ∀ [Fact (Irreducible (X ^ 2 - C (A : Kg r) : (Kg r)[X]))] [NumberField (Fg r A)]
    (ν : ℤ), 𝔇.ClNonzero ν ↔ ClNonzeroStd r A ν

end Standard

end GenFermat.Bridge

end
