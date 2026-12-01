/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeLocalInj
public import GenFermat.FiveFiveBridgeGlobalInj
public import GenFermat.FiveFiveTests
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic

/-!
# The published theorems behind G03w, G09, G11, G12

Every proof here is complete; each `Known.…` is a `def … : Prop`, a published theorem entered as
a named hypothesis, never an axiom.

* `Known.SchaeferInjective`: Schaefer, Math. Ann. 310 (1998), corrected arXiv 1507.08325,
  Theorem 2.3 (p. 6) with Proposition 3.4 (p. 15), for number fields, in the west's objects.
  `G03w_of_known`: the skeleton's G03w, word for word, from it.
* `Known.MazurWilesUnit`: Mazur–Wiles, Invent. Math. 76 (1984), Chapter 1, section 10(b),
  Theorem 2 (p. 216), the direction "Bernoulli number a unit ⇒ eigenspace zero", for characters
  with values in `ℤ_p`, primitive modulo `m`, of a subfield of the `m`-th cyclotomic field.
  `B1`: the generalised Bernoulli number `B_{1,χ}`.
  `not_clNonzeroStd_of_mazurWiles`: the deduction to the project's `ClNonzeroStd` (proved), from
  explicit data for `F = ℚ(ζ_r, √A_r)` (its embedding into `ℚ(ζ_{5r})`, the character `χ₅ ω ^ ν`
  and the unit condition on `B_{1, (χ₅ ω ^ ν)⁻¹}`), each named.
* `Known.LeopoldtReflectionZero`: Leopoldt, J. reine angew. Math. 199 (1958), the inequality after
  Satz 1 (p. 170), in the case of linear characters, abelian group, ranks zero.
* `Known.KummerRadicalClass`: Leopoldt 1958, p. 171, formulas (9), (10), with the Kummer
  criterion for an unramified radical; its audit is incomplete (`the literature audit`).
* `G09_of_std`, `G11_of_std`, `G12_of_parts`: the skeleton's G09, G11, G12, word for word, from
  statements about the standard objects only (no interface, no anchor).
-/

@[expose] public section

open Polynomial GenFermat.OddHyperelliptic NumberField IsDedekindDomain
open GenFermat.FiveFive

namespace GenFermat.Bridge

/-! ## 1. The `Known` statements -/

namespace Known

/-- **Schaefer's injectivity of the descent map, for number fields** (E. F. Schaefer, *Computing
a Selmer group of a Jacobian using functions on the curve*, Math. Ann. 310 (1998); corrected
arXiv copy
1507.08325: Theorem 2.3 (p. 6: the function map `F` equals `k ∘ w ∘ δ` on `J(K)/φ A(K)`),
Proposition 3.2 (p. 12), Proposition 3.3 (p. 13), Proposition 3.4 (p. 15: `k ∘ w` is injective on
`H¹(K, J[φ])` for a number field `K` containing `ζ_p`), Proposition 2.7 (Assumption I when
`p ∤ d`); `δ` is the Kummer coboundary, injective).

Read in the project's objects, with the dictionary of H3: his `(p, x, y, f, d)` is
our `(ℓ, y, x, T ^ 2 - A, 2)`; his `J(K)` is the class group `J K ℓ A` of the coordinate ring of
the affine curve `y ^ 2 = x ^ ℓ + A` (one point at infinity, so `Pic⁰ = Cl` of the affine ring);
his `x - T` is the west's `J.descent` (`√A - y₀` on a point; the sign is an `ℓ`-th power); his
`φ = 1 - ζ` is `J.lam ζ`. Domain as printed: `K` a number field containing a primitive `ℓ`-th
root of unity; `f` with distinct roots (`A ≠ 0`, the `IsSmooth` instance). The identification of
the Jacobian with `J K ℓ A` and of `x - T` with `J.descent` is the reading, not proved in Lean
(no Jacobian exists in Lean). -/
def SchaeferInjective : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (Odd ℓ)] (A : K)
    [IsSmooth K ℓ A] (ζ : K) (hζ : ζ ^ ℓ = 1), ζ ≠ 1 →
    ∀ D : J K ℓ A, J.descent D = 0 → ∃ D₁, D = J.lam ζ hζ D₁

end Known

/-- **The generalised Bernoulli number `B_{1,χ}`** of a Dirichlet character `χ` modulo `m` with
values in `ℤ_p`, computed with the modulus `m`: `(1 / m) ∑_{a = 0}^{m - 1} χ(a) a` in `ℚ_p`. For a
primitive character (conductor `m`, the only case used) this is Washington's
`B_{1,χ} = (1/f) ∑_{a=1}^{f} χ(a) a` (the term `a = m` is `χ(0) m = 0` when `m > 1`). -/
noncomputable def B1 {p m : ℕ} [Fact p.Prime] [NeZero m] (χ : DirichletCharacter ℤ_[p] m) :
    ℚ_[p] :=
  (m : ℚ_[p])⁻¹ * ∑ a : ZMod m, ((χ a : ℤ_[p]) : ℚ_[p]) * (a.val : ℚ_[p])

namespace Known

/-- **Mazur–Wiles, Theorem 2, in the direction "`B_{1,χ⁻¹}` a unit ⇒ `A(L)^χ = 0`"** (B. Mazur,
A. Wiles, *Class fields of abelian extensions of `ℚ`*, Invent. Math. 76 (1984) 179–330,
Chapter 1, §10(b), Theorem 2, p. 216: "For any odd prime `p` not dividing `[F:ℚ]` and any odd
character `χ ≠ ω`, `o_χ(A(F)) ~ B_1(χ⁻¹)^g`"; the classical half is Stickelberger's theorem).

Written for: `L` a number field with an embedding `ι` into the `m`-th cyclotomic field `M`
(so `L` is abelian); `ρ a` the automorphism of `L` induced by `σ_a : ξ ↦ ξ ^ a`; `χ` a Dirichlet
character modulo `m` with values in `ℤ_p` (so `g = 1`), primitive modulo `m`, odd, factoring
through `Gal(L/ℚ)`, and not congruent to `ω` (the condition `χ(a) ≢ a (mod p)` for some `a`; it
fails for `χ = ω`, so it is a restriction of the printed `χ ≠ ω`). Conclusion: no class `c` of
`p`-power order on which every `σ_a` acts by `c ↦ c ^ χ(a)` other than `1`: that is
`(Cl(L) ⊗ ℤ_p)^χ = 0`, the eigenspace being `{c : σ c = χ(σ) c}` (the convention fixed by
agreement with Herbrand's theorem as stated by Ribet 1976, (1.1); `the literature audit`).

Not in Mathlib nor in Tau Ceti in this form. Tau Ceti (pinned `e85c449a`) proves the input it
rests on, annihilation by the smoothed Stickelberger element of `ℚ(ζ_m)`
(`Ideal.Cyclotomic.isPrincipal_prod_inv_smul_pow_mul_div`) and its Bernoulli value
(`TauCeti.lift_stickelberger_eq_generalizedBernoulli`); the passage from there to this statement
(roadmap draft A.1, A.2) is a deduction, `the literature audit` section 6, after which this `Known` can be
replaced by a theorem. `B1 χ` is, for `χ ≠ 1`, Tau Ceti's `generalizedBernoulli 1` of `χ` read
in `ℚ_p` (`generalizedBernoulli_one_of_ne_one`; not linked in Lean here). -/
def MazurWilesUnit : Prop :=
  ∀ (L M : Type) [Field L] [NumberField L] [Field M] [CharZero M] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ M] (ξ : M) (_ : IsPrimitiveRoot ξ m)
    (ι : L →+* M) (ρ : (ZMod m)ˣ → (L ≃+* L)),
    (∀ (a : (ZMod m)ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod m).val → ∀ x, ι (ρ a x) = τ (ι x)) →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ p ∣ Module.finrank ℚ L →
    ∀ χ : DirichletCharacter ℤ_[p] m, χ.IsPrimitive → χ.Odd →
      (∀ a b : (ZMod m)ˣ, ρ a = ρ b → χ (a : ZMod m) = χ (b : ZMod m)) →
      (∃ a : (ZMod m)ˣ, PadicInt.toZMod (χ (a : ZMod m)) ≠ (((a : ZMod m).val : ℕ) : ZMod p)) →
      ‖B1 χ⁻¹‖ = 1 →
      ∀ (k : ℕ) (c : ClassGroup (𝓞 L)), c ^ (p ^ k) = 1 →
        (∀ (a : (ZMod m)ˣ) (e : ℕ), (p : ℤ_[p]) ^ k ∣ (e : ℤ_[p]) - χ (a : ZMod m) →
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv (ρ a)) c = c ^ e) →
        c = 1

/-- **Leopoldt's reflection inequality, rank-zero case, abelian group, linear characters**
(H.-W. Leopoldt, *Zur Struktur der `l`-Klassengruppe galoisscher Zahlkörper*, J. reine angew.
Math. 199 (1958) 165–174; p. 170, after Satz 1: "Insbesondere ist demnach
`e_Φ̄ ≥ e_Φ − δ_Φ̄`", with `Φ̄ = χ* Φ̂`, `ζ ^ σ = ζ ^ χ*(σ)` (p. 167, (7), (8)), `e` the rank of the
`Φ`-part of the `l`-class group, `δ_Φ̄` the rank of the `Φ̄`-part of the primary unit classes).
Standing hypotheses (p. 165): `ζ_l ∈ K`, `K/ℚ` Galois, `l ∤ [K : ℚ]`. Here: if the `Φ̄`-part of
all units modulo `l`-th powers is zero (so `δ_Φ̄ = 0`) and the `Φ̄`-part of `Cl(K)[l]` is zero
(`e_Φ̄ = 0`), then the `Φ`-part of `Cl(K)[l]` is zero. -/
def LeopoldtReflectionZero : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    ¬ l ∣ Module.finrank ℚ K → ∀ ζ : K, IsPrimitiveRoot ζ l →
    (∀ f g : K ≃+* K, f * g = g * f) →
    ∀ ω Φ Φbar : (K ≃+* K) →* (ZMod l)ˣ, (∀ f, f ζ = ζ ^ ((ω f : (ZMod l)ˣ) : ZMod l).val) →
      (∀ f, Φbar f = ω f * (Φ f)⁻¹) →
      (∀ u : (𝓞 K)ˣ, (∀ f : K ≃+* K, ∃ v : (𝓞 K)ˣ,
          Units.map (RingOfIntegers.mapRingEquiv f).toMonoidHom u
            = u ^ ((Φbar f : (ZMod l)ˣ) : ZMod l).val * v ^ l) → ∃ w : (𝓞 K)ˣ, u = w ^ l) →
      (∀ c : ClassGroup (𝓞 K), c ^ l = 1 → (∀ f : K ≃+* K,
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
            = c ^ ((Φbar f : (ZMod l)ˣ) : ZMod l).val) → c = 1) →
      ∀ c : ClassGroup (𝓞 K), c ^ l = 1 → (∀ f : K ≃+* K,
          ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
            = c ^ ((Φ f : (ZMod l)ˣ) : ZMod l).val) → c = 1

/-- **An unramified Kummer radical gives a class-group eigenpart** (Leopoldt 1958, p. 171,
(9), (10): the `Φ`-part of the maximal elementary abelian unramified `l`-extension is generated
by the `l`-th roots of the radicals in the `Φ̄`-eigenspace, `Φ̄ = ω Φ⁻¹`, its Galois group being
the `Φ`-part of `Cl / l` by the Artin map; with the Kummer criterion: `K(a ^ {1/l}) / K` is
unramified when `l ∣ v_𝔓(a)` at every prime and `a` is an `l`-th power in `K_𝔓` at every
`𝔓 ∣ l`). Audit incomplete: the criterion was not read in a primary source (`the literature audit`). -/
def KummerRadicalClass : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    ¬ l ∣ Module.finrank ℚ K → ∀ ζ : K, IsPrimitiveRoot ζ l →
    (∀ f g : K ≃+* K, f * g = g * f) →
    ∀ ω Ψ : (K ≃+* K) →* (ZMod l)ˣ, (∀ f, f ζ = ζ ^ ((ω f : (ZMod l)ˣ) : ZMod l).val) →
    ∀ a : Kˣ, (¬∃ b : Kˣ, a = b ^ l) →
      (∀ 𝔓 : HeightOneSpectrum (𝓞 K),
        𝔓.valuationOfNeZeroMod l (QuotientGroup.mk a) = 1) →
      (∀ 𝔓 : HeightOneSpectrum (𝓞 K), (l : 𝓞 K) ∈ 𝔓.asIdeal →
        ∃ b : 𝔓.adicCompletion K, b ^ l = algebraMap K (𝔓.adicCompletion K) a) →
      (∀ f : K ≃+* K, ∃ b : Kˣ, Units.map f.toMonoidHom a
        = a ^ ((Ψ f : (ZMod l)ˣ) : ZMod l).val * b ^ l) →
      ∃ c : ClassGroup (𝓞 K), c ≠ 1 ∧ c ^ l = 1 ∧ ∀ f : K ≃+* K,
        ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f) c
          = c ^ ((ω f * (Ψ f)⁻¹ : (ZMod l)ˣ) : ZMod l).val

end Known

/-! ## 2. G03w from Schaefer -/

section G03w

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

open GenFermat.OddHyperelliptic in
/-- **G03w from `Known.SchaeferInjective`**: the skeleton's statement, word for word, with the
hypothesis `h` first. `Kg r = ℚ(ζ_r)` is a number field. -/
theorem G03w_of_known (h : Known.SchaeferInjective) (h7 : 7 ≤ r) (A : ℤ) (hA0 : A ≠ 0)
    (ζ : Kg r) (hζ : ζ ^ r = 1) (hζ1 : ζ ≠ 1) [IsSmooth (Kg r) r (A : Kg r)]
    (D : J (Kg r) r (A : Kg r)) (hD : J.descent D = 0) : ∃ D₁, D = J.lam ζ hζ D₁ :=
  h (Kg r) r (A : Kg r) ζ hζ hζ1 D hD

end G03w

/-! ## 3. G09, G11, G12 from statements about the standard objects -/

section Std

variable {r : ℕ} [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- **G11 from the standard statement** `¬ ClNonzeroStd r A_r (-1)` (the `χ₅ ω⁻¹`-part of the
`r`-torsion of `Cl(ℚ(ζ_r, √A_r))` is zero): the skeleton's statement, word for word. -/
theorem G11_of_std
    (hstd : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))], ¬ClNonzeroStd r (Ar r) (-1))
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClMinusOne := by
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X])) :=
    ⟨C05_irreducible_global' r h7⟩
  have : NumberField (Fg r (Ar r)) := numberField_Fg (Ar r)
  unfold DescentData.ClMinusOne
  rw [b.Cl_tie]
  exact hstd

/-- **G12 from three standard statements**: the odd `ν` (`hodd`: Mazur–Wiles with H5 under
(C4)), the even `ν ≢ 0 (mod r - 1)` (`heven`: Leopoldt's reflection from the part `1 - ν`), and
`ν ≡ 0` (`hzero`: the class number of `ℚ(√5)`). The skeleton's statement, word for word. -/
theorem G12_of_parts
    (hodd : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ν : ℤ), Odd ν → ¬ClNonzeroStd r (Ar r) ν)
    (heven : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ν : ℤ), Even ν → ¬((r : ℤ) - 1 ∣ ν) →
        ¬ClNonzeroStd r (Ar r) (1 - ν) → ¬ClNonzeroStd r (Ar r) ν)
    (hzero : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ν : ℤ), (r : ℤ) - 1 ∣ ν → ¬ClNonzeroStd r (Ar r) ν)
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (hC4 : BernoulliTest r)
    (S : Setting r (Ar r)) (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.ClAll := by
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X])) :=
    ⟨C05_irreducible_global' r h7⟩
  have : NumberField (Fg r (Ar r)) := numberField_Fg (Ar r)
  intro ν
  rw [b.Cl_tie]
  by_cases hd : (r : ℤ) - 1 ∣ ν
  · exact hzero ν hd
  rcases Int.even_or_odd ν with he | ho
  · refine heven ν he hd (hodd (1 - ν) ?_)
    obtain ⟨k, hk⟩ := he
    exact ⟨-k, by omega⟩
  · exact hodd ν ho

/-- **G09 from the standard statement** (Lemma 8.5 on `F = ℚ(ζ_r, √A_r)` itself): a
unit `u` of `F` whose class lies in `𝒬`, is non-zero, is a `ν`-eigenvector for the automorphisms
fixing `√A`, and becomes an `r`-th power under some embedding `F → F_𝔩 = K_λ(√A_r)`, gives
`ClNonzeroStd r A_r (1 - ν)`. The skeleton's statement, word for word. -/
theorem G09_of_std
    (hstd : ∀ [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))]
      [NumberField (Fg r (Ar r))] (ζ : Kg r) (hζ : IsPrimitiveRoot ζ r) (ν : ℤ)
      (u : (Fg r (Ar r))ˣ), inQStd r (Ar r) (unitClass r u) → unitClass r u ≠ 0 →
      (∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := Ar r) ζ hζ x :
          Fg r (Ar r) →+* Fg r (Ar r)) : Fg r (Ar r) →* Fg r (Ar r)) u)
        = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u) →
      (∃ g : Fg r (Ar r) →+* Fl r (Ar r),
        unitClass r (Units.map (g : Fg r (Ar r) →* Fl r (Ar r)) u) = 0) →
      ClNonzeroStd r (Ar r) (1 - ν))
    (h7 : 7 ≤ r) (hC2 : NonResidueFive r) (S : Setting r (Ar r))
    (a : S.Anchor) (𝔇 : DescentData S) (b : 𝔇.Anchor a) : 𝔇.Kummer := by
  have : Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X])) :=
    ⟨C05_irreducible_global' r h7⟩
  have : NumberField (Fg r (Ar r)) := numberField_Fg (Ar r)
  intro ν t hQ hne heig hres
  have hT : ∀ t : 𝔇.T, r • t = 0 := fun t => b.eT.injective (by
    rw [map_nsmul, map_zero]; exact nsmul_descentTarget r _)
  obtain ⟨u, rfl⟩ := b.exists_eq t
  rw [b.Cl_tie]
  rw [b.inQ_tie, AddEquiv.apply_symm_apply] at hQ
  have hE : ∀ x : (ZMod r)ˣ, unitClass r (Units.map ((galAut (A := Ar r) a.ζK a.ζK_prim x :
      Fg r (Ar r) →+* Fg r (Ar r)) : Fg r (Ar r) →* Fg r (Ar r)) u)
      = (((x ^ ν : (ZMod r)ˣ) : ZMod r).val) • unitClass r u := by
    intro x
    have h := heig (a.gal.symm x)
    rw [b.sT_eT_symm (a.gal.symm x) (galAut a.ζK a.ζK_prim x)
      (by rw [Equiv.apply_symm_apply, galAut_of]) (galAut_sqrtA _ _ _),
      a.u_zpow_smul' b.T_lam hT, Equiv.apply_symm_apply] at h
    have h' := congrArg b.eT h
    rwa [AddEquiv.apply_symm_apply, map_nsmul, AddEquiv.apply_symm_apply] at h'
  have hne' : unitClass r u ≠ 0 := fun h => hne (by rw [h, map_zero])
  have hloc : ∃ g : Fg r (Ar r) →+* Fl r (Ar r),
      unitClass r (Units.map (g : Fg r (Ar r) →* Fl r (Ar r)) u) = 0 := by
    refine ⟨embF a, ?_⟩
    have hr' := b.res_tie (embF a) (fun c => by simp [embF, AdjoinRoot.lift_of]) (by simp [embF]) u
    rw [← hr', hres, map_zero]
  exact hstd a.ζK a.ζK_prim ν u hQ hne' hE hloc

end Std

/-! ## 4. From Mazur–Wiles to `ClNonzeroStd`, given the data for `F` -/

section MW

variable {r : ℕ} [hr : Fact r.Prime] [NeZero r] [Fact (Odd r)]

omit [NeZero r] [Fact (Odd r)] in
/-- In a group, `c ^ r = 1` makes `c ^ n` depend only on `n` modulo `r`. -/
theorem pow_eq_pow_of_natCast_eq {G : Type*} [Monoid G] {c : G} (hc : c ^ r = 1) {m n : ℕ}
    (h : (m : ZMod r) = n) : c ^ m = c ^ n := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod m r, ← Nat.div_add_mod n r, pow_add, pow_add, pow_mul, pow_mul, hc,
    one_pow, one_pow, h]

omit hr [NeZero r] [Fact (Odd r)] in
/-- `χ₅` of the residue of a unit modulo `5 r` is `1` or `-1`. -/
theorem chi5_unit (a : (ZMod (5 * r))ˣ) :
    chi5 (a : ZMod (5 * r)).val = 1 ∨ chi5 (a : ZMod (5 * r)).val = -1 := by
  have hcop : Nat.Coprime (a : ZMod (5 * r)).val (5 * r) := ZMod.val_coe_unit_coprime a
  have h5 : (a : ZMod (5 * r)).val % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ Nat.gcd (a : ZMod (5 * r)).val (5 * r) :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_mul_right 5 r)
    rw [hcop] at hd
    omega
  unfold chi5
  have : (a : ZMod (5 * r)).val % 5 < 5 := Nat.mod_lt _ (by norm_num)
  split_ifs <;> first | (left; rfl) | (right; rfl) | omega

omit [Fact (Odd r)] in
/-- **The deduction from Mazur–Wiles to the project's eigenpart, proved.** Let `M` be the
`5 r`-th cyclotomic field with primitive root `ξ`, `ι : F → M` an embedding and `ρ a` the
automorphism of `F` induced by `σ_a` (`hρ`), acting on `ζ_r` by `a mod r` (`hρζ`) and on `√A_r`
by `χ₅(a)` (`hρs`). Let `χ` be a primitive odd `ℤ_r`-valued Dirichlet character modulo `5 r`
factoring through `ρ` (`hfac`), congruent to `χ₅ ω ^ ν` modulo `r` (`hχ`), not congruent to `ω`
(`hω`), with `B_{1,χ⁻¹}` an `r`-adic unit (`hB`), and `r ∤ [F : ℚ]` (`hdeg`). Then
`Known.MazurWilesUnit` gives `¬ ClNonzeroStd r A_r ν`. -/
theorem not_clNonzeroStd_of_mazurWiles (hMW : Known.MazurWilesUnit) (h7 : 7 ≤ r)
    [Fact (Irreducible (X ^ 2 - C ((Ar r : ℤ) : Kg r) : (Kg r)[X]))] [NumberField (Fg r (Ar r))]
    (M : Type) [Field M] [CharZero M] [IsCyclotomicExtension {5 * r} ℚ M]
    (ξ : M) (hξ : IsPrimitiveRoot ξ (5 * r))
    (ι : Fg r (Ar r) →+* M) (ρ : (ZMod (5 * r))ˣ → (Fg r (Ar r) ≃+* Fg r (Ar r)))
    (hρ : ∀ (a : (ZMod (5 * r))ˣ) (τ : M ≃+* M), τ ξ = ξ ^ (a : ZMod (5 * r)).val →
      ∀ x, ι (ρ a x) = τ (ι x))
    (hρζ : ∀ (a : (ZMod (5 * r))ˣ) (ζ : Kg r), IsPrimitiveRoot ζ r →
      ρ a (AdjoinRoot.of _ ζ) = AdjoinRoot.of _ ζ ^
        ((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) : ZMod r).val)
    (hρs : ∀ a : (ZMod (5 * r))ˣ, ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
      = (chi5 (a : ZMod (5 * r)).val : Fg r (Ar r)) * sqrtA (Kg r) ((Ar r : ℤ) : Kg r))
    (ν : ℤ) (χ : DirichletCharacter ℤ_[r] (5 * r)) (hprim : χ.IsPrimitive) (hodd : χ.Odd)
    (hfac : ∀ a b : (ZMod (5 * r))ˣ, ρ a = ρ b → χ (a : ZMod (5 * r)) = χ (b : ZMod (5 * r)))
    (hχ : ∀ a : (ZMod (5 * r))ˣ, PadicInt.toZMod (χ (a : ZMod (5 * r)))
      = (chi5 (a : ZMod (5 * r)).val : ZMod r) *
        (((ZMod.unitsMap (dvd_mul_left r 5) a : (ZMod r)ˣ) ^ ν : (ZMod r)ˣ) : ZMod r))
    (hω : ∃ a : (ZMod (5 * r))ˣ,
      PadicInt.toZMod (χ (a : ZMod (5 * r))) ≠ (((a : ZMod (5 * r)).val : ℕ) : ZMod r))
    (hB : ‖B1 χ⁻¹‖ = 1) (hdeg : ¬ r ∣ Module.finrank ℚ (Fg r (Ar r))) :
    ¬ClNonzeroStd r (Ar r) ν := by
  rintro ⟨c, hc1, hcr, hact⟩
  have h2 : r ≠ 2 := by omega
  apply hc1
  refine hMW (Fg r (Ar r)) M (5 * r) ξ hξ ι ρ hρ r h2 hdeg χ hprim hodd hfac hω hB 1 c
    (by rwa [pow_one]) ?_
  intro a e he
  have hζ := IsCyclotomicExtension.zeta_spec r ℚ (Kg r)
  set k : (ZMod r)ˣ := ZMod.unitsMap (dvd_mul_left r 5) a with hk
  have key := hact (ρ a) k _ hζ (hρζ a _ hζ)
  -- `e ≡ χ(a) (mod r)`
  have he' : ((e : ℕ) : ZMod r) = PadicInt.toZMod (χ (a : ZMod (5 * r))) := by
    obtain ⟨d, hd⟩ := he
    have := congrArg PadicInt.toZMod hd
    rw [map_sub, map_mul, map_pow, map_natCast, map_natCast, ZMod.natCast_self, zero_pow
      one_ne_zero, zero_mul, sub_eq_zero] at this
    exact this
  rw [hχ] at he'
  set v : ℕ := ((k ^ ν : (ZMod r)ˣ) : ZMod r).val with hv
  have hvcast : ((v : ℕ) : ZMod r) = ((k ^ ν : (ZMod r)ˣ) : ZMod r) := ZMod.natCast_zmod_val _
  rcases chi5_unit a with h1 | h1
  · have hs : ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) = sqrtA (Kg r) ((Ar r : ℤ) : Kg r) := by
      rw [hρs, h1, Int.cast_one, one_mul]
    rw [key.1 hs]
    apply pow_eq_pow_of_natCast_eq hcr
    rw [hvcast, he', h1, Int.cast_one, one_mul]
  · have hs : ρ a (sqrtA (Kg r) ((Ar r : ℤ) : Kg r)) = -sqrtA (Kg r) ((Ar r : ℤ) : Kg r) := by
      rw [hρs, h1, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [key.2 hs]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    have h0 : ((e + v : ℕ) : ZMod r) = ((0 : ℕ) : ZMod r) := by
      rw [Nat.cast_add, he', hvcast, h1, Int.cast_neg, Int.cast_one, Nat.cast_zero]
      ring
    rw [pow_eq_pow_of_natCast_eq hcr h0, pow_zero]

end MW

end GenFermat.Bridge

end
