/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveBridgeLogData
public import GenFermat.FiveFiveLogSeries
public import GenFermat.FiveFiveLogSmall
public import GenFermat.FiveFiveLogUnique
public import GenFermat.FiveFiveLogInvPow
public import GenFermat.FiveFiveBridgeLogTangent
public import GenFermat.FiveFiveBridgeModules
import Mathlib.Tactic

/-!
# Constructing the logarithm of the fifth-powers bridge: definitions and assembly

Skeleton the logarithm specification (the open statements of the construction, and the statement
`D01L` of the bridge specification proved from them);

Nothing here constructs a logarithm. This file holds

* the objects of route D: the integral coordinate ring `OInt r A = ℤ_r[x, y] / (y² - x^r - A)`,
  its map `iotaO` to the coordinate ring over `ℚ_r`, tube ideals (`IsTubeIdeal`), the value
  `F(w)` of a restricted power series on a tube ideal (`IsTubeValue`), its trace (`tubeTr`), the
  class of an ideal in `J(ℚ_r)` (`tubeCls`), the ideal of a `ℤ_r`-point (`ptIdeal`), the base
  change `bcQ : J(ℚ_r) → J(K_λ)`, the count in the form "the fixed part modulo `r` has `g`
  generators" (`FixedGen`), and Mattuck's theorem as a named hypothesis (`MattuckQp`; not a
  `Known`: its primary source was not opened);
* the **assembly**, proved completely, with every open statement of the construction as an
  explicit hypothesis:
  `tubeLog_of_pieces` (the logarithm on `J(ℚ_r)`, additive, with the tie and the point values,
  from the statements about the trace on the tube), `exists_ext_of_dense` (its extension to
  the fixed part of the completion, from density and strictness) and `isLog_of_pieces` (the
  five properties of `LogData` on the standard local module, from the logarithm on `J(ℚ_r)`,
  its extension, and the count);
* three statements of the construction, proved: the ideal of a `ℤ_r`-point with unit `y` is a
  tube ideal (LOG-pt, `isTubeIdeal_ptIdeal`); the value of the primitive at such a point is
  `x₀ ^ m / (m y₀)` modulo `r` (LOG-pv, `tubeValue_point`); and a tube ideal is not zero over
  `ℚ_r` (LOG-n, `map_iotaO_ne_bot`: `𝒪 → ℚ_r[x, y] / (y² - x^r - A)` is injective and `x + A`
  is not a unit of `𝒪`, because it vanishes at the cusp `cuspHom`).

So Lean checks that the pieces of the construction fit; of the pieces it checks these three and
LOG-g (`GenFermat/FiveFiveLogSeries.lean`).
-/

@[expose] public section

namespace GenFermat.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Polynomial GenFermat.OddHyperelliptic
open GenFermat.FiveFive GenFermat.FiveFiveLocal GenFermat.FiveFiveFlag
open scoped nonZeroDivisors

/-- **Mattuck's theorem, for the curves `y² = x^r + A` over `ℚ_r`, in the class-group model**
(a named hypothesis; a candidate `Known`). For an odd prime `r` and `A ≠ 0`, the group `J(ℚ_r)`
(the class group of the coordinate ring of `y² = x^r + A` over `ℚ_r`) has a subgroup of finite
index isomorphic to `ℤ_r ^ g`, `g = (r - 1) / 2`.

Source named for it: A. Mattuck, *Abelian varieties over p-adic ground fields*, Ann. of Math.
(2) 62 (1955), 92–119. The statement is recorded from a secondary source (W. Kai,
arXiv:1309.6186v2, Introduction), and differs from it in two readings: an open subgroup of a
compact group has finite index; and the class group of the affine coordinate ring is the group
of rational points of the Jacobian. -/
def MattuckQp : Prop :=
  ∀ (r : ℕ) [Fact r.Prime] [Fact (Odd r)] (A : ℤ), A ≠ 0 →
    ∃ H : AddSubgroup (J ℚ_[r] r (A : ℚ_[r])), H.FiniteIndex ∧
      Nonempty (H ≃+ (Fin ((r - 1) / 2) → ℤ_[r]))

/-! ## 1. The objects on the tube -/

section Tube

variable (r : ℕ) [Fact r.Prime]

/-- The integral coordinate ring `𝒪 = ℤ_r[x, y] / (y ^ 2 - x ^ r - A)`. (The coordinate ring
`CoordRing` of `GenFermat/OddHyperelliptic.lean` is over a field.) -/
abbrev OInt (A : ℤ) : Type := AdjoinRoot (X ^ 2 - C (X ^ r + C (A : ℤ_[r])) : (ℤ_[r][X])[X])

/-- `x` in `𝒪`. -/
noncomputable def OInt.x (A : ℤ) : OInt r A := AdjoinRoot.of _ X

/-- `y` in `𝒪`. -/
noncomputable def OInt.y (A : ℤ) : OInt r A := AdjoinRoot.root _

/-- `b = F(w)` in a `ℤ_r`-algebra `B` receiving `𝒪` in which `x + A` is invertible: `w` is the
element with `w ^ 2 (x + A) = 1` and `w (x + A) ^ (g + 1) ≡ y (mod r)`, and `b` is the `r`-adic
limit of the partial sums of `F(w)`. (section 6.2: `w` is the parameter of the tube.) -/
def IsTubeValue (A : ℤ) (F : PowerSeries ℤ_[r]) {B : Type} [CommRing B] [Algebra ℤ_[r] B]
    (e : OInt r A →ₐ[ℤ_[r]] B) (b : B) : Prop :=
  ∃ w : B, w ^ 2 * e (OInt.x r A + (A : OInt r A)) = 1 ∧
    (∃ c : B, w * e (OInt.x r A + (A : OInt r A)) ^ ((r - 1) / 2 + 1)
      = e (OInt.y r A) + (r : B) * c) ∧
    ∀ n : ℕ, ∃ N : ℕ, ∀ N' ≥ N, ∃ c : B,
      b - ∑ k ∈ range N', PowerSeries.coeff k F • w ^ k = (r : B) ^ n * c

/-- A tube ideal: an ideal `I` of `𝒪` with `𝒪 / I` finite and free over `ℤ_r` and `x + A`
invertible in it. On paper: an effective divisor, rational over `ℚ_r`, all of whose points have
integral coordinates and do not reduce to the cusp `(x, y) = (-A, 0)` of the special fibre. -/
def IsTubeIdeal (A : ℤ) (I : Ideal (OInt r A)) : Prop :=
  Module.Free ℤ_[r] (OInt r A ⧸ I) ∧ Module.Finite ℤ_[r] (OInt r A ⧸ I) ∧
    IsUnit (Ideal.Quotient.mk I (OInt.x r A + (A : OInt r A)))

open Classical in
/-- The trace of `F(w)` over `𝒪 / I`: the trace of a value `b` with `IsTubeValue`, if one exists
(it is then unique for a tube ideal, by statement LOG-i), and `0` otherwise. -/
noncomputable def tubeTr (A : ℤ) (F : PowerSeries ℤ_[r]) (I : Ideal (OInt r A)) : ℤ_[r] :=
  if h : ∃ b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] I) b then
    Algebra.trace ℤ_[r] (OInt r A ⧸ I) h.choose
  else 0

/-- The ideal `(x - x₀, y - y₀)` of `𝒪`, for `x₀, y₀ ∈ ℤ_r`. -/
noncomputable def ptIdeal (A : ℤ) (x₀ y₀ : ℤ_[r]) : Ideal (OInt r A) :=
  Ideal.span {OInt.x r A - algebraMap ℤ_[r] (OInt r A) x₀,
    OInt.y r A - algebraMap ℤ_[r] (OInt r A) y₀}

/-- The trace does not depend on the value chosen, when the value is unique. -/
theorem tubeTr_eq {A : ℤ} {F : PowerSeries ℤ_[r]} {I : Ideal (OInt r A)}
    (hu : ∃! b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] I) b)
    {b : OInt r A ⧸ I} (hb : IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] I) b) :
    tubeTr r A F I = Algebra.trace ℤ_[r] (OInt r A ⧸ I) b := by
  have hex : ∃ b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] I) b := ⟨b, hb⟩
  unfold tubeTr
  rw [dif_pos hex, hu.unique hex.choose_spec hb]

/-- **The abstract step.** A function `tr` on a set `T` of representatives closed under
products, additive on products, zero on the representatives of the class `0`, with every class
represented, comes from a homomorphism on classes. (The representatives of `-D` exist because
every class is represented; this is how well-definedness is obtained.) -/
theorem exists_hom_of_reps {S G : Type*} [Mul S] [AddCommGroup G] (T : S → Prop) (cls : S → G)
    (tr : S → ℤ_[r])
    (hmul : ∀ a b, T a → T b →
      T (a * b) ∧ cls (a * b) = cls a + cls b ∧ tr (a * b) = tr a + tr b)
    (hsurj : ∀ D : G, ∃ a, T a ∧ cls a = D)
    (hprinc : ∀ a, T a → cls a = 0 → tr a = 0) :
    ∃ ℓ : G →+ ℤ_[r], ∀ a, T a → ℓ (cls a) = tr a := by
  have wd : ∀ a b, T a → T b → cls a = cls b → tr a = tr b := by
    intro a b ha hb hab
    obtain ⟨c, hc, hcc⟩ := hsurj (-cls a)
    obtain ⟨hac, hac1, hac2⟩ := hmul a c ha hc
    obtain ⟨hbc, hbc1, hbc2⟩ := hmul b c hb hc
    have h1 := hprinc _ hac (by rw [hac1, hcc, add_neg_cancel])
    have h2 := hprinc _ hbc (by rw [hbc1, hcc, ← hab, add_neg_cancel])
    rw [hac2] at h1
    rw [hbc2] at h2
    linear_combination h1 - h2
  choose rep hrepT hrepc using hsurj
  refine ⟨AddMonoidHom.mk' (fun D => tr (rep D)) (fun D E => ?_), fun a ha => ?_⟩
  · obtain ⟨h, h1, h2⟩ := hmul (rep D) (rep E) (hrepT D) (hrepT E)
    rw [← h2]
    exact wd _ _ (hrepT _) h (by rw [hrepc, h1, hrepc, hrepc])
  · exact wd _ _ (hrepT _) ha (hrepc _)

end Tube

/-! ## 1b. The ideal of a point is a tube ideal (statement LOG-pt, proved) -/

section PointIdeal

variable (r : ℕ) [Fact r.Prime]

/-- `𝒪` is generated as a ring by the constants, `x` and `y`. -/
theorem OInt.induction (A : ℤ) {P : OInt r A → Prop}
    (hc : ∀ c : ℤ_[r], P (algebraMap ℤ_[r] (OInt r A) c)) (hx : P (OInt.x r A))
    (hy : P (OInt.y r A)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) (z : OInt r A) : P z := by
  have hpow : ∀ (a : OInt r A), P a → ∀ n : ℕ, P (a ^ n) := by
    intro a ha n
    induction n with
    | zero => rw [pow_zero]; simpa using hc 1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih ha
  have hof : ∀ a : ℤ_[r][X], P (AdjoinRoot.of _ a) := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine hmul _ _ ?_ (hpow _ hx n)
      simpa [AdjoinRoot.algebraMap_eq', Polynomial.algebraMap_eq] using hc c
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact hmul _ _ (hof a) (hpow _ hy n)

variable {r}
variable {A : ℤ} {x₀ y₀ : ℤ_[r]}

/-- Evaluation at a `ℤ_r`-point of the curve: `x ↦ x₀`, `y ↦ y₀`. -/
noncomputable def evO (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) : OInt r A →+* ℤ_[r] :=
  AdjoinRoot.lift (evalRingHom x₀) y₀ (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, coe_evalRingHom, eval_add, eval_pow, eval_X,
      eval_C, h, sub_self])

theorem evO_x (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) : evO h (OInt.x r A) = x₀ := by
  simp [evO, OInt.x]

theorem evO_y (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) : evO h (OInt.y r A) = y₀ := by
  simp [evO, OInt.y]

theorem evO_algebraMap (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) (c : ℤ_[r]) :
    evO h (algebraMap ℤ_[r] (OInt r A) c) = c := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
  simp [evO, Polynomial.algebraMap_eq]

/-- Modulo the ideal of the point, every element of `𝒪` is its value at the point. -/
theorem sub_evO_mem (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) (z : OInt r A) :
    z - algebraMap ℤ_[r] (OInt r A) (evO h z) ∈ ptIdeal r A x₀ y₀ := by
  refine OInt.induction r A
    (P := fun z => z - algebraMap ℤ_[r] (OInt r A) (evO h z) ∈ ptIdeal r A x₀ y₀)
    ?_ ?_ ?_ ?_ ?_ z
  · intro c
    rw [evO_algebraMap, sub_self]
    exact Ideal.zero_mem _
  · rw [evO_x]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [evO_y]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · intro a b ha hb
    have := Ideal.add_mem _ ha hb
    rw [map_add (evO h), map_add (algebraMap ℤ_[r] (OInt r A))]
    convert this using 1
    ring
  · intro a b ha hb
    have := Ideal.add_mem _ (Ideal.mul_mem_left _ a hb)
      (Ideal.mul_mem_left _ (algebraMap ℤ_[r] (OInt r A) (evO h b)) ha)
    rw [map_mul (evO h), map_mul (algebraMap ℤ_[r] (OInt r A))]
    convert this using 1
    ring

/-- The ideal of the point is killed by evaluation at the point. -/
theorem ptIdeal_le_ker (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) :
    ptIdeal r A x₀ y₀ ≤ RingHom.ker (evO h) := by
  rw [ptIdeal, Ideal.span_le]
  rintro z (rfl | rfl)
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, evO_x, evO_algebraMap, sub_self]
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, evO_y, evO_algebraMap, sub_self]

/-- **LOG-pt, proved.** The ideal `(x - x₀, y - y₀)` of a `ℤ_r`-point with `y₀` a unit is a tube
ideal: the quotient is `ℤ_r`, and `x₀ + A` is a unit because `(x₀ + A) ^ r ≡ y₀ ^ 2` modulo
`r`. -/
theorem isTubeIdeal_ptIdeal [NeZero r] [Fact (Odd r)] (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) (hu : IsUnit y₀) :
    IsTubeIdeal r A (ptIdeal r A x₀ y₀) := by
  have hmk : ∀ z : OInt r A, Ideal.Quotient.mk (ptIdeal r A x₀ y₀) z
      = algebraMap ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀) (evO h z) := fun z =>
    Ideal.Quotient.eq.2 (sub_evO_mem h z)
  have hbij : Function.Bijective
      (Algebra.linearMap ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀)) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      have h1 : algebraMap ℤ_[r] (OInt r A) c ∈ ptIdeal r A x₀ y₀ :=
        Ideal.Quotient.eq_zero_iff_mem.1 hc
      have h2 := ptIdeal_le_ker h h1
      rwa [RingHom.mem_ker, evO_algebraMap] at h2
    · intro q
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨evO h z, (hmk z).symm⟩
  let E := LinearEquiv.ofBijective _ hbij
  refine ⟨Module.Free.of_equiv E, Module.Finite.equiv E, ?_⟩
  rw [hmk]
  refine IsUnit.map _ ?_
  rw [map_add, evO_x, map_intCast, padic_isUnit_iff_toZMod, map_add, map_intCast]
  intro h0
  have hy : PadicInt.toZMod y₀ ≠ 0 := (padic_isUnit_iff_toZMod _).1 hu
  have h1 : PadicInt.toZMod y₀ ^ 2 = PadicInt.toZMod x₀ + (A : ZMod r) := by
    rw [← map_pow, h, map_add, map_pow, map_intCast, ZMod.pow_card]
  rw [h0] at h1
  exact hy ((pow_eq_zero_iff two_ne_zero).1 h1)

end PointIdeal

/-! ## 1c. The value at a point (statement LOG-pv, proved) -/

section PointValue

variable {r : ℕ} [Fact r.Prime]
variable {A : ℤ} {x₀ y₀ : ℤ_[r]}

/-- The value at the point, on the quotient by the ideal of the point. -/
noncomputable def evBar (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) :
    OInt r A ⧸ ptIdeal r A x₀ y₀ →+* ℤ_[r] :=
  Ideal.Quotient.lift _ (evO h) fun _ ha => RingHom.mem_ker.1 (ptIdeal_le_ker h ha)

theorem evBar_mk (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) (z : OInt r A) :
    evBar h (Ideal.Quotient.mk _ z) = evO h z :=
  Ideal.Quotient.lift_mk _ _ _

theorem algebraMap_evBar (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]))
    (q : OInt r A ⧸ ptIdeal r A x₀ y₀) :
    algebraMap ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀) (evBar h q) = q := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [evBar_mk]
  exact (Ideal.Quotient.eq.2 (sub_evO_mem h z)).symm

theorem evBar_algebraMap (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r])) (c : ℤ_[r]) :
    evBar h (algebraMap ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀) c) = c := by
  show evBar h (Ideal.Quotient.mk _ (algebraMap ℤ_[r] (OInt r A) c)) = c
  rw [evBar_mk, evO_algebraMap]

/-- The quotient by the ideal of a point is `ℤ_r`, so the trace of an element is its value. -/
theorem trace_eq_evBar (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]))
    (q : OInt r A ⧸ ptIdeal r A x₀ y₀) :
    Algebra.trace ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀) q = evBar h q := by
  have hbij : Function.Bijective
      (Algebra.linearMap ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀)) :=
    ⟨Function.LeftInverse.injective (g := evBar h) (evBar_algebraMap h),
      fun q => ⟨evBar h q, algebraMap_evBar h q⟩⟩
  let b := (Module.Basis.singleton Unit ℤ_[r]).map (LinearEquiv.ofBijective _ hbij)
  conv_lhs => rw [← algebraMap_evBar h q]
  rw [Algebra.trace_algebraMap_of_basis b]
  simp

/-- **LOG-pv, proved (Lemma 6.3, second half).** If `m F ≡ w^(r - 2m) (1 - A w²)^m`
modulo `r`, coefficient by coefficient, then the value `b = F(w(P))` at a `ℤ_r`-point
`P = (x₀, y₀)` satisfies `b · m y₀ ≡ x₀ ^ m` modulo `r`. -/
theorem tubeValue_point [Fact (Odd r)] (A : ℤ) (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2))
    (F : PowerSeries ℤ_[r])
    (hc : ∀ k : ℕ, (r : ℤ_[r]) ∣ (m : ℤ_[r]) * PowerSeries.coeff k F
      - PowerSeries.coeff k (PowerSeries.X ^ (r - 2 * m)
          * (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) ^ m))
    (x₀ y₀ : ℤ_[r]) (h : y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]))
    (b : OInt r A ⧸ ptIdeal r A x₀ y₀)
    (hb : IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀)) b) :
    (r : ℤ_[r]) ∣ Algebra.trace ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀) b
      * ((m : ℤ_[r]) * y₀) - x₀ ^ m := by
  obtain ⟨w, hw, ⟨c, hwc⟩, hlim⟩ := hb
  rw [trace_eq_evBar h]
  have hx : evBar h (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀) (OInt.x r A + (A : OInt r A)))
      = x₀ + A := by
    rw [Ideal.Quotient.mkₐ_eq_mk, evBar_mk, map_add (evO h), evO_x, map_intCast (evO h) A]
  have hy : evBar h (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀) (OInt.y r A)) = y₀ := by
    rw [Ideal.Quotient.mkₐ_eq_mk, evBar_mk, evO_y]
  have e1 : evBar h w ^ 2 * (x₀ + A) = 1 := by
    have := congrArg (evBar h) hw
    rwa [map_mul (evBar h), map_pow (evBar h), hx, map_one (evBar h)] at this
  have e2 : evBar h w * (x₀ + A) ^ ((r - 1) / 2 + 1) = y₀ + (r : ℤ_[r]) * evBar h c := by
    have := congrArg (evBar h) hwc
    rwa [map_mul (evBar h), map_pow (evBar h), hx, map_add (evBar h), hy, map_mul (evBar h),
      map_natCast (evBar h)] at this
  set w₀ := evBar h w with hw₀
  let p : ℤ_[r][X] := X ^ (r - 2 * m) * (1 - (A : ℤ_[r][X]) * X ^ 2) ^ m
  have hA : (((A : ℤ) : ℤ_[r][X]) : PowerSeries ℤ_[r]) = (A : PowerSeries ℤ_[r]) :=
    map_intCast (Polynomial.coeToPowerSeries.ringHom (R := ℤ_[r])) A
  have hp : (p : PowerSeries ℤ_[r]) = PowerSeries.X ^ (r - 2 * m)
      * (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) ^ m := by
    simp [p, hA]
  obtain ⟨N, hN⟩ := hlim 1
  obtain ⟨c', hc'⟩ := hN (max N (p.natDegree + 1)) (le_max_left _ _)
  have e3 : evBar h b - ∑ k ∈ range (max N (p.natDegree + 1)), PowerSeries.coeff k F * w₀ ^ k
      = (r : ℤ_[r]) * evBar h c' := by
    have := congrArg (evBar h) hc'
    rw [map_sub (evBar h), map_sum (evBar h), map_mul (evBar h), map_pow (evBar h),
      map_natCast (evBar h), pow_one] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul (evBar h), evBar_algebraMap, map_pow (evBar h)]
  have e4 : ∑ k ∈ range (max N (p.natDegree + 1)), p.coeff k * w₀ ^ k = p.eval w₀ :=
    (Polynomial.eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      w₀).symm
  have e5 : p.eval w₀ = w₀ ^ (r - 2 * m) * (1 - A * w₀ ^ 2) ^ m := by simp [p]
  have e6 : (r : ℤ_[r]) ∣ (m : ℤ_[r])
      * ∑ k ∈ range (max N (p.natDegree + 1)), PowerSeries.coeff k F * w₀ ^ k
      - ∑ k ∈ range (max N (p.natDegree + 1)), p.coeff k * w₀ ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    have := hc k
    rw [← hp, Polynomial.coeff_coe] at this
    obtain ⟨d, hd⟩ := this
    exact ⟨d * w₀ ^ k, by linear_combination w₀ ^ k * hd⟩
  rw [Finset.mem_Icc] at hm
  obtain ⟨t, ht⟩ := (Fact.out : Odd r)
  have h1 : 1 - (A : ℤ_[r]) * w₀ ^ 2 = w₀ ^ 2 * x₀ := by linear_combination -e1
  have hT : p.eval w₀ = w₀ ^ r * x₀ ^ m := by
    rw [e5, h1, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    omega
  have h2 : w₀ ^ (r + 1) * (x₀ + A) ^ ((r - 1) / 2 + 1) = 1 := by
    rw [show r + 1 = 2 * ((r - 1) / 2 + 1) by omega, pow_mul, ← mul_pow, e1, one_pow]
  have hW : w₀ ^ r * y₀ = 1 - (r : ℤ_[r]) * (w₀ ^ r * evBar h c) := by
    linear_combination h2 - w₀ ^ r * e2
  rw [e4, hT] at e6
  obtain ⟨d, hd⟩ := e6
  exact ⟨evBar h c' * m * y₀ + d * y₀ - x₀ ^ m * w₀ ^ r * evBar h c, by
    linear_combination (m * y₀) * e3 + y₀ * hd + x₀ ^ m * hW⟩

end PointValue

/-! ## 2. Classes in `J(ℚ_r)` -/

section Classes

variable (r : ℕ) [Fact r.Prime] [Fact (Odd r)]

theorem map_polyInt (A : ℤ) :
    (X ^ 2 - C (X ^ r + C (A : ℤ_[r])) : (ℤ_[r][X])[X]).map (mapRingHom PadicInt.Coe.ringHom)
      = poly ℚ_[r] r (A : ℚ_[r]) := by
  rw [poly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    coe_mapRingHom, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    map_intCast]

/-- The map `𝒪 → ℚ_r[x, y] / (y ^ 2 - x ^ r - A)`: the identity on `x` and `y`, the inclusion
`ℤ_r → ℚ_r` on constants. -/
noncomputable def iotaO (A : ℤ) : OInt r A →+* CoordRing ℚ_[r] r (A : ℚ_[r]) :=
  AdjoinRoot.map (mapRingHom PadicInt.Coe.ringHom) _ (poly ℚ_[r] r (A : ℚ_[r]))
    (map_polyInt r A).symm.dvd

theorem iotaO_x (A : ℤ) : iotaO r A (OInt.x r A) = CoordRing.x ℚ_[r] r (A : ℚ_[r]) := by
  simp [iotaO, OInt.x]

theorem iotaO_y (A : ℤ) :
    iotaO r A (OInt.y r A) = AdjoinRoot.root (poly ℚ_[r] r (A : ℚ_[r])) := by
  simp [iotaO, OInt.y]

theorem iotaO_algebraMap (A : ℤ) (c : ℤ_[r]) :
    iotaO r A (algebraMap ℤ_[r] (OInt r A) c)
      = AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (C (c : ℚ_[r])) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
  simp [iotaO, Polynomial.algebraMap_eq]

/-- The ideal of a `ℤ_r`-point generates the ideal of the same point over `ℚ_r`. -/
theorem map_ptIdeal (A : ℤ) (x₀ y₀ : ℤ_[r]) :
    Ideal.map (iotaO r A) (ptIdeal r A x₀ y₀)
      = pointIdeal (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r]) := by
  unfold ptIdeal pointIdeal
  rw [Ideal.map_span, Set.image_pair, map_sub, map_sub, iotaO_x, iotaO_y, iotaO_algebraMap,
    iotaO_algebraMap, ← map_sub]

end Classes

/-! ## 2b. Tube ideals are not zero over `ℚ_r` (statement LOG-n, proved) -/

section Cusp

theorem adjoinRoot_root_sq {R : Type*} [CommRing R] (p : R) :
    AdjoinRoot.root (X ^ 2 - C p : R[X]) ^ 2 = AdjoinRoot.of _ p := by
  have h : AdjoinRoot.mk (X ^ 2 - C p : R[X]) (X ^ 2 - C p) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

variable (r : ℕ) [Fact r.Prime]

/-- **The relation `y ^ 2 = x ^ r + A`** in `𝒪`. -/
theorem OInt.y_sq (A : ℤ) :
    OInt.y r A ^ 2 = AdjoinRoot.of _ (X ^ r + C (A : ℤ_[r])) :=
  adjoinRoot_root_sq _

/-- Every element of `𝒪` is `p(x) + q(x) y`. -/
theorem OInt.exists_rep (A : ℤ) (z : OInt r A) :
    ∃ p q : ℤ_[r][X], z = AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A := by
  refine OInt.induction r A
    (P := fun z => ∃ p q : ℤ_[r][X], z = AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A)
    ?_ ?_ ?_ ?_ ?_ z
  · intro c
    exact ⟨C c, 0, by
      rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]; simp⟩
  · exact ⟨X, 0, by simp [OInt.x]⟩
  · exact ⟨0, 1, by simp⟩
  · rintro a b ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    exact ⟨p + p', q + q', by simp only [map_add]; ring⟩
  · rintro a b ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    refine ⟨p * p' + q * q' * (X ^ r + C (A : ℤ_[r])), p * q' + q * p', ?_⟩
    have hy := OInt.y_sq r A
    simp only [map_add, map_mul] at hy ⊢
    linear_combination (AdjoinRoot.of _ q * AdjoinRoot.of _ q') * hy

variable [Fact (Odd r)]

/-- `𝒪 → ℚ_r[x, y] / (y ^ 2 - x ^ r - A)` is injective. -/
theorem iotaO_injective (A : ℤ) : Function.Injective (iotaO r A) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨p, q, rfl⟩ := OInt.exists_rep r A z
  have e : iotaO r A (AdjoinRoot.of _ p + AdjoinRoot.of _ q * OInt.y r A)
      = AdjoinRoot.of (poly ℚ_[r] r (A : ℚ_[r])) (p.map PadicInt.Coe.ringHom)
        + AdjoinRoot.of _ (q.map PadicInt.Coe.ringHom) * AdjoinRoot.root _ := by
    rw [map_add (iotaO r A), map_mul (iotaO r A), iotaO_y]
    simp [iotaO]
  rw [e] at hz
  obtain ⟨hp, hq⟩ := rep_eq_zero hz
  have hinj : Function.Injective (PadicInt.Coe.ringHom : ℤ_[r] →+* ℚ_[r]) :=
    Subtype.coe_injective
  rw [(Polynomial.map_eq_zero_iff hinj).mp hp, (Polynomial.map_eq_zero_iff hinj).mp hq]
  simp

/-- The cusp of the special fibre: the ring homomorphism `𝒪 → 𝔽_r` with `x ↦ -A`, `y ↦ 0`
(a point of `y ^ 2 = x ^ r + A` modulo `r` because `(-A) ^ r = -A` there). -/
noncomputable def cuspHom (A : ℤ) : OInt r A →+* ZMod r :=
  AdjoinRoot.lift ((evalRingHom (-(A : ZMod r))).comp (mapRingHom PadicInt.toZMod)) 0 (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply, coe_mapRingHom,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      coe_evalRingHom, eval_add, eval_pow, eval_X, eval_C, map_intCast, ZMod.pow_card]
    ring)

/-- `x + A` vanishes at the cusp. -/
theorem cuspHom_x_add (A : ℤ) : cuspHom r A (OInt.x r A + (A : OInt r A)) = 0 := by
  rw [map_add (cuspHom r A), map_intCast (cuspHom r A) A]
  simp [cuspHom, OInt.x]

/-- The zero ideal is not a tube ideal: `x + A` is not a unit of `𝒪`. -/
theorem not_isTubeIdeal_bot (A : ℤ) : ¬IsTubeIdeal r A (⊥ : Ideal (OInt r A)) := by
  rintro ⟨-, -, hu⟩
  have := hu.map (Ideal.Quotient.lift ⊥ (cuspHom r A) (by
    intro a ha
    rw [Ideal.mem_bot] at ha
    rw [ha, map_zero]))
  rw [Ideal.Quotient.lift_mk, cuspHom_x_add] at this
  exact not_isUnit_zero this

/-- **LOG-n, proved.** A tube ideal is not zero over `ℚ_r`. -/
theorem map_iotaO_ne_bot (A : ℤ) {I : Ideal (OInt r A)} (hI : IsTubeIdeal r A I) :
    Ideal.map (iotaO r A) I ≠ ⊥ := by
  intro h
  have hbot : I = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hmem : iotaO r A z ∈ Ideal.map (iotaO r A) I := Ideal.mem_map_of_mem _ hz
    rw [h, Ideal.mem_bot] at hmem
    exact (Ideal.mem_bot).2 (iotaO_injective r A (hmem.trans (map_zero _).symm))
  subst hbot
  exact not_isTubeIdeal_bot r A hI

end Cusp

/-! ## 2c. Classes of tube ideals, and the logarithm on `J(ℚ_r)` -/

section TubeLog

variable (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)]

open Classical in
/-- The class in `J(ℚ_r)` of the ideal generated by `I` in the coordinate ring over `ℚ_r`
(`0` if that ideal is zero). On paper: the class of `D - deg(D) ∞` for the divisor `D` of `I`. -/
noncomputable def tubeCls (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])] (I : Ideal (OInt r A)) :
    J ℚ_[r] r (A : ℚ_[r]) :=
  if h : Ideal.map (iotaO r A) I ≠ ⊥ then
    Additive.ofMul (ClassGroup.mk0
      ⟨Ideal.map (iotaO r A) I, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩)
  else 0

/-- The class of a product is the sum of the classes, for ideals with non-zero image. -/
theorem tubeCls_mul (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])] {I₁ I₂ : Ideal (OInt r A)}
    (h1 : Ideal.map (iotaO r A) I₁ ≠ ⊥) (h2 : Ideal.map (iotaO r A) I₂ ≠ ⊥) :
    tubeCls r A (I₁ * I₂) = tubeCls r A I₁ + tubeCls r A I₂ := by
  have h12 : Ideal.map (iotaO r A) (I₁ * I₂) ≠ ⊥ := by
    rw [Ideal.map_mul]
    exact mul_ne_zero h1 h2
  unfold tubeCls
  rw [dif_pos h1, dif_pos h2, dif_pos h12, ← ofMul_mul, ← map_mul]
  congr 2
  exact Subtype.ext (Ideal.map_mul _ _ _)

/-- The class of the ideal of a `ℤ_r`-point is the class `ofPoint` of that point. -/
theorem tubeCls_ptIdeal (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])] (x₀ y₀ : ℤ_[r]) :
    tubeCls r A (ptIdeal r A x₀ y₀)
      = ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r]) := by
  have hne : Ideal.map (iotaO r A) (ptIdeal r A x₀ y₀) ≠ ⊥ := by
    rw [map_ptIdeal]
    exact pointIdeal_ne_bot _ _
  unfold tubeCls ofPoint
  rw [dif_pos hne]
  congr 2
  exact Subtype.ext (map_ptIdeal r A x₀ y₀)

/-- **Assembly of the logarithm on `J(ℚ_r)` (statement LOG-t).** From the statements about the
trace of the primitive on tube ideals (LOG-i: the value exists and is unique; LOG-h: the trace
over a principal tube ideal is `0`; LOG-j: products; LOG-m: every class is the class of a tube
ideal; LOG-m2: a tube ideal of class `0` is principal; LOG-tie: the first-order behaviour at
points), the series of LOG-g (proved: `LOGg_series`), and the three statements proved above
(LOG-n: `map_iotaO_ne_bot`; LOG-pt: `isTubeIdeal_ptIdeal`; LOG-pv: `tubeValue_point`), there is
an additive map `J(ℚ_r) → ℤ_r ^ ℕ` with the tie on residue discs and the values at points. -/
theorem tubeLog_of_pieces (h7 : 7 ≤ r) (A : ℤ) (hA : ¬(r : ℤ) ∣ A)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (hi : ∀ (F : PowerSeries ℤ_[r]), Restricted r F → ∀ I : Ideal (OInt r A),
      IsTubeIdeal r A I → ∃! b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] I) b)
    (hh : ∀ m ∈ Icc 1 ((r - 1) / 2), ∀ F : PowerSeries ℤ_[r], IsTubePrimitive r A m F →
      Restricted r F → ∀ φ : OInt r A, IsTubeIdeal r A (Ideal.span {φ}) →
      ∀ b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (Ideal.span {φ})) b →
        Algebra.trace ℤ_[r] (OInt r A ⧸ Ideal.span {φ}) b = 0)
    (hj : ∀ (F : PowerSeries ℤ_[r]) (I₁ I₂ : Ideal (OInt r A)), IsTubeIdeal r A I₁ →
      IsTubeIdeal r A I₂ → IsTubeIdeal r A (I₁ * I₂) ∧
      ∀ b₁ b₂ b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] I₁) b₁ →
        IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] I₂) b₂ →
        IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (I₁ * I₂)) b →
        Algebra.trace ℤ_[r] (OInt r A ⧸ (I₁ * I₂)) b
          = Algebra.trace ℤ_[r] (OInt r A ⧸ I₁) b₁ + Algebra.trace ℤ_[r] (OInt r A ⧸ I₂) b₂)
    (hm1 : ∀ D : J ℚ_[r] r (A : ℚ_[r]), ∃ I : Ideal (OInt r A),
      IsTubeIdeal r A I ∧ tubeCls r A I = D)
    (hm2 : ∀ I : Ideal (OInt r A), IsTubeIdeal r A I → tubeCls r A I = 0 →
      ∃ φ, I = Ideal.span {φ})
    (htie : ∀ m ∈ Icc 1 ((r - 1) / 2), ∀ F : PowerSeries ℤ_[r], IsTubePrimitive r A m F →
      Restricted r F → ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) →
      y ^ 2 = x ^ r + (A : ℤ_[r]) → IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ b₀ b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀)) b₀ →
        IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x y)) b →
        ∃ c : ℤ_[r], (Algebra.trace ℤ_[r] (OInt r A ⧸ ptIdeal r A x y) b
            - Algebra.trace ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀) b₀) * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c)) :
    ∃ L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]),
      (∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
        IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
        ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
          L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
              - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
            = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c)) ∧
      ∀ x₀ y₀ : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → IsUnit y₀ →
        ∀ m ∈ Icc 1 ((r - 1) / 2),
          (r : ℤ_[r]) ∣ L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m
            * ((m : ℤ_[r]) * y₀) - x₀ ^ m := by
  classical
  have hn : ∀ I : Ideal (OInt r A), IsTubeIdeal r A I → Ideal.map (iotaO r A) I ≠ ⊥ :=
    fun I hI => map_iotaO_ne_bot r A hI
  have hpt : ∀ x₀ y₀ : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → IsUnit y₀ →
      IsTubeIdeal r A (ptIdeal r A x₀ y₀) := fun x₀ y₀ h hu => isTubeIdeal_ptIdeal h hu
  have hpv : ∀ m ∈ Icc 1 ((r - 1) / 2), ∀ F : PowerSeries ℤ_[r],
      (∀ k : ℕ, (r : ℤ_[r]) ∣ (m : ℤ_[r]) * PowerSeries.coeff k F
        - PowerSeries.coeff k (PowerSeries.X ^ (r - 2 * m)
            * (1 - (A : PowerSeries ℤ_[r]) * PowerSeries.X ^ 2) ^ m)) →
      ∀ x₀ y₀ : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → IsUnit y₀ →
      ∀ b, IsTubeValue r A F (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀)) b →
        (r : ℤ_[r]) ∣ Algebra.trace ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀) b
          * ((m : ℤ_[r]) * y₀) - x₀ ^ m :=
    fun m hm F hc x₀ y₀ h _ b hb => tubeValue_point A m hm F hc x₀ y₀ h b hb
  have hser := fun (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)) => LOGg_series r h7 A hA m hm
  choose F hFp hFr hFc using hser
  have key : ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)),
      ∃ ℓ : J ℚ_[r] r (A : ℚ_[r]) →+ ℤ_[r],
        ∀ I, IsTubeIdeal r A I → ℓ (tubeCls r A I) = tubeTr r A (F m hm) I := by
    intro m hm
    refine exists_hom_of_reps r (IsTubeIdeal r A) (tubeCls r A) (tubeTr r A (F m hm)) ?_ hm1 ?_
    · intro I₁ I₂ h1 h2
      obtain ⟨h12, htr⟩ := hj (F m hm) I₁ I₂ h1 h2
      refine ⟨h12, tubeCls_mul r A (hn _ h1) (hn _ h2), ?_⟩
      obtain ⟨b₁, hb₁, -⟩ := hi _ (hFr m hm) I₁ h1
      obtain ⟨b₂, hb₂, -⟩ := hi _ (hFr m hm) I₂ h2
      obtain ⟨b, hb, -⟩ := hi _ (hFr m hm) _ h12
      rw [tubeTr_eq r (hi _ (hFr m hm) _ h12) hb, tubeTr_eq r (hi _ (hFr m hm) _ h1) hb₁,
        tubeTr_eq r (hi _ (hFr m hm) _ h2) hb₂]
      exact htr b₁ b₂ b hb₁ hb₂ hb
    · intro I hI h0
      obtain ⟨φ, rfl⟩ := hm2 I hI h0
      obtain ⟨b, hb, -⟩ := hi _ (hFr m hm) _ hI
      rw [tubeTr_eq r (hi _ (hFr m hm) _ hI) hb]
      exact hh m hm _ (hFp m hm) (hFr m hm) φ hI b hb
  choose ℓ hℓ using key
  let L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]) :=
    AddMonoidHom.pi fun m => if hm : m ∈ Icc 1 ((r - 1) / 2) then ℓ m hm else 0
  have hL₀ : ∀ (m : ℕ) (hm : m ∈ Icc 1 ((r - 1) / 2)) (x₀ y₀ : ℤ_[r]),
      y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → IsUnit y₀ →
      ∀ b, IsTubeValue r A (F m hm) (Ideal.Quotient.mkₐ ℤ_[r] (ptIdeal r A x₀ y₀)) b →
      L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m
        = Algebra.trace ℤ_[r] (OInt r A ⧸ ptIdeal r A x₀ y₀) b := by
    intro m hm x₀ y₀ h0 hu b hb
    have hT := hpt x₀ y₀ h0 hu
    show (if hm : m ∈ Icc 1 ((r - 1) / 2) then ℓ m hm else 0) _ = _
    rw [dif_pos hm, ← tubeCls_ptIdeal r A x₀ y₀, hℓ m hm _ hT,
      tubeTr_eq r (hi _ (hFr m hm) _ hT) hb]
  refine ⟨L₀, ?_, ?_⟩
  · intro x₀ y₀ x y h0 h1 hu hx hy m hm
    have hu' : IsUnit y := LogUnique.isUnit_of_dvd_sub hu hy
    obtain ⟨b₀, hb₀, -⟩ := hi _ (hFr m hm) _ (hpt x₀ y₀ h0 hu)
    obtain ⟨b, hb, -⟩ := hi _ (hFr m hm) _ (hpt x y h1 hu')
    obtain ⟨c, hc⟩ := htie m hm _ (hFp m hm) (hFr m hm) x₀ y₀ x y h0 h1 hu hx hy b₀ b hb₀ hb
    refine ⟨c, ?_⟩
    rw [map_sub, Pi.sub_apply, hL₀ m hm x y h1 hu' b hb, hL₀ m hm x₀ y₀ h0 hu b₀ hb₀]
    exact hc
  · intro x₀ y₀ h0 hu m hm
    obtain ⟨b, hb, -⟩ := hi _ (hFr m hm) _ (hpt x₀ y₀ h0 hu)
    rw [hL₀ m hm x₀ y₀ h0 hu b hb]
    exact hpv m hm _ (hFc m hm) x₀ y₀ h0 hu b hb

end TubeLog

/-! ## 3. From `J(ℚ_r)` to the standard local module -/

section Completion

variable (r : ℕ) [Fact r.Prime] [NeZero r] [Fact (Odd r)]

/-- The base change `J(ℚ_r) → J(K_λ)`. -/
noncomputable def bcQ (A : ℤ) : J ℚ_[r] r (A : ℚ_[r]) →+ J (Kl r) r (A : Kl r) :=
  JmapInt r A (algebraMap ℚ_[r] (Kl r))

/-- **The count, in the form used here**: the fixed part of the standard local module is
generated modulo `r` by `g = (r - 1) / 2` elements. (On paper the fixed part is the `r`-adic
completion of `J(ℚ_r)`, and `J(ℚ_r) / r J(ℚ_r)` has `r ^ g` elements.) -/
def FixedGen (A : ℤ) : Prop :=
  ∃ b : Fin ((r - 1) / 2) → JLs r A, (∀ i, FixedL r A (b i)) ∧
    ∀ x : JLs r A, FixedL r A x → ∃ (n : Fin ((r - 1) / 2) → ℤ) (z : JLs r A),
      FixedL r A z ∧ x = ∑ i, n i • b i + (r : ℤ) • z

/-- The class of a `ℤ_r`-point in the standard local module comes from `J(ℚ_r)`. -/
theorem ptLs_eq_bcQ (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])] [IsSmooth (Kl r) r (A : Kl r)]
    (x y : ℤ_[r]) :
    ptLs r A x y = Compl.of r _
      (bcQ r A (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r]))) := by
  unfold ptLs bcQ
  rw [JmapInt_ofPoint_eq]

/-- The completion is separated: an element divisible by every power of `r` is `0`. -/
theorem compl_eq_zero_of_forall_pow {M : Type} [AddCommGroup M] (x : Compl r M)
    (h : ∀ n : ℕ, ∃ z : Compl r M, x = ((r : ℤ) ^ n) • z) : x = 0 := by
  refine IsHausdorff.haus (I := Ideal.span {(r : ℤ)}) inferInstance x fun n => ?_
  obtain ⟨z, rfl⟩ := h n
  rw [SModEq.zero]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
    Submodule.mem_top

/-- Multiplication by an element of `ℤ_r` preserves the fixed part. -/
theorem fixedL_scalZ (A : ℤ) (a : ℤ_[r]) {x : JLs r A} (hx : FixedL r A x) :
    FixedL r A (scalZ r a x) := fun σ => by
  show Compl.map r (gL r A σ) (scalZ r a x) = scalZ r a x
  rw [Compl.map_scalZ]
  exact congrArg _ (hx σ)

/-- A function additive on the fixed part is `ℤ_r`-linear there. -/
theorem log_scalZ {A : ℤ} {L : JLs r A → ℕ → ℤ_[r]} (hadd : LogAdd r A L) (a : ℤ_[r])
    {x : JLs r A} (hx : FixedL r A x) (m : ℕ) : L (scalZ r a x) m = a * L x m := by
  refine sub_eq_zero.1 (LogUnique.eq_zero_of_forall_dvd _ fun n => ?_)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n a)
  have ha : a = ((a.appr n : ℕ) : ℤ_[r]) + (r : ℤ_[r]) ^ n * b := by linear_combination hb
  have hs : scalZ r a x = (a.appr n) • x + (r ^ n) • scalZ r b x := by
    have e1 : scalZ r ((r : ℤ_[r]) ^ n * b)
        = ((r ^ n : ℕ) : AddMonoid.End (JLs r A)) * scalZ r b := by
      rw [map_mul, ← Nat.cast_pow, map_natCast]
    conv_lhs => rw [ha]
    rw [map_add, map_natCast, e1]
    rfl
  rw [hs, hadd _ _ (hx.nsmul _) ((fixedL_scalZ r A b hx).nsmul _), hadd.nsmul _ hx,
    hadd.nsmul _ (fixedL_scalZ r A b hx)]
  refine ⟨L (scalZ r b x) m - b * L x m, ?_⟩
  push_cast
  linear_combination (-(L x m)) * hb

/-- The tie on the standard local module, from the tie on `J(ℚ_r)`. -/
theorem logTieStd_of (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie₀ : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (L : JLs r A → ℕ → ℤ_[r])
    (hL : ∀ D : J ℚ_[r] r (A : ℚ_[r]), L (Compl.of r _ (bcQ r A D)) = L₀ D) :
    LogTieStd r A L := by
  intro _ x₀ y₀ x y h0 h1 hu hx hy m hm
  obtain ⟨c, hc⟩ := htie₀ x₀ y₀ x y h0 h1 hu hx hy m hm
  refine ⟨c, ?_⟩
  rw [ptLs_eq_bcQ, ptLs_eq_bcQ, ← map_sub, ← map_sub, hL]
  exact hc

/-- The values at points on the standard local module, from those on `J(ℚ_r)`. -/
theorem logPts_of (A : ℤ) [IsSmooth ℚ_[r] r (A : ℚ_[r])]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (hpts₀ : ∀ x₀ y₀ : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → IsUnit y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2),
        (r : ℤ_[r]) ∣ L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m
          * ((m : ℤ_[r]) * y₀) - x₀ ^ m)
    (L : JLs r A → ℕ → ℤ_[r])
    (hL : ∀ D : J ℚ_[r] r (A : ℚ_[r]), L (Compl.of r _ (bcQ r A D)) = L₀ D) :
    LogPts r A L := by
  intro _ x₀ y₀ h0 hu m hm
  rw [ptLs_eq_bcQ, hL]
  exact hpts₀ x₀ y₀ h0 hu m hm

/-- **Surjectivity from the values at points.** A function additive on the fixed part with the
values `x₀ ^ m / (m y₀)` modulo `r` at points is onto `ℤ_r ^ g`: the `g` points
`(k ^ 2 - A, y_k)`, `1 ≤ k ≤ g`, have values forming a matrix invertible modulo `r` (a
Vandermonde matrix; this is where `(A / r) = -1` is used), hence invertible over `ℤ_r`, and
`ℤ_r` acts on the fixed part. -/
theorem logSurj_of_pts (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth (Kl r) r (A : Kl r)] {L : JLs r A → ℕ → ℤ_[r]} (hadd : LogAdd r A L)
    (hpts : LogPts r A L) : LogSurj r A L := by
  intro w
  set g := (r - 1) / 2 with hg
  have hgr : 2 * g < r := by omega
  have hcast_ne : ∀ n : ℕ, 0 < n → n < r → ((n : ZMod r)) ≠ 0 := fun n h0 h1 h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  set kk : Fin g → ZMod r := fun i => (((i : ℕ) + 1 : ℕ) : ZMod r) with hkk_def
  have hkk : ∀ i, kk i ≠ 0 := fun i => hcast_ne _ (by omega) (by omega)
  set px : Fin g → ℤ_[r] := fun i => (((((i : ℕ) + 1 : ℕ) : ℤ) ^ 2 - A : ℤ) : ℤ_[r]) with hpx_def
  have hpx : ∀ i, PadicInt.toZMod (px i) = kk i ^ 2 - (A : ZMod r) := by
    intro i; simp only [hpx_def, hkk_def, map_intCast]; push_cast; rfl
  have h2 : (2 : ZMod r) ≠ 0 := by exact_mod_cast hcast_ne 2 (by omega) (by omega)
  have hsq : ∀ i, ∃ y : ℤ_[r], y ^ 2 = px i ^ r + (A : ℤ_[r]) ∧ PadicInt.toZMod y = kk i := by
    intro i
    apply exists_padic_sqrt h2 _ _ (hkk i)
    rw [map_add, map_pow, hpx, ZMod.pow_card, map_intCast]; ring
  choose py hpy hpyk using hsq
  have hunit : ∀ i, IsUnit (py i) := fun i =>
    (padic_isUnit_iff_toZMod _).2 (by rw [hpyk]; exact hkk i)
  set xb : Fin g → ZMod r := fun i => kk i ^ 2 - (A : ZMod r) with hxb_def
  have hA' : ¬ IsSquare (A : ZMod r) := (legendreSym.eq_neg_one_iff r).1 hA
  have hxb : ∀ i, xb i ≠ 0 := fun i h => hA' ⟨kk i, by
    rw [hxb_def, sub_eq_zero] at h; rw [← h, sq]⟩
  have hkinj : Function.Injective xb := by
    intro i j h
    have h' : (kk i - kk j) * (kk i + kk j) = 0 := by
      simp only [hxb_def] at h; linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · rw [sub_eq_zero, hkk_def, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h1
      exact Fin.ext (by omega)
    · exfalso
      have he : kk i + kk j = (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℕ) : ZMod r) := by
        simp only [hkk_def]; push_cast; ring
      exact hcast_ne _ (by omega) (by omega) (he ▸ h1)
  set M : Matrix (Fin g) (Fin g) (ZMod r) := fun j i =>
    xb i ^ ((j : ℕ) + 1) * ((((j : ℕ) + 1 : ℕ) : ZMod r) * kk i)⁻¹ with hM_def
  have hval : ∀ (j i : Fin g),
      PadicInt.toZMod (L (ptLs r A (px i) (py i)) ((j : ℕ) + 1)) = M j i := by
    intro j i
    have h := hpts (px i) (py i) (hpy i) (hunit i) ((j : ℕ) + 1)
      (by rw [Finset.mem_Icc]; omega)
    rw [padic_dvd_iff_toZMod, map_sub, sub_eq_zero, map_mul, map_mul, map_pow, hpx, hpyk,
      map_natCast] at h
    rw [hM_def]
    exact (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero (hcast_ne _ (by omega) (by omega)) (hkk i))).2 h
  have hM : M = Matrix.diagonal (fun j : Fin g => ((((j : ℕ) + 1 : ℕ) : ZMod r))⁻¹) *
      (Matrix.vandermonde xb).transpose * Matrix.diagonal (fun i => xb i * (kk i)⁻¹) := by
    ext j i
    simp only [hM_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.vandermonde_apply, mul_inv]
    ring
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Matrix.det_transpose]
    refine mul_ne_zero (mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.2 hkinj)) ?_
    · exact Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hcast_ne _ (by omega) (by omega))
    · exact Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hxb i) (inv_ne_zero (hkk i))
  set P : Fin g → JLs r A := fun i => ptLs r A (px i) (py i) with hP_def
  have hPf : ∀ i, FixedL r A (P i) := fun i => ptLs_fixed A _ _
  set N : Matrix (Fin g) (Fin g) ℤ_[r] := fun j i => L (P i) ((j : ℕ) + 1) with hN_def
  have hNM : (PadicInt.toZMod : ℤ_[r] →+* ZMod r).mapMatrix N = M := by
    ext j i
    exact hval j i
  have hNdet : IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det, padic_isUnit_iff_toZMod, RingHom.map_det, hNM]
    exact hdet
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hNdet (fun j : Fin g => w ((j : ℕ) + 1))
  refine ⟨∑ i, scalZ r (c i) (P i), FixedL.sum _ _ fun i _ => fixedL_scalZ r A (c i) (hPf i),
    fun m hm => ?_⟩
  rw [Finset.mem_Icc] at hm
  obtain ⟨j, rfl⟩ : ∃ j : Fin g, (j : ℕ) + 1 = m := ⟨⟨m - 1, by omega⟩, by simp; omega⟩
  rw [hadd.sum _ _ (fun i _ => fixedL_scalZ r A (c i) (hPf i))]
  have hj := congrFun hc j
  simp only [Matrix.mulVec, dotProduct] at hj
  rw [← hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [log_scalZ r hadd (c i) (hPf i), hN_def, mul_comm]

/-- **One step of injectivity from the count.** If the fixed part is generated modulo `r` by `g`
elements and `L` is additive and onto `ℤ_r ^ g`, then a fixed element whose logarithm is
divisible by `r` is `r` times a fixed element. -/
theorem fixed_dvd_of_gen (A : ℤ) {L : JLs r A → ℕ → ℤ_[r]} (hadd : LogAdd r A L)
    (hsurj : LogSurj r A L) (hgen : FixedGen r A) (d : JLs r A) (hd : FixedL r A d)
    (h0 : ∀ m ∈ Icc 1 ((r - 1) / 2), (r : ℤ_[r]) ∣ L d m) :
    ∃ z : JLs r A, FixedL r A z ∧ d = (r : ℤ) • z := by
  obtain ⟨b, hbf, hb⟩ := hgen
  set B : Matrix (Fin ((r - 1) / 2)) (Fin ((r - 1) / 2)) (ZMod r) :=
    fun j i => PadicInt.toZMod (L (b i) ((j : ℕ) + 1)) with hB_def
  have hexp : ∀ (x : JLs r A) (n : Fin ((r - 1) / 2) → ℤ) (z : JLs r A), FixedL r A z →
      x = ∑ i, n i • b i + (r : ℤ) • z →
      ∀ j : Fin ((r - 1) / 2),
        PadicInt.toZMod (L x ((j : ℕ) + 1)) = (B.mulVec fun i => (n i : ZMod r)) j := by
    intro x n z hz hx j
    have hSf : FixedL r A (∑ i, n i • b i) := FixedL.sum _ _ fun i _ => (hbf i).zsmul _
    have hr0 : ((r : ℤ) : ZMod r) = 0 := by simp
    rw [hx, hadd _ _ hSf (hz.zsmul _), hadd.sum _ _ (fun i _ => (hbf i).zsmul _),
      hadd.zsmul _ hz, map_add, map_sum, map_mul, map_intCast, hr0, zero_mul, add_zero]
    simp only [Matrix.mulVec, dotProduct, hB_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hadd.zsmul _ (hbf i), map_mul, map_intCast, mul_comm]
  have hBsurj : Function.Surjective B.mulVec := by
    intro t
    obtain ⟨Q, hQf, hQ⟩ := hsurj
      (fun m => if h : m - 1 < (r - 1) / 2 then (((t ⟨m - 1, h⟩).val : ℕ) : ℤ_[r]) else 0)
    obtain ⟨n, z, hz, hQe⟩ := hb Q hQf
    refine ⟨fun i => (n i : ZMod r), ?_⟩
    ext j
    have hj : (j : ℕ) + 1 - 1 < (r - 1) / 2 := by have := j.isLt; omega
    have hjm : (j : ℕ) + 1 ∈ Icc 1 ((r - 1) / 2) := by
      rw [Finset.mem_Icc]; have := j.isLt; omega
    rw [← hexp Q n z hz hQe j, hQ _ hjm, dif_pos hj, map_natCast, ZMod.natCast_zmod_val]
    exact congrArg t (Fin.ext (Nat.add_sub_cancel _ _))
  have hBinj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 (Matrix.mulVec_surjective_iff_isUnit.1 hBsurj)
  obtain ⟨n, z, hz, hde⟩ := hb d hd
  have hn0 : (fun i => (n i : ZMod r)) = 0 := by
    apply hBinj
    rw [Matrix.mulVec_zero]
    ext j
    have hjm : (j : ℕ) + 1 ∈ Icc 1 ((r - 1) / 2) := by
      rw [Finset.mem_Icc]; have := j.isLt; omega
    rw [← hexp d n z hz hde j]
    exact (padic_dvd_iff_toZMod _).1 (h0 _ hjm)
  have hdiv : ∀ i, ∃ k : ℤ, n i = (r : ℤ) * k := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (n i) r).1 (congrFun hn0 i)
  choose k hk using hdiv
  refine ⟨∑ i, k i • b i + z, (FixedL.sum _ _ fun i _ => (hbf i).zsmul _).add hz, ?_⟩
  rw [hde, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hk i, mul_smul]

/-- **Injectivity from the count.** -/
theorem logInj_of_gen (A : ℤ) {L : JLs r A → ℕ → ℤ_[r]} (hadd : LogAdd r A L)
    (hsurj : LogSurj r A L) (hgen : FixedGen r A) : LogInj r A L := by
  intro x y hx hy hxy
  have hr0 : (r : ℤ_[r]) ≠ 0 := LogUnique.natCast_ne_zero
  have key : ∀ n : ℕ, ∀ d : JLs r A, FixedL r A d →
      (∀ m ∈ Icc 1 ((r - 1) / 2), L d m = 0) → ∃ z : JLs r A, d = ((r : ℤ) ^ n) • z := by
    intro n
    induction n with
    | zero => intro d _ _; exact ⟨d, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro d hd h0
      obtain ⟨z, hz, rfl⟩ := fixed_dvd_of_gen r A hadd hsurj hgen d hd
        (fun m hm => by rw [h0 m hm]; exact dvd_zero _)
      have hz0 : ∀ m ∈ Icc 1 ((r - 1) / 2), L z m = 0 := fun m hm => by
        have := h0 m hm
        rw [hadd.zsmul _ hz] at this
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by exact_mod_cast h) hr0
        · exact h
      obtain ⟨z', rfl⟩ := ih z hz hz0
      exact ⟨z', by rw [pow_succ', mul_smul]⟩
  have hd : x - y = 0 := compl_eq_zero_of_forall_pow r _ fun n =>
    key n _ (hx.sub hy) fun m hm => by rw [hadd.sub hx hy, hxy m hm, sub_self]
  exact sub_eq_zero.1 hd

/-- **Assembly of the logarithm of the standard object (statement LOG-r).** From an additive map
`L₀` on `J(ℚ_r)` with the tie and the values at points (LOG-t), a function `L` on the standard
local module that is additive on the fixed part and restricts to `L₀` on the image of `J(ℚ_r)`
(LOG-x), and the count (`FixedGen`, LOG-s): `L` has the five properties of a logarithm. -/
theorem isLog_of_pieces (h7 : 7 ≤ r) (A : ℤ) (hA : legendreSym r A = -1)
    [IsSmooth ℚ_[r] r (A : ℚ_[r])] [IsSmooth (Kl r) r (A : Kl r)]
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r]))
    (htie₀ : ∀ x₀ y₀ x y : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → y ^ 2 = x ^ r + (A : ℤ_[r]) →
      IsUnit y₀ → (r : ℤ_[r]) ∣ x - x₀ → (r : ℤ_[r]) ∣ y - y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2), ∃ c : ℤ_[r],
        L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x : ℚ_[r]) (y : ℚ_[r])
            - ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m * y₀
          = (x - x₀) * (x₀ ^ (m - 1) + (x - x₀) * c))
    (hpts₀ : ∀ x₀ y₀ : ℤ_[r], y₀ ^ 2 = x₀ ^ r + (A : ℤ_[r]) → IsUnit y₀ →
      ∀ m ∈ Icc 1 ((r - 1) / 2),
        (r : ℤ_[r]) ∣ L₀ (ofPoint (ℓ := r) (A := (A : ℚ_[r])) (x₀ : ℚ_[r]) (y₀ : ℚ_[r])) m
          * ((m : ℤ_[r]) * y₀) - x₀ ^ m)
    (L : JLs r A → ℕ → ℤ_[r]) (hadd : LogAdd r A L)
    (hL : ∀ D : J ℚ_[r] r (A : ℚ_[r]), L (Compl.of r _ (bcQ r A D)) = L₀ D)
    (hgen : FixedGen r A) : IsLog r A L := by
  have hpts := logPts_of r A L₀ hpts₀ L hL
  have hsurj := logSurj_of_pts r h7 A hA hadd hpts
  exact ⟨hadd, hsurj, logInj_of_gen r A hadd hsurj hgen, logTieStd_of r A L₀ htie₀ L hL, hpts⟩

/-! ## 4. Extending a homomorphism on `J(ℚ_r)` to the fixed part of the completion -/

/-- `(A / r) = -1` gives `r ∤ A`. -/
theorem not_dvd_of_legendre {A : ℤ} (hA : legendreSym r A = -1) : ¬(r : ℤ) ∣ A := by
  intro hdiv
  have h0 : legendreSym r A = 0 :=
    (legendreSym.eq_zero_iff r A).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd A r).2 hdiv)
  rw [hA] at h0
  exact absurd h0 (by norm_num)

/-- The image of `J(ℚ_r)` in the standard local module is fixed by the Galois group. -/
theorem fixedL_bcQ (A : ℤ) (D : J ℚ_[r] r (A : ℚ_[r])) :
    FixedL r A (Compl.of r _ (bcQ r A D)) := fun σ => by
  have hf : ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r).comp (algebraMap ℚ_[r] (Kl r))
      = algebraMap ℚ_[r] (Kl r) := RingHom.ext fun z => (autL r σ).commutes z
  show Compl.map r (gL r A σ) (Compl.of r _ (bcQ r A D)) = _
  rw [Compl.map_of_apply]
  congr 1
  unfold bcQ
  rw [JmapInt_eq]
  show JmapInt r A ((autL r σ : Kl r →ₐ[ℚ_[r]] Kl r) : Kl r →+* Kl r) _ = _
  rw [JmapInt_eq, JmapEq_comp]
  exact DFunLike.congr_fun (JmapEq_congr hf _ _ _ _) D

/-- **Assembly of the extension (statement LOG-x).** If the image of `J(ℚ_r)` is dense in the
fixed part of the standard local module (`hQ1`, statement LOG-q1) and the map is strict for the
`r`-adic filtrations up to a multiple prime to `r` (`hQ2`, statement LOG-q2), then every additive
map `L₀ : J(ℚ_r) → ℤ_r ^ ℕ` extends to a function on the standard local module that is additive
on the fixed part: `L(x)` is the limit of `L₀(D_n)` along any `D_n` with `x - D_n ∈ r ^ n`. -/
theorem exists_ext_of_dense (A : ℤ)
    (hQ1 : ∀ x : JLs r A, FixedL r A x → ∀ n : ℕ, ∃ (D : J ℚ_[r] r (A : ℚ_[r])) (z : JLs r A),
      FixedL r A z ∧ x = Compl.of r _ (bcQ r A D) + ((r : ℤ) ^ n) • z)
    (hQ2 : ∀ (D : J ℚ_[r] r (A : ℚ_[r])) (n : ℕ) (z : JLs r A),
      Compl.of r _ (bcQ r A D) = ((r : ℤ) ^ n) • z →
      ∃ (D' : J ℚ_[r] r (A : ℚ_[r])) (u : ℤ), ¬(r : ℤ) ∣ u ∧ u • D = ((r : ℤ) ^ n) • D')
    (L₀ : J ℚ_[r] r (A : ℚ_[r]) →+ (ℕ → ℤ_[r])) :
    ∃ L : JLs r A → ℕ → ℤ_[r], LogAdd r A L ∧
      ∀ D : J ℚ_[r] r (A : ℚ_[r]), L (Compl.of r _ (bcQ r A D)) = L₀ D := by
  classical
  set β : J ℚ_[r] r (A : ℚ_[r]) →+ JLs r A := (Compl.of r _).comp (bcQ r A) with hβ
  have hQ1' : ∀ x : JLs r A, FixedL r A x → ∀ n : ℕ, ∃ (D : J ℚ_[r] r (A : ℚ_[r]))
      (z : JLs r A), FixedL r A z ∧ x = β D + ((r : ℤ) ^ n) • z := hQ1
  have cont : ∀ (D : J ℚ_[r] r (A : ℚ_[r])) (n : ℕ) (z : JLs r A), β D = ((r : ℤ) ^ n) • z →
      ∀ m, (r : ℤ_[r]) ^ n ∣ L₀ D m := by
    intro D n z h m
    obtain ⟨D', u, hu, hD⟩ := hQ2 D n z h
    obtain ⟨v, hv⟩ := (LogUnique.isUnit_intCast hu).exists_left_inv
    have h1 : (u : ℤ_[r]) * L₀ D m = (r : ℤ_[r]) ^ n * L₀ D' m := by
      have := congrFun (congrArg L₀ hD) m
      rw [map_zsmul, map_zsmul, Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul] at this
      exact_mod_cast this
    exact ⟨v * L₀ D' m, by linear_combination v * h1 - L₀ D m * hv⟩
  have DL : ∀ (n : ℕ) (D₀ D₁ : J ℚ_[r] r (A : ℚ_[r])) (z₀ z₁ : JLs r A),
      β D₀ + ((r : ℤ) ^ n) • z₀ = β D₁ + ((r : ℤ) ^ n) • z₁ →
      ∀ m, (r : ℤ_[r]) ^ n ∣ L₀ D₁ m - L₀ D₀ m := by
    intro n D₀ D₁ z₀ z₁ h m
    have h' : β (D₁ - D₀) = ((r : ℤ) ^ n) • (z₀ - z₁) := by
      rw [map_sub, smul_sub, sub_eq_sub_iff_add_eq_add]
      exact h.symm.trans (add_comm _ _)
    have := cont _ n _ h' m
    rwa [map_sub, Pi.sub_apply] at this
  have huniq : ∀ x, FixedL r A x → ∀ (m : ℕ) (a a' : ℤ_[r]),
      (∀ (n : ℕ) (D : J ℚ_[r] r (A : ℚ_[r])) (z : JLs r A), x = β D + ((r : ℤ) ^ n) • z →
        (r : ℤ_[r]) ^ n ∣ a - L₀ D m) →
      (∀ (n : ℕ) (D : J ℚ_[r] r (A : ℚ_[r])) (z : JLs r A), x = β D + ((r : ℤ) ^ n) • z →
        (r : ℤ_[r]) ^ n ∣ a' - L₀ D m) → a = a' := by
    intro x hx m a a' h h'
    refine sub_eq_zero.1 (LogUnique.eq_zero_of_forall_dvd _ fun n => ?_)
    obtain ⟨D, z, -, hxe⟩ := hQ1' x hx n
    have := dvd_sub (h n D z hxe) (h' n D z hxe)
    rwa [sub_sub_sub_cancel_right] at this
  have hex : ∀ x, FixedL r A x → ∀ m : ℕ, ∃ a : ℤ_[r],
      ∀ (n : ℕ) (D : J ℚ_[r] r (A : ℚ_[r])) (z : JLs r A), x = β D + ((r : ℤ) ^ n) • z →
        (r : ℤ_[r]) ^ n ∣ a - L₀ D m := by
    intro x hx m
    choose D z hz hxe using hQ1' x hx
    obtain ⟨a, ha⟩ := InvPow.padic_lim (fun n => L₀ (D n) m) (fun n => by
      refine DL n (D n) (D (n + 1)) (z n) ((r : ℤ) • z (n + 1)) ?_ m
      rw [← hxe n, ← mul_smul, ← pow_succ]
      exact hxe (n + 1))
    refine ⟨a, fun n D' z' h => ?_⟩
    have h1 := DL n (D n) D' (z n) z' ((hxe n).symm.trans h) m
    have h2 := ha n
    have e : a - L₀ D' m = -(L₀ (D n) m - a) - (L₀ D' m - L₀ (D n) m) := by ring
    rw [e]
    exact dvd_sub ((dvd_neg).2 h2) h1
  let L : JLs r A → ℕ → ℤ_[r] := fun x m =>
    if hx : FixedL r A x then (hex x hx m).choose else 0
  have hLlim : ∀ x (hx : FixedL r A x) (m : ℕ) (n : ℕ) (D : J ℚ_[r] r (A : ℚ_[r]))
      (z : JLs r A), x = β D + ((r : ℤ) ^ n) • z → (r : ℤ_[r]) ^ n ∣ L x m - L₀ D m := by
    intro x hx m
    show ∀ (n : ℕ) (D : J ℚ_[r] r (A : ℚ_[r])) (z : JLs r A), x = β D + ((r : ℤ) ^ n) • z →
      (r : ℤ_[r]) ^ n ∣ (if hx : FixedL r A x then (hex x hx m).choose else 0) - L₀ D m
    rw [dif_pos hx]
    exact (hex x hx m).choose_spec
  refine ⟨L, ?_, ?_⟩
  · intro x y hx hy m
    refine huniq (x + y) (hx.add hy) m _ _ (hLlim _ (hx.add hy) m) ?_
    intro n D z h
    obtain ⟨D₁, z₁, -, h₁⟩ := hQ1' x hx n
    obtain ⟨D₂, z₂, -, h₂⟩ := hQ1' y hy n
    have e : β (D₁ + D₂) + ((r : ℤ) ^ n) • (z₁ + z₂) = β D + ((r : ℤ) ^ n) • z := by
      rw [← h, map_add, smul_add, add_add_add_comm, ← h₁, ← h₂]
    have h3 := DL n (D₁ + D₂) D (z₁ + z₂) z e m
    have h4 := hLlim x hx m n D₁ z₁ h₁
    have h5 := hLlim y hy m n D₂ z₂ h₂
    rw [map_add, Pi.add_apply] at h3
    have e' : L x m + L y m - L₀ D m
        = (L x m - L₀ D₁ m) + (L y m - L₀ D₂ m) - (L₀ D m - (L₀ D₁ m + L₀ D₂ m)) := by ring
    rw [e']
    exact dvd_sub (dvd_add h4 h5) h3
  · intro D
    funext m
    have hf : FixedL r A (β D) := fixedL_bcQ r A D
    refine huniq (β D) hf m _ _ (hLlim _ hf m) ?_
    intro n D' z h
    exact DL n D' D z 0 (by rw [smul_zero, add_zero]; exact h.symm) m

end Completion

end GenFermat.Bridge
