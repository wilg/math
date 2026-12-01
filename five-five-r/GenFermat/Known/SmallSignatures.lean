/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Signed
import Mathlib.Tactic

/-!
# Published theorems on individual signatures of `x ^ p + y ^ q = z ^ r`

Four sources, each read in its own text (Poonen 1998 by the first audit only;

* Siksek–Stoll, signature `(3, 4, 5)`: `GenFermat.Known.SiksekStoll345`.
* Poonen–Schaefer–Stoll, signature `(2, 3, 7)`: `GenFermat.Known.PSS237`.
* Poonen 1998, `x ^ n + y ^ n = z ^ m`: `GenFermat.Known.PoonenN5M3` (the case with all exponents at least 3) and the
  two `z ^ 2` cases `GenFermat.Known.PoonenN5M2`, `GenFermat.Known.PoonenN9M2`.
* Dahmen–Siksek, unconditional parts only: `GenFermat.Known.DahmenSiksek557`,
  `GenFermat.Known.DahmenSiksek5519`, `GenFermat.Known.DahmenSiksek775`.

Poonen–Schaefer–Stoll define *primitive* as `gcd(x, y, z) = 1`; so does Poonen 1998 according to
the first audit (the fresh-context review could not obtain that paper). Siksek–Stoll and
Dahmen–Siksek say only that `x, y, z` are coprime. For a solution of any equation in this file
the readings agree, because a prime dividing two of `x, y, z` divides the third. We use
`GenFermat.Known.GcdOne`, the weaker hypothesis, so each statement is at least as strong as either
reading.

Each `Known` statement is a `def ... : Prop`, never an axiom. Corollaries take it as a hypothesis.
Exponent `4` cannot absorb a sign; every placement below is derived explicitly.
-/

@[expose] public section

namespace GenFermat

namespace Known

/-- `gcd(x, y, z) = 1`, the meaning of "primitive" in all four sources. -/
def GcdOne (x y z : ℤ) : Prop := Int.gcd (Int.gcd x y : ℤ) z = 1

theorem GcdOne.of_isCoprime {x y : ℤ} (z : ℤ) (h : IsCoprime x y) : GcdOne x y z := by
  have : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp h
  simp [GcdOne, this]

/-- **Siksek–Stoll**, Bull. London Math. Soc. 44 (2012) 151–166, Theorem 1.1 (arXiv:1103.1979,
page 2). "The only primitive integer solutions to the equation `x^3 + y^4 + z^5 = 0` are the
trivial solutions `(0, ±1, -1)`, `(-1, 0, 1)`, `(1, 0, -1)`, `(-1, ±1, 0)`."

Audit record. Ring: `ℤ`. Primitive: "`x, y, z` are coprime" (page 2, Introduction), read as
`gcd(x, y, z) = 1`; for this equation that is equivalent to pairwise coprime. The paper calls a
solution non-trivial if `xyz ≠ 0`; the theorem lists the trivial ones, all of which have a zero
entry, so there is no primitive solution with `xyz ≠ 0`. Exceptional exponents: none (one
signature). Unconditional; the proof uses Edwards' parametrization, partial descent, and MAGMA
computations. Errata: none found by a web search (not exhaustive). Read: arXiv v1
(10 Mar 2011, the only arXiv version) and the authors' revised version of 4 July 2011 (M. Stoll's
publication page, `345-revised.pdf`); Theorem 1.1 and the definitions are identical in both. The
printed journal text was not read. -/
def SiksekStoll345 : Prop :=
  ∀ x y z : ℤ, x ^ 3 + y ^ 4 + z ^ 5 = 0 → GcdOne x y z →
    (x, y, z) ∈ [(0, 1, -1), (0, -1, -1), (-1, 0, 1), (1, 0, -1), (-1, 1, 0), (-1, -1, 0)]

/-- Every listed triple of `SiksekStoll345` is a primitive solution (so the list is exact). -/
theorem siksekStoll345_listed :
    ∀ t ∈ [((0 : ℤ), (1 : ℤ), (-1 : ℤ)), (0, -1, -1), (-1, 0, 1), (1, 0, -1), (-1, 1, 0),
      (-1, -1, 0)], t.1 ^ 3 + t.2.1 ^ 4 + t.2.2 ^ 5 = 0 ∧ GcdOne t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [GcdOne]

/-- Signature `(3, 4; 5)`: `A ^ 3 + B ^ 4 = C ^ 5`, via `(x, y, z) = (A, B, -C)`. -/
theorem SiksekStoll345.not_isPrimitiveSolution_345 (h : SiksekStoll345) (A B C : ℕ) :
    ¬IsPrimitiveSolution 3 4 5 A B C := by
  intro hs
  have heq : (A : ℤ) ^ 3 + (B : ℤ) ^ 4 = (C : ℤ) ^ 5 := by exact_mod_cast hs.eq
  have hn : (-(C : ℤ)) ^ 5 = -(C : ℤ) ^ 5 := by ring
  have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
  have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
  have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
  have hm := h A B (-(C : ℤ)) (by rw [hn]; linarith)
    (GcdOne.of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hs.coprime_AB))
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  omega

/-- Signature `(3, 5; 4)`: `A ^ 3 + B ^ 5 = C ^ 4`, via `(x, y, z) = (-A, C, -B)`:
`(-A) ^ 3 + C ^ 4 + (-B) ^ 5 = -(A ^ 3 + B ^ 5) + C ^ 4 = 0`. The fourth power keeps `C`
positive; the signs go into the odd exponents. -/
theorem SiksekStoll345.not_isPrimitiveSolution_354 (h : SiksekStoll345) (A B C : ℕ) :
    ¬IsPrimitiveSolution 3 5 4 A B C := by
  intro hs
  have heq : (A : ℤ) ^ 3 + (B : ℤ) ^ 5 = (C : ℤ) ^ 4 := by exact_mod_cast hs.eq
  have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
  have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
  have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
  have hm := h (-(A : ℤ)) C (-(B : ℤ)) (by
      have e1 : (-(A : ℤ)) ^ 3 = -(A : ℤ) ^ 3 := by ring
      have e2 : (-(B : ℤ)) ^ 5 = -(B : ℤ) ^ 5 := by ring
      rw [e1, e2]; linarith)
    (GcdOne.of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hs.coprime_AC).neg_left)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  omega

/-- Signature `(4, 5; 3)`: `A ^ 4 + B ^ 5 = C ^ 3`, via `(x, y, z) = (-C, A, B)`. -/
theorem SiksekStoll345.not_isPrimitiveSolution_453 (h : SiksekStoll345) (A B C : ℕ) :
    ¬IsPrimitiveSolution 4 5 3 A B C := by
  intro hs
  have heq : (A : ℤ) ^ 4 + (B : ℤ) ^ 5 = (C : ℤ) ^ 3 := by exact_mod_cast hs.eq
  have hn : (-(C : ℤ)) ^ 3 = -(C : ℤ) ^ 3 := by ring
  have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
  have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
  have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
  have hm := h (-(C : ℤ)) A B (by rw [hn]; linarith)
    (GcdOne.of_isCoprime _ (by
      have := Nat.isCoprime_iff_coprime.mpr hs.coprime_AC
      exact this.symm.neg_left))
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  omega

/-- **Poonen–Schaefer–Stoll**, Duke Math. J. 137 (2007) 103–158, Theorem 1.1 (arXiv:math/0508174,
page 1). "The primitive integer solutions to `x^2 + y^3 = z^7` are the 16 triples
`(±1, -1, 0)`, `(±1, 0, 1)`, `±(0, 1, 1)`, `(±3, -2, 1)`, `(±71, -17, 2)`,
`(±2213459, 1414, 65)`, `(±15312283, 9262, 113)`, `(±21063928, -76271, 17)`."

Audit record. Ring: `ℤ`. Primitive: `gcd(x, y, z) = 1` (section 1.1: "primitive if
gcd(x, y, z) = 1"). The paper uses "trivial" only informally here; the list includes the entries
with a zero. `±(0, 1, 1)` is read as `(0, 1, 1)` and `(0, -1, -1)`; both satisfy the equation
(`0 + (-1) ^ 3 = (-1) ^ 7`), and the count 16 forces this reading. Unconditional (proof uses
modularity and level lowering as published results, plus computation). Errata: B. Poonen's
errata list (`math.mit.edu/~poonen/papers/errata.pdf`, read 2026-11-29) has one entry: in the
printed proof of Lemma 4.6 the twist is by `-1/3`, not `1/3`. It does not affect Theorem 1.1.
Read: arXiv v1 (10 Aug 2005) and the author's copy dated July 16, 2006, which states that the
article appeared in Duke Math. J. 137 (2007), no. 1, 103–158; Theorem 1.1 is identical in both.
The Duke print itself was not read.
Only the direction "every primitive solution is in the list" is stated; the converse is
`pss237_listed`. -/
def PSS237 : Prop :=
  ∀ x y z : ℤ, x ^ 2 + y ^ 3 = z ^ 7 → GcdOne x y z →
    (x, y, z) ∈ [(1, -1, 0), (-1, -1, 0), (1, 0, 1), (-1, 0, 1), (0, 1, 1), (0, -1, -1),
      (3, -2, 1), (-3, -2, 1), (71, -17, 2), (-71, -17, 2), (2213459, 1414, 65),
      (-2213459, 1414, 65), (15312283, 9262, 113), (-15312283, 9262, 113),
      (21063928, -76271, 17), (-21063928, -76271, 17)]

/-- Every listed triple of `PSS237` is a primitive solution (so the list is exact). -/
theorem pss237_listed :
    ∀ t ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, -1, 0), (1, 0, 1), (-1, 0, 1), (0, 1, 1),
      (0, -1, -1), (3, -2, 1), (-3, -2, 1), (71, -17, 2), (-71, -17, 2), (2213459, 1414, 65),
      (-2213459, 1414, 65), (15312283, 9262, 113), (-15312283, 9262, 113),
      (21063928, -76271, 17), (-21063928, -76271, 17)],
      t.1 ^ 2 + t.2.1 ^ 3 = t.2.2 ^ 7 ∧ GcdOne t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> norm_num [GcdOne]

private theorem sq_ne_of_between {b n k : ℤ} (hb : 0 < b) (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) :
    b ^ 2 ≠ n := by
  intro h
  rcases le_or_gt b k with hk | hk
  · nlinarith
  · nlinarith

/-- If `x = b ^ 2` with `b > 0` and `y, z ≠ 0`, `PSS237` leaves nothing: the only listed triples
with `x` a positive square are `(1, -1, 0)` and `(1, 0, 1)`, each with a zero entry. -/
theorem PSS237.no_square (h : PSS237) {b y z : ℤ} (hb : 0 < b) (hy : y ≠ 0) (hz : z ≠ 0)
    (heq : (b ^ 2) ^ 2 + y ^ 3 = z ^ 7) (hg : GcdOne (b ^ 2) y z) : False := by
  have hm := h (b ^ 2) y z heq hg
  have h3 : b ^ 2 ≠ 3 := sq_ne_of_between (k := 1) hb (by norm_num) (by norm_num)
  have h71 : b ^ 2 ≠ 71 := sq_ne_of_between (k := 8) hb (by norm_num) (by norm_num)
  have h1 : b ^ 2 ≠ 2213459 := sq_ne_of_between (k := 1487) hb (by norm_num) (by norm_num)
  have h2 : b ^ 2 ≠ 15312283 := sq_ne_of_between (k := 3913) hb (by norm_num) (by norm_num)
  have h4 : b ^ 2 ≠ 21063928 := sq_ne_of_between (k := 4589) hb (by norm_num) (by norm_num)
  have hpos : 0 < b ^ 2 := by positivity
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  omega

/-- Signature `(3, 4; 7)`: `A ^ 3 + B ^ 4 = C ^ 7`, via `(x, y, z) = (B ^ 2, A, C)`. -/
theorem PSS237.not_isPrimitiveSolution_347 (h : PSS237) (A B C : ℕ) :
    ¬IsPrimitiveSolution 3 4 7 A B C := by
  intro hs
  have heq : (A : ℤ) ^ 3 + (B : ℤ) ^ 4 = (C : ℤ) ^ 7 := by exact_mod_cast hs.eq
  have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
  have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
  have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
  refine h.no_square hB hA.ne' hC.ne' (by linarith [show ((B : ℤ) ^ 2) ^ 2 = (B : ℤ) ^ 4 by ring])
    (GcdOne.of_isCoprime _ ?_)
  exact (Nat.isCoprime_iff_coprime.mpr hs.coprime_AB).symm.pow_left

/-- Signature `(3, 7; 4)`: `A ^ 3 + B ^ 7 = C ^ 4`, via `(x, y, z) = (C ^ 2, -A, B)`. -/
theorem PSS237.not_isPrimitiveSolution_374 (h : PSS237) (A B C : ℕ) :
    ¬IsPrimitiveSolution 3 7 4 A B C := by
  intro hs
  have heq : (A : ℤ) ^ 3 + (B : ℤ) ^ 7 = (C : ℤ) ^ 4 := by exact_mod_cast hs.eq
  have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
  have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
  have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
  refine h.no_square hC (neg_ne_zero.mpr hA.ne') hB.ne'
    (by
      have e1 : ((C : ℤ) ^ 2) ^ 2 = (C : ℤ) ^ 4 := by ring
      have e2 : (-(A : ℤ)) ^ 3 = -(A : ℤ) ^ 3 := by ring
      rw [e1, e2]; linarith)
    (GcdOne.of_isCoprime _ ?_)
  exact (Nat.isCoprime_iff_coprime.mpr hs.coprime_AC.symm).pow_left.neg_right

/-- Signature `(4, 7; 3)`: `A ^ 4 + B ^ 7 = C ^ 3`, via `(x, y, z) = (A ^ 2, -C, -B)`. -/
theorem PSS237.not_isPrimitiveSolution_473 (h : PSS237) (A B C : ℕ) :
    ¬IsPrimitiveSolution 4 7 3 A B C := by
  intro hs
  have heq : (A : ℤ) ^ 4 + (B : ℤ) ^ 7 = (C : ℤ) ^ 3 := by exact_mod_cast hs.eq
  have hA : (0 : ℤ) < A := by exact_mod_cast hs.A_pos
  have hB : (0 : ℤ) < B := by exact_mod_cast hs.B_pos
  have hC : (0 : ℤ) < C := by exact_mod_cast hs.C_pos
  refine h.no_square hA (neg_ne_zero.mpr hC.ne') (neg_ne_zero.mpr hB.ne')
    (by
      have e1 : ((A : ℤ) ^ 2) ^ 2 = (A : ℤ) ^ 4 := by ring
      have e2 : (-(C : ℤ)) ^ 3 = -(C : ℤ) ^ 3 := by ring
      have e3 : (-(B : ℤ)) ^ 7 = -(B : ℤ) ^ 7 := by ring
      rw [e1, e2, e3]; linarith)
    (GcdOne.of_isCoprime _ ?_)
  exact (Nat.isCoprime_iff_coprime.mpr hs.coprime_AC).pow_left.neg_right

/-- **Source not read by the reviewer; do not build on this statement until it is.** The
fresh-context review could not obtain Poonen's paper (both hosts that carry it refuse automated
clients); only secondary witnesses were confirmed: Darmon–Merel 1997 (introduction), the zbMATH
review Zbl 0930.11017, Dahmen–Siksek 2014 (introduction).

**Poonen**, Acta Arith. 86 (1998) 193–205, Section 4 (the case `n = 5`, `m = 3`; the paper's
Theorem 2 is the whole family `n ≥ 3`, conditional on the Shimura–Taniyama conjecture for the
cases settled by Darmon–Merel). Statement: `x ^ 5 + y ^ 5 = z ^ 3` has no nontrivial primitive
solution.

Audit record. Ring: `ℤ`. Primitive: `gcd(x, y, z) = 1` (page 193). Trivial: "`xyz` is in
`{-1, 0, 1}`" (page 193), so nontrivial means `xyz ∉ {-1, 0, 1}`; the statement below says
`xyz ∈ {-1, 0, 1}`. Conditionality: the section 4 argument is a descent on a genus 3 curve and
Jacobian, and its text (read for the occurrences of "Shimura", "Taniyama", "assume") does not
invoke the Shimura–Taniyama conjecture; that hypothesis enters the introduction only for
Darmon–Merel's prime `n ≥ 7`. I did not check each step of the proof. (The conjecture is in
any case now the modularity theorem.) Errata: none found. Source: the journal PDF as digitised
at matwbn.icm.edu.pl.

NOT RE-READ. The fresh-context review could not obtain the paper (both hosts refuse automated
clients) and confirmed only secondary witnesses: Darmon–Merel 1997 (introduction), the zbMATH
review Zbl 0930.11017, Dahmen–Siksek 2014 (introduction). The conditionality check above
searched for "Shimura", "Taniyama", "assume" only; reliance on GRH or on an uncertified
computation in section 4 has not been examined. Do not build on this statement until pages 193
and 197–205 have been read by a second reader. For this equation `xyz = ±1` is impossible, so
the conclusion is equivalent to `xyz = 0` whatever the paper's definition of trivial. -/
def PoonenN5M3 : Prop :=
  ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ 3 → GcdOne x y z →
    x * y * z = -1 ∨ x * y * z = 0 ∨ x * y * z = 1

/-- **Source not read by the reviewer; do not build on this statement until it is** (Poonen 1998
could not be obtained; see `PoonenN5M3`). Poonen, section 2 (page 194): `x ^ 9 + y ^ 9 = z ^ 2`,
same conventions as `PoonenN5M3`. Outside the range of all exponents at least 3 (exponent `2`); recorded for
completeness. Not re-read by the review; nothing depends on it. -/
def PoonenN9M2 : Prop :=
  ∀ x y z : ℤ, x ^ 9 + y ^ 9 = z ^ 2 → GcdOne x y z →
    x * y * z = -1 ∨ x * y * z = 0 ∨ x * y * z = 1

/-- **Source not read by the reviewer; do not build on this statement until it is** (Poonen 1998
could not be obtained; see `PoonenN5M3`). Poonen, section 3 (page 195): `x ^ 5 + y ^ 5 = z ^ 2`,
same conventions as `PoonenN5M3`. Outside the range of all exponents at least 3 (exponent `2`); recorded for
completeness. Not re-read by the review; nothing depends on it. -/
def PoonenN5M2 : Prop :=
  ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ 2 → GcdOne x y z →
    x * y * z = -1 ∨ x * y * z = 0 ∨ x * y * z = 1

/-- A nonzero `x * y * z` in `{-1, 0, 1}` forces `x, y, z ∈ {1, -1}`. -/
private theorem units_of_mul {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x * y * z = -1 ∨ x * y * z = 0 ∨ x * y * z = 1) :
    (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) ∧ (z = 1 ∨ z = -1) := by
  have h0 : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
  have h' : x * y * z = -1 ∨ x * y * z = 1 := by tauto
  have key : ∀ a b : ℤ, a * b = -1 ∨ a * b = 1 → a = 1 ∨ a = -1 := by
    intro a b hab
    apply Int.isUnit_iff.mp
    rcases hab with hab | hab
    · exact isUnit_iff_exists_inv.mpr ⟨-b, by linarith⟩
    · exact isUnit_iff_exists_inv.mpr ⟨b, hab⟩
  refine ⟨key x (y * z) ?_, key y (x * z) ?_, key z (x * y) ?_⟩ <;>
    (rcases h' with h' | h' <;> [left; right] <;> linarith [h'])

theorem PoonenN5M3.not_isPrimitiveIntSolution (h : PoonenN5M3) (x y z : ℤ) :
    ¬IsPrimitiveIntSolution 5 5 3 x y z := by
  intro hs
  have hm := h x y z hs.eq (GcdOne.of_isCoprime _ hs.coprime_xy)
  obtain ⟨hx, hy, hz⟩ := units_of_mul hs.x_ne_zero hs.y_ne_zero hs.z_ne_zero hm
  have heq := hs.eq
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    norm_num at heq

/-- Poonen gives, with all exponents at least 3, signatures `(5, 5; 3)`, `(5, 3; 5)` and `(3, 5; 5)`. -/
theorem PoonenN5M3.not_isPrimitiveSolution (h : PoonenN5M3) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 3 A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 3 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution 3 5 5 A B C := by
  have := not_isPrimitiveSolution_of_int (s := 5) (t := 3) h.not_isPrimitiveIntSolution
  exact ⟨this.1, (this.2 (by decide)).1, (this.2 (by decide)).2⟩

/-- **Dahmen–Siksek**, Acta Arith. 164 (2014) 65–100 (arXiv:1309.4030v2), Theorem 1, `l = 7`
(arXiv page 3): "the only solutions to the equation `x^5 + y^5 = z^l` in coprime integers are
`(±1, ∓1, 0)`, `(±1, 0, ±1)`, and `(0, ±1, ±1)`", with the signs matched "in the obvious way
within the formula": `(1, -1, 0)`, `(-1, 1, 0)`, `(1, 0, 1)`, `(-1, 0, -1)`, `(0, 1, 1)`,
`(0, -1, -1)`.

Audit record. Ring: `ℤ`. Coprime: read as `gcd(x, y, z) = 1`; equivalent to pairwise coprime
for this equation. Unconditional (the paper's GRH results are for other signatures and are not
stated here). Errata: none found (web search only). Journal reference from the publisher's page:
Acta Arith. 164 (2014), 65–100, doi 10.4064/aa164-1-5 (same abstract as arXiv v2); the journal
full text was not read. Theorems 1 to 3 are identical in arXiv v1 and v2. The sentence on matched
signs is on page 2 of v2 and is absent from v1. -/
def DahmenSiksek557 : Prop :=
  ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ 7 → GcdOne x y z →
    (x, y, z) ∈ [(1, -1, 0), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1), (0, -1, -1)]

/-- Dahmen–Siksek Theorem 1, `l = 19`: as `DahmenSiksek557` with `z ^ 19`. -/
def DahmenSiksek5519 : Prop :=
  ∀ x y z : ℤ, x ^ 5 + y ^ 5 = z ^ 19 → GcdOne x y z →
    (x, y, z) ∈ [(1, -1, 0), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1), (0, -1, -1)]

/-- Dahmen–Siksek Theorem 2 (arXiv page 3): the only solutions to `x^7 + y^7 = z^5` in coprime
integers are `(±1, ∓1, 0)`, `(±1, 0, ±1)`, `(0, ±1, ±1)`, same reading as `DahmenSiksek557`. -/
def DahmenSiksek775 : Prop :=
  ∀ x y z : ℤ, x ^ 7 + y ^ 7 = z ^ 5 → GcdOne x y z →
    (x, y, z) ∈ [(1, -1, 0), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1), (0, -1, -1)]

/-- The six listed triples are primitive solutions of each of the three equations. -/
theorem dahmenSiksek_listed :
    ∀ t ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1),
      (0, -1, -1)],
      (t.1 ^ 5 + t.2.1 ^ 5 = t.2.2 ^ 7 ∧ t.1 ^ 5 + t.2.1 ^ 5 = t.2.2 ^ 19 ∧
        t.1 ^ 7 + t.2.1 ^ 7 = t.2.2 ^ 5) ∧ GcdOne t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [GcdOne]

private theorem six_not_pos {x y z : ℤ}
    (hm : (x, y, z) ∈ [((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, 1, 0), (1, 0, 1), (-1, 0, -1), (0, 1, 1),
      (0, -1, -1)]) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : False := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  omega

theorem DahmenSiksek557.not_isPrimitiveSolution (h : DahmenSiksek557) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 7 A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 7 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution 7 5 5 A B C := by
  have := not_isPrimitiveSolution_of_int (s := 5) (t := 7) (fun x y z hs =>
    six_not_pos (h x y z hs.eq (GcdOne.of_isCoprime _ hs.coprime_xy)) hs.x_ne_zero hs.y_ne_zero
      hs.z_ne_zero)
  exact ⟨this.1, (this.2 (by decide)).1, (this.2 (by decide)).2⟩

theorem DahmenSiksek5519.not_isPrimitiveSolution (h : DahmenSiksek5519) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 19 A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 19 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution 19 5 5 A B C := by
  have := not_isPrimitiveSolution_of_int (s := 5) (t := 19) (fun x y z hs =>
    six_not_pos (h x y z hs.eq (GcdOne.of_isCoprime _ hs.coprime_xy)) hs.x_ne_zero hs.y_ne_zero
      hs.z_ne_zero)
  exact ⟨this.1, (this.2 (by decide)).1, (this.2 (by decide)).2⟩

theorem DahmenSiksek775.not_isPrimitiveSolution (h : DahmenSiksek775) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 7 7 5 A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 7 5 7 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution 5 7 7 A B C := by
  have := not_isPrimitiveSolution_of_int (s := 7) (t := 5) (fun x y z hs =>
    six_not_pos (h x y z hs.eq (GcdOne.of_isCoprime _ hs.coprime_xy)) hs.x_ne_zero hs.y_ne_zero
      hs.z_ne_zero)
  exact ⟨this.1, (this.2 (by decide)).1, (this.2 (by decide)).2⟩

/-! ### Checks (examples and near misses) -/

example : GcdOne 6 10 15 := by unfold GcdOne; decide
example : ¬GcdOne 0 0 0 := by unfold GcdOne; decide
example : ¬GcdOne 2 4 6 := by unfold GcdOne; decide

-- `GcdOne` cannot be dropped from any `def`: these satisfy the equation and are not primitive
example : (256 : ℤ) ^ 3 + 64 ^ 4 + (-32) ^ 5 = 0 ∧ ¬GcdOne 256 64 (-32) := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide
example : (8 : ℤ) ^ 2 + 4 ^ 3 = 2 ^ 7 ∧ ¬GcdOne 8 4 2 := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide
example : (2 : ℤ) ^ 5 + 2 ^ 5 = 4 ^ 3 ∧ ¬GcdOne 2 2 4 := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide
example : (2 : ℤ) ^ 5 + 2 ^ 5 = 8 ^ 2 ∧ ¬GcdOne 2 2 8 := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide
example : (2 : ℤ) ^ 9 + 2 ^ 9 = 32 ^ 2 ∧ ¬GcdOne 2 2 32 := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide
example : (16 : ℤ) ^ 5 + 16 ^ 5 = 8 ^ 7 ∧ ¬GcdOne 16 16 8 := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide
example : (32768 : ℤ) ^ 5 + 32768 ^ 5 = 16 ^ 19 ∧ ¬GcdOne 32768 32768 16 := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide
example : (4 : ℤ) ^ 7 + 4 ^ 7 = 8 ^ 5 ∧ ¬GcdOne 4 4 8 := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide

-- coprimality cannot be dropped from the corollaries
example : (256 : ℕ) ^ 3 + 64 ^ 4 = 32 ^ 5 := by norm_num
example : (65536 : ℕ) ^ 3 + 4096 ^ 4 = 128 ^ 7 := by norm_num
example : (31 : ℕ) ^ 5 + 961 ^ 3 = 62 ^ 5 := by norm_num

-- `PSS237.no_square` needs `y ≠ 0` and `z ≠ 0`: `(1, -1, 0)` and `(1, 0, 1)` have `x = 1 ^ 2`
example : ((1 : ℤ) ^ 2) ^ 2 + (-1) ^ 3 = 0 ^ 7 ∧ GcdOne (1 ^ 2) (-1) 0 := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide
example : ((1 : ℤ) ^ 2) ^ 2 + 0 ^ 3 = 1 ^ 7 ∧ GcdOne (1 ^ 2) 0 1 := by
  refine ⟨by norm_num, ?_⟩; unfold GcdOne; decide

-- `IsPrimitiveSolution` is inhabited for signatures the file does not exclude
example : IsPrimitiveSolution 5 2 4 2 7 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> norm_num
example : IsPrimitiveSolution 3 2 7 1414 2213459 65 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> norm_num

end Known

end GenFermat

end
