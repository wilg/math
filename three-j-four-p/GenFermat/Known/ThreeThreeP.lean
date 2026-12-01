/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.Signed
import Mathlib.Tactic

/-!
# Published theorems on `x ^ 3 + y ^ 3 = z ^ n` (signature `(3, 3; n)`)

Read it before relying on anything here.

Two statements are entered, each as a `def ... : Prop` (never an axiom):

* `GenFermat.Known.ChenSiksekThm2`: Chen–Siksek, Theorem 2: no solution for `3 ≤ n ≤ 10 ^ 9`
  (all such `n`, composite ones included). Text read from the author preprint, not the
  published version. See the docstring.
* `GenFermat.Known.FreitasThm3`: Freitas, Theorem 3 (published p. 296): no solution for a prime `p ≥ 17`, `p ≡ 2 (mod 3)`.

Not entered, because the theorem's own text was not read: Kraus (1998), Bruin (2000), Dahmen's
thesis (2008). Chen–Siksek Theorem 2 subsumes their ranges. Chen–Siksek Theorem 1 is not entered
either: the published text was not read, and as printed in the preprint it allows the divisor
`d = 2`, which its proof does not obviously cover.

By a sign change of a cube (`GenFermat.not_isPrimitiveSolution_of_int`), each theorem also excludes
the natural signatures `(3, n; 3)` and `(n, 3; 3)`.
-/

@[expose] public section

namespace GenFermat

namespace Known

/-- **Chen–Siksek, Theorem 2.** I. Chen and S. Siksek, *Perfect powers expressible as sums of two
cubes*, J. Algebra 322 (2009), no. 3, 638–656.

**Source not read by the reviewer; do not build on this statement until it is.** The published
Chen–Siksek text could not be opened (the publisher refuses automated access); the entry rests on
the authors' final preprint plus four concordant later quotations, against two discordant ones
judged to be slips. Kraus (1998),
on which the range of primes `17 ≤ n < 10 ^ 4` rests, was also not read.

The preprint says: "Equation (2) has no solutions for exponents
`3 ≤ n ≤ 10 ^ 9`", where equation (2) is `a ^ 3 + b ^ 3 = c ^ n`.

Audit record:
* Source actually read: the author preprint "Date: February 12, 2009" (thanks the referee), where
  this is Theorem 2, stated on page 3 (end of the Introduction) and proved in Section 12 on page 18 of the
  preprint's pagination. The published version was NOT read, so the published theorem number and
  page are NOT VERIFIED. The same range is reported for the published paper by
  Bennett–Bruni–Freitas, *Sums of two cubes as twisted perfect powers, revisited*, Theorem 1.1,
  and by the 2024 survey *Generalised Fermat equation: a survey of solved cases*, Table 1.1.
* Ring: the unknowns are integers (the paper: "one is interested in integer solutions a, b, c").
* Meaning: the paper calls a solution non-trivial if `abc ≠ 0` and primitive if `a, b, c` are
  coprime, and the abstract says "coprime, non-zero integers". Here "no solutions" is read as no
  non-trivial primitive solution (the paper's Conjecture and its proof, Section 12, are about
  those). We assume pairwise coprime, which is no weaker than `gcd(a, b, c) = 1` for this equation
  (a prime dividing two of `a ^ 3`, `b ^ 3`, `c ^ n` divides the third), so this is the paper's
  statement or a harmless restriction of it.
* Exponents: every integer `n` with `3 ≤ n ≤ 10 ^ 9`, composite included. The paper's proof
  (Section 12) reduces to primes `10 ^ 4 < n < 10 ^ 9`, because the cited results of Kraus
  (primes `17 ≤ n < 10 ^ 4`), Bruin (`n = 4, 5`), Dahmen (`n = 5, 7, 11, 13`) and the classical
  case `n = 3` (Euler) cover every other `n` in the range; this reduction is the paper's, not re-checked here.
* Conditional: modular approach (modularity, Ribet) plus computer checks (about 50 hours of
  pari/gp for primes `10 ^ 4 < n < 10 ^ 9`). No GRH.
  Kraus's 1998 result was stated assuming the Taniyama–Weil conjecture, now a theorem (Breuil,
  Conrad, Diamond, Taylor 2001). The exponents 7, 11, 13 rest on Dahmen's Ph.D. thesis (Utrecht
  2008, Section 3.3.2, p. 60), not on a journal article. Bruin's and Dahmen's texts were read by
  the reviewer; Kraus's was not.
* Errata: none found. The preprint's Theorem 1 is consistent with the published abstract: its
  residue classes give Dirichlet density exactly 28219/44928, the number in the published
  abstract (recomputed; without the class 589 mod 1296 it would be 338089/539136). Later papers
  quote Theorem 1 without 589, and Bennett–Bruni–Freitas without 17 mod 78 because that class
  lies in n = 2 mod 3; these are differences in the quotations. Two papers misquote the range of
  Theorem 2: Freitas (arXiv v1 and Comment. Math. Helv. p. 296) prints 10^7 and density 0.681,
  and Bennett–Chen–Dahmen–Yazdani (IJNT 2015, Table 3) prints 10^4. Dahmen–Siksek (2014),
  Bennett–Mihailescu–Siksek (2016), Bennett–Bruni–Freitas (2018) and the 2024 survey print 10^9. -/
def ChenSiksekThm2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 10 ^ 9 → ∀ x y z : ℤ, ¬IsPrimitiveIntSolution 3 3 n x y z

/-- **Freitas, Theorem 3.** N. Freitas, *On the Fermat-type equation `x ^ 3 + y ^ 3 = z ^ p`*,
Comment. Math. Helv. 91 (2016), no. 2, 295–304: "Let `p ≥ 17` be a prime satisfying
`(-3/p) = -1`, that is `p ≡ 2 mod 3`. Then equation (1.1) has no non-trivial primitive
solutions."

Audit record:
* Sources read: the published version, Comment. Math. Helv. 91 (2016), Theorem 3 on p. 296
  (read by the reviewer), and arXiv:1601.06361v1 (24 Jan 2016, the only arXiv version),
  Theorem 3 on p. 2. Identical wording.
* Ring: integers `(a, b, c)`. Non-trivial means `abc ≠ 0`, primitive means `gcd(a, b, c) = 1`.
  Pairwise coprime is used here; equivalent for this equation (see `ChenSiksekThm2`).
* Exponents: primes `p ≥ 17` with `p ≡ 2 (mod 3)`. Composite `n` are not in the theorem; they are
  handled below by `not_isPrimitiveIntSolution_of_dvd`.
* Conditional: modularity and level-lowering only; the proof builds on Kraus' Theorem 1 (that
  paper was not read: **source not read by the reviewer** for that dependency). -/
def FreitasThm3 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p → p % 3 = 2 → ∀ x y z : ℤ, ¬IsPrimitiveIntSolution 3 3 p x y z

end Known

/-- A primitive solution of `x ^ 3 + y ^ 3 = z ^ (d * k)` gives one of
`x ^ 3 + y ^ 3 = (z ^ k) ^ d`. -/
theorem IsPrimitiveIntSolution.of_mul {d k : ℕ} {x y z : ℤ}
    (h : IsPrimitiveIntSolution 3 3 (d * k) x y z) :
    IsPrimitiveIntSolution 3 3 d x y (z ^ k) :=
  ⟨h.x_ne_zero, h.y_ne_zero, pow_ne_zero _ h.z_ne_zero, by rw [← pow_mul, mul_comm k d]; exact h.eq,
    h.coprime_xy, h.coprime_xz.pow_right, h.coprime_yz.pow_right⟩

/-- Natural-number consequences of excluding every integer solution of signature `(3, 3; n)`:
the signatures `(3, 3; n)`, `(3, n; 3)` and `(n, 3; 3)` have no primitive solution. -/
theorem noSolutions_of_int {n : ℕ} (h : ∀ x y z : ℤ, ¬IsPrimitiveIntSolution 3 3 n x y z) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 3 n A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 n 3 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution n 3 3 A B C := by
  have := not_isPrimitiveSolution_of_int h
  exact ⟨this.1, (this.2 ⟨1, by norm_num⟩).1, (this.2 ⟨1, by norm_num⟩).2⟩

/-- A theorem excluding `(3, 3; p)` for an exponent `p` (not required to be prime) excludes `(3, 3; n)` for every multiple `n`
of `p`. -/
theorem not_isPrimitiveIntSolution_of_dvd {p n : ℕ} (hpn : p ∣ n)
    (h : ∀ x y z : ℤ, ¬IsPrimitiveIntSolution 3 3 p x y z) :
    ∀ x y z : ℤ, ¬IsPrimitiveIntSolution 3 3 n x y z := by
  obtain ⟨k, rfl⟩ := hpn
  exact fun x y z hsol => h x y (z ^ k) hsol.of_mul

/-- **Chen–Siksek, Theorem 2, consequences.** For every `n` with `3 ≤ n ≤ 10 ^ 9` (in particular
`n = 4`, every prime `5 ≤ n ≤ 10 ^ 9`, and composite `n`), no primitive solution of signature
`(3, 3; n)`, `(3, n; 3)` or `(n, 3; 3)`. -/
theorem noSolutions_of_chenSiksek (hCS : Known.ChenSiksekThm2) {n : ℕ} (h3 : 3 ≤ n)
    (hn : n ≤ 10 ^ 9) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 3 n A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 n 3 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution n 3 3 A B C :=
  noSolutions_of_int (hCS n h3 hn)

/-- **Freitas, Theorem 3, consequences.** For every `n` divisible by a prime `p ≥ 17` with
`p ≡ 2 (mod 3)` (so beyond the Chen–Siksek range too), no primitive solution of signature
`(3, 3; n)`, `(3, n; 3)` or `(n, 3; 3)`. -/
theorem noSolutions_of_freitas (hF : Known.FreitasThm3) {p n : ℕ} (hp : p.Prime) (h17 : 17 ≤ p)
    (hp3 : p % 3 = 2) (hpn : p ∣ n) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 3 n A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 n 3 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution n 3 3 A B C :=
  noSolutions_of_int (not_isPrimitiveIntSolution_of_dvd hpn (hF p hp h17 hp3))

/-- **Combined.** Under `Known.ChenSiksekThm2` and `Known.FreitasThm3`, signatures `(3, 3; n)`,
`(3, n; 3)`, `(n, 3; 3)` have no primitive solution for `n = 4`, for every prime `n` with
`5 ≤ n ≤ 10 ^ 9`, and in fact for every `n` with `3 ≤ n ≤ 10 ^ 9` and for every `n` divisible by a
prime `p ≥ 17` with `p ≡ 2 (mod 3)`.

Not covered by this theorem: `n > 10 ^ 9` with no prime factor `p ≥ 17`, `p ≡ 2 (mod 3)`. Many
of these are still excluded by the two sources through `not_isPrimitiveIntSolution_of_dvd`:
every `n` with a divisor `d`, `3 ≤ d ≤ 10 ^ 9`, for example `n = 2 ^ 31` (see
`noSolutions_combined_divisor`). Not covered by the two sources at all: exactly the `n` all of
whose prime factors are either `2` (with `4 ∤ n`) or primes `q > 10 ^ 9` with `q ≡ 1 (mod 3)`.
Chen–Siksek Theorem 1 would cover more; it is not entered. The exponent `n = 2` is not of this kind (`1 + 2 ^ 3 = 3 ^ 2`). -/
theorem noSolutions_combined (hCS : Known.ChenSiksekThm2) (hF : Known.FreitasThm3) {n : ℕ}
    (hn : (3 ≤ n ∧ n ≤ 10 ^ 9) ∨ ∃ p : ℕ, p.Prime ∧ 17 ≤ p ∧ p % 3 = 2 ∧ p ∣ n) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 3 n A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 n 3 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution n 3 3 A B C := by
  rcases hn with ⟨h3, h9⟩ | ⟨p, hp, h17, hp3, hpn⟩
  · exact noSolutions_of_chenSiksek hCS h3 h9
  · exact noSolutions_of_freitas hF hp h17 hp3 hpn

/-- **Combined, divisor form** (strengthens `noSolutions_combined`, which is kept). Under
`Known.ChenSiksekThm2` and `Known.FreitasThm3`, signatures `(3, 3; n)`, `(3, n; 3)`, `(n, 3; 3)`
have no primitive solution for every `n` with a divisor `d`, `3 ≤ d ≤ 10 ^ 9`, and for every `n`
divisible by a prime `p ≥ 17` with `p ≡ 2 (mod 3)`. For example `n = 2 ^ 31`. -/
theorem noSolutions_combined_divisor (hCS : Known.ChenSiksekThm2) (hF : Known.FreitasThm3)
    {n : ℕ}
    (hn : (∃ d : ℕ, 3 ≤ d ∧ d ≤ 10 ^ 9 ∧ d ∣ n) ∨
      ∃ p : ℕ, p.Prime ∧ 17 ≤ p ∧ p % 3 = 2 ∧ p ∣ n) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 3 n A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 n 3 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution n 3 3 A B C := by
  rcases hn with ⟨d, h3, h9, hdn⟩ | ⟨p, hp, h17, hp3, hpn⟩
  · exact noSolutions_of_int (not_isPrimitiveIntSolution_of_dvd hdn (hCS d h3 h9))
  · exact noSolutions_of_freitas hF hp h17 hp3 hpn

/-- The two requested special cases: `n = 4` and prime `5 ≤ n ≤ 10 ^ 9`. -/
theorem noSolutions_four_or_prime (hCS : Known.ChenSiksekThm2) {n : ℕ}
    (hn : n = 4 ∨ (n.Prime ∧ 5 ≤ n ∧ n ≤ 10 ^ 9)) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 3 n A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 3 n 3 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution n 3 3 A B C := by
  rcases hn with rfl | ⟨-, h5, h9⟩
  · exact noSolutions_of_chenSiksek hCS (by norm_num) (by norm_num)
  · exact noSolutions_of_chenSiksek hCS (by omega) h9

/-! ### Checks (near misses) -/

-- the lower bound `3 ≤ n` cannot be lowered to `2`, for either `Known` statement or the signed
-- signatures: `1 ^ 3 + 2 ^ 3 = 3 ^ 2` and `8 ^ 3 + (-7) ^ 3 = 13 ^ 2`
example : IsPrimitiveIntSolution 3 3 2 1 2 3 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨1, 0, by norm_num⟩, ⟨1, 0, by norm_num⟩,
    ⟨-1, 1, by norm_num⟩⟩
example : IsPrimitiveIntSolution 3 3 2 8 (-7) 13 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨1, 1, by norm_num⟩, ⟨5, -3, by norm_num⟩,
    ⟨-2, -1, by norm_num⟩⟩
-- the sign-moved signature needs the same bound
example : IsPrimitiveSolution 3 2 3 7 13 8 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
-- coprimality is needed: these solve the equation with `n` in range but are not primitive
example : (14 : ℤ) ^ 3 + (-7) ^ 3 = 7 ^ 4 := by norm_num
example : (104 : ℤ) ^ 3 + (-91) ^ 3 = 13 ^ 5 := by norm_num

end GenFermat

end
