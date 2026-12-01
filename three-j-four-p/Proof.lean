/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Statements
public import GenFermat
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# The four target propositions, the equivalence of definitions, checks, and the axiom audit

This file proves the propositions of `Statements.lean` from the proof library in `GenFermat/`. It
contains no `sorry` and no hypothesis other than the published theorems of `ThreeJFourP.Known`,
which appear as premises of the propositions themselves.

1. **Equivalence of definitions (section 1).** The curves, lines, tables, trace congruences and
   symplectic conditions of `Statements.lean` are sent to those of the library, and Lean checks
   that each of the five published hypotheses of `Statements.lean` is equivalent to the
   corresponding hypothesis of the library (`known_tables_iff`, `known_tablesAndSymplectic_iff`,
   and `Iff.rfl` for the other three).
2. **The four target propositions (section 2):** `main_theorem`, `congruence_theorem`,
   `cube_fourth_theorem`, `three_divisibility_theorem`.
3. **Checks (section 3).**
   * `nine_four_thirty_seven`: the main theorem at `(3 J, 4, p) = (9, 4, 37)`.
   * `catalan_satisfies_known`: Catalan's solutions `(±3)² + (-2)³ = 1^p` satisfy the hypotheses
     of `Known.FNS23pTablesAndSymplectic` for every prime `p ≥ 11`, and its conclusion holds for
     them, with every clause (the trace congruences at every prime `q ≥ 5`) proved in Lean. So the
     hypothesis is not refuted by the one known non-trivial primitive solution.
   * The listed solutions of `Known.FNS23pSplitCartanCM`, `Known.SiksekStoll345` and
     `Known.PSS237` are primitive solutions (each list is exact).
   * Sharpness: the trivial solutions `(1, 0, 1)` and, for odd `J`, `(-1, 1, 0)`, show that the
     conclusion `x * y * z = 0` cannot be replaced by "no solution"; `16⁹ + 512⁴ = 2³⁷` shows that
     coprimality is needed.
   * The seven Weierstrass models give the Frobenius traces of Cremona's tables at a few primes.
4. **Axiom audit (section 4):** `#print axioms` for every theorem above.
-/

@[expose] public section

namespace ThreeJFourP

open Finset

/-! ## 1. The definitions of `Statements.lean` against the library -/

section Equivalence

/-- The seven curves of `Statements.lean`, sent to the same curves of the library. -/
def toCurve : FNSCurve → GenFermat.FNSCurve
  | .c27a1 => .c27a1
  | .c54a1 => .c54a1
  | .c96a1 => .c96a1
  | .c288a1 => .c288a1
  | .c864a1 => .c864a1
  | .c864b1 => .c864b1
  | .c864c1 => .c864c1

/-- The inverse of `toCurve`. -/
def ofCurve : GenFermat.FNSCurve → FNSCurve
  | .c27a1 => .c27a1
  | .c54a1 => .c54a1
  | .c96a1 => .c96a1
  | .c288a1 => .c288a1
  | .c864a1 => .c864a1
  | .c864b1 => .c864b1
  | .c864c1 => .c864c1

/-- The 2-adic lines of `Statements.lean`, sent to those of the library. -/
def toLine2 : FNSLine2 → GenFermat.FNSLine2
  | .l1 => .l1 | .l2 => .l2 | .l3 => .l3 | .l4 => .l4 | .l5 => .l5 | .l6 => .l6

/-- The inverse of `toLine2`. -/
def ofLine2 : GenFermat.FNSLine2 → FNSLine2
  | .l1 => .l1 | .l2 => .l2 | .l3 => .l3 | .l4 => .l4 | .l5 => .l5 | .l6 => .l6

/-- The 3-adic lines of `Statements.lean`, sent to those of the library. -/
def toLine3 : FNSLine3 → GenFermat.FNSLine3
  | .l1 => .l1 | .l2 => .l2 | .l3 => .l3 | .l4 => .l4
  | .l5 => .l5 | .l6 => .l6 | .l7 => .l7 | .l8 => .l8

/-- The inverse of `toLine3`. -/
def ofLine3 : GenFermat.FNSLine3 → FNSLine3
  | .l1 => .l1 | .l2 => .l2 | .l3 => .l3 | .l4 => .l4
  | .l5 => .l5 | .l6 => .l6 | .l7 => .l7 | .l8 => .l8

theorem toCurve_ofCurve (E : GenFermat.FNSCurve) : toCurve (ofCurve E) = E := by
  cases E <;> rfl

theorem toLine2_ofLine2 (i : GenFermat.FNSLine2) : toLine2 (ofLine2 i) = i := by
  cases i <;> rfl

theorem toLine3_ofLine3 (i : GenFermat.FNSLine3) : toLine3 (ofLine3 i) = i := by
  cases i <;> rfl

theorem trace_toCurve (E : FNSCurve) (q : ℕ) [NeZero q] : (toCurve E).trace q = E.trace q := by
  cases E <;> rfl

theorem table1_iff (i₂ : FNSLine2) (a b c d : ℤ) :
    fnsTable1Cond i₂ a b c d ↔ GenFermat.fnsTable1Cond (toLine2 i₂) a b c d := by
  cases i₂ <;> exact Iff.rfl

theorem table2_iff (i₃ : FNSLine3) (a b c d : ℤ) :
    fnsTable2Cond i₃ a b c d ↔ GenFermat.fnsTable2Cond (toLine3 i₃) a b c d := by
  cases i₃ <;> exact Iff.rfl

theorem table3_iff (i₂ : FNSLine2) (i₃ : FNSLine3) (E : FNSCurve) :
    fnsTable3 i₂ i₃ = some E ↔
      GenFermat.fnsTable3 (toLine2 i₂) (toLine3 i₃) = some (toCurve E) := by
  cases i₂ <;> cases i₃ <;> cases E <;> decide

theorem traceCongruence_iff (p : ℕ) (E : FNSCurve) (a b c d : ℤ) :
    fnsTraceCongruence p E a b c d ↔ GenFermat.fnsTraceCongruence p (toCurve E) a b c d := by
  constructor
  · intro h q hq hq5 hqp
    rw [trace_toCurve]
    exact h q hq5 hqp
  · intro h q hq hq5 hqp
    have h' := h q hq5 hqp
    rw [trace_toCurve] at h'
    exact h'

theorem symp2_iff (p : ℕ) [Fact p.Prime] (E : FNSCurve) (i₂ : FNSLine2) (d s : ℤ) :
    fnsSymp2 p E i₂ d s ↔ GenFermat.fnsSymp2 p (toCurve E) (toLine2 i₂) d s := by
  cases E <;> cases i₂ <;> simp [fnsSymp2, GenFermat.fnsSymp2, toCurve, toLine2]

theorem symp3_iff (p : ℕ) [Fact p.Prime] (E : FNSCurve) (i₃ : FNSLine3) (d s : ℤ) :
    fnsSymp3 p E i₃ d s ↔ GenFermat.fnsSymp3 p (toCurve E) (toLine3 i₃) d s := by
  cases E <;> exact Iff.rfl

/-- `Known.FNS23pTables` of `Statements.lean` is equivalent to the library's hypothesis. -/
theorem known_tables_iff : Known.FNS23pTables ↔ GenFermat.Known.FNS23pTables := by
  constructor
  · intro h p hp hp11 a b c heq hne hg
    obtain ⟨d, i₂, i₃, E, hd, h1, h2, h3, htr⟩ := h p hp11 a b c heq hne hg
    exact ⟨d, toLine2 i₂, toLine3 i₃, toCurve E, hd, (table1_iff i₂ a b c d).1 h1,
      (table2_iff i₃ a b c d).1 h2, (table3_iff i₂ i₃ E).1 h3,
      (traceCongruence_iff p E a b c d).1 htr⟩
  · intro h p hp hp11 a b c heq hne hg
    obtain ⟨d, i₂', i₃', E', hd, h1, h2, h3, htr⟩ := h p hp11 a b c heq hne hg
    rw [← toLine2_ofLine2 i₂'] at h1 h3
    rw [← toLine3_ofLine3 i₃'] at h2 h3
    rw [← toCurve_ofCurve E'] at h3 htr
    exact ⟨d, ofLine2 i₂', ofLine3 i₃', ofCurve E', hd, (table1_iff _ a b c d).2 h1,
      (table2_iff _ a b c d).2 h2, (table3_iff _ _ _).2 h3,
      (traceCongruence_iff p _ a b c d).2 htr⟩

/-- `Known.FNS23pTablesAndSymplectic` of `Statements.lean` is equivalent to the library's
hypothesis. -/
theorem known_tablesAndSymplectic_iff :
    Known.FNS23pTablesAndSymplectic ↔ GenFermat.Known.FNS23pTablesAndSymplectic := by
  constructor
  · intro h p hp hp11 a b c heq hne hg
    obtain ⟨d, i₂, i₃, E, s, hd, hs, h1, h2, h3, htr, hs2, hs3⟩ := h p hp11 a b c heq hne hg
    exact ⟨d, toLine2 i₂, toLine3 i₃, toCurve E, s, hd, hs, (table1_iff i₂ a b c d).1 h1,
      (table2_iff i₃ a b c d).1 h2, (table3_iff i₂ i₃ E).1 h3,
      (traceCongruence_iff p E a b c d).1 htr, (symp2_iff p E i₂ d s).1 hs2,
      (symp3_iff p E i₃ d s).1 hs3⟩
  · intro h p hp hp11 a b c heq hne hg
    obtain ⟨d, i₂', i₃', E', s, hd, hs, h1, h2, h3, htr, hs2, hs3⟩ := h p hp11 a b c heq hne hg
    rw [← toLine2_ofLine2 i₂'] at h1 h3 hs2
    rw [← toLine3_ofLine3 i₃'] at h2 h3 hs3
    rw [← toCurve_ofCurve E'] at h3 htr hs2 hs3
    exact ⟨d, ofLine2 i₂', ofLine3 i₃', ofCurve E', s, hd, hs, (table1_iff _ a b c d).2 h1,
      (table2_iff _ a b c d).2 h2, (table3_iff _ _ _).2 h3,
      (traceCongruence_iff p _ a b c d).2 htr, (symp2_iff p _ _ d s).2 hs2,
      (symp3_iff p _ _ d s).2 hs3⟩

/-- `Known.FNS23pSplitCartanCM` of `Statements.lean` is the library's hypothesis, by unfolding. -/
theorem known_cm_iff : Known.FNS23pSplitCartanCM ↔ GenFermat.Known.FNS23pSplitCartanCM := Iff.rfl

/-- `Known.SiksekStoll345` of `Statements.lean` is the library's hypothesis, by unfolding. -/
theorem known_ss_iff : Known.SiksekStoll345 ↔ GenFermat.Known.SiksekStoll345 := Iff.rfl

/-- `Known.PSS237` of `Statements.lean` is the library's hypothesis, by unfolding. -/
theorem known_pss_iff : Known.PSS237 ↔ GenFermat.Known.PSS237 := Iff.rfl

end Equivalence

/-! ## 2. The four target propositions -/

private theorem three_le_of_odd {J : ℕ} (hJ : 2 ≤ J) (hJodd : Odd J) : 3 ≤ J := by
  obtain ⟨k, rfl⟩ := hJodd
  omega

/-- **The main theorem, `ThreeJFourP.MainTheorem`.** For `J ≥ 2` and a prime `p ≥ 37` with
`p ≡ 13 (mod 24)`: the signed form is `GenFermat.threeJFour_ge_two_J_signed`, and for odd `J` the six orders
are the six theorems `GenFermat.not_isPrimitiveSolution_*_threeMulOdd_*`. -/
theorem main_theorem : MainTheorem := by
  intro hFNS hCM J p hJ hp hp37 hp24
  have hF := known_tablesAndSymplectic_iff.mp hFNS
  refine ⟨fun x y z heq hg => GenFermat.threeJFour_ge_two_J_signed hF hCM hJ hp hp37 hp24 heq hg,
    fun hJodd => ?_⟩
  have hJ3 := three_le_of_odd hJ hJodd
  intro A B C hA hB hC hAB hAC hBC
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact GenFermat.not_isPrimitiveSolution_threeMulOdd_four_p hF hCM hJodd hJ3 hp hp37 hp24 A B C
      ⟨hA, hB, hC, h, hAB, hAC, hBC⟩
  · exact GenFermat.not_isPrimitiveSolution_four_threeMulOdd_p hF hCM hJodd hJ3 hp hp37 hp24 A B C
      ⟨hA, hB, hC, h, hAB, hAC, hBC⟩
  · exact GenFermat.not_isPrimitiveSolution_threeMulOdd_p_four hF hCM hJodd hJ3 hp hp37 hp24 A B C
      ⟨hA, hB, hC, h, hAB, hAC, hBC⟩
  · exact GenFermat.not_isPrimitiveSolution_p_threeMulOdd_four hF hCM hJodd hJ3 hp hp37 hp24 A B C
      ⟨hA, hB, hC, h, hAB, hAC, hBC⟩
  · exact GenFermat.not_isPrimitiveSolution_four_p_threeMulOdd hF hCM hJodd hJ3 hp hp37 hp24 A B C
      ⟨hA, hB, hC, h, hAB, hAC, hBC⟩
  · exact GenFermat.not_isPrimitiveSolution_p_four_threeMulOdd hF hCM hJodd hJ3 hp hp37 hp24 A B C
      ⟨hA, hB, hC, h, hAB, hAC, hBC⟩

/-- **Local conditions on `x ^ 3 + y ^ 4 = z ^ p`, `ThreeJFourP.CongruenceTheorem`:** this is
`GenFermat.threeJFour_statement_A`. -/
theorem congruence_theorem : CongruenceTheorem := by
  intro hFNS hCM p hp hp11 x y z heq hne hg
  obtain ⟨⟨h2, h3, -⟩, h17, h13⟩ :=
    GenFermat.threeJFour_statement_A (known_tablesAndSymplectic_iff.mp hFNS) hCM hp hp11 heq hne hg
  exact ⟨⟨h2, h3⟩, h17, h13⟩

/-- **`z` prime to `6`, `ThreeJFourP.CubeFourthTheorem`:** this is
`GenFermat.cubeFourth_coprime_six_of_prime_ge_five` and `GenFermat.cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five`.
For `p = 5` and `p = 7` the library shows there is no solution with `x * y * z ≠ 0` at all, from
`Known.SiksekStoll345` and `Known.PSS237`. -/
theorem cube_fourth_theorem : CubeFourthTheorem := by
  intro hFNS hSS hPSS p hp hp5
  have hF := known_tablesAndSymplectic_iff.mp hFNS
  refine ⟨fun x y z heq hne hg => ?_, ?_⟩
  · obtain ⟨h2, h3, -⟩ := GenFermat.cubeFourth_coprime_six_of_prime_ge_five hF hSS hPSS hp hp5 heq hne hg
    exact ⟨h2, h3⟩
  · intro A B C hA hB hC hAB hAC hBC
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ :=
      GenFermat.cubeFourth_isPrimitiveSolution_all_orders_prime_ge_five hF hSS hPSS hp hp5 A B C
    exact ⟨fun h => o1 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
      fun h => o2 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
      fun h => o3 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
      fun h => o4 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
      fun h => o5 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
      fun h => o6 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩⟩

/-- **`3 ∤ z`, `ThreeJFourP.ThreeDivisibilityTheorem`:** this is `GenFermat.threeJFour_statement_C_signed` and
`GenFermat.threeJFour_statement_C_odd_J_all_orders`. -/
theorem three_divisibility_theorem : ThreeDivisibilityTheorem := by
  intro hTab J K p hJ hK hp hp11
  have hT := known_tables_iff.mp hTab
  refine ⟨fun x y z heq hne hg => GenFermat.threeJFour_statement_C_signed hT hJ hK hp hp11 heq hne hg,
    fun hJodd => ?_⟩
  have hJ3 := three_le_of_odd hJ hJodd
  intro A B C hA hB hC hAB hAC hBC
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ :=
    GenFermat.threeJFour_statement_C_odd_J_all_orders hT hJodd hJ3 hK hp hp11 A B C
  exact ⟨fun h => o1 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
    fun h => o2 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
    fun h => o3 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
    fun h => o4 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
    fun h => o5 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩,
    fun h => o6 ⟨hA, hB, hC, h, hAB, hAC, hBC⟩⟩

/-! ## 3. Checks -/

section Checks

/-- **The main theorem at `(9, 4, 37)`:** from the two published hypotheses, every coprime integer
solution of `x ^ 9 + y ^ 4 = z ^ 37` has `x * y * z = 0`, and none of the six equations with
exponents `9`, `4`, `37` in any order has a solution in positive pairwise coprime integers. -/
theorem nine_four_thirty_seven (hFNS : Known.FNS23pTablesAndSymplectic)
    (hCM : Known.FNS23pSplitCartanCM) :
    OnlyTrivialSigned 3 37 ∧ NoPrimitiveAnyOrder 3 37 := by
  obtain ⟨h1, h2⟩ := main_theorem hFNS hCM 3 37 (by norm_num) (by norm_num) le_rfl (by norm_num)
  exact ⟨h1, h2 (by decide)⟩

/-- Coprimality is needed: `16 ^ 9 + 512 ^ 4 = 2 ^ 37` in positive integers that are not
coprime. -/
theorem guard_coprimality_needed : (16 : ℕ) ^ 9 + 512 ^ 4 = 2 ^ 37 ∧ ¬Nat.Coprime 16 512 := by
  refine ⟨by norm_num, by decide⟩

/-- The conclusion `x * y * z = 0` is sharp: `(1, 0, 1)` is a coprime solution of
`x ^ (3 J) + y ^ 4 = z ^ p` for all `J` and `p`, and for odd `J` and `p ≥ 1` so is `(-1, 1, 0)`. -/
theorem guard_trivial_solutions (J p : ℕ) :
    ((1 : ℤ) ^ (3 * J) + 0 ^ 4 = 1 ^ p ∧ GcdOne 1 0 1) ∧
      (Odd J → 1 ≤ p → (-1 : ℤ) ^ (3 * J) + 1 ^ 4 = 0 ^ p ∧ GcdOne (-1) 1 0) := by
  refine ⟨⟨by simp, by unfold GcdOne; decide⟩, fun hJ hp => ⟨?_, by unfold GcdOne; decide⟩⟩
  have h3J : Odd (3 * J) := Odd.mul (by decide) hJ
  rw [h3J.neg_one_pow, zero_pow (by omega)]
  norm_num

/-- The listed solutions of `Known.FNS23pSplitCartanCM` are primitive solutions lying in the two
local conditions, for every odd `p`. -/
theorem guard_cm_listed {p : ℕ} (hp : Odd p) :
    (∀ t ∈ ([((1 : ℤ), (0 : ℤ), (1 : ℤ)), (-1, 0, 1)] : List (ℤ × ℤ × ℤ)),
      t.1 ^ 2 + t.2.1 ^ 3 = t.2.2 ^ p ∧ GcdOne t.1 t.2.1 t.2.2 ∧
        ¬(2 : ℤ) ∣ t.2.2 ∧ (8 : ℤ) ∣ t.2.1) ∧
    (∀ t ∈ ([((0 : ℤ), (1 : ℤ), (1 : ℤ)), (0, -1, -1)] : List (ℤ × ℤ × ℤ)),
      t.1 ^ 2 + t.2.1 ^ 3 = t.2.2 ^ p ∧ GcdOne t.1 t.2.1 t.2.2 ∧ ¬(3 : ℤ) ∣ t.2.2 ∧
        (t.1 % 9 = 0 ∧ (t.2.1 % 3 = 1 ∨ t.2.1 % 3 = 2))) :=
  GenFermat.Known.fns23pSplitCartanCM_listed hp

/-- The six triples listed in `Known.SiksekStoll345` are primitive solutions of
`x ^ 3 + y ^ 4 + z ^ 5 = 0`. -/
theorem guard_ss_listed :
    ∀ t ∈ ([((0 : ℤ), (1 : ℤ), (-1 : ℤ)), (0, -1, -1), (-1, 0, 1), (1, 0, -1), (-1, 1, 0),
      (-1, -1, 0)] : List (ℤ × ℤ × ℤ)), t.1 ^ 3 + t.2.1 ^ 4 + t.2.2 ^ 5 = 0 ∧
        GcdOne t.1 t.2.1 t.2.2 :=
  GenFermat.Known.siksekStoll345_listed

/-- The sixteen triples listed in `Known.PSS237` are primitive solutions of
`x ^ 2 + y ^ 3 = z ^ 7`. -/
theorem guard_pss_listed :
    ∀ t ∈ ([((1 : ℤ), (-1 : ℤ), (0 : ℤ)), (-1, -1, 0), (1, 0, 1), (-1, 0, 1), (0, 1, 1),
      (0, -1, -1), (3, -2, 1), (-3, -2, 1), (71, -17, 2), (-71, -17, 2), (2213459, 1414, 65),
      (-2213459, 1414, 65), (15312283, 9262, 113), (-15312283, 9262, 113),
      (21063928, -76271, 17), (-21063928, -76271, 17)] : List (ℤ × ℤ × ℤ)),
      t.1 ^ 2 + t.2.1 ^ 3 = t.2.2 ^ 7 ∧ GcdOne t.1 t.2.1 t.2.2 :=
  GenFermat.Known.pss237_listed

/-- The seven Weierstrass models give, by point counting in Lean's kernel, the traces of Frobenius
listed for these curves in Cremona's tables: `a₁₃(27a1) = 5`, `a₅(54a1) = 3`, `a₇(54a1) = -1`,
`a₇(96a1) = -4`, `a₁₇(96a1) = -6`, `a₅(288a1) = -4`, `a₅(864a1) = -1`, `a₅(864b1) = 2`,
`a₇(864c1) = 1`. -/
theorem guard_curve_traces :
    FNSCurve.c27a1.trace 13 = 5 ∧
    FNSCurve.c54a1.trace 5 = 3 ∧
    FNSCurve.c54a1.trace 7 = -1 ∧
    FNSCurve.c96a1.trace 7 = -4 ∧
    FNSCurve.c96a1.trace 17 = -6 ∧
    FNSCurve.c288a1.trace 5 = -4 ∧
    FNSCurve.c864a1.trace 5 = -1 ∧
    FNSCurve.c864b1.trace 5 = 2 ∧
    FNSCurve.c864c1.trace 7 = 1 := by
  decide

/-! ### Catalan's solutions satisfy `Known.FNS23pTablesAndSymplectic` -/

/-- The number of square roots of `r` in `ZMod q`. -/
def sqCount (q : ℕ) [Fintype (ZMod q)] [DecidableEq (ZMod q)] (r : ZMod q) : ℕ :=
  (Finset.univ.filter fun y : ZMod q => y ^ 2 = r).card

/-- For an odd prime `q`, `r` has `1 + χ_q(r)` square roots in `ZMod q`. -/
theorem sqCount_eq_one_add_quadraticChar {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (r : ZMod q) :
    (sqCount q r : ℤ) = 1 + quadraticChar (ZMod q) r := by
  have hp : q.Prime := Fact.out
  by_cases hr : r = 0
  · subst hr
    rw [quadraticChar_zero, add_zero]
    have hset : (Finset.univ.filter fun y : ZMod q => y ^ 2 = 0) = {0} := by
      ext y
      simp
    unfold sqCount
    rw [hset]
    simp
  · by_cases hsq : IsSquare r
    · rw [(quadraticChar_one_iff_isSquare hr).mpr hsq]
      obtain ⟨y₀, hy₀⟩ := hsq
      have hy₀_ne : y₀ ≠ 0 := by
        rintro rfl
        simp at hy₀
        exact hr hy₀
      have h2_ne : (2 : ZMod q) ≠ 0 := by
        intro h20
        have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h20)
        have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have hge : 2 ≤ q := hp.two_le
        omega
      have hne_neg : y₀ ≠ -y₀ := by
        intro heq
        have h2y : (2 : ZMod q) * y₀ = 0 := by linear_combination heq
        rcases mul_eq_zero.mp h2y with h2 | hy
        · exact h2_ne h2
        · exact hy₀_ne hy
      have hset : (Finset.univ.filter fun y : ZMod q => y ^ 2 = r) = {y₀, -y₀} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hy
          have hfac : (y - y₀) * (y + y₀) = 0 := by
            calc (y - y₀) * (y + y₀) = y ^ 2 - y₀ * y₀ := by ring
            _ = r - r := by rw [hy, ← hy₀]
            _ = 0 := sub_self r
          rcases mul_eq_zero.mp hfac with hsub | hadd
          · exact Or.inl (sub_eq_zero.mp hsub)
          · exact Or.inr (add_eq_zero_iff_eq_neg.mp hadd)
        · rintro (rfl | rfl) <;> rw [hy₀] <;> ring
      unfold sqCount
      rw [hset, Finset.card_pair hne_neg]
      norm_num
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      have hset : (Finset.univ.filter fun y : ZMod q => y ^ 2 = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hsq ⟨y, by rw [← hy]; ring⟩
      unfold sqCount
      rw [hset]
      simp

/-- `weierstrassTrace q 0 0 0 A B` as a sum of square-root counts. -/
theorem shortWeierstrassTrace_eq_sum (q : ℕ) [NeZero q] (A B : ZMod q) :
    weierstrassTrace q 0 0 0 A B =
      (q : ℤ) - ∑ x : ZMod q, (sqCount q (x ^ 3 + A * x + B) : ℤ) := by
  unfold weierstrassTrace sqCount
  congr 1
  simp only [zero_mul, add_zero]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  rfl

/-- At an odd prime `q`, `a_q = -∑_x χ_q(x ^ 3 + A x + B)`. -/
theorem shortWeierstrassTrace_eq_neg_sum_quadraticChar {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (A B : ZMod q) :
    weierstrassTrace q 0 0 0 A B =
      -∑ x : ZMod q, quadraticChar (ZMod q) (x ^ 3 + A * x + B) := by
  rw [shortWeierstrassTrace_eq_sum]
  simp_rw [sqCount_eq_one_add_quadraticChar hq2]
  rw [Finset.sum_add_distrib]
  have hcard : (∑ _x : ZMod q, (1 : ℤ)) = (q : ℤ) := by
    simp [ZMod.card q]
  rw [hcard]
  ring

/-- `freyTrace q α β` is `weierstrassTrace q 0 0 0 (3 β) (-2 α)`. -/
theorem freyTrace_eq_shortWeierstrassTrace (q : ℕ) [NeZero q] (α β : ZMod q) :
    freyTrace q α β = weierstrassTrace q 0 0 0 (3 * β) (-2 * α) := by
  unfold freyTrace weierstrassTrace
  refine congrArg (fun n : ℕ => (q : ℤ) - (n : ℤ)) (congrArg Finset.card ?_)
  ext pt
  simp [sub_eq_add_neg]

/-- **Quadratic twists multiply the trace by a Legendre symbol:** at an odd prime `q`, for
`(d : ZMod q) ≠ 0`, the trace of `Y² = X³ + AX + B` is `(d/q)` times the trace of
`Y² = X³ + d²AX + d³B`. -/
theorem shortWeierstrass_trace_twist {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (A B : ZMod q) (d : ℤ) (hd : (d : ZMod q) ≠ 0) :
    weierstrassTrace q 0 0 0 A B =
      legendreSym q d * weierstrassTrace q 0 0 0 ((d : ZMod q) ^ 2 * A) ((d : ZMod q) ^ 3 * B) := by
  rw [shortWeierstrassTrace_eq_neg_sum_quadraticChar hq2,
    shortWeierstrassTrace_eq_neg_sum_quadraticChar hq2]
  let mulEquiv : ZMod q ≃ ZMod q :=
    { toFun := fun x => (d : ZMod q) * x
      invFun := fun x => (d : ZMod q)⁻¹ * x
      left_inv := fun x => inv_mul_cancel_left₀ hd x
      right_inv := fun x => mul_inv_cancel_left₀ hd x }
  have hbij :
      (∑ x' : ZMod q,
          quadraticChar (ZMod q) (x' ^ 3 + (d : ZMod q) ^ 2 * A * x' + (d : ZMod q) ^ 3 * B)) =
        ∑ x : ZMod q,
          quadraticChar (ZMod q)
            (((d : ZMod q) * x) ^ 3 + (d : ZMod q) ^ 2 * A * ((d : ZMod q) * x) +
              (d : ZMod q) ^ 3 * B) := by
    simpa [mulEquiv] using (Equiv.sum_comp mulEquiv fun x' : ZMod q =>
      quadraticChar (ZMod q) (x' ^ 3 + (d : ZMod q) ^ 2 * A * x' + (d : ZMod q) ^ 3 * B)).symm
  rw [hbij]
  have hterm :
      ∀ x : ZMod q,
        quadraticChar (ZMod q)
            (((d : ZMod q) * x) ^ 3 + (d : ZMod q) ^ 2 * A * ((d : ZMod q) * x) +
              (d : ZMod q) ^ 3 * B) =
          quadraticChar (ZMod q) (d : ZMod q) * quadraticChar (ZMod q) (x ^ 3 + A * x + B) := by
    intro x
    have hpoly :
        ((d : ZMod q) * x) ^ 3 + (d : ZMod q) ^ 2 * A * ((d : ZMod q) * x) +
            (d : ZMod q) ^ 3 * B =
          (d : ZMod q) * (d : ZMod q) ^ 2 * (x ^ 3 + A * x + B) := by
      ring
    rw [hpoly, map_mul, map_mul, quadraticChar_sq_one' hd, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  change -∑ x : ZMod q, quadraticChar (ZMod q) (x ^ 3 + A * x + B) =
    quadraticChar (ZMod q) (d : ZMod q) *
      -(quadraticChar (ZMod q) (d : ZMod q) *
        ∑ x : ZMod q, quadraticChar (ZMod q) (x ^ 3 + A * x + B))
  have hsq : quadraticChar (ZMod q) (d : ZMod q) ^ 2 = 1 := quadraticChar_sq_one hd
  have hring :
      quadraticChar (ZMod q) (d : ZMod q) *
          -(quadraticChar (ZMod q) (d : ZMod q) *
            ∑ x : ZMod q, quadraticChar (ZMod q) (x ^ 3 + A * x + B)) =
        -(quadraticChar (ZMod q) (d : ZMod q) ^ 2 *
          ∑ x : ZMod q, quadraticChar (ZMod q) (x ^ 3 + A * x + B)) := by
    ring
  rw [hring, hsq, one_mul]

private theorem two_cast_ne_zero_of_ge_five {q : ℕ} [Fact q.Prime] (hq5 : 5 ≤ q) :
    ((2 : ℤ) : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : (q : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 q).mp h0
  have hnat : q ∣ 2 := Int.ofNat_dvd.mp hdvd
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hnat
  omega

private theorem neg_two_cast_ne_zero_of_ge_five {q : ℕ} [Fact q.Prime] (hq5 : 5 ≤ q) :
    ((-2 : ℤ) : ZMod q) ≠ 0 := by
  rw [Int.cast_neg]
  exact neg_ne_zero.mpr (two_cast_ne_zero_of_ge_five hq5)

/-- The Frey curve of `(3, -2, 1)`, `Y² = X³ - 6X - 6`, twisted by `-2` is `864b1`:
`a_q(E_(3,-2,1)) = (-2/q) a_q(864b1)` at every prime `q ≥ 5`. -/
theorem freyTrace_catalan_pos (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) :
    freyTrace q ((3 : ℤ) : ZMod q) ((-2 : ℤ) : ZMod q) =
      legendreSym q (-2) * FNSCurve.c864b1.trace q := by
  have hq2 : q ≠ 2 := by omega
  have : NeZero q := ⟨by omega⟩
  rw [freyTrace_eq_shortWeierstrassTrace,
    shortWeierstrass_trace_twist hq2 _ _ (-2) (neg_two_cast_ne_zero_of_ge_five hq5)]
  unfold FNSCurve.trace FNSCurve.weierstrass
  congr 2 <;> push_cast <;> ring

/-- The Frey curve of `(-3, -2, 1)`, `Y² = X³ - 6X + 6`, twisted by `2` is `864b1`:
`a_q(E_(-3,-2,1)) = (2/q) a_q(864b1)` at every prime `q ≥ 5`. -/
theorem freyTrace_catalan_neg (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) :
    freyTrace q ((-3 : ℤ) : ZMod q) ((-2 : ℤ) : ZMod q) =
      legendreSym q 2 * FNSCurve.c864b1.trace q := by
  have hq2 : q ≠ 2 := by omega
  have : NeZero q := ⟨by omega⟩
  rw [freyTrace_eq_shortWeierstrassTrace,
    shortWeierstrass_trace_twist hq2 _ _ 2 (two_cast_ne_zero_of_ge_five hq5)]
  unfold FNSCurve.trace FNSCurve.weierstrass
  congr 2 <;> push_cast <;> ring

private theorem catalan_traceCongruence_pos (p : ℕ) :
    fnsTraceCongruence p .c864b1 3 (-2) 1 (-2) := by
  intro q hq hq5 _hqp
  constructor
  · intro _hq1
    rw [freyTrace_catalan_pos q hq5]
  · intro hq1
    have hnat : q ∣ 1 := Int.ofNat_dvd.mp hq1
    have hle : q ≤ 1 := Nat.le_of_dvd (by norm_num) hnat
    omega

private theorem catalan_traceCongruence_neg (p : ℕ) :
    fnsTraceCongruence p .c864b1 (-3) (-2) 1 2 := by
  intro q hq hq5 _hqp
  constructor
  · intro _hq1
    rw [freyTrace_catalan_neg q hq5]
  · intro hq1
    have hnat : q ∣ 1 := Int.ofNat_dvd.mp hq1
    have hle : q ≤ 1 := Nat.le_of_dvd (by norm_num) hnat
    omega

/-- **Catalan's solutions and `Known.FNS23pTablesAndSymplectic`.** For every prime `p ≥ 11` and
`a = ±3`, the triple `(a, -2, 1)` satisfies the hypotheses of `Known.FNS23pTablesAndSymplectic`
(`a ^ 2 + (-2) ^ 3 = 1 ^ p`, `a * (-2) * 1 ≠ 0`, `gcd = 1`), and its conclusion holds for it:
`d = -2` (for `a = 3`) or `d = 2` (for `a = -3`), lines `6` and `3`, the curve `864b1`, and the
sign `s = 1`, with the trace congruences at every prime `q ≥ 5`. -/
theorem catalan_satisfies_known (p : ℕ) [Fact p.Prime] (_hp11 : 11 ≤ p) {a : ℤ}
    (ha : a = 3 ∨ a = -3) :
    a ^ 2 + (-2 : ℤ) ^ 3 = (1 : ℤ) ^ p ∧ a * (-2) * 1 ≠ 0 ∧ GcdOne a (-2) 1 ∧
    ∃ (d : ℤ) (i₂ : FNSLine2) (i₃ : FNSLine3) (E : FNSCurve) (s : ℤ),
      d ∈ fnsAllowedTwists ∧
      s ∈ ([1, -1] : List ℤ) ∧
      fnsTable1Cond i₂ a (-2) 1 d ∧
      fnsTable2Cond i₃ a (-2) 1 d ∧
      fnsTable3 i₂ i₃ = some E ∧
      fnsTraceCongruence p E a (-2) 1 d ∧
      fnsSymp2 p E i₂ d s ∧
      fnsSymp3 p E i₃ d s := by
  rcases ha with rfl | rfl
  · refine ⟨by norm_num, by norm_num, by unfold GcdOne; decide, -2, .l6, .l3, .c864b1, 1,
      by decide, by decide, ?_, ?_, rfl, catalan_traceCongruence_pos p, ?_, ?_⟩
    · simp [fnsTable1Cond]
    · simp [fnsTable2Cond, fnsAllowedTwists]
    · simp [fnsSymp2]
    · simp [fnsSymp3]
  · refine ⟨by norm_num, by norm_num, by unfold GcdOne; decide, 2, .l6, .l3, .c864b1, 1,
      by decide, by decide, ?_, ?_, rfl, catalan_traceCongruence_neg p, ?_, ?_⟩
    · simp [fnsTable1Cond]
    · simp [fnsTable2Cond, fnsAllowedTwists]
    · simp [fnsSymp2]
    · simp [fnsSymp3]

end Checks

end ThreeJFourP

end

/-! ## 4. Axiom audit

Every line printed below must list only a subset of `[propext, Classical.choice, Quot.sound]`. -/

#print axioms ThreeJFourP.main_theorem
#print axioms ThreeJFourP.congruence_theorem
#print axioms ThreeJFourP.cube_fourth_theorem
#print axioms ThreeJFourP.three_divisibility_theorem
#print axioms ThreeJFourP.known_tables_iff
#print axioms ThreeJFourP.known_tablesAndSymplectic_iff
#print axioms ThreeJFourP.known_cm_iff
#print axioms ThreeJFourP.known_ss_iff
#print axioms ThreeJFourP.known_pss_iff
#print axioms ThreeJFourP.nine_four_thirty_seven
#print axioms ThreeJFourP.catalan_satisfies_known
#print axioms ThreeJFourP.guard_coprimality_needed
#print axioms ThreeJFourP.guard_trivial_solutions
#print axioms ThreeJFourP.guard_cm_listed
#print axioms ThreeJFourP.guard_ss_listed
#print axioms ThreeJFourP.guard_pss_listed
#print axioms ThreeJFourP.guard_curve_traces
