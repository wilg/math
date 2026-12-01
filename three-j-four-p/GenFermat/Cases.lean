/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.ExplicitAbc
public import GenFermat.Quartic344
public import GenFermat.Lucas443

/-!
# Cases of the conjecture proved outright

Signatures for which this project has a complete Lean proof that no primitive solution exists,
with no hypothesis taken from the literature.

* `{3, 4, 4}` in every arrangement: `A ^ 4 + B ^ 4 = C ^ 3` (`GenFermat/Lucas443.lean`) and
  `A ^ 3 + B ^ 4 = C ^ 4`, `A ^ 4 + B ^ 3 = C ^ 4` (`GenFermat/Quartic344.lean`).
-/

@[expose] public section

namespace GenFermat

/-- **The signature `{3, 4, 4}` is closed outright.** If the exponents `(p, q; r)` are `3, 4, 4`
in some order, then `A ^ p + B ^ q = C ^ r` has no solution in positive pairwise coprime
integers. Nothing is assumed. -/
theorem not_isPrimitiveSolution_of_isRearrangement_three_four_four {p q r A B C : ℕ}
    (h : IsRearrangement p q r 3 4 4) : ¬IsPrimitiveSolution p q r A B C := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact not_isPrimitiveSolution_three_four_four A B C
  · exact not_isPrimitiveSolution_three_four_four A B C
  · exact not_isPrimitiveSolution_four_three_four A B C
  · exact not_isPrimitiveSolution_four_four_three A B C
  · exact not_isPrimitiveSolution_four_three_four A B C
  · exact not_isPrimitiveSolution_four_four_three A B C

end GenFermat

end
