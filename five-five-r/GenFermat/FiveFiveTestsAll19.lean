/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 19/29 (`7583 .. 7867`)

Checks `8` primes (`sum r = 61842`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `7583` passes all five tests (`g = 5`). -/
theorem covered_7583 : Covered 7583 :=
  covered_of_fastCoveredBool (r := 7583) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `7603` passes all five tests (`g = 2`). -/
theorem covered_7603 : Covered 7603 :=
  covered_of_fastCoveredBool (r := 7603) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7673` passes all five tests (`g = 3`). -/
theorem covered_7673 : Covered 7673 :=
  covered_of_fastCoveredBool (r := 7673) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `7687` passes all five tests (`g = 6`). -/
theorem covered_7687 : Covered 7687 :=
  covered_of_fastCoveredBool (r := 7687) (g := 6) (by decide +kernel)

/-- Kernel-checked verification that `7753` passes all five tests (`g = 10`). -/
theorem covered_7753 : Covered 7753 :=
  covered_of_fastCoveredBool (r := 7753) (g := 10) (by decide +kernel)

/-- Kernel-checked verification that `7823` passes all five tests (`g = 5`). -/
theorem covered_7823 : Covered 7823 :=
  covered_of_fastCoveredBool (r := 7823) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `7853` passes all five tests (`g = 2`). -/
theorem covered_7853 : Covered 7853 :=
  covered_of_fastCoveredBool (r := 7853) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7867` passes all five tests (`g = 3`). -/
theorem covered_7867 : Covered 7867 :=
  covered_of_fastCoveredBool (r := 7867) (g := 3) (by decide +kernel)

/-- Prime list for shard `19`. -/
def group_19 : List ℕ := [7583, 7603, 7673, 7687, 7753, 7823, 7853, 7867]

/-- Every prime in shard `19` satisfies `Covered r`. -/
theorem covered_group_19 {r : ℕ} (hr : r ∈ group_19) : Covered r := by
  simp only [group_19, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_7583
  · exact covered_7603
  · exact covered_7673
  · exact covered_7687
  · exact covered_7753
  · exact covered_7823
  · exact covered_7853
  · exact covered_7867

end GenFermat.FiveFive.All

end
