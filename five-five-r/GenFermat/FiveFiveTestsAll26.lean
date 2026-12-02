/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 26/29 (`9377 .. 9533`)

Checks `6` primes (`sum r = 56710`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `9377` passes all five tests (`g = 3`). -/
theorem covered_9377 : Covered 9377 :=
  covered_of_fastCoveredBool (r := 9377) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `9433` passes all five tests (`g = 5`). -/
theorem covered_9433 : Covered 9433 :=
  covered_of_fastCoveredBool (r := 9433) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `9437` passes all five tests (`g = 2`). -/
theorem covered_9437 : Covered 9437 :=
  covered_of_fastCoveredBool (r := 9437) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9463` passes all five tests (`g = 3`). -/
theorem covered_9463 : Covered 9463 :=
  covered_of_fastCoveredBool (r := 9463) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `9467` passes all five tests (`g = 2`). -/
theorem covered_9467 : Covered 9467 :=
  covered_of_fastCoveredBool (r := 9467) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9533` passes all five tests (`g = 2`). -/
theorem covered_9533 : Covered 9533 :=
  covered_of_fastCoveredBool (r := 9533) (g := 2) (by decide +kernel)

/-- Prime list for shard `26`. -/
def group_26 : List ℕ := [9377, 9433, 9437, 9463, 9467, 9533]

/-- Every prime in shard `26` satisfies `Covered r`. -/
theorem covered_group_26 {r : ℕ} (hr : r ∈ group_26) : Covered r := by
  simp only [group_26, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_9377
  · exact covered_9433
  · exact covered_9437
  · exact covered_9463
  · exact covered_9467
  · exact covered_9533

end GenFermat.FiveFive.All

end
