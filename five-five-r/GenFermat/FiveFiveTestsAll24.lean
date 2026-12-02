/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 24/29 (`8803 .. 9133`)

Checks `7` primes (`sum r = 62389`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `8803` passes all five tests (`g = 2`). -/
theorem covered_8803 : Covered 8803 :=
  covered_of_fastCoveredBool (r := 8803) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `8807` passes all five tests (`g = 5`). -/
theorem covered_8807 : Covered 8807 :=
  covered_of_fastCoveredBool (r := 8807) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `8867` passes all five tests (`g = 2`). -/
theorem covered_8867 : Covered 8867 :=
  covered_of_fastCoveredBool (r := 8867) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `8893` passes all five tests (`g = 5`). -/
theorem covered_8893 : Covered 8893 :=
  covered_of_fastCoveredBool (r := 8893) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `8923` passes all five tests (`g = 2`). -/
theorem covered_8923 : Covered 8923 :=
  covered_of_fastCoveredBool (r := 8923) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `8963` passes all five tests (`g = 2`). -/
theorem covered_8963 : Covered 8963 :=
  covered_of_fastCoveredBool (r := 8963) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9133` passes all five tests (`g = 6`). -/
theorem covered_9133 : Covered 9133 :=
  covered_of_fastCoveredBool (r := 9133) (g := 6) (by decide +kernel)

/-- Prime list for shard `24`. -/
def group_24 : List ℕ := [8803, 8807, 8867, 8893, 8923, 8963, 9133]

/-- Every prime in shard `24` satisfies `Covered r`. -/
theorem covered_group_24 {r : ℕ} (hr : r ∈ group_24) : Covered r := by
  simp only [group_24, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_8803
  · exact covered_8807
  · exact covered_8867
  · exact covered_8893
  · exact covered_8923
  · exact covered_8963
  · exact covered_9133

end GenFermat.FiveFive.All

end
