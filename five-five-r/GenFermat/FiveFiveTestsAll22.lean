/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 22/29 (`8363 .. 8623`)

Checks `7` primes (`sum r = 59399`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `8363` passes all five tests (`g = 2`). -/
theorem covered_8363 : Covered 8363 :=
  covered_of_fastCoveredBool (r := 8363) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `8377` passes all five tests (`g = 5`). -/
theorem covered_8377 : Covered 8377 :=
  covered_of_fastCoveredBool (r := 8377) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `8423` passes all five tests (`g = 5`). -/
theorem covered_8423 : Covered 8423 :=
  covered_of_fastCoveredBool (r := 8423) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `8513` passes all five tests (`g = 5`). -/
theorem covered_8513 : Covered 8513 :=
  covered_of_fastCoveredBool (r := 8513) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `8537` passes all five tests (`g = 3`). -/
theorem covered_8537 : Covered 8537 :=
  covered_of_fastCoveredBool (r := 8537) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `8563` passes all five tests (`g = 2`). -/
theorem covered_8563 : Covered 8563 :=
  covered_of_fastCoveredBool (r := 8563) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `8623` passes all five tests (`g = 3`). -/
theorem covered_8623 : Covered 8623 :=
  covered_of_fastCoveredBool (r := 8623) (g := 3) (by decide +kernel)

/-- Prime list for shard `22`. -/
def group_22 : List ℕ := [8363, 8377, 8423, 8513, 8537, 8563, 8623]

/-- Every prime in shard `22` satisfies `Covered r`. -/
theorem covered_group_22 {r : ℕ} (hr : r ∈ group_22) : Covered r := by
  simp only [group_22, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_8363
  · exact covered_8377
  · exact covered_8423
  · exact covered_8513
  · exact covered_8537
  · exact covered_8563
  · exact covered_8623

end GenFermat.FiveFive.All

end
