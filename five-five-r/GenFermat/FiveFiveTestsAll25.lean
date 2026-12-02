/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 25/29 (`9157 .. 9337`)

Checks `7` primes (`sum r = 64673`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `9157` passes all five tests (`g = 6`). -/
theorem covered_9157 : Covered 9157 :=
  covered_of_fastCoveredBool (r := 9157) (g := 6) (by decide +kernel)

/-- Kernel-checked verification that `9173` passes all five tests (`g = 2`). -/
theorem covered_9173 : Covered 9173 :=
  covered_of_fastCoveredBool (r := 9173) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9203` passes all five tests (`g = 2`). -/
theorem covered_9203 : Covered 9203 :=
  covered_of_fastCoveredBool (r := 9203) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9227` passes all five tests (`g = 2`). -/
theorem covered_9227 : Covered 9227 :=
  covered_of_fastCoveredBool (r := 9227) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9283` passes all five tests (`g = 2`). -/
theorem covered_9283 : Covered 9283 :=
  covered_of_fastCoveredBool (r := 9283) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9293` passes all five tests (`g = 2`). -/
theorem covered_9293 : Covered 9293 :=
  covered_of_fastCoveredBool (r := 9293) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9337` passes all five tests (`g = 5`). -/
theorem covered_9337 : Covered 9337 :=
  covered_of_fastCoveredBool (r := 9337) (g := 5) (by decide +kernel)

/-- Prime list for shard `25`. -/
def group_25 : List ℕ := [9157, 9173, 9203, 9227, 9283, 9293, 9337]

/-- Every prime in shard `25` satisfies `Covered r`. -/
theorem covered_group_25 {r : ℕ} (hr : r ∈ group_25) : Covered r := by
  simp only [group_25, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_9157
  · exact covered_9173
  · exact covered_9203
  · exact covered_9227
  · exact covered_9283
  · exact covered_9293
  · exact covered_9337

end GenFermat.FiveFive.All

end
