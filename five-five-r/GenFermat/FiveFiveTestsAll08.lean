/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 08/29 (`4363 .. 4603`)

Checks `14` primes (`sum r = 63040`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `4363` passes all five tests (`g = 2`). -/
theorem covered_4363 : Covered 4363 :=
  covered_of_fastCoveredBool (r := 4363) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4397` passes all five tests (`g = 2`). -/
theorem covered_4397 : Covered 4397 :=
  covered_of_fastCoveredBool (r := 4397) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4423` passes all five tests (`g = 3`). -/
theorem covered_4423 : Covered 4423 :=
  covered_of_fastCoveredBool (r := 4423) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `4447` passes all five tests (`g = 3`). -/
theorem covered_4447 : Covered 4447 :=
  covered_of_fastCoveredBool (r := 4447) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `4483` passes all five tests (`g = 2`). -/
theorem covered_4483 : Covered 4483 :=
  covered_of_fastCoveredBool (r := 4483) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4493` passes all five tests (`g = 2`). -/
theorem covered_4493 : Covered 4493 :=
  covered_of_fastCoveredBool (r := 4493) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4507` passes all five tests (`g = 2`). -/
theorem covered_4507 : Covered 4507 :=
  covered_of_fastCoveredBool (r := 4507) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4513` passes all five tests (`g = 7`). -/
theorem covered_4513 : Covered 4513 :=
  covered_of_fastCoveredBool (r := 4513) (g := 7) (by decide +kernel)

/-- Kernel-checked verification that `4517` passes all five tests (`g = 2`). -/
theorem covered_4517 : Covered 4517 :=
  covered_of_fastCoveredBool (r := 4517) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4547` passes all five tests (`g = 2`). -/
theorem covered_4547 : Covered 4547 :=
  covered_of_fastCoveredBool (r := 4547) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4567` passes all five tests (`g = 3`). -/
theorem covered_4567 : Covered 4567 :=
  covered_of_fastCoveredBool (r := 4567) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `4583` passes all five tests (`g = 5`). -/
theorem covered_4583 : Covered 4583 :=
  covered_of_fastCoveredBool (r := 4583) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `4597` passes all five tests (`g = 5`). -/
theorem covered_4597 : Covered 4597 :=
  covered_of_fastCoveredBool (r := 4597) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `4603` passes all five tests (`g = 2`). -/
theorem covered_4603 : Covered 4603 :=
  covered_of_fastCoveredBool (r := 4603) (g := 2) (by decide +kernel)

/-- Prime list for shard `08`. -/
def group_08 : List ℕ := [4363, 4397, 4423, 4447, 4483, 4493, 4507, 4513, 4517, 4547, 4567, 4583, 4597, 4603]

/-- Every prime in shard `08` satisfies `Covered r`. -/
theorem covered_group_08 {r : ℕ} (hr : r ∈ group_08) : Covered r := by
  simp only [group_08, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_4363
  · exact covered_4397
  · exact covered_4423
  · exact covered_4447
  · exact covered_4483
  · exact covered_4493
  · exact covered_4507
  · exact covered_4513
  · exact covered_4517
  · exact covered_4547
  · exact covered_4567
  · exact covered_4583
  · exact covered_4597
  · exact covered_4603

end GenFermat.FiveFive.All

end
