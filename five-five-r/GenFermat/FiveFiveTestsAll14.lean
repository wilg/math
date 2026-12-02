/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 14/29 (`6317 .. 6607`)

Checks `10` primes (`sum r = 64384`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `6317` passes all five tests (`g = 2`). -/
theorem covered_6317 : Covered 6317 :=
  covered_of_fastCoveredBool (r := 6317) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6337` passes all five tests (`g = 10`). -/
theorem covered_6337 : Covered 6337 :=
  covered_of_fastCoveredBool (r := 6337) (g := 10) (by decide +kernel)

/-- Kernel-checked verification that `6343` passes all five tests (`g = 3`). -/
theorem covered_6343 : Covered 6343 :=
  covered_of_fastCoveredBool (r := 6343) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `6367` passes all five tests (`g = 3`). -/
theorem covered_6367 : Covered 6367 :=
  covered_of_fastCoveredBool (r := 6367) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `6397` passes all five tests (`g = 2`). -/
theorem covered_6397 : Covered 6397 :=
  covered_of_fastCoveredBool (r := 6397) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6427` passes all five tests (`g = 3`). -/
theorem covered_6427 : Covered 6427 :=
  covered_of_fastCoveredBool (r := 6427) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `6473` passes all five tests (`g = 3`). -/
theorem covered_6473 : Covered 6473 :=
  covered_of_fastCoveredBool (r := 6473) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `6553` passes all five tests (`g = 10`). -/
theorem covered_6553 : Covered 6553 :=
  covered_of_fastCoveredBool (r := 6553) (g := 10) (by decide +kernel)

/-- Kernel-checked verification that `6563` passes all five tests (`g = 5`). -/
theorem covered_6563 : Covered 6563 :=
  covered_of_fastCoveredBool (r := 6563) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `6607` passes all five tests (`g = 3`). -/
theorem covered_6607 : Covered 6607 :=
  covered_of_fastCoveredBool (r := 6607) (g := 3) (by decide +kernel)

/-- Prime list for shard `14`. -/
def group_14 : List ℕ := [6317, 6337, 6343, 6367, 6397, 6427, 6473, 6553, 6563, 6607]

/-- Every prime in shard `14` satisfies `Covered r`. -/
theorem covered_group_14 {r : ℕ} (hr : r ∈ group_14) : Covered r := by
  simp only [group_14, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_6317
  · exact covered_6337
  · exact covered_6343
  · exact covered_6367
  · exact covered_6397
  · exact covered_6427
  · exact covered_6473
  · exact covered_6553
  · exact covered_6563
  · exact covered_6607

end GenFermat.FiveFive.All

end
