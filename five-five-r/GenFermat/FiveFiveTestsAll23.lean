/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 23/29 (`8627 .. 8783`)

Checks `7` primes (`sum r = 61023`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `8627` passes all five tests (`g = 2`). -/
theorem covered_8627 : Covered 8627 :=
  covered_of_fastCoveredBool (r := 8627) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `8663` passes all five tests (`g = 5`). -/
theorem covered_8663 : Covered 8663 :=
  covered_of_fastCoveredBool (r := 8663) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `8713` passes all five tests (`g = 5`). -/
theorem covered_8713 : Covered 8713 :=
  covered_of_fastCoveredBool (r := 8713) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `8737` passes all five tests (`g = 5`). -/
theorem covered_8737 : Covered 8737 :=
  covered_of_fastCoveredBool (r := 8737) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `8747` passes all five tests (`g = 2`). -/
theorem covered_8747 : Covered 8747 :=
  covered_of_fastCoveredBool (r := 8747) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `8753` passes all five tests (`g = 3`). -/
theorem covered_8753 : Covered 8753 :=
  covered_of_fastCoveredBool (r := 8753) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `8783` passes all five tests (`g = 5`). -/
theorem covered_8783 : Covered 8783 :=
  covered_of_fastCoveredBool (r := 8783) (g := 5) (by decide +kernel)

/-- Prime list for shard `23`. -/
def group_23 : List ℕ := [8627, 8663, 8713, 8737, 8747, 8753, 8783]

/-- Every prime in shard `23` satisfies `Covered r`. -/
theorem covered_group_23 {r : ℕ} (hr : r ∈ group_23) : Covered r := by
  simp only [group_23, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_8627
  · exact covered_8663
  · exact covered_8713
  · exact covered_8737
  · exact covered_8747
  · exact covered_8753
  · exact covered_8783

end GenFermat.FiveFive.All

end
