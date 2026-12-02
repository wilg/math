/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 27/29 (`9547 .. 9743`)

Checks `6` primes (`sum r = 57956`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `9547` passes all five tests (`g = 2`). -/
theorem covered_9547 : Covered 9547 :=
  covered_of_fastCoveredBool (r := 9547) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9613` passes all five tests (`g = 2`). -/
theorem covered_9613 : Covered 9613 :=
  covered_of_fastCoveredBool (r := 9613) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9643` passes all five tests (`g = 2`). -/
theorem covered_9643 : Covered 9643 :=
  covered_of_fastCoveredBool (r := 9643) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9677` passes all five tests (`g = 2`). -/
theorem covered_9677 : Covered 9677 :=
  covered_of_fastCoveredBool (r := 9677) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9733` passes all five tests (`g = 2`). -/
theorem covered_9733 : Covered 9733 :=
  covered_of_fastCoveredBool (r := 9733) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9743` passes all five tests (`g = 5`). -/
theorem covered_9743 : Covered 9743 :=
  covered_of_fastCoveredBool (r := 9743) (g := 5) (by decide +kernel)

/-- Prime list for shard `27`. -/
def group_27 : List ℕ := [9547, 9613, 9643, 9677, 9733, 9743]

/-- Every prime in shard `27` satisfies `Covered r`. -/
theorem covered_group_27 {r : ℕ} (hr : r ∈ group_27) : Covered r := by
  simp only [group_27, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_9547
  · exact covered_9613
  · exact covered_9643
  · exact covered_9677
  · exact covered_9733
  · exact covered_9743

end GenFermat.FiveFive.All

end
