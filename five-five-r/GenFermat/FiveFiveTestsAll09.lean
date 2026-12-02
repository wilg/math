/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 09/29 (`4637 .. 4987`)

Checks `13` primes (`sum r = 62333`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `4637` passes all five tests (`g = 2`). -/
theorem covered_4637 : Covered 4637 :=
  covered_of_fastCoveredBool (r := 4637) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4657` passes all five tests (`g = 15`). -/
theorem covered_4657 : Covered 4657 :=
  covered_of_fastCoveredBool (r := 4657) (g := 15) (by decide +kernel)

/-- Kernel-checked verification that `4663` passes all five tests (`g = 3`). -/
theorem covered_4663 : Covered 4663 :=
  covered_of_fastCoveredBool (r := 4663) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `4673` passes all five tests (`g = 3`). -/
theorem covered_4673 : Covered 4673 :=
  covered_of_fastCoveredBool (r := 4673) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `4733` passes all five tests (`g = 5`). -/
theorem covered_4733 : Covered 4733 :=
  covered_of_fastCoveredBool (r := 4733) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `4783` passes all five tests (`g = 6`). -/
theorem covered_4783 : Covered 4783 :=
  covered_of_fastCoveredBool (r := 4783) (g := 6) (by decide +kernel)

/-- Kernel-checked verification that `4787` passes all five tests (`g = 2`). -/
theorem covered_4787 : Covered 4787 :=
  covered_of_fastCoveredBool (r := 4787) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4813` passes all five tests (`g = 2`). -/
theorem covered_4813 : Covered 4813 :=
  covered_of_fastCoveredBool (r := 4813) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4817` passes all five tests (`g = 3`). -/
theorem covered_4817 : Covered 4817 :=
  covered_of_fastCoveredBool (r := 4817) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `4877` passes all five tests (`g = 2`). -/
theorem covered_4877 : Covered 4877 :=
  covered_of_fastCoveredBool (r := 4877) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4933` passes all five tests (`g = 2`). -/
theorem covered_4933 : Covered 4933 :=
  covered_of_fastCoveredBool (r := 4933) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4973` passes all five tests (`g = 2`). -/
theorem covered_4973 : Covered 4973 :=
  covered_of_fastCoveredBool (r := 4973) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4987` passes all five tests (`g = 2`). -/
theorem covered_4987 : Covered 4987 :=
  covered_of_fastCoveredBool (r := 4987) (g := 2) (by decide +kernel)

/-- Prime list for shard `09`. -/
def group_09 : List ℕ := [4637, 4657, 4663, 4673, 4733, 4783, 4787, 4813, 4817, 4877, 4933, 4973, 4987]

/-- Every prime in shard `09` satisfies `Covered r`. -/
theorem covered_group_09 {r : ℕ} (hr : r ∈ group_09) : Covered r := by
  simp only [group_09, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_4637
  · exact covered_4657
  · exact covered_4663
  · exact covered_4673
  · exact covered_4733
  · exact covered_4783
  · exact covered_4787
  · exact covered_4813
  · exact covered_4817
  · exact covered_4877
  · exact covered_4933
  · exact covered_4973
  · exact covered_4987

end GenFermat.FiveFive.All

end
