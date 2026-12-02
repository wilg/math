/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 28/29 (`9767 .. 9857`)

Checks `6` primes (`sum r = 58864`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `9767` passes all five tests (`g = 5`). -/
theorem covered_9767 : Covered 9767 :=
  covered_of_fastCoveredBool (r := 9767) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `9787` passes all five tests (`g = 3`). -/
theorem covered_9787 : Covered 9787 :=
  covered_of_fastCoveredBool (r := 9787) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `9803` passes all five tests (`g = 2`). -/
theorem covered_9803 : Covered 9803 :=
  covered_of_fastCoveredBool (r := 9803) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9817` passes all five tests (`g = 5`). -/
theorem covered_9817 : Covered 9817 :=
  covered_of_fastCoveredBool (r := 9817) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `9833` passes all five tests (`g = 3`). -/
theorem covered_9833 : Covered 9833 :=
  covered_of_fastCoveredBool (r := 9833) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `9857` passes all five tests (`g = 5`). -/
theorem covered_9857 : Covered 9857 :=
  covered_of_fastCoveredBool (r := 9857) (g := 5) (by decide +kernel)

/-- Prime list for shard `28`. -/
def group_28 : List ℕ := [9767, 9787, 9803, 9817, 9833, 9857]

/-- Every prime in shard `28` satisfies `Covered r`. -/
theorem covered_group_28 {r : ℕ} (hr : r ∈ group_28) : Covered r := by
  simp only [group_28, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_9767
  · exact covered_9787
  · exact covered_9803
  · exact covered_9817
  · exact covered_9833
  · exact covered_9857

end GenFermat.FiveFive.All

end
