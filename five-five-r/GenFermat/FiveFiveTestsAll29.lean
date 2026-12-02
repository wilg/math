/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 29/29 (`9887 .. 9973`)

Checks `4` primes (`sum r = 39690`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `9887` passes all five tests (`g = 5`). -/
theorem covered_9887 : Covered 9887 :=
  covered_of_fastCoveredBool (r := 9887) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `9907` passes all five tests (`g = 2`). -/
theorem covered_9907 : Covered 9907 :=
  covered_of_fastCoveredBool (r := 9907) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9923` passes all five tests (`g = 2`). -/
theorem covered_9923 : Covered 9923 :=
  covered_of_fastCoveredBool (r := 9923) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `9973` passes all five tests (`g = 11`). -/
theorem covered_9973 : Covered 9973 :=
  covered_of_fastCoveredBool (r := 9973) (g := 11) (by decide +kernel)

/-- Prime list for shard `29`. -/
def group_29 : List ℕ := [9887, 9907, 9923, 9973]

/-- Every prime in shard `29` satisfies `Covered r`. -/
theorem covered_group_29 {r : ℕ} (hr : r ∈ group_29) : Covered r := by
  simp only [group_29, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact covered_9887
  · exact covered_9907
  · exact covered_9923
  · exact covered_9973

end GenFermat.FiveFive.All

end
