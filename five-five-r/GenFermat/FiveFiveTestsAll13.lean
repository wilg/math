/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 13/29 (`6073 .. 6277`)

Checks `10` primes (`sum r = 61956`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `6073` passes all five tests (`g = 10`). -/
theorem covered_6073 : Covered 6073 :=
  covered_of_fastCoveredBool (r := 6073) (g := 10) (by decide +kernel)

/-- Kernel-checked verification that `6133` passes all five tests (`g = 5`). -/
theorem covered_6133 : Covered 6133 :=
  covered_of_fastCoveredBool (r := 6133) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `6143` passes all five tests (`g = 5`). -/
theorem covered_6143 : Covered 6143 :=
  covered_of_fastCoveredBool (r := 6143) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `6163` passes all five tests (`g = 3`). -/
theorem covered_6163 : Covered 6163 :=
  covered_of_fastCoveredBool (r := 6163) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `6197` passes all five tests (`g = 2`). -/
theorem covered_6197 : Covered 6197 :=
  covered_of_fastCoveredBool (r := 6197) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6203` passes all five tests (`g = 2`). -/
theorem covered_6203 : Covered 6203 :=
  covered_of_fastCoveredBool (r := 6203) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6247` passes all five tests (`g = 5`). -/
theorem covered_6247 : Covered 6247 :=
  covered_of_fastCoveredBool (r := 6247) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `6257` passes all five tests (`g = 3`). -/
theorem covered_6257 : Covered 6257 :=
  covered_of_fastCoveredBool (r := 6257) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `6263` passes all five tests (`g = 5`). -/
theorem covered_6263 : Covered 6263 :=
  covered_of_fastCoveredBool (r := 6263) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `6277` passes all five tests (`g = 2`). -/
theorem covered_6277 : Covered 6277 :=
  covered_of_fastCoveredBool (r := 6277) (g := 2) (by decide +kernel)

/-- Prime list for shard `13`. -/
def group_13 : List ℕ := [6073, 6133, 6143, 6163, 6197, 6203, 6247, 6257, 6263, 6277]

/-- Every prime in shard `13` satisfies `Covered r`. -/
theorem covered_group_13 {r : ℕ} (hr : r ∈ group_13) : Covered r := by
  simp only [group_13, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_6073
  · exact covered_6133
  · exact covered_6143
  · exact covered_6163
  · exact covered_6197
  · exact covered_6203
  · exact covered_6247
  · exact covered_6257
  · exact covered_6263
  · exact covered_6277

end GenFermat.FiveFive.All

end
