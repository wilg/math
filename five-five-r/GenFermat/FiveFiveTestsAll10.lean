/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 10/29 (`4993 .. 5387`)

Checks `12` primes (`sum r = 62162`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `4993` passes all five tests (`g = 5`). -/
theorem covered_4993 : Covered 4993 :=
  covered_of_fastCoveredBool (r := 4993) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `5003` passes all five tests (`g = 2`). -/
theorem covered_5003 : Covered 5003 :=
  covered_of_fastCoveredBool (r := 5003) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `5023` passes all five tests (`g = 3`). -/
theorem covered_5023 : Covered 5023 :=
  covered_of_fastCoveredBool (r := 5023) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `5087` passes all five tests (`g = 5`). -/
theorem covered_5087 : Covered 5087 :=
  covered_of_fastCoveredBool (r := 5087) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `5113` passes all five tests (`g = 19`). -/
theorem covered_5113 : Covered 5113 :=
  covered_of_fastCoveredBool (r := 5113) (g := 19) (by decide +kernel)

/-- Kernel-checked verification that `5153` passes all five tests (`g = 5`). -/
theorem covered_5153 : Covered 5153 :=
  covered_of_fastCoveredBool (r := 5153) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `5167` passes all five tests (`g = 6`). -/
theorem covered_5167 : Covered 5167 :=
  covered_of_fastCoveredBool (r := 5167) (g := 6) (by decide +kernel)

/-- Kernel-checked verification that `5233` passes all five tests (`g = 10`). -/
theorem covered_5233 : Covered 5233 :=
  covered_of_fastCoveredBool (r := 5233) (g := 10) (by decide +kernel)

/-- Kernel-checked verification that `5323` passes all five tests (`g = 5`). -/
theorem covered_5323 : Covered 5323 :=
  covered_of_fastCoveredBool (r := 5323) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `5333` passes all five tests (`g = 2`). -/
theorem covered_5333 : Covered 5333 :=
  covered_of_fastCoveredBool (r := 5333) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `5347` passes all five tests (`g = 3`). -/
theorem covered_5347 : Covered 5347 :=
  covered_of_fastCoveredBool (r := 5347) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `5387` passes all five tests (`g = 2`). -/
theorem covered_5387 : Covered 5387 :=
  covered_of_fastCoveredBool (r := 5387) (g := 2) (by decide +kernel)

/-- Prime list for shard `10`. -/
def group_10 : List ℕ := [4993, 5003, 5023, 5087, 5113, 5153, 5167, 5233, 5323, 5333, 5347, 5387]

/-- Every prime in shard `10` satisfies `Covered r`. -/
theorem covered_group_10 {r : ℕ} (hr : r ∈ group_10) : Covered r := by
  simp only [group_10, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_4993
  · exact covered_5003
  · exact covered_5023
  · exact covered_5087
  · exact covered_5113
  · exact covered_5153
  · exact covered_5167
  · exact covered_5233
  · exact covered_5323
  · exact covered_5333
  · exact covered_5347
  · exact covered_5387

end GenFermat.FiveFive.All

end
