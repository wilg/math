/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 17/29 (`7187 .. 7393`)

Checks `8` primes (`sum r = 58106`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `7187` passes all five tests (`g = 2`). -/
theorem covered_7187 : Covered 7187 :=
  covered_of_fastCoveredBool (r := 7187) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7193` passes all five tests (`g = 3`). -/
theorem covered_7193 : Covered 7193 :=
  covered_of_fastCoveredBool (r := 7193) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `7213` passes all five tests (`g = 5`). -/
theorem covered_7213 : Covered 7213 :=
  covered_of_fastCoveredBool (r := 7213) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `7243` passes all five tests (`g = 2`). -/
theorem covered_7243 : Covered 7243 :=
  covered_of_fastCoveredBool (r := 7243) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7247` passes all five tests (`g = 5`). -/
theorem covered_7247 : Covered 7247 :=
  covered_of_fastCoveredBool (r := 7247) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `7297` passes all five tests (`g = 5`). -/
theorem covered_7297 : Covered 7297 :=
  covered_of_fastCoveredBool (r := 7297) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `7333` passes all five tests (`g = 6`). -/
theorem covered_7333 : Covered 7333 :=
  covered_of_fastCoveredBool (r := 7333) (g := 6) (by decide +kernel)

/-- Kernel-checked verification that `7393` passes all five tests (`g = 5`). -/
theorem covered_7393 : Covered 7393 :=
  covered_of_fastCoveredBool (r := 7393) (g := 5) (by decide +kernel)

/-- Prime list for shard `17`. -/
def group_17 : List ℕ := [7187, 7193, 7213, 7243, 7247, 7297, 7333, 7393]

/-- Every prime in shard `17` satisfies `Covered r`. -/
theorem covered_group_17 {r : ℕ} (hr : r ∈ group_17) : Covered r := by
  simp only [group_17, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_7187
  · exact covered_7193
  · exact covered_7213
  · exact covered_7243
  · exact covered_7247
  · exact covered_7297
  · exact covered_7333
  · exact covered_7393

end GenFermat.FiveFive.All

end
