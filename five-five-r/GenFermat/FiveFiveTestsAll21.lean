/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 21/29 (`8117 .. 8353`)

Checks `7` primes (`sum r = 57727`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `8117` passes all five tests (`g = 2`). -/
theorem covered_8117 : Covered 8117 :=
  covered_of_fastCoveredBool (r := 8117) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `8167` passes all five tests (`g = 3`). -/
theorem covered_8167 : Covered 8167 :=
  covered_of_fastCoveredBool (r := 8167) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `8233` passes all five tests (`g = 10`). -/
theorem covered_8233 : Covered 8233 :=
  covered_of_fastCoveredBool (r := 8233) (g := 10) (by decide +kernel)

/-- Kernel-checked verification that `8273` passes all five tests (`g = 3`). -/
theorem covered_8273 : Covered 8273 :=
  covered_of_fastCoveredBool (r := 8273) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `8287` passes all five tests (`g = 3`). -/
theorem covered_8287 : Covered 8287 :=
  covered_of_fastCoveredBool (r := 8287) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `8297` passes all five tests (`g = 3`). -/
theorem covered_8297 : Covered 8297 :=
  covered_of_fastCoveredBool (r := 8297) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `8353` passes all five tests (`g = 5`). -/
theorem covered_8353 : Covered 8353 :=
  covered_of_fastCoveredBool (r := 8353) (g := 5) (by decide +kernel)

/-- Prime list for shard `21`. -/
def group_21 : List ℕ := [8117, 8167, 8233, 8273, 8287, 8297, 8353]

/-- Every prime in shard `21` satisfies `Covered r`. -/
theorem covered_group_21 {r : ℕ} (hr : r ∈ group_21) : Covered r := by
  simp only [group_21, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_8117
  · exact covered_8167
  · exact covered_8233
  · exact covered_8273
  · exact covered_8287
  · exact covered_8297
  · exact covered_8353

end GenFermat.FiveFive.All

end
