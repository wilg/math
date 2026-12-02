/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 18/29 (`7433 .. 7577`)

Checks `8` primes (`sum r = 60074`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `7433` passes all five tests (`g = 3`). -/
theorem covered_7433 : Covered 7433 :=
  covered_of_fastCoveredBool (r := 7433) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `7457` passes all five tests (`g = 3`). -/
theorem covered_7457 : Covered 7457 :=
  covered_of_fastCoveredBool (r := 7457) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `7487` passes all five tests (`g = 5`). -/
theorem covered_7487 : Covered 7487 :=
  covered_of_fastCoveredBool (r := 7487) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `7507` passes all five tests (`g = 2`). -/
theorem covered_7507 : Covered 7507 :=
  covered_of_fastCoveredBool (r := 7507) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7517` passes all five tests (`g = 2`). -/
theorem covered_7517 : Covered 7517 :=
  covered_of_fastCoveredBool (r := 7517) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7523` passes all five tests (`g = 2`). -/
theorem covered_7523 : Covered 7523 :=
  covered_of_fastCoveredBool (r := 7523) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7573` passes all five tests (`g = 2`). -/
theorem covered_7573 : Covered 7573 :=
  covered_of_fastCoveredBool (r := 7573) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7577` passes all five tests (`g = 3`). -/
theorem covered_7577 : Covered 7577 :=
  covered_of_fastCoveredBool (r := 7577) (g := 3) (by decide +kernel)

/-- Prime list for shard `18`. -/
def group_18 : List ℕ := [7433, 7457, 7487, 7507, 7517, 7523, 7573, 7577]

/-- Every prime in shard `18` satisfies `Covered r`. -/
theorem covered_group_18 {r : ℕ} (hr : r ∈ group_18) : Covered r := by
  simp only [group_18, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_7433
  · exact covered_7457
  · exact covered_7487
  · exact covered_7507
  · exact covered_7517
  · exact covered_7523
  · exact covered_7573
  · exact covered_7577

end GenFermat.FiveFive.All

end
