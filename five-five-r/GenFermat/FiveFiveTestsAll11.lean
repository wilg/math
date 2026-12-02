/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 11/29 (`5407 .. 5573`)

Checks `11` primes (`sum r = 60267`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `5407` passes all five tests (`g = 3`). -/
theorem covered_5407 : Covered 5407 :=
  covered_of_fastCoveredBool (r := 5407) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `5413` passes all five tests (`g = 5`). -/
theorem covered_5413 : Covered 5413 :=
  covered_of_fastCoveredBool (r := 5413) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `5417` passes all five tests (`g = 3`). -/
theorem covered_5417 : Covered 5417 :=
  covered_of_fastCoveredBool (r := 5417) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `5437` passes all five tests (`g = 5`). -/
theorem covered_5437 : Covered 5437 :=
  covered_of_fastCoveredBool (r := 5437) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `5443` passes all five tests (`g = 2`). -/
theorem covered_5443 : Covered 5443 :=
  covered_of_fastCoveredBool (r := 5443) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `5483` passes all five tests (`g = 2`). -/
theorem covered_5483 : Covered 5483 :=
  covered_of_fastCoveredBool (r := 5483) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `5503` passes all five tests (`g = 3`). -/
theorem covered_5503 : Covered 5503 :=
  covered_of_fastCoveredBool (r := 5503) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `5507` passes all five tests (`g = 2`). -/
theorem covered_5507 : Covered 5507 :=
  covered_of_fastCoveredBool (r := 5507) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `5527` passes all five tests (`g = 5`). -/
theorem covered_5527 : Covered 5527 :=
  covered_of_fastCoveredBool (r := 5527) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `5557` passes all five tests (`g = 2`). -/
theorem covered_5557 : Covered 5557 :=
  covered_of_fastCoveredBool (r := 5557) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `5573` passes all five tests (`g = 2`). -/
theorem covered_5573 : Covered 5573 :=
  covered_of_fastCoveredBool (r := 5573) (g := 2) (by decide +kernel)

/-- Prime list for shard `11`. -/
def group_11 : List ℕ := [5407, 5413, 5417, 5437, 5443, 5483, 5503, 5507, 5527, 5557, 5573]

/-- Every prime in shard `11` satisfies `Covered r`. -/
theorem covered_group_11 {r : ℕ} (hr : r ∈ group_11) : Covered r := by
  simp only [group_11, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_5407
  · exact covered_5413
  · exact covered_5417
  · exact covered_5437
  · exact covered_5443
  · exact covered_5483
  · exact covered_5503
  · exact covered_5507
  · exact covered_5527
  · exact covered_5557
  · exact covered_5573

end GenFermat.FiveFive.All

end
