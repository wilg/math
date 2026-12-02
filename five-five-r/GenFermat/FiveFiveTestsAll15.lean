/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 15/29 (`6637 .. 6823`)

Checks `9` primes (`sum r = 60555`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `6637` passes all five tests (`g = 2`). -/
theorem covered_6637 : Covered 6637 :=
  covered_of_fastCoveredBool (r := 6637) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6653` passes all five tests (`g = 2`). -/
theorem covered_6653 : Covered 6653 :=
  covered_of_fastCoveredBool (r := 6653) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6673` passes all five tests (`g = 5`). -/
theorem covered_6673 : Covered 6673 :=
  covered_of_fastCoveredBool (r := 6673) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `6703` passes all five tests (`g = 5`). -/
theorem covered_6703 : Covered 6703 :=
  covered_of_fastCoveredBool (r := 6703) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `6733` passes all five tests (`g = 2`). -/
theorem covered_6733 : Covered 6733 :=
  covered_of_fastCoveredBool (r := 6733) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6737` passes all five tests (`g = 3`). -/
theorem covered_6737 : Covered 6737 :=
  covered_of_fastCoveredBool (r := 6737) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `6793` passes all five tests (`g = 10`). -/
theorem covered_6793 : Covered 6793 :=
  covered_of_fastCoveredBool (r := 6793) (g := 10) (by decide +kernel)

/-- Kernel-checked verification that `6803` passes all five tests (`g = 2`). -/
theorem covered_6803 : Covered 6803 :=
  covered_of_fastCoveredBool (r := 6803) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6823` passes all five tests (`g = 3`). -/
theorem covered_6823 : Covered 6823 :=
  covered_of_fastCoveredBool (r := 6823) (g := 3) (by decide +kernel)

/-- Prime list for shard `15`. -/
def group_15 : List ℕ := [6637, 6653, 6673, 6703, 6733, 6737, 6793, 6803, 6823]

/-- Every prime in shard `15` satisfies `Covered r`. -/
theorem covered_group_15 {r : ℕ} (hr : r ∈ group_15) : Covered r := by
  simp only [group_15, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_6637
  · exact covered_6653
  · exact covered_6673
  · exact covered_6703
  · exact covered_6733
  · exact covered_6737
  · exact covered_6793
  · exact covered_6803
  · exact covered_6823

end GenFermat.FiveFive.All

end
