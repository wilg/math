/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 06/29 (`3457 .. 3863`)

Checks `17` primes (`sum r = 62243`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `3457` passes all five tests (`g = 7`). -/
theorem covered_3457 : Covered 3457 :=
  covered_of_fastCoveredBool (r := 3457) (g := 7) (by decide +kernel)

/-- Kernel-checked verification that `3463` passes all five tests (`g = 3`). -/
theorem covered_3463 : Covered 3463 :=
  covered_of_fastCoveredBool (r := 3463) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `3527` passes all five tests (`g = 5`). -/
theorem covered_3527 : Covered 3527 :=
  covered_of_fastCoveredBool (r := 3527) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3533` passes all five tests (`g = 2`). -/
theorem covered_3533 : Covered 3533 :=
  covered_of_fastCoveredBool (r := 3533) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3547` passes all five tests (`g = 2`). -/
theorem covered_3547 : Covered 3547 :=
  covered_of_fastCoveredBool (r := 3547) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3557` passes all five tests (`g = 2`). -/
theorem covered_3557 : Covered 3557 :=
  covered_of_fastCoveredBool (r := 3557) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3583` passes all five tests (`g = 3`). -/
theorem covered_3583 : Covered 3583 :=
  covered_of_fastCoveredBool (r := 3583) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `3593` passes all five tests (`g = 3`). -/
theorem covered_3593 : Covered 3593 :=
  covered_of_fastCoveredBool (r := 3593) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `3623` passes all five tests (`g = 5`). -/
theorem covered_3623 : Covered 3623 :=
  covered_of_fastCoveredBool (r := 3623) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3637` passes all five tests (`g = 2`). -/
theorem covered_3637 : Covered 3637 :=
  covered_of_fastCoveredBool (r := 3637) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3767` passes all five tests (`g = 5`). -/
theorem covered_3767 : Covered 3767 :=
  covered_of_fastCoveredBool (r := 3767) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3793` passes all five tests (`g = 5`). -/
theorem covered_3793 : Covered 3793 :=
  covered_of_fastCoveredBool (r := 3793) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3797` passes all five tests (`g = 2`). -/
theorem covered_3797 : Covered 3797 :=
  covered_of_fastCoveredBool (r := 3797) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3823` passes all five tests (`g = 3`). -/
theorem covered_3823 : Covered 3823 :=
  covered_of_fastCoveredBool (r := 3823) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `3833` passes all five tests (`g = 3`). -/
theorem covered_3833 : Covered 3833 :=
  covered_of_fastCoveredBool (r := 3833) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `3847` passes all five tests (`g = 5`). -/
theorem covered_3847 : Covered 3847 :=
  covered_of_fastCoveredBool (r := 3847) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3863` passes all five tests (`g = 5`). -/
theorem covered_3863 : Covered 3863 :=
  covered_of_fastCoveredBool (r := 3863) (g := 5) (by decide +kernel)

/-- Prime list for shard `06`. -/
def group_06 : List ℕ := [3457, 3463, 3527, 3533, 3547, 3557, 3583, 3593, 3623, 3637, 3767, 3793, 3797, 3823, 3833, 3847, 3863]

/-- Every prime in shard `06` satisfies `Covered r`. -/
theorem covered_group_06 {r : ℕ} (hr : r ∈ group_06) : Covered r := by
  simp only [group_06, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_3457
  · exact covered_3463
  · exact covered_3527
  · exact covered_3533
  · exact covered_3547
  · exact covered_3557
  · exact covered_3583
  · exact covered_3593
  · exact covered_3623
  · exact covered_3637
  · exact covered_3767
  · exact covered_3793
  · exact covered_3797
  · exact covered_3823
  · exact covered_3833
  · exact covered_3847
  · exact covered_3863

end GenFermat.FiveFive.All

end
