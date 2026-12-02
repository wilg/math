/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 20/29 (`7877 .. 8053`)

Checks `8` primes (`sum r = 63510`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `7877` passes all five tests (`g = 2`). -/
theorem covered_7877 : Covered 7877 :=
  covered_of_fastCoveredBool (r := 7877) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7883` passes all five tests (`g = 2`). -/
theorem covered_7883 : Covered 7883 :=
  covered_of_fastCoveredBool (r := 7883) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7907` passes all five tests (`g = 2`). -/
theorem covered_7907 : Covered 7907 :=
  covered_of_fastCoveredBool (r := 7907) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7927` passes all five tests (`g = 3`). -/
theorem covered_7927 : Covered 7927 :=
  covered_of_fastCoveredBool (r := 7927) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `7933` passes all five tests (`g = 2`). -/
theorem covered_7933 : Covered 7933 :=
  covered_of_fastCoveredBool (r := 7933) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7937` passes all five tests (`g = 3`). -/
theorem covered_7937 : Covered 7937 :=
  covered_of_fastCoveredBool (r := 7937) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `7993` passes all five tests (`g = 5`). -/
theorem covered_7993 : Covered 7993 :=
  covered_of_fastCoveredBool (r := 7993) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `8053` passes all five tests (`g = 2`). -/
theorem covered_8053 : Covered 8053 :=
  covered_of_fastCoveredBool (r := 8053) (g := 2) (by decide +kernel)

/-- Prime list for shard `20`. -/
def group_20 : List ℕ := [7877, 7883, 7907, 7927, 7933, 7937, 7993, 8053]

/-- Every prime in shard `20` satisfies `Covered r`. -/
theorem covered_group_20 {r : ℕ} (hr : r ∈ group_20) : Covered r := by
  simp only [group_20, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_7877
  · exact covered_7883
  · exact covered_7907
  · exact covered_7927
  · exact covered_7933
  · exact covered_7937
  · exact covered_7993
  · exact covered_8053

end GenFermat.FiveFive.All

end
