/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 05/29 (`2777 .. 3433`)

Checks `21` primes (`sum r = 64973`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `2777` passes all five tests (`g = 3`). -/
theorem covered_2777 : Covered 2777 :=
  covered_of_fastCoveredBool (r := 2777) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `2797` passes all five tests (`g = 2`). -/
theorem covered_2797 : Covered 2797 :=
  covered_of_fastCoveredBool (r := 2797) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2803` passes all five tests (`g = 2`). -/
theorem covered_2803 : Covered 2803 :=
  covered_of_fastCoveredBool (r := 2803) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2857` passes all five tests (`g = 11`). -/
theorem covered_2857 : Covered 2857 :=
  covered_of_fastCoveredBool (r := 2857) (g := 11) (by decide +kernel)

/-- Kernel-checked verification that `2887` passes all five tests (`g = 5`). -/
theorem covered_2887 : Covered 2887 :=
  covered_of_fastCoveredBool (r := 2887) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `2917` passes all five tests (`g = 5`). -/
theorem covered_2917 : Covered 2917 :=
  covered_of_fastCoveredBool (r := 2917) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `2953` passes all five tests (`g = 13`). -/
theorem covered_2953 : Covered 2953 :=
  covered_of_fastCoveredBool (r := 2953) (g := 13) (by decide +kernel)

/-- Kernel-checked verification that `2963` passes all five tests (`g = 2`). -/
theorem covered_2963 : Covered 2963 :=
  covered_of_fastCoveredBool (r := 2963) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3023` passes all five tests (`g = 5`). -/
theorem covered_3023 : Covered 3023 :=
  covered_of_fastCoveredBool (r := 3023) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3037` passes all five tests (`g = 2`). -/
theorem covered_3037 : Covered 3037 :=
  covered_of_fastCoveredBool (r := 3037) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3137` passes all five tests (`g = 3`). -/
theorem covered_3137 : Covered 3137 :=
  covered_of_fastCoveredBool (r := 3137) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `3163` passes all five tests (`g = 3`). -/
theorem covered_3163 : Covered 3163 :=
  covered_of_fastCoveredBool (r := 3163) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `3167` passes all five tests (`g = 5`). -/
theorem covered_3167 : Covered 3167 :=
  covered_of_fastCoveredBool (r := 3167) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3187` passes all five tests (`g = 2`). -/
theorem covered_3187 : Covered 3187 :=
  covered_of_fastCoveredBool (r := 3187) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3203` passes all five tests (`g = 2`). -/
theorem covered_3203 : Covered 3203 :=
  covered_of_fastCoveredBool (r := 3203) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3217` passes all five tests (`g = 5`). -/
theorem covered_3217 : Covered 3217 :=
  covered_of_fastCoveredBool (r := 3217) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3323` passes all five tests (`g = 2`). -/
theorem covered_3323 : Covered 3323 :=
  covered_of_fastCoveredBool (r := 3323) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3343` passes all five tests (`g = 5`). -/
theorem covered_3343 : Covered 3343 :=
  covered_of_fastCoveredBool (r := 3343) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3373` passes all five tests (`g = 5`). -/
theorem covered_3373 : Covered 3373 :=
  covered_of_fastCoveredBool (r := 3373) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `3413` passes all five tests (`g = 2`). -/
theorem covered_3413 : Covered 3413 :=
  covered_of_fastCoveredBool (r := 3413) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3433` passes all five tests (`g = 5`). -/
theorem covered_3433 : Covered 3433 :=
  covered_of_fastCoveredBool (r := 3433) (g := 5) (by decide +kernel)

/-- Prime list for shard `05`. -/
def group_05 : List ℕ := [2777, 2797, 2803, 2857, 2887, 2917, 2953, 2963, 3023, 3037, 3137, 3163, 3167, 3187, 3203, 3217, 3323, 3343, 3373, 3413, 3433]

/-- Every prime in shard `05` satisfies `Covered r`. -/
theorem covered_group_05 {r : ℕ} (hr : r ∈ group_05) : Covered r := by
  simp only [group_05, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_2777
  · exact covered_2797
  · exact covered_2803
  · exact covered_2857
  · exact covered_2887
  · exact covered_2917
  · exact covered_2953
  · exact covered_2963
  · exact covered_3023
  · exact covered_3037
  · exact covered_3137
  · exact covered_3163
  · exact covered_3167
  · exact covered_3187
  · exact covered_3203
  · exact covered_3217
  · exact covered_3323
  · exact covered_3343
  · exact covered_3373
  · exact covered_3413
  · exact covered_3433

end GenFermat.FiveFive.All

end
