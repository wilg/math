/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 07/29 (`3877 .. 4297`)

Checks `15` primes (`sum r = 61471`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `3877` passes all five tests (`g = 2`). -/
theorem covered_3877 : Covered 3877 :=
  covered_of_fastCoveredBool (r := 3877) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3907` passes all five tests (`g = 2`). -/
theorem covered_3907 : Covered 3907 :=
  covered_of_fastCoveredBool (r := 3907) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `3923` passes all five tests (`g = 2`). -/
theorem covered_3923 : Covered 3923 :=
  covered_of_fastCoveredBool (r := 3923) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4003` passes all five tests (`g = 2`). -/
theorem covered_4003 : Covered 4003 :=
  covered_of_fastCoveredBool (r := 4003) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4007` passes all five tests (`g = 5`). -/
theorem covered_4007 : Covered 4007 :=
  covered_of_fastCoveredBool (r := 4007) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `4057` passes all five tests (`g = 5`). -/
theorem covered_4057 : Covered 4057 :=
  covered_of_fastCoveredBool (r := 4057) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `4073` passes all five tests (`g = 3`). -/
theorem covered_4073 : Covered 4073 :=
  covered_of_fastCoveredBool (r := 4073) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `4127` passes all five tests (`g = 5`). -/
theorem covered_4127 : Covered 4127 :=
  covered_of_fastCoveredBool (r := 4127) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `4133` passes all five tests (`g = 2`). -/
theorem covered_4133 : Covered 4133 :=
  covered_of_fastCoveredBool (r := 4133) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4157` passes all five tests (`g = 2`). -/
theorem covered_4157 : Covered 4157 :=
  covered_of_fastCoveredBool (r := 4157) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4177` passes all five tests (`g = 5`). -/
theorem covered_4177 : Covered 4177 :=
  covered_of_fastCoveredBool (r := 4177) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `4217` passes all five tests (`g = 3`). -/
theorem covered_4217 : Covered 4217 :=
  covered_of_fastCoveredBool (r := 4217) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `4243` passes all five tests (`g = 2`). -/
theorem covered_4243 : Covered 4243 :=
  covered_of_fastCoveredBool (r := 4243) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `4273` passes all five tests (`g = 5`). -/
theorem covered_4273 : Covered 4273 :=
  covered_of_fastCoveredBool (r := 4273) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `4297` passes all five tests (`g = 5`). -/
theorem covered_4297 : Covered 4297 :=
  covered_of_fastCoveredBool (r := 4297) (g := 5) (by decide +kernel)

/-- Prime list for shard `07`. -/
def group_07 : List ℕ := [3877, 3907, 3923, 4003, 4007, 4057, 4073, 4127, 4133, 4157, 4177, 4217, 4243, 4273, 4297]

/-- Every prime in shard `07` satisfies `Covered r`. -/
theorem covered_group_07 {r : ℕ} (hr : r ∈ group_07) : Covered r := by
  simp only [group_07, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_3877
  · exact covered_3907
  · exact covered_3923
  · exact covered_4003
  · exact covered_4007
  · exact covered_4057
  · exact covered_4073
  · exact covered_4127
  · exact covered_4133
  · exact covered_4157
  · exact covered_4177
  · exact covered_4217
  · exact covered_4243
  · exact covered_4273
  · exact covered_4297

end GenFermat.FiveFive.All

end
