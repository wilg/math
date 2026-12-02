/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 16/29 (`6827 .. 7177`)

Checks `9` primes (`sum r = 63051`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `6827` passes all five tests (`g = 2`). -/
theorem covered_6827 : Covered 6827 :=
  covered_of_fastCoveredBool (r := 6827) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6947` passes all five tests (`g = 2`). -/
theorem covered_6947 : Covered 6947 :=
  covered_of_fastCoveredBool (r := 6947) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6967` passes all five tests (`g = 5`). -/
theorem covered_6967 : Covered 6967 :=
  covered_of_fastCoveredBool (r := 6967) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `6977` passes all five tests (`g = 3`). -/
theorem covered_6977 : Covered 6977 :=
  covered_of_fastCoveredBool (r := 6977) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `6983` passes all five tests (`g = 5`). -/
theorem covered_6983 : Covered 6983 :=
  covered_of_fastCoveredBool (r := 6983) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `7013` passes all five tests (`g = 2`). -/
theorem covered_7013 : Covered 7013 :=
  covered_of_fastCoveredBool (r := 7013) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `7057` passes all five tests (`g = 5`). -/
theorem covered_7057 : Covered 7057 :=
  covered_of_fastCoveredBool (r := 7057) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `7103` passes all five tests (`g = 5`). -/
theorem covered_7103 : Covered 7103 :=
  covered_of_fastCoveredBool (r := 7103) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `7177` passes all five tests (`g = 10`). -/
theorem covered_7177 : Covered 7177 :=
  covered_of_fastCoveredBool (r := 7177) (g := 10) (by decide +kernel)

/-- Prime list for shard `16`. -/
def group_16 : List ℕ := [6827, 6947, 6967, 6977, 6983, 7013, 7057, 7103, 7177]

/-- Every prime in shard `16` satisfies `Covered r`. -/
theorem covered_group_16 {r : ℕ} (hr : r ∈ group_16) : Covered r := by
  simp only [group_16, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_6827
  · exact covered_6947
  · exact covered_6967
  · exact covered_6977
  · exact covered_6983
  · exact covered_7013
  · exact covered_7057
  · exact covered_7103
  · exact covered_7177

end GenFermat.FiveFive.All

end
