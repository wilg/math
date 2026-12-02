/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 04/29 (`2153 .. 2767`)

Checks `26` primes (`sum r = 64254`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `2153` passes all five tests (`g = 3`). -/
theorem covered_2153 : Covered 2153 :=
  covered_of_fastCoveredBool (r := 2153) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `2203` passes all five tests (`g = 5`). -/
theorem covered_2203 : Covered 2203 :=
  covered_of_fastCoveredBool (r := 2203) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `2213` passes all five tests (`g = 2`). -/
theorem covered_2213 : Covered 2213 :=
  covered_of_fastCoveredBool (r := 2213) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2237` passes all five tests (`g = 2`). -/
theorem covered_2237 : Covered 2237 :=
  covered_of_fastCoveredBool (r := 2237) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2273` passes all five tests (`g = 3`). -/
theorem covered_2273 : Covered 2273 :=
  covered_of_fastCoveredBool (r := 2273) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `2293` passes all five tests (`g = 2`). -/
theorem covered_2293 : Covered 2293 :=
  covered_of_fastCoveredBool (r := 2293) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2333` passes all five tests (`g = 2`). -/
theorem covered_2333 : Covered 2333 :=
  covered_of_fastCoveredBool (r := 2333) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2347` passes all five tests (`g = 3`). -/
theorem covered_2347 : Covered 2347 :=
  covered_of_fastCoveredBool (r := 2347) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `2357` passes all five tests (`g = 2`). -/
theorem covered_2357 : Covered 2357 :=
  covered_of_fastCoveredBool (r := 2357) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2377` passes all five tests (`g = 5`). -/
theorem covered_2377 : Covered 2377 :=
  covered_of_fastCoveredBool (r := 2377) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `2393` passes all five tests (`g = 3`). -/
theorem covered_2393 : Covered 2393 :=
  covered_of_fastCoveredBool (r := 2393) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `2417` passes all five tests (`g = 3`). -/
theorem covered_2417 : Covered 2417 :=
  covered_of_fastCoveredBool (r := 2417) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `2437` passes all five tests (`g = 2`). -/
theorem covered_2437 : Covered 2437 :=
  covered_of_fastCoveredBool (r := 2437) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2447` passes all five tests (`g = 5`). -/
theorem covered_2447 : Covered 2447 :=
  covered_of_fastCoveredBool (r := 2447) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `2473` passes all five tests (`g = 5`). -/
theorem covered_2473 : Covered 2473 :=
  covered_of_fastCoveredBool (r := 2473) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `2557` passes all five tests (`g = 2`). -/
theorem covered_2557 : Covered 2557 :=
  covered_of_fastCoveredBool (r := 2557) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2593` passes all five tests (`g = 7`). -/
theorem covered_2593 : Covered 2593 :=
  covered_of_fastCoveredBool (r := 2593) (g := 7) (by decide +kernel)

/-- Kernel-checked verification that `2633` passes all five tests (`g = 3`). -/
theorem covered_2633 : Covered 2633 :=
  covered_of_fastCoveredBool (r := 2633) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `2647` passes all five tests (`g = 3`). -/
theorem covered_2647 : Covered 2647 :=
  covered_of_fastCoveredBool (r := 2647) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `2657` passes all five tests (`g = 3`). -/
theorem covered_2657 : Covered 2657 :=
  covered_of_fastCoveredBool (r := 2657) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `2677` passes all five tests (`g = 2`). -/
theorem covered_2677 : Covered 2677 :=
  covered_of_fastCoveredBool (r := 2677) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2683` passes all five tests (`g = 2`). -/
theorem covered_2683 : Covered 2683 :=
  covered_of_fastCoveredBool (r := 2683) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2687` passes all five tests (`g = 5`). -/
theorem covered_2687 : Covered 2687 :=
  covered_of_fastCoveredBool (r := 2687) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `2693` passes all five tests (`g = 2`). -/
theorem covered_2693 : Covered 2693 :=
  covered_of_fastCoveredBool (r := 2693) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2707` passes all five tests (`g = 2`). -/
theorem covered_2707 : Covered 2707 :=
  covered_of_fastCoveredBool (r := 2707) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2767` passes all five tests (`g = 3`). -/
theorem covered_2767 : Covered 2767 :=
  covered_of_fastCoveredBool (r := 2767) (g := 3) (by decide +kernel)

/-- Prime list for shard `04`. -/
def group_04 : List ℕ := [2153, 2203, 2213, 2237, 2273, 2293, 2333, 2347, 2357, 2377, 2393, 2417, 2437, 2447, 2473, 2557, 2593, 2633, 2647, 2657, 2677, 2683, 2687, 2693, 2707, 2767]

/-- Every prime in shard `04` satisfies `Covered r`. -/
theorem covered_group_04 {r : ℕ} (hr : r ∈ group_04) : Covered r := by
  simp only [group_04, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_2153
  · exact covered_2203
  · exact covered_2213
  · exact covered_2237
  · exact covered_2273
  · exact covered_2293
  · exact covered_2333
  · exact covered_2347
  · exact covered_2357
  · exact covered_2377
  · exact covered_2393
  · exact covered_2417
  · exact covered_2437
  · exact covered_2447
  · exact covered_2473
  · exact covered_2557
  · exact covered_2593
  · exact covered_2633
  · exact covered_2647
  · exact covered_2657
  · exact covered_2677
  · exact covered_2683
  · exact covered_2687
  · exact covered_2693
  · exact covered_2707
  · exact covered_2767

end GenFermat.FiveFive.All

end
