/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 12/29 (`5647 .. 6067`)

Checks `11` primes (`sum r = 64561`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `5647` passes all five tests (`g = 3`). -/
theorem covered_5647 : Covered 5647 :=
  covered_of_fastCoveredBool (r := 5647) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `5653` passes all five tests (`g = 5`). -/
theorem covered_5653 : Covered 5653 :=
  covered_of_fastCoveredBool (r := 5653) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `5693` passes all five tests (`g = 2`). -/
theorem covered_5693 : Covered 5693 :=
  covered_of_fastCoveredBool (r := 5693) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `5843` passes all five tests (`g = 2`). -/
theorem covered_5843 : Covered 5843 :=
  covered_of_fastCoveredBool (r := 5843) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `5857` passes all five tests (`g = 7`). -/
theorem covered_5857 : Covered 5857 :=
  covered_of_fastCoveredBool (r := 5857) (g := 7) (by decide +kernel)

/-- Kernel-checked verification that `5897` passes all five tests (`g = 3`). -/
theorem covered_5897 : Covered 5897 :=
  covered_of_fastCoveredBool (r := 5897) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `5927` passes all five tests (`g = 5`). -/
theorem covered_5927 : Covered 5927 :=
  covered_of_fastCoveredBool (r := 5927) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `5953` passes all five tests (`g = 7`). -/
theorem covered_5953 : Covered 5953 :=
  covered_of_fastCoveredBool (r := 5953) (g := 7) (by decide +kernel)

/-- Kernel-checked verification that `5987` passes all five tests (`g = 2`). -/
theorem covered_5987 : Covered 5987 :=
  covered_of_fastCoveredBool (r := 5987) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `6037` passes all five tests (`g = 5`). -/
theorem covered_6037 : Covered 6037 :=
  covered_of_fastCoveredBool (r := 6037) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `6067` passes all five tests (`g = 2`). -/
theorem covered_6067 : Covered 6067 :=
  covered_of_fastCoveredBool (r := 6067) (g := 2) (by decide +kernel)

/-- Prime list for shard `12`. -/
def group_12 : List ℕ := [5647, 5653, 5693, 5843, 5857, 5897, 5927, 5953, 5987, 6037, 6067]

/-- Every prime in shard `12` satisfies `Covered r`. -/
theorem covered_group_12 {r : ℕ} (hr : r ∈ group_12) : Covered r := by
  simp only [group_12, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_5647
  · exact covered_5653
  · exact covered_5693
  · exact covered_5843
  · exact covered_5857
  · exact covered_5897
  · exact covered_5927
  · exact covered_5953
  · exact covered_5987
  · exact covered_6037
  · exact covered_6067

end GenFermat.FiveFive.All

end
