/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 02/29 (`577 .. 1187`)

Checks `35` primes (`sum r = 30531`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `577` passes all five tests (`g = 5`). -/
theorem covered_577 : Covered 577 :=
  covered_of_fastCoveredBool (r := 577) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `587` passes all five tests (`g = 2`). -/
theorem covered_587 : Covered 587 :=
  covered_of_fastCoveredBool (r := 587) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `593` passes all five tests (`g = 3`). -/
theorem covered_593 : Covered 593 :=
  covered_of_fastCoveredBool (r := 593) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `607` passes all five tests (`g = 3`). -/
theorem covered_607 : Covered 607 :=
  covered_of_fastCoveredBool (r := 607) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `613` passes all five tests (`g = 2`). -/
theorem covered_613 : Covered 613 :=
  covered_of_fastCoveredBool (r := 613) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `643` passes all five tests (`g = 11`). -/
theorem covered_643 : Covered 643 :=
  covered_of_fastCoveredBool (r := 643) (g := 11) (by decide +kernel)

/-- Kernel-checked verification that `647` passes all five tests (`g = 5`). -/
theorem covered_647 : Covered 647 :=
  covered_of_fastCoveredBool (r := 647) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `727` passes all five tests (`g = 5`). -/
theorem covered_727 : Covered 727 :=
  covered_of_fastCoveredBool (r := 727) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `733` passes all five tests (`g = 6`). -/
theorem covered_733 : Covered 733 :=
  covered_of_fastCoveredBool (r := 733) (g := 6) (by decide +kernel)

/-- Kernel-checked verification that `743` passes all five tests (`g = 5`). -/
theorem covered_743 : Covered 743 :=
  covered_of_fastCoveredBool (r := 743) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `757` passes all five tests (`g = 2`). -/
theorem covered_757 : Covered 757 :=
  covered_of_fastCoveredBool (r := 757) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `773` passes all five tests (`g = 2`). -/
theorem covered_773 : Covered 773 :=
  covered_of_fastCoveredBool (r := 773) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `797` passes all five tests (`g = 2`). -/
theorem covered_797 : Covered 797 :=
  covered_of_fastCoveredBool (r := 797) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `823` passes all five tests (`g = 3`). -/
theorem covered_823 : Covered 823 :=
  covered_of_fastCoveredBool (r := 823) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `827` passes all five tests (`g = 2`). -/
theorem covered_827 : Covered 827 :=
  covered_of_fastCoveredBool (r := 827) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `853` passes all five tests (`g = 2`). -/
theorem covered_853 : Covered 853 :=
  covered_of_fastCoveredBool (r := 853) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `857` passes all five tests (`g = 3`). -/
theorem covered_857 : Covered 857 :=
  covered_of_fastCoveredBool (r := 857) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `877` passes all five tests (`g = 2`). -/
theorem covered_877 : Covered 877 :=
  covered_of_fastCoveredBool (r := 877) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `883` passes all five tests (`g = 2`). -/
theorem covered_883 : Covered 883 :=
  covered_of_fastCoveredBool (r := 883) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `887` passes all five tests (`g = 5`). -/
theorem covered_887 : Covered 887 :=
  covered_of_fastCoveredBool (r := 887) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `907` passes all five tests (`g = 2`). -/
theorem covered_907 : Covered 907 :=
  covered_of_fastCoveredBool (r := 907) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `937` passes all five tests (`g = 5`). -/
theorem covered_937 : Covered 937 :=
  covered_of_fastCoveredBool (r := 937) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `947` passes all five tests (`g = 2`). -/
theorem covered_947 : Covered 947 :=
  covered_of_fastCoveredBool (r := 947) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `967` passes all five tests (`g = 5`). -/
theorem covered_967 : Covered 967 :=
  covered_of_fastCoveredBool (r := 967) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `983` passes all five tests (`g = 5`). -/
theorem covered_983 : Covered 983 :=
  covered_of_fastCoveredBool (r := 983) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `997` passes all five tests (`g = 7`). -/
theorem covered_997 : Covered 997 :=
  covered_of_fastCoveredBool (r := 997) (g := 7) (by decide +kernel)

/-- Kernel-checked verification that `1013` passes all five tests (`g = 3`). -/
theorem covered_1013 : Covered 1013 :=
  covered_of_fastCoveredBool (r := 1013) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1033` passes all five tests (`g = 5`). -/
theorem covered_1033 : Covered 1033 :=
  covered_of_fastCoveredBool (r := 1033) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1097` passes all five tests (`g = 3`). -/
theorem covered_1097 : Covered 1097 :=
  covered_of_fastCoveredBool (r := 1097) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1103` passes all five tests (`g = 5`). -/
theorem covered_1103 : Covered 1103 :=
  covered_of_fastCoveredBool (r := 1103) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1117` passes all five tests (`g = 2`). -/
theorem covered_1117 : Covered 1117 :=
  covered_of_fastCoveredBool (r := 1117) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1123` passes all five tests (`g = 2`). -/
theorem covered_1123 : Covered 1123 :=
  covered_of_fastCoveredBool (r := 1123) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1153` passes all five tests (`g = 5`). -/
theorem covered_1153 : Covered 1153 :=
  covered_of_fastCoveredBool (r := 1153) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1163` passes all five tests (`g = 5`). -/
theorem covered_1163 : Covered 1163 :=
  covered_of_fastCoveredBool (r := 1163) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1187` passes all five tests (`g = 2`). -/
theorem covered_1187 : Covered 1187 :=
  covered_of_fastCoveredBool (r := 1187) (g := 2) (by decide +kernel)

/-- Prime list for shard `02`. -/
def group_02 : List ℕ := [577, 587, 593, 607, 613, 643, 647, 727, 733, 743, 757, 773, 797, 823, 827, 853, 857, 877, 883, 887, 907, 937, 947, 967, 983, 997, 1013, 1033, 1097, 1103, 1117, 1123, 1153, 1163, 1187]

/-- Every prime in shard `02` satisfies `Covered r`. -/
theorem covered_group_02 {r : ℕ} (hr : r ∈ group_02) : Covered r := by
  simp only [group_02, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_577
  · exact covered_587
  · exact covered_593
  · exact covered_607
  · exact covered_613
  · exact covered_643
  · exact covered_647
  · exact covered_727
  · exact covered_733
  · exact covered_743
  · exact covered_757
  · exact covered_773
  · exact covered_797
  · exact covered_823
  · exact covered_827
  · exact covered_853
  · exact covered_857
  · exact covered_877
  · exact covered_883
  · exact covered_887
  · exact covered_907
  · exact covered_937
  · exact covered_947
  · exact covered_967
  · exact covered_983
  · exact covered_997
  · exact covered_1013
  · exact covered_1033
  · exact covered_1097
  · exact covered_1103
  · exact covered_1117
  · exact covered_1123
  · exact covered_1153
  · exact covered_1163
  · exact covered_1187

end GenFermat.FiveFive.All

end
