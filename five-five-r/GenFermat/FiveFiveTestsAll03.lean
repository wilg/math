/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 03/29 (`1193 .. 2113`)

Checks `35` primes (`sum r = 57137`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `1193` passes all five tests (`g = 3`). -/
theorem covered_1193 : Covered 1193 :=
  covered_of_fastCoveredBool (r := 1193) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1217` passes all five tests (`g = 3`). -/
theorem covered_1217 : Covered 1217 :=
  covered_of_fastCoveredBool (r := 1217) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1223` passes all five tests (`g = 5`). -/
theorem covered_1223 : Covered 1223 :=
  covered_of_fastCoveredBool (r := 1223) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1297` passes all five tests (`g = 10`). -/
theorem covered_1297 : Covered 1297 :=
  covered_of_fastCoveredBool (r := 1297) (g := 10) (by decide +kernel)

/-- Kernel-checked verification that `1307` passes all five tests (`g = 2`). -/
theorem covered_1307 : Covered 1307 :=
  covered_of_fastCoveredBool (r := 1307) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1367` passes all five tests (`g = 5`). -/
theorem covered_1367 : Covered 1367 :=
  covered_of_fastCoveredBool (r := 1367) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1373` passes all five tests (`g = 2`). -/
theorem covered_1373 : Covered 1373 :=
  covered_of_fastCoveredBool (r := 1373) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1423` passes all five tests (`g = 3`). -/
theorem covered_1423 : Covered 1423 :=
  covered_of_fastCoveredBool (r := 1423) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1427` passes all five tests (`g = 2`). -/
theorem covered_1427 : Covered 1427 :=
  covered_of_fastCoveredBool (r := 1427) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1453` passes all five tests (`g = 2`). -/
theorem covered_1453 : Covered 1453 :=
  covered_of_fastCoveredBool (r := 1453) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1483` passes all five tests (`g = 2`). -/
theorem covered_1483 : Covered 1483 :=
  covered_of_fastCoveredBool (r := 1483) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1487` passes all five tests (`g = 5`). -/
theorem covered_1487 : Covered 1487 :=
  covered_of_fastCoveredBool (r := 1487) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1493` passes all five tests (`g = 2`). -/
theorem covered_1493 : Covered 1493 :=
  covered_of_fastCoveredBool (r := 1493) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1553` passes all five tests (`g = 3`). -/
theorem covered_1553 : Covered 1553 :=
  covered_of_fastCoveredBool (r := 1553) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1567` passes all five tests (`g = 3`). -/
theorem covered_1567 : Covered 1567 :=
  covered_of_fastCoveredBool (r := 1567) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1583` passes all five tests (`g = 5`). -/
theorem covered_1583 : Covered 1583 :=
  covered_of_fastCoveredBool (r := 1583) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1597` passes all five tests (`g = 11`). -/
theorem covered_1597 : Covered 1597 :=
  covered_of_fastCoveredBool (r := 1597) (g := 11) (by decide +kernel)

/-- Kernel-checked verification that `1613` passes all five tests (`g = 3`). -/
theorem covered_1613 : Covered 1613 :=
  covered_of_fastCoveredBool (r := 1613) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1657` passes all five tests (`g = 11`). -/
theorem covered_1657 : Covered 1657 :=
  covered_of_fastCoveredBool (r := 1657) (g := 11) (by decide +kernel)

/-- Kernel-checked verification that `1663` passes all five tests (`g = 3`). -/
theorem covered_1663 : Covered 1663 :=
  covered_of_fastCoveredBool (r := 1663) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1667` passes all five tests (`g = 2`). -/
theorem covered_1667 : Covered 1667 :=
  covered_of_fastCoveredBool (r := 1667) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1697` passes all five tests (`g = 3`). -/
theorem covered_1697 : Covered 1697 :=
  covered_of_fastCoveredBool (r := 1697) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1723` passes all five tests (`g = 3`). -/
theorem covered_1723 : Covered 1723 :=
  covered_of_fastCoveredBool (r := 1723) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1753` passes all five tests (`g = 7`). -/
theorem covered_1753 : Covered 1753 :=
  covered_of_fastCoveredBool (r := 1753) (g := 7) (by decide +kernel)

/-- Kernel-checked verification that `1777` passes all five tests (`g = 5`). -/
theorem covered_1777 : Covered 1777 :=
  covered_of_fastCoveredBool (r := 1777) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1787` passes all five tests (`g = 2`). -/
theorem covered_1787 : Covered 1787 :=
  covered_of_fastCoveredBool (r := 1787) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1847` passes all five tests (`g = 5`). -/
theorem covered_1847 : Covered 1847 :=
  covered_of_fastCoveredBool (r := 1847) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1877` passes all five tests (`g = 2`). -/
theorem covered_1877 : Covered 1877 :=
  covered_of_fastCoveredBool (r := 1877) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1907` passes all five tests (`g = 2`). -/
theorem covered_1907 : Covered 1907 :=
  covered_of_fastCoveredBool (r := 1907) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `1913` passes all five tests (`g = 3`). -/
theorem covered_1913 : Covered 1913 :=
  covered_of_fastCoveredBool (r := 1913) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `1993` passes all five tests (`g = 5`). -/
theorem covered_1993 : Covered 1993 :=
  covered_of_fastCoveredBool (r := 1993) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `1997` passes all five tests (`g = 2`). -/
theorem covered_1997 : Covered 1997 :=
  covered_of_fastCoveredBool (r := 1997) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2027` passes all five tests (`g = 2`). -/
theorem covered_2027 : Covered 2027 :=
  covered_of_fastCoveredBool (r := 2027) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2083` passes all five tests (`g = 2`). -/
theorem covered_2083 : Covered 2083 :=
  covered_of_fastCoveredBool (r := 2083) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `2113` passes all five tests (`g = 5`). -/
theorem covered_2113 : Covered 2113 :=
  covered_of_fastCoveredBool (r := 2113) (g := 5) (by decide +kernel)

/-- Prime list for shard `03`. -/
def group_03 : List ℕ := [1193, 1217, 1223, 1297, 1307, 1367, 1373, 1423, 1427, 1453, 1483, 1487, 1493, 1553, 1567, 1583, 1597, 1613, 1657, 1663, 1667, 1697, 1723, 1753, 1777, 1787, 1847, 1877, 1907, 1913, 1993, 1997, 2027, 2083, 2113]

/-- Every prime in shard `03` satisfies `Covered r`. -/
theorem covered_group_03 {r : ℕ} (hr : r ∈ group_03) : Covered r := by
  simp only [group_03, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_1193
  · exact covered_1217
  · exact covered_1223
  · exact covered_1297
  · exact covered_1307
  · exact covered_1367
  · exact covered_1373
  · exact covered_1423
  · exact covered_1427
  · exact covered_1453
  · exact covered_1483
  · exact covered_1487
  · exact covered_1493
  · exact covered_1553
  · exact covered_1567
  · exact covered_1583
  · exact covered_1597
  · exact covered_1613
  · exact covered_1657
  · exact covered_1663
  · exact covered_1667
  · exact covered_1697
  · exact covered_1723
  · exact covered_1753
  · exact covered_1777
  · exact covered_1787
  · exact covered_1847
  · exact covered_1877
  · exact covered_1907
  · exact covered_1913
  · exact covered_1993
  · exact covered_1997
  · exact covered_2027
  · exact covered_2083
  · exact covered_2113

end GenFermat.FiveFive.All

end
