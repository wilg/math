/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast
public import GenFermat.FiveFiveTestsAll01
public import GenFermat.FiveFiveTestsAll02
public import GenFermat.FiveFiveTestsAll03
public import GenFermat.FiveFiveTestsAll04
public import GenFermat.FiveFiveTestsAll05
public import GenFermat.FiveFiveTestsAll06
public import GenFermat.FiveFiveTestsAll07
public import GenFermat.FiveFiveTestsAll08
public import GenFermat.FiveFiveTestsAll09
public import GenFermat.FiveFiveTestsAll10
public import GenFermat.FiveFiveTestsAll11
public import GenFermat.FiveFiveTestsAll12
public import GenFermat.FiveFiveTestsAll13
public import GenFermat.FiveFiveTestsAll14
public import GenFermat.FiveFiveTestsAll15
public import GenFermat.FiveFiveTestsAll16
public import GenFermat.FiveFiveTestsAll17
public import GenFermat.FiveFiveTestsAll18
public import GenFermat.FiveFiveTestsAll19
public import GenFermat.FiveFiveTestsAll20
public import GenFermat.FiveFiveTestsAll21
public import GenFermat.FiveFiveTestsAll22
public import GenFermat.FiveFiveTestsAll23
public import GenFermat.FiveFiveTestsAll24
public import GenFermat.FiveFiveTestsAll25
public import GenFermat.FiveFiveTestsAll26
public import GenFermat.FiveFiveTestsAll27
public import GenFermat.FiveFiveTestsAll28
public import GenFermat.FiveFiveTestsAll29
public import GenFermat.FiveFiveMain
public import GenFermat.FiveFiveDisc

@[expose] public section

/-! # Kernel verification of all `372` exponents of `covered372`

Replaces the finite-computation hypothesis `∀ r ∈ covered372, Covered r` with a complete
kernel-checked proof built from the shards `GenFermat/FiveFiveTestsAll01.lean` through
`GenFermat/FiveFiveTestsAll29.lean`.
-/

namespace GenFermat.FiveFive

/-- The `372` primes below `10000` passing all five tests (the same list as `Covered372.lean`). -/
def covered372 : List Nat := [
  7, 13, 23, 37, 43, 47, 53, 83, 97, 103, 113, 157, 173, 193, 197, 223, 227, 233, 257, 263,
  277, 283, 307, 317, 337, 353, 367, 373, 397, 433, 463, 467, 487, 523, 563, 577, 587, 593,
  607, 613, 643, 647, 727, 733, 743, 757, 773, 797, 823, 827, 853, 857, 877, 883, 887, 907,
  937, 947, 967, 983, 997, 1013, 1033, 1097, 1103, 1117, 1123, 1153, 1163, 1187, 1193, 1217,
  1223, 1297, 1307, 1367, 1373, 1423, 1427, 1453, 1483, 1487, 1493, 1553, 1567, 1583, 1597,
  1613, 1657, 1663, 1667, 1697, 1723, 1753, 1777, 1787, 1847, 1877, 1907, 1913, 1993, 1997,
  2027, 2083, 2113, 2153, 2203, 2213, 2237, 2273, 2293, 2333, 2347, 2357, 2377, 2393, 2417,
  2437, 2447, 2473, 2557, 2593, 2633, 2647, 2657, 2677, 2683, 2687, 2693, 2707, 2767, 2777,
  2797, 2803, 2857, 2887, 2917, 2953, 2963, 3023, 3037, 3137, 3163, 3167, 3187, 3203, 3217,
  3323, 3343, 3373, 3413, 3433, 3457, 3463, 3527, 3533, 3547, 3557, 3583, 3593, 3623, 3637,
  3767, 3793, 3797, 3823, 3833, 3847, 3863, 3877, 3907, 3923, 4003, 4007, 4057, 4073, 4127,
  4133, 4157, 4177, 4217, 4243, 4273, 4297, 4363, 4397, 4423, 4447, 4483, 4493, 4507, 4513,
  4517, 4547, 4567, 4583, 4597, 4603, 4637, 4657, 4663, 4673, 4733, 4783, 4787, 4813, 4817,
  4877, 4933, 4973, 4987, 4993, 5003, 5023, 5087, 5113, 5153, 5167, 5233, 5323, 5333, 5347,
  5387, 5407, 5413, 5417, 5437, 5443, 5483, 5503, 5507, 5527, 5557, 5573, 5647, 5653, 5693,
  5843, 5857, 5897, 5927, 5953, 5987, 6037, 6067, 6073, 6133, 6143, 6163, 6197, 6203, 6247,
  6257, 6263, 6277, 6317, 6337, 6343, 6367, 6397, 6427, 6473, 6553, 6563, 6607, 6637, 6653,
  6673, 6703, 6733, 6737, 6793, 6803, 6823, 6827, 6947, 6967, 6977, 6983, 7013, 7057, 7103,
  7177, 7187, 7193, 7213, 7243, 7247, 7297, 7333, 7393, 7433, 7457, 7487, 7507, 7517, 7523,
  7573, 7577, 7583, 7603, 7673, 7687, 7753, 7823, 7853, 7867, 7877, 7883, 7907, 7927, 7933,
  7937, 7993, 8053, 8117, 8167, 8233, 8273, 8287, 8297, 8353, 8363, 8377, 8423, 8513, 8537,
  8563, 8623, 8627, 8663, 8713, 8737, 8747, 8753, 8783, 8803, 8807, 8867, 8893, 8923, 8963,
  9133, 9157, 9173, 9203, 9227, 9283, 9293, 9337, 9377, 9433, 9437, 9463, 9467, 9533, 9547,
  9613, 9643, 9677, 9733, 9743, 9767, 9787, 9803, 9817, 9833, 9857, 9887, 9907, 9923, 9973
]

private theorem covered372_eq_groups :
    covered372 =
    All.group_01 ++ (All.group_02 ++ (All.group_03 ++ (All.group_04 ++
    (All.group_05 ++ (All.group_06 ++ (All.group_07 ++ (All.group_08 ++
    (All.group_09 ++ (All.group_10 ++ (All.group_11 ++ (All.group_12 ++
    (All.group_13 ++ (All.group_14 ++ (All.group_15 ++ (All.group_16 ++
    (All.group_17 ++ (All.group_18 ++ (All.group_19 ++ (All.group_20 ++
    (All.group_21 ++ (All.group_22 ++ (All.group_23 ++ (All.group_24 ++
    (All.group_25 ++ (All.group_26 ++ (All.group_27 ++
    (All.group_28 ++ All.group_29))))))))))))))))))))))))))) := by
  decide +kernel

/-- Every prime in `covered372` satisfies `Covered r`, checked completely in Lean's kernel. -/
theorem covered_of_mem_covered372 : ∀ r ∈ covered372, Covered r := by
  intro r hr
  rw [covered372_eq_groups] at hr
  simp only [List.mem_append] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact All.covered_group_01 h
  · exact All.covered_group_02 h
  · exact All.covered_group_03 h
  · exact All.covered_group_04 h
  · exact All.covered_group_05 h
  · exact All.covered_group_06 h
  · exact All.covered_group_07 h
  · exact All.covered_group_08 h
  · exact All.covered_group_09 h
  · exact All.covered_group_10 h
  · exact All.covered_group_11 h
  · exact All.covered_group_12 h
  · exact All.covered_group_13 h
  · exact All.covered_group_14 h
  · exact All.covered_group_15 h
  · exact All.covered_group_16 h
  · exact All.covered_group_17 h
  · exact All.covered_group_18 h
  · exact All.covered_group_19 h
  · exact All.covered_group_20 h
  · exact All.covered_group_21 h
  · exact All.covered_group_22 h
  · exact All.covered_group_23 h
  · exact All.covered_group_24 h
  · exact All.covered_group_25 h
  · exact All.covered_group_26 h
  · exact All.covered_group_27 h
  · exact All.covered_group_28 h
  · exact All.covered_group_29 h

end GenFermat.FiveFive

namespace GenFermat.Bridge

section
open GenFermat.FiveFive

/-- `DiscOne r` holds for every `r ∈ covered372`, given only the two Galois hypotheses. -/
theorem discOne_of_mem_covered372
    (hKRC : _root_.Known.KummerRadicalClassGalois)
    (hLeo : GenFermat.Bridge.Known.LeopoldtReflectionZeroGalois)
    {r : ℕ} (hr : r ∈ covered372) : DiscOne r :=
  discOne_of_covered hKRC hLeo (covered_of_mem_covered372 r hr)

/-- No primitive positive solution with signature `(5, 5, r)`, `(5, r, 5)`, or `(r, 5, 5)`
exists for any `r ∈ covered372`, assuming the four published theorems (without any unproved
computation hypothesis). -/
theorem no_solution_of_mem_covered372
    (hKRC : _root_.Known.KummerRadicalClassGalois)
    (hLeo : GenFermat.Bridge.Known.LeopoldtReflectionZeroGalois)
    (hDS : GenFermat.Known.DahmenSiksekFiveDvd)
    (hBCDF : GenFermat.Known.BCDFSecondCase)
    {r : ℕ} (hr : r ∈ covered372) :
    (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 5 r A B C) ∧
      (∀ A B C : ℕ, ¬IsPrimitiveSolution 5 r 5 A B C) ∧
        ∀ A B C : ℕ, ¬IsPrimitiveSolution r 5 5 A B C := by
  have hc : Covered r := covered_of_mem_covered372 r hr
  exact no_solution_of_covered hKRC hLeo
    (hDS r hc.1.two_le) (hBCDF r hc.1) hc

end

end GenFermat.Bridge

end
