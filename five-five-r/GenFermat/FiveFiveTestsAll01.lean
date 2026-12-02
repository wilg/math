/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import GenFermat.FiveFiveTestsFast

@[expose] public section

/-! # Kernel verification of `Covered r`, shard 01/29 (`7 .. 563`)

Checks `35` primes (`sum r = 8489`) inside Lean's kernel using
`GenFermat.FiveFive.covered_of_fastCoveredBool`. -/

namespace GenFermat.FiveFive.All

/-- Kernel-checked verification that `7` passes all five tests (`g = 3`). -/
theorem covered_7 : Covered 7 :=
  covered_of_fastCoveredBool (r := 7) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `13` passes all five tests (`g = 2`). -/
theorem covered_13 : Covered 13 :=
  covered_of_fastCoveredBool (r := 13) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `23` passes all five tests (`g = 5`). -/
theorem covered_23 : Covered 23 :=
  covered_of_fastCoveredBool (r := 23) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `37` passes all five tests (`g = 2`). -/
theorem covered_37 : Covered 37 :=
  covered_of_fastCoveredBool (r := 37) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `43` passes all five tests (`g = 3`). -/
theorem covered_43 : Covered 43 :=
  covered_of_fastCoveredBool (r := 43) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `47` passes all five tests (`g = 5`). -/
theorem covered_47 : Covered 47 :=
  covered_of_fastCoveredBool (r := 47) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `53` passes all five tests (`g = 2`). -/
theorem covered_53 : Covered 53 :=
  covered_of_fastCoveredBool (r := 53) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `83` passes all five tests (`g = 2`). -/
theorem covered_83 : Covered 83 :=
  covered_of_fastCoveredBool (r := 83) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `97` passes all five tests (`g = 5`). -/
theorem covered_97 : Covered 97 :=
  covered_of_fastCoveredBool (r := 97) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `103` passes all five tests (`g = 5`). -/
theorem covered_103 : Covered 103 :=
  covered_of_fastCoveredBool (r := 103) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `113` passes all five tests (`g = 3`). -/
theorem covered_113 : Covered 113 :=
  covered_of_fastCoveredBool (r := 113) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `157` passes all five tests (`g = 5`). -/
theorem covered_157 : Covered 157 :=
  covered_of_fastCoveredBool (r := 157) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `173` passes all five tests (`g = 2`). -/
theorem covered_173 : Covered 173 :=
  covered_of_fastCoveredBool (r := 173) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `193` passes all five tests (`g = 5`). -/
theorem covered_193 : Covered 193 :=
  covered_of_fastCoveredBool (r := 193) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `197` passes all five tests (`g = 2`). -/
theorem covered_197 : Covered 197 :=
  covered_of_fastCoveredBool (r := 197) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `223` passes all five tests (`g = 3`). -/
theorem covered_223 : Covered 223 :=
  covered_of_fastCoveredBool (r := 223) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `227` passes all five tests (`g = 2`). -/
theorem covered_227 : Covered 227 :=
  covered_of_fastCoveredBool (r := 227) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `233` passes all five tests (`g = 3`). -/
theorem covered_233 : Covered 233 :=
  covered_of_fastCoveredBool (r := 233) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `257` passes all five tests (`g = 3`). -/
theorem covered_257 : Covered 257 :=
  covered_of_fastCoveredBool (r := 257) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `263` passes all five tests (`g = 5`). -/
theorem covered_263 : Covered 263 :=
  covered_of_fastCoveredBool (r := 263) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `277` passes all five tests (`g = 5`). -/
theorem covered_277 : Covered 277 :=
  covered_of_fastCoveredBool (r := 277) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `283` passes all five tests (`g = 3`). -/
theorem covered_283 : Covered 283 :=
  covered_of_fastCoveredBool (r := 283) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `307` passes all five tests (`g = 5`). -/
theorem covered_307 : Covered 307 :=
  covered_of_fastCoveredBool (r := 307) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `317` passes all five tests (`g = 2`). -/
theorem covered_317 : Covered 317 :=
  covered_of_fastCoveredBool (r := 317) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `337` passes all five tests (`g = 10`). -/
theorem covered_337 : Covered 337 :=
  covered_of_fastCoveredBool (r := 337) (g := 10) (by decide +kernel)

/-- Kernel-checked verification that `353` passes all five tests (`g = 3`). -/
theorem covered_353 : Covered 353 :=
  covered_of_fastCoveredBool (r := 353) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `367` passes all five tests (`g = 6`). -/
theorem covered_367 : Covered 367 :=
  covered_of_fastCoveredBool (r := 367) (g := 6) (by decide +kernel)

/-- Kernel-checked verification that `373` passes all five tests (`g = 2`). -/
theorem covered_373 : Covered 373 :=
  covered_of_fastCoveredBool (r := 373) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `397` passes all five tests (`g = 5`). -/
theorem covered_397 : Covered 397 :=
  covered_of_fastCoveredBool (r := 397) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `433` passes all five tests (`g = 5`). -/
theorem covered_433 : Covered 433 :=
  covered_of_fastCoveredBool (r := 433) (g := 5) (by decide +kernel)

/-- Kernel-checked verification that `463` passes all five tests (`g = 3`). -/
theorem covered_463 : Covered 463 :=
  covered_of_fastCoveredBool (r := 463) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `467` passes all five tests (`g = 2`). -/
theorem covered_467 : Covered 467 :=
  covered_of_fastCoveredBool (r := 467) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `487` passes all five tests (`g = 3`). -/
theorem covered_487 : Covered 487 :=
  covered_of_fastCoveredBool (r := 487) (g := 3) (by decide +kernel)

/-- Kernel-checked verification that `523` passes all five tests (`g = 2`). -/
theorem covered_523 : Covered 523 :=
  covered_of_fastCoveredBool (r := 523) (g := 2) (by decide +kernel)

/-- Kernel-checked verification that `563` passes all five tests (`g = 2`). -/
theorem covered_563 : Covered 563 :=
  covered_of_fastCoveredBool (r := 563) (g := 2) (by decide +kernel)

/-- Prime list for shard `01`. -/
def group_01 : List ℕ := [7, 13, 23, 37, 43, 47, 53, 83, 97, 103, 113, 157, 173, 193, 197, 223, 227, 233, 257, 263, 277, 283, 307, 317, 337, 353, 367, 373, 397, 433, 463, 467, 487, 523, 563]

/-- Every prime in shard `01` satisfies `Covered r`. -/
theorem covered_group_01 {r : ℕ} (hr : r ∈ group_01) : Covered r := by
  simp only [group_01, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered_7
  · exact covered_13
  · exact covered_23
  · exact covered_37
  · exact covered_43
  · exact covered_47
  · exact covered_53
  · exact covered_83
  · exact covered_97
  · exact covered_103
  · exact covered_113
  · exact covered_157
  · exact covered_173
  · exact covered_193
  · exact covered_197
  · exact covered_223
  · exact covered_227
  · exact covered_233
  · exact covered_257
  · exact covered_263
  · exact covered_277
  · exact covered_283
  · exact covered_307
  · exact covered_317
  · exact covered_337
  · exact covered_353
  · exact covered_367
  · exact covered_373
  · exact covered_397
  · exact covered_433
  · exact covered_463
  · exact covered_467
  · exact covered_487
  · exact covered_523
  · exact covered_563

end GenFermat.FiveFive.All

end
