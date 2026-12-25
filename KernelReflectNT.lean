import KernelReflectNT.Core
import KernelReflectNT.TotientClassification
import KernelReflectNT.TotientCard6
import KernelReflectNT.Card9TailBounds
import KernelReflectNT.ErdosStraus
import KernelReflectNT.Erdos375SmoothOracle
import KernelReflectNT.TotientPrefixAlgebra

/-!
# KernelReflectNT

Root entry point exporting the complete pure-kernel reflective certification suite:
- `KernelReflectNT.Core`: Reusable pure-kernel primitives (`noSmallDiv37`, `natModInv`,
  `fastSqrt`, `fastCut`, `monotone_mul_sub_one`, `scanRange`).
- `KernelReflectNT.TotientClassification`: Erdős #411 classification for `1 ≤ |S| ≤ 5`.
- `KernelReflectNT.TotientCard6`: Erdős #411 impossibility for `|S| = 6`.
- `KernelReflectNT.Card9TailBounds`: All 30 sharp five-prime tail cutoffs for `|S| = 9`.
- `KernelReflectNT.ErdosStraus`: Erdős–Straus conjecture certified for `2 ≤ n ≤ 1,000,000`.
- `KernelReflectNT.Erdos375SmoothOracle` (post-submission extension): Erdős #375 smooth-divisor
  exclusion via a 1-mod 47-smooth oracle (`p375_exclude_two_smooth_divisors_48_49_hi_div37`).
- `KernelReflectNT.TotientPrefixAlgebra` (post-submission extension): Sharp prefix square cap
  and top-two prime recovery for Erdős #411 (`|S| ≥ 10`).
-/
