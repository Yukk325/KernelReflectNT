import KernelReflectNT.Core
import KernelReflectNT.TotientClassification
import KernelReflectNT.TotientCard6
import KernelReflectNT.Card9TailBounds
import KernelReflectNT.ErdosStraus

/-!
# KernelReflectNT

Root entry point exporting the complete pure-kernel reflective certification suite:
- `KernelReflectNT.Core`: Reusable pure-kernel primitives (`noSmallDiv37`, `natModInv`,
  `fastSqrt`, `fastCut`, `monotone_mul_sub_one`, `scanRange`).
- `KernelReflectNT.TotientClassification`: Erdős #411 classification for `1 ≤ |S| ≤ 5`.
- `KernelReflectNT.TotientCard6`: Erdős #411 impossibility for `|S| = 6`.
- `KernelReflectNT.Card9TailBounds`: All 30 sharp five-prime tail cutoffs for `|S| = 9`.
- `KernelReflectNT.ErdosStraus`: Erdős–Straus conjecture certified for `2 ≤ n ≤ 1,000,000`.
-/
