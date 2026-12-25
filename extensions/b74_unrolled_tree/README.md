# Erdős #411 `b74` Unrolled Base-64 Tree Generator (Post-Submission Extension)

This directory contains `gen_b74_chunk.py`, the certificate generator used to close
`L-erdos-p411 :: p411_b74_458820_461609` (5,348,671 total `v`-checks across 122 surviving `t` values)
via an 8-chunk balanced decomposition, with all 8 chunks independently verified in pure Lean 4.36.0
kernel (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Key Techniques

- **Unrolled 10-step base-64 tree (`b74Tree`)**: Replaces unary `Nat.rec` recursion with
  `Nat.pow ... 64` balanced fan-out, avoiding stack/heartbeat blowups in the Lean 4 kernel.
- **Sequential/grouped top-level conjunctions**: Groups `t`-range checks into 4 balanced
  sub-lemmas per chunk to stay well within cloud verifier memory limits.

## Cloud-Verified ProofMesh Job IDs (8 / 8 `VERIFIED`)

| Chunk | Node ID | ProofMesh Job ID |
|---|---|---|
| Decomposition | `p411_b74_458820_461609` | `vj_4a1b5edf40712b4aa235d093ddab0749` |
| Chunk 1 | `micro_7cf39fa90427b216_1` | `vj_4cfecd824140d698e4279f6ec5994afd` |
| Chunk 2 | `micro_7cf39fa90427b216_2` | `vj_05b717e3be5bb95bccecc86a0052dd25` |
| Chunk 3 | `micro_7cf39fa90427b216_3` | `vj_84c7456bda15f0315da7d9888977efe9` |
| Chunk 4 | `micro_7cf39fa90427b216_4` | `vj_08d0f3db34a528d58d7c86c3562b20b6` |
| Chunk 5 | `micro_7cf39fa90427b216_5` | `vj_f23cd7939cc97c68f4556d3af5e00b8d` |
| Chunk 6 | `micro_7cf39fa90427b216_6` | `vj_8948afc2e6df1e4b39a7d90b96eacb4e` |
| Chunk 7 | `micro_7cf39fa90427b216_7` | `vj_a3e9757044f0d5208c3bee4b774226c7` |
| Chunk 8 | `micro_7cf39fa90427b216_8` | `vj_3675b639966c657730864a974113471f` |

> **Note**: To keep GitHub Actions CI runtime fast, the 8 generated chunks (~5.35M checks total)
> are not imported into the default `lake build` target; they can be regenerated and verified
> locally on demand using `gen_b74_chunk.py`.
