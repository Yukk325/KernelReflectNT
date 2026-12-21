# KernelReflectNT

**Pure-Kernel Reflective Certification for Computational Number Theory in Lean 4 (Zero `sorry`, Zero `native_decide`, Zero Extra Axioms).**

## Repository Structure

- `KernelReflectNT/Core.lean` — Reusable pure-kernel primitives (29.53s, standard axioms only):
  - `noSmallDiv37` & `gcd_primorial29_eq_one_of_prime` (fast over-approximate prime filters)
  - `natModInv` & `zmod_inv_eq_of_mul_mod` (pure-`Nat` extended GCD modular inverse)
  - `fastSqrt` & `eq_natSqrt_of_bounds` (structural Newton integer square root)
  - `fastCut` & `natRec_cut_eq_fastCut` (linearization of `@Nat.rec` binary search)
  - `monotone_mul_sub_one` & `scanRange_sound` (fraction-free `ℕ` monotonicity & range scanner)
- **Case Study 1 — Erdős #411 Totient Equation**:
  - `KernelReflectNT/TotientClassification.lean` — End-to-end certified classification (`erdos411_totient_classification_le_five`) for $1 \le |S| \le 5$ (34.71s, standard axioms only).
  - `KernelReflectNT/TotientCard6.lean` — Pure-kernel proof (`erdos411_totient_card6`) that no solution exists for $|S| = 6$, combining a pure-kernel `lucas_primality` certificate for $473{,}896{,}897$ with depth-14 binary-tree odd-step reflection (345.47s, standard axioms only).
  - `KernelReflectNT/Card9TailBounds.lean` — Machine-checked sharp five-prime tail cutoffs (`p411_5n7_card9_r5_tail_bounds`) for all 30 surviving three-prime prefixes in the $|S| = 9$ branch (31.45s local / 7.30s remote cloud).
- `KernelReflectNT.lean` — Root entry point exporting all five modules (`lake build`).
- `.github/workflows/ci.yml` — Automated GitHub Actions CI compiling all modules on Lean 4.36.0 and auditing zero `sorry` / zero `native_decide`.
- **Case Study 2 — Erdős–Straus Conjecture**:
  - `KernelReflectNT/ErdosStraus.lean` — Pure-kernel certification (`erdos_straus_upto_1000000`) of $4/n = 1/x + 1/y + 1/z$ for all $2 \le n \le 1{,}000{,}000$ via mod-24 algebraic covering, `noSmallDiv37ES` prime-scaling reduction (98.14% elimination), small-modulus Type-I/II witnesses, strong-induction composite sieving, and 41 depth-10 binary-tree chunks (179.19s, standard axioms only).
- **Benchmarks**:
  - `benchmarks/run_ablation.py` & `benchmarks/ablation_results.json` — Full-Mathlib ablation suite (`decide` vs `native_decide` vs `KernelReflectNT`).
  - `benchmarks/run_profiler_ablation.py` & `benchmarks/profiler_results.json` — Zero-Mathlib fine-grained Lean 4.36 `profiler` ablations (exact net kernel ms, tree-depth scaling $d \in \{6, 8, 10, 12, 14\}$, and prime-filter threshold trade-off $p_{\max} \in \{19, 29, 37, 53\}$).
- **Manuscript & Submission Kit**:
  - `paper/main.tex` — Complete Elsevier `elsarticle` LaTeX manuscript (with 4 native `pgfplots` vector figures, 3 tables, and 29 references) targeting *Applied Mathematics and Computation* (CAS Tier-2).
  - `paper/cover_letter.txt` & `paper/SUBMISSION_CHECKLIST.md` — Ready-to-use Cover Letter and step-by-step submission guide.

## Verification

All theorems compile cleanly with Lean `v4.36.0` (0 warnings, 0 `sorry`, 0 `native_decide`) and depend exclusively on `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`).
