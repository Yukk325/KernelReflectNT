"""
Fine-grained Lean 4.36.0 profiler ablation suite for KernelReflectNT.

Uses `set_option profiler true` on minimal-import standalone benchmarks (exact
verbatim predicates from TotientClassification.lean, TotientCard6.lean, and
ErdosStraus.lean) to separate net kernel typechecking time (ms) from Mathlib
cold-import overhead, measuring:
  - Exp A: Mechanism & TCB comparison (KernelReflectNT `decide +kernel` vs `native_decide`)
           on both Case Study 1 (Totient |S|=5 full search tree & |S|=6 depth-14 chunk)
           and Case Study 2 (Erdos-Straus <= 100,000 full 5-chunk verification).
  - Exp B: Binary-tree depth scaling (d in {6, 8, 10, 12, 14}) vs linear recursion
           on Case Study 1's |S|=6 kernel loop `treeScanR2 3436992 3436930 [1327, 37, 7, 5]`.
  - Exp C: Prime over-approximation filter threshold (p_max in {19, 29, 37, 53}) trade-off
           between false-positive composite rate and net kernel reduction time (ms)
           on the exact |S|=6 depth-14 workload (16,384 odd steps, q in [55437, 88203]).
"""

import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

LEAN_WORKDIR = Path(r"C:\Users\28432\goldbach-fast\lean")
OUT_JSON = Path(r"c:\Users\28432\Desktop\哥猜\KernelReflectNT\benchmarks\profiler_results.json")


def parse_profiler_ms(output: str):
    per_lemma_tc_ms = []
    for m in re.finditer(r"type checking took ([0-9.]+)(ms|s)", output):
        val = float(m.group(1))
        if m.group(2) == "s":
            val *= 1000.0
        per_lemma_tc_ms.append(round(val, 2))

    cum = {}
    in_cum = False
    for line in output.splitlines():
        if "cumulative profiling times:" in line:
            in_cum = True
            continue
        if in_cum:
            m = re.match(r"^\s+(.+?)\s+([0-9.]+)(ms|s)\s*$", line)
            if m:
                key = m.group(1).strip()
                val = float(m.group(2))
                if m.group(3) == "s":
                    val *= 1000.0
                cum[key] = round(val, 2)
            elif line.strip():
                in_cum = False

    axioms = []
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", output):
        raw = m.group(1).strip()
        axioms = [a.strip() for a in raw.split(",") if a.strip()] if raw else []
    if "does not depend on any axioms" in output:
        axioms = []

    return {
        "type_checking_ms": cum.get("type checking", sum(per_lemma_tc_ms)),
        "elaboration_ms": cum.get("elaboration", 0.0),
        "tactic_execution_ms": cum.get("tactic execution", 0.0),
        "per_lemma_tc_ms": per_lemma_tc_ms,
        "axioms": axioms,
    }


def run_lean_snippet(name: str, code: str, timeout: int = 120):
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", prefix=f"prof_{name}_", delete=False, encoding="utf-8"
    ) as f:
        f.write("set_option profiler true\n\n" + code)
        tmp_path = f.name
    try:
        t0 = time.perf_counter()
        proc = subprocess.run(
            ["lake", "env", "lean", tmp_path],
            cwd=str(LEAN_WORKDIR),
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        prof = parse_profiler_ms(combined)
        err_line = ""
        if proc.returncode != 0:
            for ln in combined.splitlines():
                if "error:" in ln:
                    err_line = ln.strip()
                    break
        return {
            "name": name,
            "exit_code": proc.returncode,
            "wall_ms": wall_ms,
            "type_checking_ms": prof["type_checking_ms"],
            "elaboration_ms": prof["elaboration_ms"],
            "tactic_execution_ms": prof["tactic_execution_ms"],
            "axioms": prof["axioms"],
            "error": err_line,
        }
    finally:
        try:
            os.remove(tmp_path)
        except OSError:
            pass


# Exact verbatim Totient |S|=5 checkTree from TotientClassification.lean
TOTIENT_CARD5_DEFS = r"""
def noSmallDiv37 (q : Nat) : Bool :=
  q % 2 != 0 && q % 3 != 0 && q % 5 != 0 && q % 7 != 0 &&
  q % 11 != 0 && q % 13 != 0 && q % 17 != 0 && q % 19 != 0 &&
  q % 23 != 0 && q % 29 != 0 && q % 31 != 0 && q % 37 != 0

def isCandPrime (n : Nat) : Bool :=
  if n ≤ 37 then
    n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19 ||
    n == 23 || n == 29 || n == 31 || n == 37
  else
    noSmallDiv37 n

def compatWith (S : List Nat) (x : Nat) : Bool :=
  S.all (fun p => (x - 1) % p != 0)

def checkTree (allowed : List (List Nat)) : Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _ => false
  | 1, a, b, prev, S =>
    if a ≤ b then true
    else
      let d := a - b
      if (a + 2) % d != 0 then true
      else
        let x := (a + 2) / d
        if x ≤ prev || !isCandPrime x || !compatWith S x then true
        else allowed.contains (S.reverse ++ [x])
  | r + 2, a, b, prev, S =>
    if a ≤ b then true
    else
      let d := a - b
      let lo := max (prev + 1) (a / d + 1)
      let hi := ((r + 2) * a) / d
      if hi < lo then true
      else
        (List.range' lo (hi - lo + 1)).all (fun x =>
          if !isCandPrime x || !compatWith S x then true
          else checkTree allowed (r + 1) (a * (x - 1)) (b * x) x (x :: S))
"""

# Exact verbatim Erdos-Straus verifier from ErdosStraus.lean
ES_DEFS = r"""
def noSmallDiv37ES (q : Nat) : Bool :=
  q % 2 != 0 && q % 3 != 0 && q % 5 != 0 && q % 7 != 0 &&
  q % 11 != 0 && q % 13 != 0 && q % 17 != 0 && q % 19 != 0 &&
  q % 23 != 0 && q % 29 != 0 && q % 31 != 0 && q % 37 != 0

def checkESPair (n d u : Nat) : Bool :=
  let mod := 4 * d * u - 1
  (n + d) % mod == 0 || (u * n + 1) % mod == 0

def checkESRow (n d u : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 => checkESPair n d u || checkESRow n d (u + 1) fuel

def checkESRect (n d uFuel : Nat) : Nat → Bool
  | 0 => false
  | dFuel + 1 => checkESRow n d 1 uFuel || checkESRect n (d + 1) uFuel dFuel

def hasOddDiv (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if d < n then
      if n % d == 0 then true
      else hasOddDiv n (d + 2) fuel
    else false

def checkESMod24 (m : Nat) : Bool :=
  let n := 24 * m + 1
  !noSmallDiv37ES n ||
  checkESRect n 1 8 4 ||
  checkESRect n 1 40 16 ||
  hasOddDiv n 41 140 ||
  checkESRect n 1 150 14

def treeScanES : Nat → Nat → Bool
  | 0, m0 => checkESMod24 m0
  | d + 1, m0 => treeScanES d m0 && treeScanES d (m0 + 2 ^ d)
"""

# Exact verbatim |S|=6 checkOneX & treeScanR2 from TotientCard6.lean
CARD6_R2_TEMPLATE = r"""
def filterFn (q : Nat) : Bool :=
  {filter_body}

def isCandPrime6 (n : Nat) : Bool :=
  if n ≤ {p_max} then
    {small_primes_check}
  else
    filterFn n

def compatWith6 (S : List Nat) (x : Nat) : Bool :=
  S.all (fun p => (x - 1) % p != 0)

def checkOneX (a b : Nat) (S : List Nat) (x : Nat) : Bool :=
  if !isCandPrime6 x || !compatWith6 S x then true
  else
    let a1 := a * (x - 1)
    let b1 := b * x
    if a1 ≤ b1 then true
    else
      let d1 := a1 - b1
      if (a1 + 2) % d1 != 0 then true
      else
        let y := (a1 + 2) / d1
        y ≤ x || !isCandPrime6 y || !compatWith6 (x :: S) y

def treeScanR2 (a b : Nat) (S : List Nat) : Nat → Nat → Bool
  | 0, x0 => checkOneX a b S x0
  | d + 1, x0 => treeScanR2 a b S d x0 && treeScanR2 a b S d (x0 + 2 * 2 ^ d)

def linearScanR2 (a b : Nat) (S : List Nat) (x : Nat) : Nat → Bool
  | 0 => true
  | f + 1 => checkOneX a b S x && linearScanR2 a b S (x + 2) f
"""

PRIMES_UP_TO = {
    19: [2, 3, 5, 7, 11, 13, 17, 19],
    29: [2, 3, 5, 7, 11, 13, 17, 19, 23, 29],
    37: [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37],
    53: [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53],
}


def make_card6_defs(p_max: int) -> str:
    ps = PRIMES_UP_TO[p_max]
    filter_body = " && ".join(f"q % {p} != 0" for p in ps)
    small_check = " || ".join(f"n == {p}" for p in ps if p >= 5)
    return CARD6_R2_TEMPLATE.format(
        filter_body=filter_body, p_max=p_max, small_primes_check=small_check
    )


def compute_filter_stats(p_max: int, lo: int, count: int):
    filt = PRIMES_UP_TO[p_max]

    def is_prime(n):
        if n < 2:
            return False
        d = 2
        while d * d <= n:
            if n % d == 0:
                return False
            d += 1
        return True

    survivors = 0
    true_primes = 0
    for i in range(count):
        q = lo + 2 * i
        if all(q % p != 0 for p in filt):
            survivors += 1
            if is_prime(q):
                true_primes += 1
    false_pos = survivors - true_primes
    return {
        "total_odd": count,
        "survivors": survivors,
        "true_primes": true_primes,
        "false_positives": false_pos,
        "fp_rate_pct": round(100.0 * false_pos / survivors, 2) if survivors else 0.0,
    }


def main():
    results = {"exp_A_mechanism": [], "exp_B_depth": [], "exp_C_filter": []}

    print("=== Experiment A: Mechanism & TCB Comparison (Net Profiler ms) ===")
    # A1: Totient |S|=5 full search tree (checkTree [] 5 3 2 0 [] = true)
    for tag, tactic in [("totient_card5_kernel", "decide +kernel"), ("totient_card5_native", "native_decide")]:
        code = TOTIENT_CARD5_DEFS + f"\ntheorem bench : checkTree [] 5 3 2 0 [] = true := by {tactic}\n#print axioms bench\n"
        r = run_lean_snippet(tag, code)
        print(r)
        results["exp_A_mechanism"].append(r)

    # A2: Totient |S|=6 depth-14 chunk (16,384 odd steps, prefix [1327, 37, 7, 5])
    base_c6 = make_card6_defs(37)
    for tag, tactic in [("totient_card6_d14_kernel", "decide +kernel"), ("totient_card6_d14_native", "native_decide")]:
        code = base_c6 + f"\ntheorem bench : treeScanR2 3436992 3436930 [1327, 37, 7, 5] 14 55437 = true := by {tactic}\n#print axioms bench\n"
        r = run_lean_snippet(tag, code)
        print(r)
        results["exp_A_mechanism"].append(r)

    # A3: Erdos-Straus <= 100,000 (all 5 chunks)
    for tag, tactic in [("es_100k_kernel", "decide +kernel"), ("es_100k_native", "native_decide")]:
        code = ES_DEFS + f"""
theorem c0 : treeScanES 10 1 = true := by {tactic}
theorem c1 : treeScanES 10 1025 = true := by {tactic}
theorem c2 : treeScanES 10 2049 = true := by {tactic}
theorem c3 : treeScanES 10 3073 = true := by {tactic}
theorem c4 : treeScanES 7 4097 = true := by {tactic}
theorem bench : treeScanES 10 1 = true ∧ treeScanES 10 1025 = true ∧ treeScanES 10 2049 = true ∧ treeScanES 10 3073 = true ∧ treeScanES 7 4097 = true :=
  ⟨c0, c1, c2, c3, c4⟩
#print axioms bench
"""
        r = run_lean_snippet(tag, code)
        print(r)
        results["exp_A_mechanism"].append(r)

    print("\n=== Experiment B: Binary-Tree Depth Scaling vs Linear Recursion ===")
    # B0: Linear recursion on 16,384 steps (same workload as d=14!)
    r_lin = run_lean_snippet(
        "linear_16384_kernel",
        base_c6 + "\ntheorem bench : linearScanR2 3436992 3436930 [1327, 37, 7, 5] 55437 16384 = true := by decide +kernel\n",
    )
    print(r_lin)
    results["exp_B_depth"].append({**r_lin, "depth": "linear(16384)", "leaves": 16384})

    # B1: Binary-tree scaling for d in {6, 8, 10, 12, 14}
    for d in [6, 8, 10, 12, 14]:
        leaves = 2 ** d
        code = base_c6 + f"\ntheorem bench : treeScanR2 3436992 3436930 [1327, 37, 7, 5] {d} 55437 = true := by decide +kernel\n#print axioms bench\n"
        r = run_lean_snippet(f"tree_d{d}", code)
        r["depth"] = d
        r["leaves"] = leaves
        r["us_per_leaf"] = round(1000.0 * r["type_checking_ms"] / leaves, 2) if r["exit_code"] == 0 else None
        print(r)
        results["exp_B_depth"].append(r)

    print("\n=== Experiment C: Prime Filter Threshold Trade-off (p_max in {19, 29, 37, 53}) ===")
    # Exact |S|=6 depth-14 workload (16,384 odd steps, q in [55437, 88203])
    for p_max in [19, 29, 37, 53]:
        code = make_card6_defs(p_max) + \
            "\ntheorem bench : treeScanR2 3436992 3436930 [1327, 37, 7, 5] 14 55437 = true := by decide +kernel\n"
        r = run_lean_snippet(f"filter_p{p_max}", code)
        stats = compute_filter_stats(p_max, 55437, 16384)
        r.update({"p_max": p_max, **stats})
        print(r)
        results["exp_C_filter"].append(r)

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved all profiler results to {OUT_JSON}")


if __name__ == "__main__":
    main()
