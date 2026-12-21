import json
import subprocess
import time
from pathlib import Path

LEAN_DIR = Path(r"C:\Users\28432\goldbach-fast\lean")
BENCH_DIR = Path(r"c:\Users\28432\Desktop\哥猜\KernelReflectNT\benchmarks")
BENCH_DIR.mkdir(parents=True, exist_ok=True)

def run_lean(path: Path, timeout_s: int = 45):
    t0 = time.perf_counter()
    try:
        p = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        dt = time.perf_counter() - t0
        out = (p.stdout + "\n" + p.stderr).strip()
        axioms = ""
        for ln in out.splitlines():
            if "depends on axioms:" in ln:
                axioms = ln.strip()
        return {"ok": p.returncode == 0, "time_s": round(dt, 3), "timeout": False, "axioms": axioms, "tail": out[-300:]}
    except subprocess.TimeoutExpired:
        dt = time.perf_counter() - t0
        return {"ok": False, "time_s": round(dt, 3), "timeout": True, "axioms": "", "tail": f"TIMEOUT > {timeout_s}s"}

results = {}

# --- Benchmark 1: Totient |S|=5 tree search ---
# 1a: Ours (KernelReflectNT: isCandPrime + decide +kernel)
b1_ours = BENCH_DIR / "b1_totient5_ours.lean"
b1_ours.write_text(r"""import Mathlib
def noSmallDiv37 (q : ℕ) : Bool :=
  q % 2 != 0 && q % 3 != 0 && q % 5 != 0 && q % 7 != 0 &&
  q % 11 != 0 && q % 13 != 0 && q % 17 != 0 && q % 19 != 0 &&
  q % 23 != 0 && q % 29 != 0 && q % 31 != 0 && q % 37 != 0
def isCandPrime (n : ℕ) : Bool :=
  if n ≤ 37 then n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19 || n == 23 || n == 29 || n == 31 || n == 37
  else noSmallDiv37 n
def compatWith (S : List ℕ) (x : ℕ) : Bool := S.all (fun p => (x - 1) % p != 0)
def checkTree : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, a, b, prev, S =>
    if a ≤ b then true else
      let d := a - b
      if (a + 2) % d != 0 then true else
        let x := (a + 2) / d
        x ≤ prev || !isCandPrime x || !compatWith S x
  | r + 2, a, b, prev, S =>
    if a ≤ b then true else
      let d := a - b
      let lo := max (prev + 1) (a / d + 1)
      let hi := ((r + 2) * a) / d
      if hi < lo then true else
        (List.range' lo (hi - lo + 1)).all (fun x =>
          if !isCandPrime x || !compatWith S x then true
          else checkTree (r + 1) (a * (x - 1)) (b * x) x (x :: S))
theorem bench_b1_ours : checkTree 5 3 2 3 [] = true := by decide +kernel
#print axioms bench_b1_ours
""", encoding="utf-8")

# 1b: Baseline naive decide with Nat.Prime
b1_naive = BENCH_DIR / "b1_totient5_naive_decide.lean"
b1_naive.write_text(r"""import Mathlib
def compatWith (S : List ℕ) (x : ℕ) : Bool := S.all (fun p => (x - 1) % p != 0)
def checkTreeNaive : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, a, b, prev, S =>
    if a ≤ b then true else
      let d := a - b
      if (a + 2) % d != 0 then true else
        let x := (a + 2) / d
        x ≤ prev || !(decide (Nat.Prime x)) || !compatWith S x
  | r + 2, a, b, prev, S =>
    if a ≤ b then true else
      let d := a - b
      let lo := max (prev + 1) (a / d + 1)
      let hi := ((r + 2) * a) / d
      if hi < lo then true else
        (List.range' lo (hi - lo + 1)).all (fun x =>
          if !(decide (Nat.Prime x)) || !compatWith S x then true
          else checkTreeNaive (r + 1) (a * (x - 1)) (b * x) x (x :: S))
theorem bench_b1_naive : checkTreeNaive 5 3 2 3 [] = true := by decide
#print axioms bench_b1_naive
""", encoding="utf-8")

# 1c: Baseline native_decide with Nat.Prime
b1_native = BENCH_DIR / "b1_totient5_native_decide.lean"
b1_native.write_text(b1_naive.read_text(encoding="utf-8").replace("by decide", "by native_decide").replace("bench_b1_naive", "bench_b1_native"), encoding="utf-8")

# --- Benchmark 2: @Nat.rec binary search linearization (k = 14, 18, 26) ---
def make_rec_bench(k: int, linear: bool) -> Path:
    p = BENCH_DIR / f"b2_rec_{'linear' if linear else 'naive'}_k{k}.lean"
    if not linear:
        code = f"""import Mathlib
def testW (z : ℕ) : Bool := z < 1000000
def recCut (k : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) id (fun j recL z => if testW (z + 2 ^ j) then recL (z + 2 ^ j) else recL z) k 0
theorem bench_rec : recCut {k} = recCut {k} := by
  dsimp [recCut]
  rfl
"""
    else:
        code = f"""import Mathlib
def testW (z : ℕ) : Bool := z < 1000000
def fastCut (w : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, z => z
  | j + 1, z => fastCut w j (if w (z + 2 ^ j) then z + 2 ^ j else z)
lemma natRec_eq (w : ℕ → Bool) : ∀ k z,
    @Nat.rec (fun _ => ℕ → ℕ) id (fun j recL z => if w (z + 2 ^ j) then recL (z + 2 ^ j) else recL z) k z = fastCut w k z
  | 0, _ => rfl
  | j + 1, z => by
    change (if w (z + 2 ^ j) then _ else _) = fastCut w (j + 1) z
    unfold fastCut; split_ifs <;> exact natRec_eq w j _
theorem bench_rec : @Nat.rec (fun _ => ℕ → ℕ) id (fun j recL z => if testW (z + 2 ^ j) then recL (z + 2 ^ j) else recL z) {k} 0 = fastCut testW {k} 0 :=
  natRec_eq testW {k} 0
#print axioms bench_rec
"""
    p.write_text(code, encoding="utf-8")
    return p

# --- Benchmark 3: Full end-to-end files ---
for name, path in [
    ("B1_totient5_ours_kernel", b1_ours),
    ("B1_totient5_naive_decide", b1_naive),
    ("B1_totient5_native_decide", b1_native),
    ("B2_rec_naive_k14", make_rec_bench(14, False)),
    ("B2_rec_naive_k18", make_rec_bench(18, False)),
    ("B2_rec_linear_k26", make_rec_bench(26, True)),
    ("Full_Core", Path(r"c:\Users\28432\Desktop\哥猜\KernelReflectNT\KernelReflectNT\Core.lean")),
    ("Full_TotientClassification", Path(r"c:\Users\28432\Desktop\哥猜\KernelReflectNT\KernelReflectNT\TotientClassification.lean")),
    ("Full_Card9TailBounds", Path(r"c:\Users\28432\Desktop\哥猜\KernelReflectNT\KernelReflectNT\Card9TailBounds.lean")),
]:
    print(f"Running {name}...", flush=True)
    r = run_lean(path, timeout_s=45)
    results[name] = r
    print(f"  -> ok={r['ok']} time={r['time_s']}s timeout={r['timeout']} {r['axioms']}", flush=True)

(BENCH_DIR / "ablation_results.json").write_text(json.dumps(results, indent=2, ensure_ascii=False), encoding="utf-8")
print("Saved ablation_results.json!")
