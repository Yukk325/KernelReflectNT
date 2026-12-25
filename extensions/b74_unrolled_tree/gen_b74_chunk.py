import json, sys
from math import gcd
from pathlib import Path

SCRATCH = Path(__file__).parent
sys.path.insert(0, str(SCRATCH))

W_VAL = 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530

def unrolled_f10() -> str:
    # Build unrolled expression definitionally equal to:
    # (Nat.rec (fun d => 2^d % v) (fun _ f d => (f (d/64)^64 * 2^(d % 64)) % v) 10 ((b*v+1)/a))
    # Depth 0: Nat.mod (Nat.pow 2 (d_10)) v
    def div64(expr: str, times: int) -> str:
        for _ in range(times):
            expr = f"Nat.div ({expr}) 64"
        return expr
    base_d = "Nat.div (Nat.add (Nat.mul b v) 1) a"
    cur = f"Nat.mod (Nat.pow 2 ({div64(base_d, 10)})) v"
    for step in range(9, -1, -1):
        d_step = div64(base_d, step)
        cur = f"Nat.mod (Nat.mul (Nat.pow ({cur}) 64) (Nat.pow 2 (Nat.mod ({d_step}) 64))) v"
    return cur

def build_b74_chunk(lo: int, hi: int):
    ts = [t for t in range(lo, hi) if gcd(t, W_VAL) == 1 and gcd(t - 1, 5 * 7 * 37 * 1307) == 1]
    assert len(ts) > 0

    f10_expr = unrolled_f10()
    helpers = f"""def b74W : Nat := {W_VAL}

def b74Keep (t : Nat) : Bool :=
  Nat.beq (Nat.gcd t b74W) 1 && Nat.beq (Nat.gcd (t - 1) (5 * 7 * 37 * 1307)) 1

def b74Test (a b v : Nat) : Bool :=
  (!(Nat.beq (Nat.gcd v b74W) 1) ||
   !(Nat.beq (Nat.gcd (Nat.div (Nat.add (Nat.mul (Nat.mul 4 b) v) 1) 3) b74W) 1) ||
   !(Nat.beq ({f10_expr}) 1))

def b74Tree (p : Nat → Bool) (m : Nat) : Nat → Nat → Bool
  | 0, x => p x
  | n + 1, x => b74Tree p m n x && b74Tree p m n (x + m * 2 ^ n)

lemma b74TreeSound (p : Nat → Bool) (m n x : Nat) (ok : b74Tree p m n x = true) :
    ∀ i : Nat, i < 2 ^ n → p (x + m * i) = true := by
  induction n generalizing x with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simpa [b74Tree] using ok
  | succ n ih =>
    unfold b74Tree at ok
    rw [Bool.and_eq_true] at ok
    intro i hi
    by_cases h : i < 2 ^ n
    · exact ih x ok.1 i h
    · rw [pow_succ] at hi
      have h' := ih (x + m * 2 ^ n) ok.2 (i - 2 ^ n) (by omega)
      have heq : x + m * 2 ^ n + m * (i - 2 ^ n) = x + m * i := by
        have hle : 2 ^ n ≤ i := by omega
        calc x + m * 2 ^ n + m * (i - 2 ^ n)
            = x + m * (2 ^ n + (i - 2 ^ n)) := by ring
          _ = x + m * i := by rw [Nat.add_sub_of_le hle]
      rwa [heq] at h'

lemma b74Progression6 (m b lo hi s : Nat) (p : Nat → Bool)
    (pos : 0 < m) (cop : Nat.gcd m b = 1) (start : m ∣ b * s + 1)
    (first : s < lo + m) (last : hi < s + m * (6 * 8192))
    (h0 : b74Tree p m 13 s = true)
    (h1 : b74Tree p m 13 (s + m * 8192) = true)
    (h2 : b74Tree p m 13 (s + m * (2 * 8192)) = true)
    (h3 : b74Tree p m 13 (s + m * (3 * 8192)) = true)
    (h4 : b74Tree p m 13 (s + m * (4 * 8192)) = true)
    (h5 : b74Tree p m 13 (s + m * (5 * 8192)) = true) :
    ∀ v : Nat, lo ≤ v → v ≤ hi → m ∣ b * v + 1 → p v = true := by
  intro v hv hv' hd
  have hm : Nat.ModEq m s v := by
    apply Nat.ModEq.cancel_left_of_coprime cop
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n := m) 1)
    exact start.modEq_zero_nat.trans hd.zero_modEq_nat
  have hsv : s ≤ v := by
    by_contra! bad
    have hle := Nat.le_of_dvd (by omega : 0 < s - v) hm.symm.dvd'
    omega
  obtain ⟨i, hi'⟩ := hm.dvd'
  have he : v = s + m * i := by omega
  have hlt : i < 6 * 8192 := by
    apply (Nat.mul_lt_mul_left pos).mp
    omega
  rw [he]
  have hblk : i / 8192 < 6 := by omega
  interval_cases hk : i / 8192
  · exact b74TreeSound p m 13 s h0 i (by omega)
  · have h' := b74TreeSound p m 13 (s + m * 8192) h1 (i - 8192) (by omega)
    have heq : s + m * 8192 + m * (i - 8192) = s + m * i := by
      have : 8192 ≤ i := by omega
      calc s + m * 8192 + m * (i - 8192) = s + m * (8192 + (i - 8192)) := by ring
        _ = s + m * i := by rw [Nat.add_sub_of_le this]
    rwa [heq] at h'
  · have h' := b74TreeSound p m 13 (s + m * (2 * 8192)) h2 (i - 2 * 8192) (by omega)
    have heq : s + m * (2 * 8192) + m * (i - 2 * 8192) = s + m * i := by
      have : 2 * 8192 ≤ i := by omega
      calc s + m * (2 * 8192) + m * (i - 2 * 8192) = s + m * (2 * 8192 + (i - 2 * 8192)) := by ring
        _ = s + m * i := by rw [Nat.add_sub_of_le this]
    rwa [heq] at h'
  · have h' := b74TreeSound p m 13 (s + m * (3 * 8192)) h3 (i - 3 * 8192) (by omega)
    have heq : s + m * (3 * 8192) + m * (i - 3 * 8192) = s + m * i := by
      have : 3 * 8192 ≤ i := by omega
      calc s + m * (3 * 8192) + m * (i - 3 * 8192) = s + m * (3 * 8192 + (i - 3 * 8192)) := by ring
        _ = s + m * i := by rw [Nat.add_sub_of_le this]
    rwa [heq] at h'
  · have h' := b74TreeSound p m 13 (s + m * (4 * 8192)) h4 (i - 4 * 8192) (by omega)
    have heq : s + m * (4 * 8192) + m * (i - 4 * 8192) = s + m * i := by
      have : 4 * 8192 ≤ i := by omega
      calc s + m * (4 * 8192) + m * (i - 4 * 8192) = s + m * (4 * 8192 + (i - 4 * 8192)) := by ring
        _ = s + m * i := by rw [Nat.add_sub_of_le this]
    rwa [heq] at h'
  · have h' := b74TreeSound p m 13 (s + m * (5 * 8192)) h5 (i - 5 * 8192) (by omega)
    have heq : s + m * (5 * 8192) + m * (i - 5 * 8192) = s + m * i := by
      have : 5 * 8192 ≤ i := by omega
      calc s + m * (5 * 8192) + m * (i - 5 * 8192) = s + m * (5 * 8192 + (i - 5 * 8192)) := by ring
        _ = s + m * i := by rw [Nat.add_sub_of_le this]
    rwa [heq] at h'

def b74CheckSieve (lo : Nat) (keep : List Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let t := lo + n
    (!b74Keep t || keep.any (fun x => Nat.beq x t)) && b74CheckSieve lo keep n

lemma b74CheckSieveSound (lo : Nat) (keep : List Nat) (n t : Nat)
    (hok : b74CheckSieve lo keep n = true) (hlo : lo ≤ t) (hhi : t < lo + n) (hk : b74Keep t = true) :
    t ∈ keep := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold b74CheckSieve at hok
    rw [Bool.and_eq_true] at hok
    by_cases heq : t = lo + n
    · subst heq
      have h1 := hok.1
      rw [Bool.or_eq_true, hk] at h1
      have hany : keep.any (fun x => Nat.beq x (lo + n)) = true := h1.resolve_left (by decide)
      rw [List.any_eq_true] at hany
      rcases hany with ⟨x, hx, hxeq⟩
      have : x = lo + n := Nat.beq_eq.mp hxeq
      rwa [← this]
    · exact ih hok.2 (by omega)
"""

    # Compute exact parameters for each surviving t
    t_specs = []
    for t in ts:
        a = 1296 * 1306 * (t - 1)
        b = 1295 * 1307 * t
        H = (3 * a) // (a - b)
        k = (17 * a) // (8 * (a - b))
        vlo = max((H - 2) ** 3, (k + 1) * (H + 1) * (a * k * H + 1) // (a * k * H - b * ((k + 1) * (H + 1))) + 1)
        vhi = (k + 1) * (k + 1) * (a * k * k + 1) // (a * k * k - b * ((k + 1) * (k + 1)))
        m = 16 * a
        assert gcd(m, b) == 1
        r0 = (-pow(b, -1, m)) % m
        s = vlo + ((r0 - vlo) % m)
        assert vhi < s + m * (6 * 8192), f"t={t} exceeds 6*8192!"
        t_specs.append((t, a, b, m, vlo, vhi, s))

    # Group all t_specs into 4 top-level conjunction lemmas (zero thread-limit fault, 4-way parallel!)
    num_groups = min(4, len(t_specs))
    groups = [[] for _ in range(num_groups)]
    for idx, spec in enumerate(t_specs):
        groups[idx % num_groups].append((idx, spec))

    extra = []
    # Map (idx, blk) -> projection expression
    proj_map = {}
    for g_idx, g_items in enumerate(groups):
        props = []
        pos_list = []
        for idx, (t, a, b, m, vlo, vhi, s) in g_items:
            for blk in range(6):
                st = s if blk == 0 else f"({s} + {m} * ({blk} * 8192))" if blk > 1 else f"({s} + {m} * 8192)"
                props.append(f"(b74Tree (b74Test {a} {b}) {m} 13 {st} = true)")
                pos_list.append((idx, blk))
        conj_ty = " ∧ ".join(props)
        conj_pf = "⟨" + ", ".join("by decide +kernel" for _ in props) + "⟩"
        extra.append(f"lemma b74_g{g_idx} : {conj_ty} := {conj_pf}")
        total = len(pos_list)
        for pos, (idx, blk) in enumerate(pos_list):
            if total == 1:
                expr = f"b74_g{g_idx}"
            else:
                expr = f"b74_g{g_idx}." + ("2." * pos) + ("1" if pos < total - 1 else "")
                expr = expr.rstrip(".")
            proj_map[(idx, blk)] = expr

    # Emit sieve lemma
    keep_str = "[" + ", ".join(str(t) for t in ts) + "]"
    extra.append(f"lemma b74_sieve_ok : b74CheckSieve {lo} {keep_str} {hi - lo} = true := by decide +kernel")

    helpers = helpers + "\n" + "\n".join(extra) + "\n"

    # Proof body
    body_lines = [
        "by",
        "  dsimp only",
        "  intro t hlo hhi hkeep",
        f"  have hmem : t ∈ ({keep_str} : List Nat) := b74CheckSieveSound {lo} {keep_str} {hi - lo} t b74_sieve_ok hlo hhi hkeep",
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem",
    ]
    rcases_pat = " | ".join("rfl" for _ in ts)
    if len(ts) == 1:
        body_lines.append("  subst hmem")
        t, a, b, m, vlo, vhi, s = t_specs[0]
        hs = " ".join(proj_map[(0, blk)] for blk in range(6))
        body_lines.append(f"  exact b74Progression6 {m} {b} {vlo} {vhi} {s} (b74Test {a} {b}) (by omega) (by decide) (by decide) (by omega) (by omega) {hs}")
    else:
        body_lines.append(f"  rcases hmem with {rcases_pat}")
        for idx, (t, a, b, m, vlo, vhi, s) in enumerate(t_specs):
            hs = " ".join(proj_map[(idx, blk)] for blk in range(6))
            body_lines.append(f"  · exact b74Progression6 {m} {b} {vlo} {vhi} {s} (b74Test {a} {b}) (by omega) (by decide) (by decide) (by omega) (by omega) {hs}")

    return helpers, "\n".join(body_lines), ts


if __name__ == "__main__":
    from pm_mcp import ProofMeshMCP
    cli = ProofMeshMCP()
    # Check skeleton job status!
    r = cli.call_tool("get_verification_job", {"job_id": "vj_4a1b5edf40712b4aa235d093ddab0749"})
    print("SKELETON JOB:", json.dumps(r, ensure_ascii=False, indent=2)[:1500])
