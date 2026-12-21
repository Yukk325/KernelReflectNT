import Mathlib

/-!
# KernelReflectNT.TotientCard6

Pure-kernel proof (0 `sorry`, 0 `native_decide`, standard axioms only) that the
Erdős #411 totient equation
  `3 * ∏ q ∈ S, (q - 1) = 2 * (∏ q ∈ S, q + 1)`
has **no** solution with `|S| = 6`, all `q ∈ S` prime `≥ 5`, and `∀ q r ∈ S, ¬ q ∣ r - 1`.
-/

namespace KernelReflectNT

/-! ### 1. Fast Pure-`Nat` Primitives & Binary Modular Exponentiation -/

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      powModAux m fuel ((base * base) % m) (exp / 2) acc'

private def powMod (a e m : ℕ) : ℕ := powModAux m 64 (a % m) e (1 % m)

private lemma powModAux_zmod (m : ℕ) [NeZero m] :
    ∀ (fuel base exp acc : ℕ), exp < 2 ^ fuel →
      ((powModAux m fuel base exp acc : ℕ) : ZMod m) = (acc : ZMod m) * (base : ZMod m) ^ exp
  | 0, _, exp, acc, hexp => by
    have h0 : exp = 0 := by simp at hexp; exact hexp
    subst h0; simp [powModAux]
  | fuel + 1, base, exp, acc, hexp => by
    unfold powModAux
    by_cases h0 : exp = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hexp2 : exp / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hcast_sq : (((base * base) % m : ℕ) : ZMod m) = (base : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod]; push_cast; ring
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [powModAux_zmod m fuel ((base * base) % m) (exp / 2) ((acc * base) % m) hexp2]
        rw [hcast_sq, ← pow_mul, ZMod.natCast_mod]; push_cast
        have he : exp = 2 * (exp / 2) + 1 := by omega
        conv_rhs => rw [he, pow_succ]
        ring
      · simp only [hodd, ↓reduceIte]
        rw [powModAux_zmod m fuel ((base * base) % m) (exp / 2) acc hexp2]
        rw [hcast_sq, ← pow_mul]
        have he : exp = 2 * (exp / 2) := by omega
        conv_rhs => rw [he]

private lemma zmod_pow_eq_powMod (a e m : ℕ) [NeZero m] (he : e < 2 ^ 64) :
    (a : ZMod m) ^ e = (powMod a e m : ZMod m) := by
  unfold powMod
  rw [powModAux_zmod m 64 (a % m) e (1 % m) he]
  rw [ZMod.natCast_mod, ZMod.natCast_mod]
  simp

private def noSmallDiv37_c6 (q : ℕ) : Bool :=
  q % 2 != 0 && q % 3 != 0 && q % 5 != 0 && q % 7 != 0 &&
  q % 11 != 0 && q % 13 != 0 && q % 17 != 0 && q % 19 != 0 &&
  q % 23 != 0 && q % 29 != 0 && q % 31 != 0 && q % 37 != 0

private def isCandPrime6 (n : ℕ) : Bool :=
  if n ≤ 37 then
    n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19 ||
    n == 23 || n == 29 || n == 31 || n == 37
  else
    noSmallDiv37_c6 n

private lemma prime_mod_ne_zero6 {q p : ℕ} (hq : q.Prime) (hp : 2 ≤ p) (hpg : p < q) :
    q % p ≠ 0 := by
  intro h
  rcases hq.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h) with rfl | rfl <;> omega

private lemma isCandPrime6_of_prime {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    isCandPrime6 q = true := by
  unfold isCandPrime6
  split_ifs with h37
  · have hsmall : ∀ x ≤ 37, 5 ≤ x → x.Prime →
        (x == 5 || x == 7 || x == 11 || x == 13 || x == 17 || x == 19 ||
         x == 23 || x == 29 || x == 31 || x == 37) = true := by decide
    exact hsmall q h37 h5 hq
  · have h38 : 38 ≤ q := by omega
    simp only [noSmallDiv37_c6, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)
    · exact prime_mod_ne_zero6 hq (by omega) (by omega)

private def prodSub1_6 : List ℕ → ℕ
  | [] => 1
  | x :: xs => (x - 1) * prodSub1_6 xs

private def prodId_6 : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * prodId_6 xs

private lemma prodSub1_6_pos : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) → 0 < prodSub1_6 L
  | [], _ => by simp [prodSub1_6]
  | x :: xs, h => Nat.mul_pos (by have := h x (by simp); omega)
      (prodSub1_6_pos xs (fun y hy => h y (by simp [hy])))

private lemma prodSub1_6_le_prodId_6 : ∀ L : List ℕ, prodSub1_6 L ≤ prodId_6 L
  | [] => le_refl 1
  | x :: xs => Nat.mul_le_mul (Nat.sub_le x 1) (prodSub1_6_le_prodId_6 xs)

private lemma bernoulli6 (q : ℕ) :
    ∀ L : List ℕ, (∀ x ∈ L, q ≤ x) →
      (q - L.length) * prodId_6 L ≤ q * prodSub1_6 L
  | [], _ => by simp [prodId_6, prodSub1_6]
  | x :: xs, h => by
    have hqx : q ≤ x := h x (by simp)
    have ih := bernoulli6 q xs (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, prodId_6, prodSub1_6]
    by_cases hlen : xs.length + 1 ≤ q
    · have hstep : (q - (xs.length + 1)) * x ≤ (q - xs.length) * (x - 1) := by
        zify [show xs.length + 1 ≤ q by omega, show xs.length ≤ q by omega, show 1 ≤ x by omega]
        nlinarith
      calc (q - (xs.length + 1)) * (x * prodId_6 xs)
          = ((q - (xs.length + 1)) * x) * prodId_6 xs := by ring
        _ ≤ ((q - xs.length) * (x - 1)) * prodId_6 xs := Nat.mul_le_mul_right _ hstep
        _ = (x - 1) * ((q - xs.length) * prodId_6 xs) := by ring
        _ ≤ (x - 1) * (q * prodSub1_6 xs) := Nat.mul_le_mul_left _ ih
        _ = q * ((x - 1) * prodSub1_6 xs) := by ring
    · have hz : q - (xs.length + 1) = 0 := by omega
      rw [hz, zero_mul]; exact Nat.zero_le _

private lemma prodId_6_ge_sq :
    ∀ L : List ℕ, 2 ≤ L.length → ∀ q, 1 ≤ q → (∀ x ∈ L, q ≤ x) → q * q ≤ prodId_6 L
  | [], h, _, _, _ => by simp at h
  | [_], h, _, _, _ => by simp at h
  | x :: y :: xs, _, q, hq1, h => by
    simp only [prodId_6]
    have hx : q ≤ x := h x (by simp)
    have hy : q ≤ y := h y (by simp)
    have hxs : 1 ≤ prodId_6 xs := by
      have : ∀ M : List ℕ, (∀ z ∈ M, 1 ≤ z) → 1 ≤ prodId_6 M := by
        intro M; induction M with
        | nil => intro _; simp [prodId_6]
        | cons z zs ih => intro hz; simp only [prodId_6]; exact Nat.mul_pos (hz z (by simp)) (ih (fun w hw => hz w (by simp [hw])))
      exact this xs (fun z hz => le_trans hq1 (h z (by simp [hz])))
    calc q * q ≤ x * y := Nat.mul_le_mul hx hy
      _ = x * y * 1 := (mul_one _).symm
      _ ≤ x * y * prodId_6 xs := Nat.mul_le_mul_left _ hxs
      _ = x * (y * prodId_6 xs) := by ring

private lemma head_bounds6 {a b q : ℕ} {rest : List ℕ}
    (hq5 : 5 ≤ q) (hrest_ge : ∀ x ∈ rest, q ≤ x) (hrest_ne : rest ≠ [])
    (hEq : a * ((q - 1) * prodSub1_6 rest) = b * (q * prodId_6 rest) + 2) :
    b < a ∧ a < (a - b) * q ∧ (a - b) * q ≤ (rest.length + 1) * a := by
  have hL_ge : ∀ x ∈ q :: rest, q ≤ x := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact le_refl x
    · exact hrest_ge x hx
  have hle_id := prodSub1_6_le_prodId_6 (q :: rest)
  have hba : b < a := by
    by_contra h
    have h1 := Nat.mul_le_mul (Nat.le_of_not_lt h) hle_id
    simp only [prodSub1_6, prodId_6] at h1; omega
  have hlow : a < (a - b) * q := by
    have hrest_pos := prodSub1_6_pos rest (fun x hx => le_trans (by omega : 2 ≤ q) (hrest_ge x hx))
    have h1 : b * q * prodSub1_6 rest < a * (q - 1) * prodSub1_6 rest := by
      have hle := Nat.mul_le_mul_left (b * q) (prodSub1_6_le_prodId_6 rest)
      have heq' : a * (q - 1) * prodSub1_6 rest = b * q * prodId_6 rest + 2 := by
        calc a * (q - 1) * prodSub1_6 rest = a * ((q - 1) * prodSub1_6 rest) := by ring
          _ = b * (q * prodId_6 rest) + 2 := hEq
          _ = b * q * prodId_6 rest + 2 := by ring
      omega
    have h2 : b * q < a * (q - 1) := Nat.lt_of_mul_lt_mul_right h1
    have h3 : a * (q - 1) + a = a * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ q)
      calc a * (q - 1) + a = a * (q - 1 + 1) := by ring
        _ = a * q := by rw [this]
    have h4 : (a - b) * q + b * q = a * q := by
      have := Nat.sub_add_cancel (le_of_lt hba)
      calc (a - b) * q + b * q = (a - b + b) * q := by ring
        _ = a * q := by rw [this]
    omega
  have hup : (a - b) * q ≤ (rest.length + 1) * a := by
    have hlen2 : 2 ≤ (q :: rest).length := by cases rest <;> simp_all
    have hbern := bernoulli6 q (q :: rest) hL_ge
    simp only [List.length_cons, prodId_6, prodSub1_6] at hbern
    have hmul := Nat.mul_le_mul_left a hbern
    have hEq' : a * (q * ((q - 1) * prodSub1_6 rest)) = q * (b * (q * prodId_6 rest) + 2) := by
      calc a * (q * ((q - 1) * prodSub1_6 rest)) = q * (a * ((q - 1) * prodSub1_6 rest)) := by ring
        _ = q * (b * (q * prodId_6 rest) + 2) := by rw [hEq]
    rw [hEq'] at hmul
    have hPge : q * q ≤ q * prodId_6 rest := by
      simpa [prodId_6] using prodId_6_ge_sq (q :: rest) hlen2 q (by omega) hL_ge
    by_contra hgt
    by_cases hrq : rest.length + 1 ≤ q
    · have hsub_eq : a * (q - (rest.length + 1)) + (rest.length + 1) * a = a * q := by
        have := Nat.sub_add_cancel hrq
        calc a * (q - (rest.length + 1)) + (rest.length + 1) * a
            = a * (q - (rest.length + 1) + (rest.length + 1)) := by ring
          _ = a * q := by rw [this]
      have habq : (a - b) * q + b * q = a * q := by
        have := Nat.sub_add_cancel (le_of_lt hba)
        calc (a - b) * q + b * q = (a - b + b) * q := by ring
          _ = a * q := by rw [this]
      have hcoef : b * q + 1 ≤ a * (q - (rest.length + 1)) := by omega
      have h1 := Nat.mul_le_mul_right (q * prodId_6 rest) hcoef
      have h2 : a * (q - (rest.length + 1)) * (q * prodId_6 rest) ≤ q * (b * (q * prodId_6 rest) + 2) := by
        calc a * (q - (rest.length + 1)) * (q * prodId_6 rest)
            = a * ((q - (rest.length + 1)) * (q * prodId_6 rest)) := by ring
          _ ≤ q * (b * (q * prodId_6 rest) + 2) := hmul
      have h3 := le_trans h1 h2
      have hL : (b * q + 1) * (q * prodId_6 rest) = q * (b * (q * prodId_6 rest)) + q * prodId_6 rest := by ring
      have hR : q * (b * (q * prodId_6 rest) + 2) = q * (b * (q * prodId_6 rest)) + 2 * q := by ring
      rw [hL, hR] at h3
      have hqq : 2 * q < q * q := by nlinarith
      omega
    · have h1 := Nat.mul_le_mul_right q (Nat.sub_le a b)
      have h2 := Nat.mul_le_mul_left a (show q ≤ rest.length + 1 by omega)
      rw [mul_comm a (rest.length + 1)] at h2
      omega
  exact ⟨hba, hlow, hup⟩

/-! ### 2. Part A: Algebraic Elimination of `(5, 7, 37, 1297)` via `lucas_primality` -/

private lemma prime_5953 : Nat.Prime 5953 := by norm_num

private lemma zmod_pow_ne_one_of_powMod {a e m : ℕ} [NeZero m]
    (he : e < 2 ^ 64) (h1 : powMod a e m ≠ 1) (h2 : powMod a e m < m) (hm : 1 < m) :
    ((a : ℕ) : ZMod m) ^ e ≠ 1 := by
  rw [zmod_pow_eq_powMod a e m he]
  intro h
  have hcast : ((powMod a e m : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hm] at hcast
  exact h1 hcast

private lemma prime_473896897 : Nat.Prime 473896897 := by
  apply lucas_primality 473896897 (10 : ZMod 473896897)
  · change ((10 : ℕ) : ZMod 473896897) ^ 473896896 = 1
    rw [zmod_pow_eq_powMod 10 473896896 473896897 (by norm_num)]
    have h : powMod 10 473896896 473896897 = 1 := by decide +kernel
    rw [h]; simp
  · intro q hq hdvd
    have hfac : (473896897 - 1 : ℕ) = 2 ^ 6 * 3 * 11 * 17 * 67 * 197 := by rfl
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 17 ∨ q = 67 ∨ q = 197 := by
      have hsub : ∀ p : ℕ, p.Prime → p ∣ 2 ^ 6 * 3 * 11 * 17 * 67 * 197 →
          p = 2 ∨ p = 3 ∨ p = 11 ∨ p = 17 ∨ p = 67 ∨ p = 197 := by
        intro p hp hd
        rcases hp.dvd_mul.mp hd with hd | h197
        · rcases hp.dvd_mul.mp hd with hd | h67
          · rcases hp.dvd_mul.mp hd with hd | h17
            · rcases hp.dvd_mul.mp hd with hd | h11
              · rcases hp.dvd_mul.mp hd with h2 | h3
                · left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h2)
                · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3
              · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h11
            · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h17
          · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h67
        · right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h197
      exact hsub q hq hdvd
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_powMod (a := 10) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
    · exact zmod_pow_ne_one_of_powMod (a := 10) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
    · exact zmod_pow_ne_one_of_powMod (a := 10) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
    · exact zmod_pow_ne_one_of_powMod (a := 10) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
    · exact zmod_pow_ne_one_of_powMod (a := 10) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
    · exact zmod_pow_ne_one_of_powMod (a := 10) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)

private lemma card6_prefix_5_7_37_1297 {p5 p6 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hEq : 3 * (4 * (6 * (36 * (1296 * ((p5 - 1) * ((p6 - 1) * 1)))))) =
           2 * (5 * (7 * (37 * (1297 * (p5 * (p6 * 1)))))) + 2) : False := by
  have h1 : 1679616 * (p5 - 1) * (p6 - 1) = 1679615 * p5 * p6 + 1 := by
    simp only [mul_one] at hEq
    linarith
  have hp5_ge : 1679617 ≤ p5 := by
    by_contra h
    have hle : p5 ≤ 1679616 := by omega
    have h2 : 1679616 * (p5 - 1) ≤ 1679615 * p5 := by omega
    have h3 : 1679616 * (p5 - 1) * (p6 - 1) ≤ 1679615 * p5 * p6 :=
      Nat.mul_le_mul h2 (Nat.sub_le p6 1)
    omega
  set u := p5 - 1679616
  set v := p6 - 1679616
  have hu : 1 ≤ u := by omega
  have huv : u < v := by omega
  have hp5_eq : p5 = u + 1679616 := by omega
  have hp6_eq : p6 = v + 1679616 := by omega
  have hmul : u * v = 5953 * 473896897 := by
    have hp5m : p5 - 1 = u + 1679615 := by omega
    have hp6m : p6 - 1 = v + 1679615 := by omega
    rw [hp5m, hp6m, hp5_eq, hp6_eq] at h1
    linarith
  have hdvd : u ∣ 5953 * 473896897 := ⟨v, hmul.symm⟩
  have hcases : u = 1 ∨ u = 5953 := by
    by_cases h5953 : 5953 ∣ u
    · rcases h5953 with ⟨k, hk_eq⟩
      have hk : k * v = 473896897 := by
        have : 5953 * (k * v) = 5953 * 473896897 := by
          calc 5953 * (k * v) = (5953 * k) * v := by ring
            _ = u * v := by rw [← hk_eq]
            _ = 5953 * 473896897 := hmul
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      rcases prime_473896897.eq_one_or_self_of_dvd k ⟨v, hk.symm⟩ with hk1 | hk4
      · right; rw [hk_eq, hk1]
      · have hv1 : v = 1 := by rw [hk4] at hk; nlinarith
        omega
    · have hcop : Nat.Coprime u 5953 :=
        (prime_5953.coprime_iff_not_dvd.mpr h5953).symm
      have hu2 : u ∣ 473896897 := hcop.dvd_of_dvd_mul_left hdvd
      rcases prime_473896897.eq_one_or_self_of_dvd u hu2 with h | h
      · left; exact h
      · have hv5953 : v = 5953 := by nlinarith
        omega
  rcases hcases with hu1 | hu5953
  · have hp5_val : p5 = 1679617 := by omega
    rw [hp5_val] at hp5
    have h17 : 17 ∣ 1679617 := ⟨98801, by rfl⟩
    rcases hp5.eq_one_or_self_of_dvd 17 h17 with h | h <;> omega
  · have hv_val : v = 473896897 := by nlinarith
    have hp6_val : p6 = 475576513 := by omega
    rw [hp6_val] at hp6
    have h17 : 17 ∣ 475576513 := ⟨27975089, by rfl⟩
    rcases hp6.eq_one_or_self_of_dvd 17 h17 with h | h <;> omega

/-! ### 3. Part B & C: Pure-Kernel Binary-Tree Odd-Step Verifier -/

private def compatWith6 (S : List ℕ) (x : ℕ) : Bool :=
  S.all (fun p => (x - 1) % p != 0)

private def checkOneX (a b : ℕ) (S : List ℕ) (x : ℕ) : Bool :=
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

private lemma checkOneX_sound {a b x y : ℕ} {S : List ℕ}
    (h1 : checkOneX a b S x = true)
    (hxy : x < y) (hpx : isCandPrime6 x = true) (hpy : isCandPrime6 y = true)
    (hcx : compatWith6 S x = true) (hcy : compatWith6 (x :: S) y = true)
    (hEq : a * ((x - 1) * ((y - 1) * 1)) = b * (x * (y * 1)) + 2) : False := by
  unfold checkOneX at h1
  simp only [hpx, hcx, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h1
  have ha1b1 : b * x < a * (x - 1) := by
    by_contra hle
    have : a * (x - 1) * (y - 1) ≤ b * x * y :=
      Nat.mul_le_mul (Nat.le_of_not_lt hle) (Nat.sub_le y 1)
    linarith
  have hdy : (a * (x - 1) - b * x) * y = a * (x - 1) + 2 := by
    have hy1 : 1 ≤ y := by omega
    have h_1 : a * (x - 1) * (y - 1) + a * (x - 1) = a * (x - 1) * y := by
      have := Nat.sub_add_cancel hy1
      calc a * (x - 1) * (y - 1) + a * (x - 1) = a * (x - 1) * (y - 1 + 1) := by ring
        _ = a * (x - 1) * y := by rw [this]
    have h_2 : (a * (x - 1) - b * x) * y + b * x * y = a * (x - 1) * y := by
      have := Nat.sub_add_cancel (le_of_lt ha1b1)
      calc (a * (x - 1) - b * x) * y + b * x * y = (a * (x - 1) - b * x + b * x) * y := by ring
        _ = a * (x - 1) * y := by rw [this]
    linarith
  have hmod : (a * (x - 1) + 2) % (a * (x - 1) - b * x) = 0 := by
    rw [← hdy, Nat.mul_mod_right]
  have hdiv : (a * (x - 1) + 2) / (a * (x - 1) - b * x) = y := by
    rw [← hdy, Nat.mul_div_cancel_left y (by omega)]
  simp only [show ¬ a * (x - 1) ≤ b * x by omega, ↓reduceIte, hmod, bne_self_eq_false,
    Bool.false_eq_true, hdiv, show ¬ y ≤ x by omega, hpy, hcy, Bool.not_true,
    Bool.or_false, decide_false] at h1

private def treeScanR2 (a b : ℕ) (S : List ℕ) : ℕ → ℕ → Bool
  | 0, x0 => checkOneX a b S x0
  | d + 1, x0 => treeScanR2 a b S d x0 && treeScanR2 a b S d (x0 + 2 * 2 ^ d)

private lemma treeScanR2_sound (a b : ℕ) (S : List ℕ) :
    ∀ (d x0 : ℕ), treeScanR2 a b S d x0 = true →
      ∀ x, x0 ≤ x → x < x0 + 2 * 2 ^ d → x % 2 = x0 % 2 → checkOneX a b S x = true
  | 0, x0, h, x, hx1, hx2, _ => by
    have : x = x0 := by simp at hx2; omega
    subst this; exact h
  | d + 1, x0, h, x, hx1, hx2, hpar => by
    simp only [treeScanR2, Bool.and_eq_true] at h
    have hpow : 2 * 2 ^ (d + 1) = 2 * 2 ^ d + 2 * 2 ^ d := by ring
    by_cases hmid : x < x0 + 2 * 2 ^ d
    · exact treeScanR2_sound a b S d x0 h.1 x hx1 hmid hpar
    · exact treeScanR2_sound a b S d (x0 + 2 * 2 ^ d) h.2 x (by omega) (by omega) (by omega)

private def scanR2Blocks (a b : ℕ) (S : List ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | x0, blocks + 1 => treeScanR2 a b S 8 x0 && scanR2Blocks a b S (x0 + 512) blocks

private lemma scanR2Blocks_sound (a b : ℕ) (S : List ℕ) :
    ∀ (blocks x0 : ℕ), scanR2Blocks a b S x0 blocks = true →
      ∀ x, x0 ≤ x → x < x0 + 512 * blocks → x % 2 = x0 % 2 → checkOneX a b S x = true
  | 0, _, _, _, h1, h2, _ => by omega
  | blocks + 1, x0, h, x, h1, h2, hpar => by
    simp only [scanR2Blocks, Bool.and_eq_true] at h
    by_cases hmid : x < x0 + 512
    · exact treeScanR2_sound a b S 8 x0 h.1 x h1 (by omega) hpar
    · exact scanR2Blocks_sound a b S blocks (x0 + 512) h.2 x (by omega) (by omega) (by omega)

private def checkR2 (a b prev : ℕ) (S : List ℕ) : Bool :=
  if a ≤ b then true
  else
    let d := a - b
    let lo0 := max (prev + 1) (a / d + 1)
    let lo := if lo0 % 2 = 1 then lo0 else lo0 + 1
    let hi := (2 * a) / d
    if hi < lo then true
    else scanR2Blocks a b S lo ((hi - lo) / 512 + 1)

private lemma checkR2_sound {a b prev x y : ℕ} {S : List ℕ}
    (hchk : checkR2 a b prev S = true)
    (hprev : prev < x) (hx5 : 5 ≤ x) (hxy : x < y) (hxodd : x % 2 = 1)
    (hpx : isCandPrime6 x = true) (hpy : isCandPrime6 y = true)
    (hcx : compatWith6 S x = true) (hcy : compatWith6 (x :: S) y = true)
    (hEq : a * ((x - 1) * ((y - 1) * 1)) = b * (x * (y * 1)) + 2) : False := by
  have hrest_ge : ∀ z ∈ [y], x ≤ z := by intro z hz; simp at hz; omega
  rcases head_bounds6 hx5 hrest_ge (by simp) hEq with ⟨hba, hlow, hup⟩
  have hlo0 : max (prev + 1) (a / (a - b) + 1) ≤ x := by
    have : a / (a - b) < x := by
      have hdm := Nat.div_mul_le_self a (a - b)
      by_contra h
      have h1 := Nat.mul_le_mul_left (a - b) (Nat.le_of_not_lt h)
      rw [mul_comm (a - b) (a / (a - b))] at h1; omega
    omega
  have hx_hi : x ≤ (2 * a) / (a - b) := by
    have hup' : (a - b) * x ≤ 2 * a := by simpa using hup
    exact (Nat.le_div_iff_mul_le (by omega : 0 < a - b)).mpr (by rw [mul_comm]; exact hup')
  unfold checkR2 at hchk
  simp only [show ¬ a ≤ b by omega, ↓reduceIte] at hchk
  set lo0 := max (prev + 1) (a / (a - b) + 1)
  set lo := if lo0 % 2 = 1 then lo0 else lo0 + 1
  have hlo_odd : lo % 2 = 1 := by dsimp only [lo]; split_ifs <;> omega
  have hlo_le : lo ≤ x := by dsimp only [lo]; split_ifs <;> omega
  have hnotlt : ¬ (2 * a) / (a - b) < lo := by omega
  simp only [hnotlt, ↓reduceIte] at hchk
  have hone := scanR2Blocks_sound a b S (((2 * a) / (a - b) - lo) / 512 + 1) lo hchk x
    hlo_le (by omega) (by omega)
  exact checkOneX_sound hone hxy hpx hpy hcx hcy hEq

/-! ### 4. Dedicated Depth-14 Tree Splits for `p4 ∈ {1307, 1319, 1327}` -/

private lemma card6_5737_1307_b0 : treeScanR2 3385152 3385130 [1307, 37, 7, 5] 14 153871 = true := by decide +kernel
private lemma card6_5737_1307_b1 : treeScanR2 3385152 3385130 [1307, 37, 7, 5] 14 186639 = true := by decide +kernel
private lemma card6_5737_1307_b2 : treeScanR2 3385152 3385130 [1307, 37, 7, 5] 14 219407 = true := by decide +kernel
private lemma card6_5737_1307_b3 : treeScanR2 3385152 3385130 [1307, 37, 7, 5] 14 252175 = true := by decide +kernel
private lemma card6_5737_1307_b4 : treeScanR2 3385152 3385130 [1307, 37, 7, 5] 14 284943 = true := by decide +kernel
private lemma card6_5737_1307_sound {p5 p6 : ℕ}
    (h56 : p5 < p6) (hp5odd : p5 % 2 = 1)
    (hp5c : isCandPrime6 p5 = true) (hp6c : isCandPrime6 p6 = true)
    (hc5 : compatWith6 [1307, 37, 7, 5] p5 = true) (hc6 : compatWith6 [p5, 1307, 37, 7, 5] p6 = true)
    (hEq : 3385152 * ((p5 - 1) * ((p6 - 1) * 1)) = 3385130 * (p5 * (p6 * 1)) + 2) : False := by
  have hrest_ge : ∀ z ∈ [p6], p5 ≤ z := by intro z hz; simp at hz; omega
  have hp5_ge5 : 5 ≤ p5 := by
    by_contra h; unfold isCandPrime6 at hp5c; interval_cases p5 <;> simp at hp5c
  rcases head_bounds6 hp5_ge5 hrest_ge (by simp) hEq with ⟨_, hlow, hup⟩
  have hlo : 153871 ≤ p5 := by clear hEq; omega
  have hhi : p5 ≤ 307741 := by clear hEq; simp at hup; omega
  have hone : checkOneX 3385152 3385130 [1307, 37, 7, 5] p5 = true := by
    if hb0 : p5 < 186639 then
      exact treeScanR2_sound 3385152 3385130 [1307, 37, 7, 5] 14 153871 card6_5737_1307_b0 p5 (by omega) hb0 (by omega)
    else
    if hb1 : p5 < 219407 then
      exact treeScanR2_sound 3385152 3385130 [1307, 37, 7, 5] 14 186639 card6_5737_1307_b1 p5 (by omega) hb1 (by omega)
    else
    if hb2 : p5 < 252175 then
      exact treeScanR2_sound 3385152 3385130 [1307, 37, 7, 5] 14 219407 card6_5737_1307_b2 p5 (by omega) hb2 (by omega)
    else
    if hb3 : p5 < 284943 then
      exact treeScanR2_sound 3385152 3385130 [1307, 37, 7, 5] 14 252175 card6_5737_1307_b3 p5 (by omega) hb3 (by omega)
    else
      exact treeScanR2_sound 3385152 3385130 [1307, 37, 7, 5] 14 284943 card6_5737_1307_b4 p5 (by omega) (by omega) (by omega)
  exact checkOneX_sound hone h56 hp5c hp6c hc5 hc6 hEq

private lemma card6_5737_1319_b0 : treeScanR2 3416256 3416210 [1319, 37, 7, 5] 14 74267 = true := by decide +kernel
private lemma card6_5737_1319_b1 : treeScanR2 3416256 3416210 [1319, 37, 7, 5] 14 107035 = true := by decide +kernel
private lemma card6_5737_1319_b2 : treeScanR2 3416256 3416210 [1319, 37, 7, 5] 14 139803 = true := by decide +kernel
private lemma card6_5737_1319_sound {p5 p6 : ℕ}
    (h56 : p5 < p6) (hp5odd : p5 % 2 = 1)
    (hp5c : isCandPrime6 p5 = true) (hp6c : isCandPrime6 p6 = true)
    (hc5 : compatWith6 [1319, 37, 7, 5] p5 = true) (hc6 : compatWith6 [p5, 1319, 37, 7, 5] p6 = true)
    (hEq : 3416256 * ((p5 - 1) * ((p6 - 1) * 1)) = 3416210 * (p5 * (p6 * 1)) + 2) : False := by
  have hrest_ge : ∀ z ∈ [p6], p5 ≤ z := by intro z hz; simp at hz; omega
  have hp5_ge5 : 5 ≤ p5 := by
    by_contra h; unfold isCandPrime6 at hp5c; interval_cases p5 <;> simp at hp5c
  rcases head_bounds6 hp5_ge5 hrest_ge (by simp) hEq with ⟨_, hlow, hup⟩
  have hlo : 74267 ≤ p5 := by clear hEq; omega
  have hhi : p5 ≤ 148532 := by clear hEq; simp at hup; omega
  have hone : checkOneX 3416256 3416210 [1319, 37, 7, 5] p5 = true := by
    if hb0 : p5 < 107035 then
      exact treeScanR2_sound 3416256 3416210 [1319, 37, 7, 5] 14 74267 card6_5737_1319_b0 p5 (by omega) hb0 (by omega)
    else
    if hb1 : p5 < 139803 then
      exact treeScanR2_sound 3416256 3416210 [1319, 37, 7, 5] 14 107035 card6_5737_1319_b1 p5 (by omega) hb1 (by omega)
    else
      exact treeScanR2_sound 3416256 3416210 [1319, 37, 7, 5] 14 139803 card6_5737_1319_b2 p5 (by omega) (by omega) (by omega)
  exact checkOneX_sound hone h56 hp5c hp6c hc5 hc6 hEq

private lemma card6_5737_1327_b0 : treeScanR2 3436992 3436930 [1327, 37, 7, 5] 14 55437 = true := by decide +kernel
private lemma card6_5737_1327_b1 : treeScanR2 3436992 3436930 [1327, 37, 7, 5] 14 88205 = true := by decide +kernel
private lemma card6_5737_1327_sound {p5 p6 : ℕ}
    (h56 : p5 < p6) (hp5odd : p5 % 2 = 1)
    (hp5c : isCandPrime6 p5 = true) (hp6c : isCandPrime6 p6 = true)
    (hc5 : compatWith6 [1327, 37, 7, 5] p5 = true) (hc6 : compatWith6 [p5, 1327, 37, 7, 5] p6 = true)
    (hEq : 3436992 * ((p5 - 1) * ((p6 - 1) * 1)) = 3436930 * (p5 * (p6 * 1)) + 2) : False := by
  have hrest_ge : ∀ z ∈ [p6], p5 ≤ z := by intro z hz; simp at hz; omega
  have hp5_ge5 : 5 ≤ p5 := by
    by_contra h; unfold isCandPrime6 at hp5c; interval_cases p5 <;> simp at hp5c
  rcases head_bounds6 hp5_ge5 hrest_ge (by simp) hEq with ⟨_, hlow, hup⟩
  have hlo : 55437 ≤ p5 := by clear hEq; omega
  have hhi : p5 ≤ 110870 := by clear hEq; simp at hup; omega
  have hone : checkOneX 3436992 3436930 [1327, 37, 7, 5] p5 = true := by
    if hb0 : p5 < 88205 then
      exact treeScanR2_sound 3436992 3436930 [1327, 37, 7, 5] 14 55437 card6_5737_1327_b0 p5 (by omega) hb0 (by omega)
    else
      exact treeScanR2_sound 3436992 3436930 [1327, 37, 7, 5] 14 88205 card6_5737_1327_b1 p5 (by omega) (by omega) (by omega)
  exact checkOneX_sound hone h56 hp5c hp6c hc5 hc6 hEq


/-! ### 5. Balanced Chunks for `p4 ∈ [1328, 3888]` & Remaining Branches -/

private def checkP4 (p4 : ℕ) : Bool :=
  if !isCandPrime6 p4 || !compatWith6 [37, 7, 5] p4 then true
  else checkR2 (2592 * (p4 - 1)) (2590 * p4) p4 [p4, 37, 7, 5]

private def scanP4Range : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => checkP4 x && scanP4Range (x + 1) n

private lemma scanP4Range_sound :
    ∀ (x0 n : ℕ), scanP4Range x0 n = true → ∀ p4, x0 ≤ p4 → p4 < x0 + n → checkP4 p4 = true
  | _, 0, _, _, h1, h2 => by omega
  | x0, n + 1, h, p4, h1, h2 => by
    simp only [scanP4Range, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact scanP4Range_sound (x0 + 1) n h.2 p4 (by omega) (by omega)

private lemma card6_5737_c0 : scanP4Range 1328 71 = true := by decide +kernel
private lemma card6_5737_c1 : scanP4Range 1399 10 = true := by decide +kernel
private lemma card6_5737_c2 : scanP4Range 1409 14 = true := by decide +kernel
private lemma card6_5737_c3 : scanP4Range 1423 4 = true := by decide +kernel
private lemma card6_5737_c4 : scanP4Range 1427 12 = true := by decide +kernel
private lemma card6_5737_c5 : scanP4Range 1439 14 = true := by decide +kernel
private lemma card6_5737_c6 : scanP4Range 1453 30 = true := by decide +kernel
private lemma card6_5737_c7 : scanP4Range 1483 6 = true := by decide +kernel
private lemma card6_5737_c8 : scanP4Range 1489 34 = true := by decide +kernel
private lemma card6_5737_c9 : scanP4Range 1523 30 = true := by decide +kernel
private lemma card6_5737_c10 : scanP4Range 1553 26 = true := by decide +kernel
private lemma card6_5737_c11 : scanP4Range 1579 40 = true := by decide +kernel
private lemma card6_5737_c12 : scanP4Range 1619 44 = true := by decide +kernel
private lemma card6_5737_c13 : scanP4Range 1663 36 = true := by decide +kernel
private lemma card6_5737_c14 : scanP4Range 1699 64 = true := by decide +kernel
private lemma card6_5737_c15 : scanP4Range 1763 104 = true := by decide +kernel
private lemma card6_5737_c16 : scanP4Range 1867 60 = true := by decide +kernel
private lemma card6_5737_c17 : scanP4Range 1927 100 = true := by decide +kernel
private lemma card6_5737_c18 : scanP4Range 2027 62 = true := by decide +kernel
private lemma card6_5737_c19 : scanP4Range 2089 118 = true := by decide +kernel
private lemma card6_5737_c20 : scanP4Range 2207 86 = true := by decide +kernel
private lemma card6_5737_c21 : scanP4Range 2293 106 = true := by decide +kernel
private lemma card6_5737_c22 : scanP4Range 2399 140 = true := by decide +kernel
private lemma card6_5737_c23 : scanP4Range 2539 138 = true := by decide +kernel
private lemma card6_5737_c24 : scanP4Range 2677 90 = true := by decide +kernel
private lemma card6_5737_c25 : scanP4Range 2767 150 = true := by decide +kernel
private lemma card6_5737_c26 : scanP4Range 2917 246 = true := by decide +kernel
private lemma card6_5737_c27 : scanP4Range 3163 306 = true := by decide +kernel
private lemma card6_5737_c28 : scanP4Range 3469 420 = true := by decide +kernel

private lemma card6_5737_p4_ge_1328 (p4 : ℕ) (hlo : 1328 ≤ p4) (hhi : p4 < 3889) :
    checkP4 p4 = true := by
  if h0 : 1328 ≤ p4 ∧ p4 < 1399 then exact scanP4Range_sound 1328 71 card6_5737_c0 p4 h0.1 h0.2 else
  if h1 : 1399 ≤ p4 ∧ p4 < 1409 then exact scanP4Range_sound 1399 10 card6_5737_c1 p4 h1.1 h1.2 else
  if h2 : 1409 ≤ p4 ∧ p4 < 1423 then exact scanP4Range_sound 1409 14 card6_5737_c2 p4 h2.1 h2.2 else
  if h3 : 1423 ≤ p4 ∧ p4 < 1427 then exact scanP4Range_sound 1423 4 card6_5737_c3 p4 h3.1 h3.2 else
  if h4 : 1427 ≤ p4 ∧ p4 < 1439 then exact scanP4Range_sound 1427 12 card6_5737_c4 p4 h4.1 h4.2 else
  if h5 : 1439 ≤ p4 ∧ p4 < 1453 then exact scanP4Range_sound 1439 14 card6_5737_c5 p4 h5.1 h5.2 else
  if h6 : 1453 ≤ p4 ∧ p4 < 1483 then exact scanP4Range_sound 1453 30 card6_5737_c6 p4 h6.1 h6.2 else
  if h7 : 1483 ≤ p4 ∧ p4 < 1489 then exact scanP4Range_sound 1483 6 card6_5737_c7 p4 h7.1 h7.2 else
  if h8 : 1489 ≤ p4 ∧ p4 < 1523 then exact scanP4Range_sound 1489 34 card6_5737_c8 p4 h8.1 h8.2 else
  if h9 : 1523 ≤ p4 ∧ p4 < 1553 then exact scanP4Range_sound 1523 30 card6_5737_c9 p4 h9.1 h9.2 else
  if h10 : 1553 ≤ p4 ∧ p4 < 1579 then exact scanP4Range_sound 1553 26 card6_5737_c10 p4 h10.1 h10.2 else
  if h11 : 1579 ≤ p4 ∧ p4 < 1619 then exact scanP4Range_sound 1579 40 card6_5737_c11 p4 h11.1 h11.2 else
  if h12 : 1619 ≤ p4 ∧ p4 < 1663 then exact scanP4Range_sound 1619 44 card6_5737_c12 p4 h12.1 h12.2 else
  if h13 : 1663 ≤ p4 ∧ p4 < 1699 then exact scanP4Range_sound 1663 36 card6_5737_c13 p4 h13.1 h13.2 else
  if h14 : 1699 ≤ p4 ∧ p4 < 1763 then exact scanP4Range_sound 1699 64 card6_5737_c14 p4 h14.1 h14.2 else
  if h15 : 1763 ≤ p4 ∧ p4 < 1867 then exact scanP4Range_sound 1763 104 card6_5737_c15 p4 h15.1 h15.2 else
  if h16 : 1867 ≤ p4 ∧ p4 < 1927 then exact scanP4Range_sound 1867 60 card6_5737_c16 p4 h16.1 h16.2 else
  if h17 : 1927 ≤ p4 ∧ p4 < 2027 then exact scanP4Range_sound 1927 100 card6_5737_c17 p4 h17.1 h17.2 else
  if h18 : 2027 ≤ p4 ∧ p4 < 2089 then exact scanP4Range_sound 2027 62 card6_5737_c18 p4 h18.1 h18.2 else
  if h19 : 2089 ≤ p4 ∧ p4 < 2207 then exact scanP4Range_sound 2089 118 card6_5737_c19 p4 h19.1 h19.2 else
  if h20 : 2207 ≤ p4 ∧ p4 < 2293 then exact scanP4Range_sound 2207 86 card6_5737_c20 p4 h20.1 h20.2 else
  if h21 : 2293 ≤ p4 ∧ p4 < 2399 then exact scanP4Range_sound 2293 106 card6_5737_c21 p4 h21.1 h21.2 else
  if h22 : 2399 ≤ p4 ∧ p4 < 2539 then exact scanP4Range_sound 2399 140 card6_5737_c22 p4 h22.1 h22.2 else
  if h23 : 2539 ≤ p4 ∧ p4 < 2677 then exact scanP4Range_sound 2539 138 card6_5737_c23 p4 h23.1 h23.2 else
  if h24 : 2677 ≤ p4 ∧ p4 < 2767 then exact scanP4Range_sound 2677 90 card6_5737_c24 p4 h24.1 h24.2 else
  if h25 : 2767 ≤ p4 ∧ p4 < 2917 then exact scanP4Range_sound 2767 150 card6_5737_c25 p4 h25.1 h25.2 else
  if h26 : 2917 ≤ p4 ∧ p4 < 3163 then exact scanP4Range_sound 2917 246 card6_5737_c26 p4 h26.1 h26.2 else
  if h27 : 3163 ≤ p4 ∧ p4 < 3469 then exact scanP4Range_sound 3163 306 card6_5737_c27 p4 h27.1 h27.2 else
  if h28 : 3469 ≤ p4 ∧ p4 < 3889 then exact scanP4Range_sound 3469 420 card6_5737_c28 p4 h28.1 h28.2 else
  omega

private def checkR3 (a b prev : ℕ) (S : List ℕ) : Bool :=
  if a ≤ b then true
  else
    let d := a - b
    let lo := max (prev + 1) (a / d + 1)
    let hi := (3 * a) / d
    if hi < lo then true
    else
      (List.range' lo (hi - lo + 1)).all (fun x =>
        if !isCandPrime6 x || !compatWith6 S x then true
        else checkR2 (a * (x - 1)) (b * x) x (x :: S))

private lemma checkR3_sound {a b prev p4 p5 p6 : ℕ} {S : List ℕ}
    (hchk : checkR3 a b prev S = true)
    (hprev : prev < p4) (h4 : 5 ≤ p4) (h45 : p4 < p5) (h56 : p5 < p6) (hp5odd : p5 % 2 = 1)
    (hp4c : isCandPrime6 p4 = true) (hp5c : isCandPrime6 p5 = true) (hp6c : isCandPrime6 p6 = true)
    (hc4 : compatWith6 S p4 = true) (hc5 : compatWith6 (p4 :: S) p5 = true) (hc6 : compatWith6 (p5 :: p4 :: S) p6 = true)
    (hEq : a * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))) = b * (p4 * (p5 * (p6 * 1))) + 2) : False := by
  have hrest_ge : ∀ z ∈ [p5, p6], p4 ≤ z := by intro z hz; simp at hz; omega
  rcases head_bounds6 h4 hrest_ge (by simp) hEq with ⟨hba, hlow, hup⟩
  have hlo_le : max (prev + 1) (a / (a - b) + 1) ≤ p4 := by
    have : a / (a - b) < p4 := by
      have hdm := Nat.div_mul_le_self a (a - b)
      by_contra h
      have h1 := Nat.mul_le_mul_left (a - b) (Nat.le_of_not_lt h)
      rw [mul_comm (a - b) (a / (a - b))] at h1; omega
    omega
  have hp4_hi : p4 ≤ (3 * a) / (a - b) := by
    have hup' : (a - b) * p4 ≤ 3 * a := by simpa using hup
    exact (Nat.le_div_iff_mul_le (by omega : 0 < a - b)).mpr (by rw [mul_comm]; exact hup')
  unfold checkR3 at hchk
  simp only [show ¬ a ≤ b by omega, ↓reduceIte,
    show ¬ (3 * a) / (a - b) < max (prev + 1) (a / (a - b) + 1) by omega] at hchk
  rw [List.all_eq_true] at hchk
  have hmem : p4 ∈ List.range' (max (prev + 1) (a / (a - b) + 1))
      ((3 * a) / (a - b) - max (prev + 1) (a / (a - b) + 1) + 1) := by
    rw [List.mem_range']; exact ⟨p4 - max (prev + 1) (a / (a - b) + 1), by omega, by omega⟩
  have hsub := hchk p4 hmem
  simp only [hp4c, hc4, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsub
  have hEq2 : a * (p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1)) = b * p4 * (p5 * (p6 * 1)) + 2 := by
    calc a * (p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))
        = a * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))) := by ring
      _ = b * (p4 * (p5 * (p6 * 1))) + 2 := hEq
      _ = b * p4 * (p5 * (p6 * 1)) + 2 := by ring
  exact checkR2_sound hsub h45 (by omega) h56 hp5odd hp5c hp6c hc5 hc6 hEq2

private def check_5_7_gt37 : Bool :=
  (List.range' 38 (144 - 38 + 1)).all (fun p3 =>
    if !isCandPrime6 p3 || !compatWith6 [7, 5] p3 then true
    else checkR3 (72 * (p3 - 1)) (70 * p3) p3 [p3, 7, 5])

private lemma card6_5_7_gt37_ok : check_5_7_gt37 = true := by decide +kernel

private def check_non_5_7 : Bool :=
  (List.range' 8 (30 - 8 + 1)).all (fun p2 =>
    if !isCandPrime6 p2 || !compatWith6 [5] p2 then true
    else
      let a2 := 12 * (p2 - 1); let b2 := 10 * p2
      let d2 := a2 - b2
      let lo3 := max (p2 + 1) (a2 / d2 + 1); let hi3 := (4 * a2) / d2
      if hi3 < lo3 then true
      else (List.range' lo3 (hi3 - lo3 + 1)).all (fun p3 =>
        if !isCandPrime6 p3 || !compatWith6 [p2, 5] p3 then true
        else checkR3 (a2 * (p3 - 1)) (b2 * p3) p3 [p3, p2, 5])) &&
  (List.range' 7 (18 - 7 + 1)).all (fun p1 =>
    if !isCandPrime6 p1 then true
    else
      let a1 := 3 * (p1 - 1); let b1 := 2 * p1
      let d1 := a1 - b1
      let lo2 := max (p1 + 1) (a1 / d1 + 1); let hi2 := (5 * a1) / d1
      if hi2 < lo2 then true
      else (List.range' lo2 (hi2 - lo2 + 1)).all (fun p2 =>
        if !isCandPrime6 p2 || !compatWith6 [p1] p2 then true
        else
          let a2 := a1 * (p2 - 1); let b2 := b1 * p2
          if a2 ≤ b2 then true
          else
            let d2 := a2 - b2
            let lo3 := max (p2 + 1) (a2 / d2 + 1); let hi3 := (4 * a2) / d2
            if hi3 < lo3 then true
            else (List.range' lo3 (hi3 - lo3 + 1)).all (fun p3 =>
              if !isCandPrime6 p3 || !compatWith6 [p2, p1] p3 then true
              else checkR3 (a2 * (p3 - 1)) (b2 * p3) p3 [p3, p2, p1])))

private lemma card6_non_5_7_ok : check_non_5_7 = true := by decide +kernel

/-! ### 6. Main Theorem: No Solution for `|S| = 6` -/

set_option maxHeartbeats 400000 in
theorem erdos411_totient_card6 (S : Finset ℕ) (hcard : S.card = 6)
    (hSp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hSndvd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (hEq : 3 * (∏ q ∈ S, (q - 1)) = 2 * ((∏ q ∈ S, q) + 1)) :
    False := by
  have hlen : (S.sort (· ≤ ·)).length = 6 := by rw [Finset.length_sort, hcard]
  have hso : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  have hpw : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hso hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hso i j hi hj hij) (hnd i j hi hj hij)
  rcases hlist : S.sort (· ≤ ·) with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  swap
  · simp [hlist] at hlen
  rw [hlist] at hpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  rcases hpw with ⟨⟨h12, _, _, _, _⟩, ⟨h23, _, _, _⟩, ⟨h34, _, _⟩, ⟨h45, _⟩, ⟨h56, _⟩⟩
  have hmem : ∀ x, x ∈ S ↔ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 ∨ x = p5 ∨ x = p6 := by
    intro x; rw [← Finset.mem_sort (r := (· ≤ ·)), hlist]; simp
  have hp1S : p1 ∈ S := (hmem p1).mpr (by tauto)
  have hp2S : p2 ∈ S := (hmem p2).mpr (by tauto)
  have hp3S : p3 ∈ S := (hmem p3).mpr (by tauto)
  have hp4S : p4 ∈ S := (hmem p4).mpr (by tauto)
  have hp5S : p5 ∈ S := (hmem p5).mpr (by tauto)
  have hp6S : p6 ∈ S := (hmem p6).mpr (by tauto)
  have hp1 := hSp p1 hp1S; have hp2 := hSp p2 hp2S; have hp3 := hSp p3 hp3S
  have hp4 := hSp p4 hp4S; have hp5 := hSp p5 hp5S; have hp6 := hSp p6 hp6S
  have hp1c := isCandPrime6_of_prime hp1.1 hp1.2
  have hp2c := isCandPrime6_of_prime hp2.1 hp2.2
  have hp3c := isCandPrime6_of_prime hp3.1 hp3.2
  have hp4c := isCandPrime6_of_prime hp4.1 hp4.2
  have hp5c := isCandPrime6_of_prime hp5.1 hp5.2
  have hp6c := isCandPrime6_of_prime hp6.1 hp6.2
  have hp5odd : p5 % 2 = 1 := by
    have hne := prime_mod_ne_zero6 (p := 2) hp5.1 (le_refl 2) (by have := hp5.2; omega)
    omega
  have hnd : ∀ a ∈ S, ∀ b ∈ S, (b - 1) % a ≠ 0 := fun a ha b hb hm =>
    hSndvd a ha b hb (Nat.dvd_of_mod_eq_zero hm)
  have hc_compat : ∀ (L : List ℕ) (x : ℕ), (∀ p ∈ L, p ∈ S) → x ∈ S → compatWith6 L x = true := by
    intro L x hL hx
    rw [compatWith6, List.all_eq_true]
    intro p hp; simp only [bne_iff_ne, ne_eq]; exact hnd p (hL p hp) x hx
  have hprod_id : ∏ q ∈ S, q = p1 * (p2 * (p3 * (p4 * (p5 * (p6 * 1))))) := by
    have h1 : ∏ q ∈ S, q = (S.sort (· ≤ ·)).prod := by
      rw [← Finset.prod_toList]; exact (Finset.sort_perm_toList S (· ≤ ·)).prod_eq.symm
    rw [h1, hlist]; simp [List.prod_cons, List.prod_nil]
  have hprod_sub : ∏ q ∈ S, (q - 1) = (p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))))) := by
    have h1 : ∏ q ∈ S, (q - 1) = ((S.sort (· ≤ ·)).map (fun q => q - 1)).prod := by
      rw [← Finset.prod_map_toList]; exact ((Finset.sort_perm_toList S (· ≤ ·)).map (fun q => q - 1)).prod_eq.symm
    rw [h1, hlist]; simp [List.map_cons, List.prod_cons, List.prod_nil]
  have hEqL : 3 * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1)))))) =
              2 * (p1 * (p2 * (p3 * (p4 * (p5 * (p6 * 1)))))) + 2 := by
    rw [← hprod_sub, ← hprod_id]; omega
  have hb1 := head_bounds6 hp1.2 (rest := [p2, p3, p4, p5, p6])
    (by intro z hz; simp at hz; omega) (by simp) hEqL
  have hp1_le : p1 ≤ 18 := by simp at hb1; omega
  have hEq1 : 3 * (p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))))) =
              2 * p1 * (p2 * (p3 * (p4 * (p5 * (p6 * 1))))) + 2 := by
    calc _ = 3 * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1)))))) := by ring
      _ = 2 * (p1 * (p2 * (p3 * (p4 * (p5 * (p6 * 1)))))) + 2 := hEqL
      _ = _ := by ring
  have hb2 := head_bounds6 (by omega : 5 ≤ p2) (rest := [p3, p4, p5, p6])
    (by intro z hz; simp at hz; omega) (by simp) hEq1
  have hEq2 : 3 * (p1 - 1) * (p2 - 1) * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1)))) =
              2 * p1 * p2 * (p3 * (p4 * (p5 * (p6 * 1)))) + 2 := by
    calc _ = 3 * (p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))))) := by ring
      _ = 2 * p1 * (p2 * (p3 * (p4 * (p5 * (p6 * 1))))) + 2 := hEq1
      _ = _ := by ring
  have hb3 := head_bounds6 (by omega : 5 ≤ p3) (rest := [p4, p5, p6])
    (by intro z hz; simp at hz; omega) (by simp) hEq2
  have hEq3 : 3 * (p1 - 1) * (p2 - 1) * (p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))) =
              2 * p1 * p2 * p3 * (p4 * (p5 * (p6 * 1))) + 2 := by
    calc _ = 3 * (p1 - 1) * (p2 - 1) * ((p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1)))) := by ring
      _ = 2 * p1 * p2 * (p3 * (p4 * (p5 * (p6 * 1)))) + 2 := hEq2
      _ = _ := by ring
  by_cases hp1_5 : p1 = 5
  · subst hp1_5
    have hp2_le : p2 ≤ 30 := by simp at hb2; omega
    by_cases hp2_7 : p2 = 7
    · subst hp2_7
      have hp3_lo : 37 ≤ p3 := by simp at hb3; omega
      have hp3_hi : p3 ≤ 144 := by simp at hb3; omega
      by_cases hp3_37 : p3 = 37
      · subst hp3_37
        have hb4 := head_bounds6 (by omega : 5 ≤ p4) (rest := [p5, p6])
          (by intro z hz; simp at hz; omega) (by simp) hEq3
        have hp4_lo : 1297 ≤ p4 := by simp at hb4; omega
        have hp4_hi : p4 ≤ 3888 := by simp at hb4; omega
        by_cases hp4_1297 : p4 = 1297
        · subst hp4_1297
          exact card6_prefix_5_7_37_1297 hp5.1 hp6.1 h56 hEqL
        · by_cases hp4_1307 : p4 = 1307
          · subst hp4_1307
            have hEq4 : 3385152 * ((p5 - 1) * ((p6 - 1) * 1)) = 3385130 * (p5 * (p6 * 1)) + 2 := by linarith
            exact card6_5737_1307_sound h56 hp5odd hp5c hp6c
              (hc_compat [1307, 37, 7, 5] p5 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) hp5S)
              (hc_compat [p5, 1307, 37, 7, 5] p6 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) hp6S)
              hEq4
          · by_cases hp4_1319 : p4 = 1319
            · subst hp4_1319
              have hEq4 : 3416256 * ((p5 - 1) * ((p6 - 1) * 1)) = 3416210 * (p5 * (p6 * 1)) + 2 := by linarith
              exact card6_5737_1319_sound h56 hp5odd hp5c hp6c
                (hc_compat [1319, 37, 7, 5] p5 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) hp5S)
                (hc_compat [p5, 1319, 37, 7, 5] p6 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) hp6S)
                hEq4
            · by_cases hp4_1327 : p4 = 1327
              · subst hp4_1327
                have hEq4 : 3436992 * ((p5 - 1) * ((p6 - 1) * 1)) = 3436930 * (p5 * (p6 * 1)) + 2 := by linarith
                exact card6_5737_1327_sound h56 hp5odd hp5c hp6c
                  (hc_compat [1327, 37, 7, 5] p5 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) hp5S)
                  (hc_compat [p5, 1327, 37, 7, 5] p6 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) hp6S)
                  hEq4
              · have hp4_ge1328 : 1328 ≤ p4 := by
                  by_contra hlt
                  have hno : ∀ x ∈ List.range' 1298 30,
                      (x == 1307 || x == 1319 || x == 1327 || !(isCandPrime6 x && compatWith6 [37, 7, 5] x)) = true := by decide
                  have hmem4 : p4 ∈ List.range' 1298 30 := by
                    rw [List.mem_range']; exact ⟨p4 - 1298, by omega, by omega⟩
                  have hc4 := hc_compat [37, 7, 5] p4 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) hp4S
                  have := hno p4 hmem4
                  simp [hp4c, hc4, hp4_1307, hp4_1319, hp4_1327] at this
                have hchk4 := card6_5737_p4_ge_1328 p4 hp4_ge1328 (by omega)
                have hc4 := hc_compat [37, 7, 5] p4 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) hp4S
                unfold checkP4 at hchk4
                simp only [hp4c, hc4, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hchk4
                have hEq4 : 2592 * (p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1)) = 2590 * p4 * (p5 * (p6 * 1)) + 2 := by
                  linarith
                exact checkR2_sound hchk4 h45 (by omega) h56 hp5odd hp5c hp6c
                  (hc_compat [p4, 37, 7, 5] p5 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) hp5S)
                  (hc_compat [p5, p4, 37, 7, 5] p6 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) hp6S)
                  hEq4
      · have hchk := card6_5_7_gt37_ok
        unfold check_5_7_gt37 at hchk
        rw [List.all_eq_true] at hchk
        have hmem3 : p3 ∈ List.range' 38 (144 - 38 + 1) := by
          rw [List.mem_range']; exact ⟨p3 - 38, by omega, by omega⟩
        have hsub := hchk p3 hmem3
        have hc3 := hc_compat [7, 5] p3 (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption) hp3S
        simp only [hp3c, hc3, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsub
        have hEq3' : 72 * (p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))) = 70 * p3 * (p4 * (p5 * (p6 * 1))) + 2 := by
          simpa using hEq3
        exact checkR3_sound hsub h34 (by omega) h45 h56 hp5odd hp4c hp5c hp6c
          (hc_compat [p3, 7, 5] p4 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) hp4S)
          (hc_compat [p4, p3, 7, 5] p5 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) hp5S)
          (hc_compat [p5, p4, p3, 7, 5] p6 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) hp6S)
          hEq3'
    · have hp2_ge8 : 8 ≤ p2 := by
        have := hp2.1; have : p2 ≠ 6 := by intro h; rw [h] at this; exact absurd this (by decide)
        omega
      have hchk := card6_non_5_7_ok
      unfold check_non_5_7 at hchk
      rw [Bool.and_eq_true] at hchk
      have h1 := hchk.1
      rw [List.all_eq_true] at h1
      have hmem2 : p2 ∈ List.range' 8 (30 - 8 + 1) := by
        rw [List.mem_range']; exact ⟨p2 - 8, by omega, by omega⟩
      have hsub2 := h1 p2 hmem2
      have hc2 := hc_compat [5] p2 (by intro p hp; simp at hp; rcases hp with rfl; assumption) hp2S
      simp only [hp2c, hc2, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsub2
      set a2 := 12 * (p2 - 1); set b2 := 10 * p2
      have hb3' : b2 < a2 ∧ a2 < (a2 - b2) * p3 ∧ (a2 - b2) * p3 ≤ 4 * a2 := by
        simpa [a2, b2] using hb3
      have hlo3 : max (p2 + 1) (a2 / (a2 - b2) + 1) ≤ p3 := by
        have : a2 / (a2 - b2) < p3 := by
          have hdm := Nat.div_mul_le_self a2 (a2 - b2)
          by_contra h; have h1 := Nat.mul_le_mul_left (a2 - b2) (Nat.le_of_not_lt h)
          rw [mul_comm (a2 - b2) (a2 / (a2 - b2))] at h1; omega
        omega
      have hp3_hi : p3 ≤ (4 * a2) / (a2 - b2) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < a2 - b2)).mpr (by rw [mul_comm]; exact hb3'.2.2)
      simp only [show ¬ (4 * a2) / (a2 - b2) < max (p2 + 1) (a2 / (a2 - b2) + 1) by omega, ↓reduceIte] at hsub2
      rw [List.all_eq_true] at hsub2
      have hmem3 : p3 ∈ List.range' (max (p2 + 1) (a2 / (a2 - b2) + 1))
          ((4 * a2) / (a2 - b2) - max (p2 + 1) (a2 / (a2 - b2) + 1) + 1) := by
        rw [List.mem_range']; exact ⟨p3 - max (p2 + 1) (a2 / (a2 - b2) + 1), by omega, by omega⟩
      have hsub3 := hsub2 p3 hmem3
      have hc3 := hc_compat [p2, 5] p3 (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption) hp3S
      simp only [hp3c, hc3, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsub3
      have hEq3' : a2 * (p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))) = b2 * p3 * (p4 * (p5 * (p6 * 1))) + 2 := by
        simpa [a2, b2] using hEq3
      exact checkR3_sound hsub3 h34 (by omega) h45 h56 hp5odd hp4c hp5c hp6c
        (hc_compat [p3, p2, 5] p4 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) hp4S)
        (hc_compat [p4, p3, p2, 5] p5 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) hp5S)
        (hc_compat [p5, p4, p3, p2, 5] p6 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) hp6S)
        hEq3'
  · have hp1_ge7 : 7 ≤ p1 := by
      have := hp1.1; have : p1 ≠ 6 := by intro h; rw [h] at this; exact absurd this (by decide)
      omega
    have hchk := card6_non_5_7_ok
    unfold check_non_5_7 at hchk
    rw [Bool.and_eq_true] at hchk
    have h2 := hchk.2
    rw [List.all_eq_true] at h2
    have hmem1 : p1 ∈ List.range' 7 (18 - 7 + 1) := by
      rw [List.mem_range']; exact ⟨p1 - 7, by omega, by omega⟩
    have hsub1 := h2 p1 hmem1
    simp only [hp1c, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsub1
    set a1 := 3 * (p1 - 1); set b1 := 2 * p1
    have hb2' : b1 < a1 ∧ a1 < (a1 - b1) * p2 ∧ (a1 - b1) * p2 ≤ 5 * a1 := by
      simpa [a1, b1] using hb2
    have hlo2 : max (p1 + 1) (a1 / (a1 - b1) + 1) ≤ p2 := by
      have : a1 / (a1 - b1) < p2 := by
        have hdm := Nat.div_mul_le_self a1 (a1 - b1)
        by_contra h; have h1 := Nat.mul_le_mul_left (a1 - b1) (Nat.le_of_not_lt h)
        rw [mul_comm (a1 - b1) (a1 / (a1 - b1))] at h1; omega
      omega
    have hp2_hi : p2 ≤ (5 * a1) / (a1 - b1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < a1 - b1)).mpr (by rw [mul_comm]; exact hb2'.2.2)
    simp only [show ¬ (5 * a1) / (a1 - b1) < max (p1 + 1) (a1 / (a1 - b1) + 1) by omega, ↓reduceIte] at hsub1
    rw [List.all_eq_true] at hsub1
    have hmem2 : p2 ∈ List.range' (max (p1 + 1) (a1 / (a1 - b1) + 1))
        ((5 * a1) / (a1 - b1) - max (p1 + 1) (a1 / (a1 - b1) + 1) + 1) := by
      rw [List.mem_range']; exact ⟨p2 - max (p1 + 1) (a1 / (a1 - b1) + 1), by omega, by omega⟩
    have hsub2 := hsub1 p2 hmem2
    have hc2 := hc_compat [p1] p2 (by intro p hp; simp at hp; rcases hp with rfl; assumption) hp2S
    simp only [hp2c, hc2, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsub2
    set a2 := a1 * (p2 - 1); set b2 := b1 * p2
    have hb3' : b2 < a2 ∧ a2 < (a2 - b2) * p3 ∧ (a2 - b2) * p3 ≤ 4 * a2 := by
      simpa [a2, b2, a1, b1] using hb3
    have hlo3 : max (p2 + 1) (a2 / (a2 - b2) + 1) ≤ p3 := by
      have : a2 / (a2 - b2) < p3 := by
        have hdm := Nat.div_mul_le_self a2 (a2 - b2)
        by_contra h; have h1 := Nat.mul_le_mul_left (a2 - b2) (Nat.le_of_not_lt h)
        rw [mul_comm (a2 - b2) (a2 / (a2 - b2))] at h1; omega
      omega
    have hp3_hi : p3 ≤ (4 * a2) / (a2 - b2) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < a2 - b2)).mpr (by rw [mul_comm]; exact hb3'.2.2)
    simp only [show ¬ a2 ≤ b2 by omega,
      show ¬ (4 * a2) / (a2 - b2) < max (p2 + 1) (a2 / (a2 - b2) + 1) by omega, ↓reduceIte] at hsub2
    rw [List.all_eq_true] at hsub2
    have hmem3 : p3 ∈ List.range' (max (p2 + 1) (a2 / (a2 - b2) + 1))
        ((4 * a2) / (a2 - b2) - max (p2 + 1) (a2 / (a2 - b2) + 1) + 1) := by
      rw [List.mem_range']; exact ⟨p3 - max (p2 + 1) (a2 / (a2 - b2) + 1), by omega, by omega⟩
    have hsub3 := hsub2 p3 hmem3
    have hc3 := hc_compat [p2, p1] p3 (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption) hp3S
    simp only [hp3c, hc3, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsub3
    have hEq3' : a2 * (p3 - 1) * ((p4 - 1) * ((p5 - 1) * ((p6 - 1) * 1))) = b2 * p3 * (p4 * (p5 * (p6 * 1))) + 2 := by
      simpa [a2, b2, a1, b1] using hEq3
    exact checkR3_sound hsub3 h34 (by omega) h45 h56 hp5odd hp4c hp5c hp6c
      (hc_compat [p3, p2, p1] p4 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) hp4S)
      (hc_compat [p4, p3, p2, p1] p5 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) hp5S)
      (hc_compat [p5, p4, p3, p2, p1] p6 (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) hp6S)
      hEq3'

#print axioms erdos411_totient_card6

end KernelReflectNT
