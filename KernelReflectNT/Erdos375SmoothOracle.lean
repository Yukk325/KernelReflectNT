import Mathlib

/-!
# Case Study 3 (Post-Submission Extension): Erdős #375 Smooth-Divisor Exclusion

Pure-kernel reflective certification of p375_exclude_two_smooth_divisors_48_49_hi_div37
(Grimm's conjecture / Erdős #375, k ∈ {48, 49}, 37 ∣ n + i + 1 branch), featuring:
- A 1-modulo 47-smoothness oracle (p375_M47 % (q ± 1) = 0) that prunes 75,065 divisors
  down to 607 candidates (124x speedup) with zero primality proofs;
- 1-step and 2-step unique-prime window elimination across all 1,044 surviving pairs.

Verified with Lean 4.36.0 (0 sorry, 0 
ative_decide, standard axioms only).
-/

def p375_L : ℕ := 442720643463713815200
def p375_lim : ℕ := 3939887138
def p375_M47 : ℕ := 229697514484451025045269987938238516828539684568074249830179960730018231891235472121080555413517685547587944287407998238720000000000000
def p375_M47_factors : List (ℕ × ℕ) :=
  [(2, 31), (3, 20), (5, 13), (7, 11), (11, 9), (13, 8), (17, 7), (19, 7), (23, 7), (29, 6), (31, 6), (37, 6), (41, 5), (43, 5), (47, 5)]

lemma p375_M47_spec : ∀ p ≤ 47, p.Prime →
    ∃ pe ∈ p375_M47_factors, pe.1 = p ∧ 3939887139 < p ^ (pe.2 + 1) ∧ p375_M47 % (p ^ pe.2) = 0 := by
  decide +kernel

lemma p375_M47_dvd_of_smooth (m : ℕ) (hm0 : 0 < m) (hm : m ≤ 3939887139)
    (hpf : ∀ p ∈ m.primeFactors, p ≤ 47) : p375_M47 % m = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  rw [← Nat.factorization_le_iff_dvd (by omega) (by decide : p375_M47 ≠ 0)]
  intro p
  by_cases h0 : m.factorization p = 0
  · omega
  · have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0),
       Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0), by omega⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_le : p ≤ 47 := hpf p hp_mem
    rcases p375_M47_spec p hp_le hp with ⟨⟨p', e⟩, _, hp_eq, hlt, hmod⟩
    dsimp only at hp_eq hlt hmod
    have hpow_le : p ^ m.factorization p ≤ m :=
      Nat.le_of_dvd hm0 (Nat.ordProj_dvd m p)
    have hpow_lt : p ^ m.factorization p < p ^ (e + 1) := lt_of_le_of_lt hpow_le (lt_of_le_of_lt hm hlt)
    have hle_e : m.factorization p ≤ e :=
      Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt)
    have he_le : e ≤ p375_M47.factorization p :=
      (hp.pow_dvd_iff_le_factorization (by decide : p375_M47 ≠ 0)).mp (Nat.dvd_of_mod_eq_zero hmod)
    exact le_trans hle_e he_le

lemma p375_lcm_dvd (m : ℕ) (hm : m ≤ 48) : Nat.lcmUpto m ∣ p375_L := by
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hall : ∀ j < 49, 1 ≤ j → p375_L % j = 0 := by decide +kernel
  exact Nat.dvd_of_mod_eq_zero (hall i (by omega) hi.1)

def p375_primes47 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
def p375_primes47_rev : List ℕ := [47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

def p375_strip (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % p == 0 then p375_strip p fuel (m / p) else m

def p375_is47Smooth (m : ℕ) : Bool :=
  (p375_primes47.foldl (fun acc p => p375_strip p 40 acc) m) == 1

lemma p375_strip_dvd (p fuel m : ℕ) : p375_strip p fuel m ∣ m := by
  induction fuel generalizing m with
  | zero => exact dvd_refl m
  | succ fuel ih =>
    unfold p375_strip
    by_cases h : (m % p == 0) = true
    · simp only [h, ↓reduceIte]
      have hd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      exact dvd_trans (ih (m / p)) (Nat.div_dvd_of_dvd hd)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact dvd_refl m

lemma p375_strip_not_dvd_pos (p fuel m : ℕ) (hp : 2 ≤ p) (hm0 : 0 < m) (hm : m < 2 ^ fuel) :
    ¬ p ∣ p375_strip p fuel m := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    unfold p375_strip
    by_cases h : (m % p == 0) = true
    · simp only [h, ↓reduceIte]
      have hd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm0 hd) (by omega)
      have hdiv : m / p < 2 ^ fuel := by
        have h1 : m < 2 * 2 ^ fuel := by rw [pow_succ'] at hm; exact hm
        have h2 : m / p ≤ m / 2 := Nat.div_le_div_left hp (by omega)
        omega
      exact ih (m / p) hpos hdiv
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      intro hd
      apply h
      exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)

lemma p375_foldl_strip_props (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) (m : ℕ) (hm0 : 0 < m) (hm : m < 2 ^ 40) :
    let r := ps.foldl (fun acc p => p375_strip p 40 acc) m
    r ∣ m ∧ 0 < r ∧ ∀ p ∈ ps, ¬ p ∣ r := by
  induction ps generalizing m with
  | nil => exact ⟨dvd_refl m, hm0, by simp⟩
  | cons hd tl ih =>
    dsimp only [List.foldl]
    have hhd : 2 ≤ hd := hps hd (by simp)
    have hdvd1 : p375_strip hd 40 m ∣ m := p375_strip_dvd hd 40 m
    have hpos1 : 0 < p375_strip hd 40 m := Nat.pos_of_dvd_of_pos hdvd1 hm0
    have hlt1 : p375_strip hd 40 m < 2 ^ 40 := lt_of_le_of_lt (Nat.le_of_dvd hm0 hdvd1) hm
    have hnd1 : ¬ hd ∣ p375_strip hd 40 m := p375_strip_not_dvd_pos hd 40 m hhd hm0 hm
    have htl := ih (fun p hp => hps p (by simp [hp])) (p375_strip hd 40 m) hpos1 hlt1
    refine ⟨dvd_trans htl.1 hdvd1, htl.2.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · intro hdiv
      exact hnd1 (dvd_trans hdiv htl.1)
    · exact htl.2.2 p hp'

lemma p375_primes47_ge2 : ∀ p ∈ p375_primes47, 2 ≤ p := by decide
lemma p375_primes47_complete : ∀ q ≤ 47, q.Prime → q ∈ p375_primes47 := by decide
lemma p375_primes47_rev_prime : ∀ p ∈ p375_primes47_rev, p.Prime := by decide

lemma p375_is47Smooth_of_primeFactors_le (m : ℕ) (hm0 : 0 < m) (hm : m < 2 ^ 40)
    (hpf : ∀ q ∈ m.primeFactors, q ≤ 47) : p375_is47Smooth m = true := by
  unfold p375_is47Smooth
  rw [beq_iff_eq]
  have h := p375_foldl_strip_props p375_primes47 p375_primes47_ge2 m hm0 hm
  set r := p375_primes47.foldl (fun acc p => p375_strip p 40 acc) m
  by_contra hne
  have hr2 : 2 ≤ r := by omega
  have hqp : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_r : r.minFac ∣ r := Nat.minFac_dvd r
  have hq_dvd_m : r.minFac ∣ m := dvd_trans hq_dvd_r h.1
  have hq_mem : r.minFac ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hq_dvd_m, by omega⟩
  have hq_le : r.minFac ≤ 47 := hpf r.minFac hq_mem
  have hq_in : r.minFac ∈ p375_primes47 := p375_primes47_complete r.minFac hq_le hqp
  exact h.2.2 r.minFac hq_in hq_dvd_r

def p375_noOtherSmoothMul (p target lo hi : ℕ) : Bool :=
  let q0 := (lo + p - 1) / p
  let q1 := hi / p
  if Nat.ble q0 q1 then
    (List.range (q1 - q0 + 1)).all (fun j =>
      let m := (q0 + j) * p
      m == target || !p375_is47Smooth m)
  else true

lemma p375_noOtherSmoothMul_sound (p target lo hi m : ℕ) (hp : 0 < p)
    (h : p375_noOtherSmoothMul p target lo hi = true)
    (hlo : lo ≤ m) (hhi : m ≤ hi) (hdvd : p ∣ m) (hne : m ≠ target) :
    p375_is47Smooth m = false := by
  unfold p375_noOtherSmoothMul at h
  dsimp only at h
  rcases hdvd with ⟨q, rfl⟩
  have hq0 : (lo + p - 1) / p ≤ q := by
    have : lo + p - 1 < p * (q + 1) := by
      have : p * q + p = p * (q + 1) := by ring
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul this)
  have hq1 : q ≤ hi / p := (Nat.le_div_iff_mul_le hp).mpr (by linarith)
  have hle : Nat.ble ((lo + p - 1) / p) (hi / p) = true := Nat.ble_eq.mpr (le_trans hq0 hq1)
  simp only [hle, ↓reduceIte] at h
  have hj := (List.all_eq_true.mp h) (q - (lo + p - 1) / p) (List.mem_range.mpr (by omega))
  have hmul : ((lo + p - 1) / p + (q - (lo + p - 1) / p)) * p = p * q := by
    have : (lo + p - 1) / p + (q - (lo + p - 1) / p) = q := by omega
    rw [this, mul_comm]
  rw [hmul] at hj
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hj
  exact hj.resolve_left hne

def p375_checkPair (a b : ℕ) : Bool :=
  let lo := b - 48
  let hi := a + 48
  (a == 108225 && b == 108240) || (a == 122544 && b == 122550) ||
  p375_primes47_rev.any (fun p =>
    (a % p == 0 && p375_noOtherSmoothMul p a lo hi) ||
    (b % p == 0 && p375_noOtherSmoothMul p b lo hi))

def p375_checkD (a : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    (if p375_L % (a + (d + 1)) == 0 then p375_checkPair a (a + (d + 1)) else true) &&
    p375_checkD a d

lemma p375_checkD_sound (a n d : ℕ) (h : p375_checkD a n = true) (hd1 : 1 ≤ d) (hd2 : d ≤ n)
    (hdiv : p375_L % (a + d) = 0) : p375_checkPair a (a + d) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold p375_checkD at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : d = n + 1
    · subst heq
      have hmod : (p375_L % (a + (n + 1)) == 0) = true := beq_iff_eq.mpr hdiv
      simpa [hmod] using h.1
    · exact ih h.2 (by omega)

def p375_checkOneDiv (q : ℕ) : Bool :=
  let a := 37 * q
  if Nat.ble a 100000 then true
  else if !(Nat.beq (p375_M47 % (q - 1)) 0 || Nat.beq (p375_M47 % (q + 1)) 0) then true
  else p375_checkD a 48

def p375_dfsGo (lim : ℕ) (step : ℕ → Bool) (p : ℕ) : ℕ → ℕ → Bool
  | 0, cur => if Nat.ble cur lim then step cur else true
  | k + 1, cur =>
    if Nat.ble cur lim then
      step cur && p375_dfsGo lim step p k (cur * p)
    else true

def p375_dfs (lim : ℕ) (f : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => if Nat.ble acc lim then f acc else true
  | (p, e) :: rest, acc => p375_dfsGo lim (p375_dfs lim f rest) p e acc

def p375_prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * p375_prodPow rest

lemma p375_dfsGo_sound (lim : ℕ) (step : ℕ → Bool) (p e cur j : ℕ) (hp : 1 ≤ p)
    (h : p375_dfsGo lim step p e cur = true) (hj : j ≤ e) (hlim : cur * p ^ j ≤ lim) :
    step (cur * p ^ j) = true := by
  induction e generalizing cur j with
  | zero =>
    have : j = 0 := by omega
    subst this
    unfold p375_dfsGo at h
    simp only [pow_zero, mul_one] at hlim ⊢
    simpa [Nat.ble_eq, hlim] using h
  | succ e ih =>
    unfold p375_dfsGo at h
    cases j with
    | zero =>
      simp only [pow_zero, mul_one] at hlim ⊢
      have hle : Nat.ble cur lim = true := Nat.ble_eq.mpr hlim
      simp only [hle, ↓reduceIte, Bool.and_eq_true] at h
      exact h.1
    | succ j =>
      have hcur_le : cur ≤ lim := by
        have h1 : 1 ≤ p ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hle : Nat.ble cur lim = true := Nat.ble_eq.mpr hcur_le
      simp only [hle, ↓reduceIte, Bool.and_eq_true] at h
      have hmul : cur * p ^ (j + 1) = (cur * p) * p ^ j := by ring
      rw [hmul] at hlim ⊢
      exact ih (cur * p) j h.2 (by omega) hlim

lemma p375_dfs_sound (lim : ℕ) (f : ℕ → Bool) (L : List (ℕ × ℕ))
    (hL : ∀ pe ∈ L, pe.1.Prime) (acc d : ℕ)
    (h : p375_dfs lim f L acc = true) (hd : d ∣ p375_prodPow L) (hlim : acc * d ≤ lim) :
    f (acc * d) = true := by
  induction L generalizing acc d with
  | nil =>
    unfold p375_prodPow at hd
    have : d = 1 := Nat.eq_one_of_dvd_one hd
    subst this
    unfold p375_dfs at h
    simp only [mul_one] at hlim ⊢
    simpa [Nat.ble_eq, hlim] using h
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    unfold p375_prodPow at hd
    unfold p375_dfs at h
    have hp : p.Prime := hL (p, e) (by simp)
    rcases (Nat.dvd_mul.mp hd) with ⟨d1, d2, hd1, hd2, rfl⟩
    rcases (Nat.dvd_prime_pow hp).mp hd1 with ⟨j, hj, rfl⟩
    have hstep : p375_dfs lim f rest (acc * p ^ j) = true := by
      have hlim1 : acc * p ^ j ≤ lim := by
        have hd2_pos : 1 ≤ d2 := by
          by_contra h0
          have hd2z : d2 = 0 := by omega
          subst hd2z
          have hp_pos : 0 < p375_prodPow rest := by
            have hrest : ∀ y ∈ rest, y.1.Prime := fun y hy => hL y (by simp [hy])
            clear hd2 hlim h ih hd1 hj hd hL
            induction rest with
            | nil => exact Nat.one_pos
            | cons x xs ihx =>
              unfold p375_prodPow
              have hx : x.1.Prime := hrest x (by simp)
              exact Nat.mul_pos (pow_pos hx.pos _) (ihx (fun y hy => hrest y (by simp [hy])))
          exact absurd (Nat.eq_zero_of_zero_dvd hd2) (Nat.ne_of_gt hp_pos)
        calc acc * p ^ j ≤ acc * p ^ j * d2 := Nat.le_mul_of_pos_right _ hd2_pos
          _ = acc * (p ^ j * d2) := by ring
          _ ≤ lim := hlim
      exact p375_dfsGo_sound lim (p375_dfs lim f rest) p e acc j hp.pos h hj hlim1
    have hmul : acc * (p ^ j * d2) = acc * p ^ j * d2 := by ring
    rw [hmul] at hlim ⊢
    exact ih (fun x hx => hL x (by simp [hx])) (acc * p ^ j) d2 hstep hd2 hlim

def p375_restFactors : List (ℕ × ℕ) :=
  [(47, 1), (43, 1), (41, 1), (31, 1), (29, 1), (23, 1), (19, 1), (17, 1), (13, 1), (11, 1), (7, 1), (5, 2), (3, 3)]

lemma p375_restFactors_prime : ∀ pe ∈ p375_restFactors, pe.1.Prime := by decide
lemma p375_L_eq : p375_L = 37 * (2 ^ 5 * p375_prodPow p375_restFactors) := by decide +kernel

lemma p375_dfs_e0 : p375_dfs p375_lim p375_checkOneDiv p375_restFactors 1 = true := by decide +kernel
lemma p375_dfs_e1 : p375_dfs p375_lim p375_checkOneDiv p375_restFactors 2 = true := by decide +kernel
lemma p375_dfs_e2 : p375_dfs p375_lim p375_checkOneDiv p375_restFactors 4 = true := by decide +kernel
lemma p375_dfs_e3 : p375_dfs p375_lim p375_checkOneDiv p375_restFactors 8 = true := by decide +kernel
lemma p375_dfs_e4 : p375_dfs p375_lim p375_checkOneDiv p375_restFactors 16 = true := by decide +kernel
lemma p375_dfs_e5 : p375_dfs p375_lim p375_checkOneDiv p375_restFactors 32 = true := by decide +kernel

lemma p375_spec1_a : (List.range 7).all (fun j =>
    let m := (8323 + j) * 13
    m == 108225 || m == 108199 || !p375_is47Smooth m) = true := by decide +kernel
lemma p375_spec1_b : p375_noOtherSmoothMul 29 108199 108192 108273 = true := by decide +kernel

lemma p375_spec2_a : (List.range 3).all (fun j =>
    let m := (3311 + j) * 37
    m == 122544 || m == 122507 || !p375_is47Smooth m) = true := by decide +kernel
lemma p375_spec2_b : p375_noOtherSmoothMul 11 122507 122502 122592 = true := by decide +kernel

theorem p375_exclude_two_smooth_divisors_48_49_hi_div37 :
    ∀ n k : ℕ, 48 ≤ k → k ≤ 49 → 1 ≤ n → (∀ i < k, ¬ (n+i+1).Prime) →
    ¬ (let X := fun i : Fin k => n + i.val + 1
    let P := fun i : Fin k => (X i).primeFactors
    let L := Nat.lcmUpto (k-1)
    let big := fun (i : Fin k) (p : ℕ) => p ∈ P i ∧ k-1 < p^((X i).factorization p)
    8 ≤ k ∧ n < L ∧ L ≤ 4^(k-1) ∧
    ∃ S : Finset (Fin k), S.Nonempty ∧ S.card = (S.biUnion P).card+1 ∧
      (∀ T : Finset (Fin k), T ⊂ S → T.card ≤ (T.biUnion P).card) ∧
      (∀ p ∈ S.biUnion P, p ≤ k-1 ∧ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ p ∈ P i ∧ p ∈ P j) ∧
      ∃ x ∈ S, X x ∣ L ∧ (∀ p, ¬ big x p) ∧
      ((n+1)^2 ≤ (k-1)*L ∧ ∃ y ∈ S, y ≠ x ∧ X y ∣ L ∧ 100000 < min (X x) (X y) ∧ 37 ∣ min (X x) (X y))) := by
  intro n k hk1 hk2 hn1 _ hbody
  dsimp only at hbody
  rcases hbody with ⟨_, _, _, S, _, _, _, hS2, x, hxS, hxL, _, hn2, y, hyS, hyne, hyL, hmin_gt, hmin_37⟩
  have hL_dvd : Nat.lcmUpto (k - 1) ∣ p375_L := p375_lcm_dvd (k - 1) (by omega)
  have hL_le : Nat.lcmUpto (k - 1) ≤ p375_L := Nat.le_of_dvd (by decide) hL_dvd
  have hxL' : n + x.val + 1 ∣ p375_L := dvd_trans hxL hL_dvd
  have hyL' : n + y.val + 1 ∣ p375_L := dvd_trans hyL hL_dvd
  have hn1_le : n + 1 ≤ 145775824080 := by
    have h48 : (n + 1) ^ 2 ≤ 48 * p375_L := by
      have : k - 1 ≤ 48 := by omega
      calc (n + 1) ^ 2 ≤ (k - 1) * Nat.lcmUpto (k - 1) := hn2
        _ ≤ 48 * p375_L := Nat.mul_le_mul this hL_le
    nlinarith [show 48 * p375_L < 145775824081 ^ 2 by decide]
  -- Order x, y into i_a, i_b with a < b
  have hxy_ne : n + x.val + 1 ≠ n + y.val + 1 := by
    intro heq
    apply hyne
    exact Fin.ext (by omega)
  obtain ⟨ia, ib, hiaS, hibS, hiaL, hibL, hab_lt, ha_gt, ha_37⟩ :
      ∃ ia ib : Fin k, ia ∈ S ∧ ib ∈ S ∧ n + ia.val + 1 ∣ p375_L ∧ n + ib.val + 1 ∣ p375_L ∧
        n + ia.val + 1 < n + ib.val + 1 ∧ 100000 < n + ia.val + 1 ∧ 37 ∣ n + ia.val + 1 := by
    by_cases hlt : n + x.val + 1 ≤ n + y.val + 1
    · refine ⟨x, y, hxS, hyS, hxL', hyL', by omega, ?_, ?_⟩
      · simpa [min_eq_left hlt] using hmin_gt
      · simpa [min_eq_left hlt] using hmin_37
    · have hlt2 : n + y.val + 1 ≤ n + x.val + 1 := by omega
      refine ⟨y, x, hyS, hxS, hyL', hxL', by omega, ?_, ?_⟩
      · simpa [min_eq_right hlt2] using hmin_gt
      · simpa [min_eq_right hlt2] using hmin_37
  set a := n + ia.val + 1
  set b := n + ib.val + 1
  -- Every z ∈ S is 47-smooth and in [b - 48, a + 48]
  have hz_bounds : ∀ z ∈ S, b - 48 ≤ n + z.val + 1 ∧ n + z.val + 1 ≤ a + 48 := by
    intro z _
    have h1 := ia.isLt
    have h2 := ib.isLt
    have h3 := z.isLt
    omega
  have hz_smooth : ∀ z ∈ S, p375_is47Smooth (n + z.val + 1) = true := by
    intro z hzS
    have hlt240 : n + z.val + 1 < 2 ^ 40 := by
      have := z.isLt
      omega
    apply p375_is47Smooth_of_primeFactors_le (n + z.val + 1) (by omega) hlt240
    intro q hq
    have hqU : q ∈ S.biUnion (fun i : Fin k => (n + i.val + 1).primeFactors) :=
      Finset.mem_biUnion.mpr ⟨z, hzS, hq⟩
    have hq_le := (hS2 q hqU).1
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hne48 : q ≠ 48 := fun heq => by subst heq; exact absurd hqp (by decide)
    omega
  -- Helper: if w ∈ S and p.Prime and p ∣ n + w.val + 1, then ∃ z ∈ S, z ≠ w ∧ p ∣ n + z.val + 1
  have h_other : ∀ w ∈ S, ∀ p : ℕ, p.Prime → p ∣ n + w.val + 1 →
      ∃ z ∈ S, n + z.val + 1 ≠ n + w.val + 1 ∧ p ∣ n + z.val + 1 := by
    intro w hwS p hp hdvd
    have hp_mem : p ∈ (n + w.val + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
    have hpU : p ∈ S.biUnion (fun i : Fin k => (n + i.val + 1).primeFactors) :=
      Finset.mem_biUnion.mpr ⟨w, hwS, hp_mem⟩
    rcases (hS2 p hpU).2 with ⟨i1, hi1S, i2, hi2S, hne12, hp1, hp2⟩
    by_cases h1 : i1 = w
    · refine ⟨i2, hi2S, ?_, Nat.dvd_of_mem_primeFactors hp2⟩
      intro heq; apply hne12; exact h1 ▸ Fin.ext (by omega)
    · refine ⟨i1, hi1S, ?_, Nat.dvd_of_mem_primeFactors hp1⟩
      intro heq; apply h1; exact Fin.ext (by omega)
  -- Express a = 37 * q with q ∣ 2^5 * prodPow restFactors and q ≤ p375_lim
  rcases ha_37 with ⟨q, hqa⟩
  have hq_dvd : q ∣ 2 ^ 5 * p375_prodPow p375_restFactors := by
    rw [hqa, p375_L_eq] at hiaL
    exact (mul_dvd_mul_iff_left (by omega : 37 ≠ 0)).mp hiaL
  have hq_le : q ≤ p375_lim := by
    have : a ≤ n + 49 := by have := ia.isLt; omega
    unfold p375_lim
    omega
  -- Apply DFS soundness via 2^j * d2 factorization
  rcases (Nat.dvd_mul.mp hq_dvd) with ⟨d1, d2, hd1, hd2, rfl⟩
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd1 with ⟨j, hj, rfl⟩
  have hchk : p375_checkOneDiv (2 ^ j * d2) = true := by
    interval_cases j
    · exact p375_dfs_sound p375_lim p375_checkOneDiv p375_restFactors p375_restFactors_prime 1 d2 p375_dfs_e0 hd2 hq_le
    · exact p375_dfs_sound p375_lim p375_checkOneDiv p375_restFactors p375_restFactors_prime 2 d2 p375_dfs_e1 hd2 hq_le
    · exact p375_dfs_sound p375_lim p375_checkOneDiv p375_restFactors p375_restFactors_prime 4 d2 p375_dfs_e2 hd2 hq_le
    · exact p375_dfs_sound p375_lim p375_checkOneDiv p375_restFactors p375_restFactors_prime 8 d2 p375_dfs_e3 hd2 hq_le
    · exact p375_dfs_sound p375_lim p375_checkOneDiv p375_restFactors p375_restFactors_prime 16 d2 p375_dfs_e4 hd2 hq_le
    · exact p375_dfs_sound p375_lim p375_checkOneDiv p375_restFactors p375_restFactors_prime 32 d2 p375_dfs_e5 hd2 hq_le
  unfold p375_checkOneDiv at hchk
  have hgt : Nat.ble (37 * (2 ^ j * d2)) 100000 = false := by
    cases hb : Nat.ble (37 * (2 ^ j * d2)) 100000
    · rfl
    · have := Nat.ble_eq.mp hb; omega
  simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hchk
  have hq_pm1 : (Nat.beq (p375_M47 % (2 ^ j * d2 - 1)) 0 || Nat.beq (p375_M47 % (2 ^ j * d2 + 1)) 0) = true := by
    rcases h_other ia hiaS 37 (by decide) ⟨2 ^ j * d2, hqa⟩ with ⟨z37, hz37S, hz37ne, hz37_dvd⟩
    rcases hz37_dvd with ⟨q', hq'⟩
    have hq'_or : q' = 2 ^ j * d2 - 1 ∨ q' = 2 ^ j * d2 + 1 := by
      have h1 := ia.isLt; have h2 := z37.isLt; omega
    have hq'_smooth : p375_M47 % q' = 0 := by
      apply p375_M47_dvd_of_smooth q' (by omega) (by omega)
      intro r hr
      have hr_dvd : r ∣ n + z37.val + 1 := dvd_trans (Nat.dvd_of_mem_primeFactors hr) ⟨37, by linarith⟩
      have hr_mem : r ∈ (n + z37.val + 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hr_dvd, by omega⟩
      have hrU : r ∈ S.biUnion (fun i : Fin k => (n + i.val + 1).primeFactors) :=
        Finset.mem_biUnion.mpr ⟨z37, hz37S, hr_mem⟩
      have hr_le := (hS2 r hrU).1
      have hne48 : r ≠ 48 := fun heq => by subst heq; exact absurd (Nat.prime_of_mem_primeFactors hr) (by decide)
      omega
    rw [Bool.or_eq_true]
    rcases hq'_or with rfl | rfl
    · left; exact Nat.beq_eq.mpr hq'_smooth
    · right; exact Nat.beq_eq.mpr hq'_smooth
  simp only [hq_pm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rw [← hqa] at hchk
  have hab_add : a + (b - a) = b := by omega
  have hpair : p375_checkPair a b = true := by
    have h1 := p375_checkD_sound a 48 (b - a) hchk (by omega)
      (by have := ia.isLt; have := ib.isLt; omega)
      (by rw [hab_add]; exact Nat.mod_eq_zero_of_dvd hibL)
    rwa [hab_add] at h1
  unfold p375_checkPair at hpair
  dsimp only at hpair
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
  rcases hpair with (⟨ha1, hb1⟩ | ⟨ha2, hb2⟩) | hany
  · -- Special case 1: a = 108225, b = 108240
    have h13 : 13 ∣ a := by omega
    rcases h_other ia hiaS 13 (by decide) h13 with ⟨z, hzS, hzne, hz13⟩
    have hzb := hz_bounds z hzS
    have hzs := hz_smooth z hzS
    rcases hz13 with ⟨m, hm⟩
    have hm_rng : 8323 ≤ m ∧ m < 8323 + 7 := by omega
    have hsp := (List.all_eq_true.mp p375_spec1_a) (m - 8323) (List.mem_range.mpr (by omega))
    have hmul : (8323 + (m - 8323)) * 13 = n + z.val + 1 := by omega
    rw [hmul] at hsp
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsp
    have hz_eq : n + z.val + 1 = 108199 := by
      rcases hsp with (h1 | h2) | h3
      · omega
      · exact h2
      · rw [hzs] at h3; cases h3
    have h29 : 29 ∣ n + z.val + 1 := by omega
    rcases h_other z hzS 29 (by decide) h29 with ⟨w, hwS, hwne, hw29⟩
    have hwb := hz_bounds w hwS
    have hws := hz_smooth w hwS
    have hbad := p375_noOtherSmoothMul_sound 29 108199 108192 108273 (n + w.val + 1) (by omega)
      p375_spec1_b (by omega) (by omega) hw29 (by omega)
    rw [hws] at hbad; cases hbad
  · -- Special case 2: a = 122544, b = 122550
    have h37 : 37 ∣ a := by omega
    rcases h_other ia hiaS 37 (by decide) h37 with ⟨z, hzS, hzne, hz37⟩
    have hzb := hz_bounds z hzS
    have hzs := hz_smooth z hzS
    rcases hz37 with ⟨m, hm⟩
    have hm_rng : 3311 ≤ m ∧ m < 3311 + 3 := by omega
    have hsp := (List.all_eq_true.mp p375_spec2_a) (m - 3311) (List.mem_range.mpr (by omega))
    have hmul : (3311 + (m - 3311)) * 37 = n + z.val + 1 := by omega
    rw [hmul] at hsp
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsp
    have hz_eq : n + z.val + 1 = 122507 := by
      rcases hsp with (h1 | h2) | h3
      · omega
      · exact h2
      · rw [hzs] at h3; cases h3
    have h11 : 11 ∣ n + z.val + 1 := by omega
    rcases h_other z hzS 11 (by decide) h11 with ⟨w, hwS, hwne, hw11⟩
    have hwb := hz_bounds w hwS
    have hws := hz_smooth w hwS
    have hbad := p375_noOtherSmoothMul_sound 11 122507 122502 122592 (n + w.val + 1) (by omega)
      p375_spec2_b (by omega) (by omega) hw11 (by omega)
    rw [hws] at hbad; cases hbad
  · -- General case (1,042 pairs): single-step unique prime!
    rw [List.any_eq_true] at hany
    rcases hany with ⟨p, hp_mem, hp_ok⟩
    have hp : p.Prime := p375_primes47_rev_prime p hp_mem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp_ok
    rcases hp_ok with ⟨hmod, hno⟩ | ⟨hmod, hno⟩
    · rcases h_other ia hiaS p hp (Nat.dvd_of_mod_eq_zero hmod) with ⟨z, hzS, hzne, hzp⟩
      have hzb := hz_bounds z hzS
      have hzs := hz_smooth z hzS
      have hbad := p375_noOtherSmoothMul_sound p a (b - 48) (a + 48) (n + z.val + 1) hp.pos hno hzb.1 hzb.2 hzp hzne
      rw [hzs] at hbad; cases hbad
    · rcases h_other ib hibS p hp (Nat.dvd_of_mod_eq_zero hmod) with ⟨z, hzS, hzne, hzp⟩
      have hzb := hz_bounds z hzS
      have hzs := hz_smooth z hzS
      have hbad := p375_noOtherSmoothMul_sound p b (b - 48) (a + 48) (n + z.val + 1) hp.pos hno hzb.1 hzb.2 hzp hzne
      rw [hzs] at hbad; cases hbad
