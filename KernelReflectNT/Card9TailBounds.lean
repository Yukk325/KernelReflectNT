import Mathlib

namespace KernelReflectNT


private def p411_valid3 (p1 p2 p3 q : ℕ) : Bool :=
  q % 2 != 0 && q % 3 != 0 && q % 5 != 0 && q % 7 != 0 &&
  q % 11 != 0 && q % 13 != 0 && q % 17 != 0 && q % 19 != 0 &&
  q % 23 != 0 && q % 29 != 0 && q % 31 != 0 && q % 37 != 0 &&
  (q - 1) % 5 != 0 && q != 1297 &&
  (q - 1) % p1 != 0 && (q - 1) % p2 != 0 && (q - 1) % p3 != 0

private def p411_scan (p1 p2 p3 t0 t1 t2 t3 : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 =>
    (!(p411_valid3 p1 p2 p3 x) || x == t0 || x == t1 || x == t2 || x == t3) &&
    p411_scan p1 p2 p3 t0 t1 t2 t3 (x + 1) n

private lemma p411_scan_sound (p1 p2 p3 t0 t1 t2 t3 : ℕ) :
    ∀ (n x : ℕ), p411_scan p1 p2 p3 t0 t1 t2 t3 x n = true →
      ∀ y, x ≤ y → y < x + n → p411_valid3 p1 p2 p3 y = true →
        y = t0 ∨ y = t1 ∨ y = t2 ∨ y = t3
  | 0, _, _, _, hy1, hy2, _ => by omega
  | n + 1, x, h, y, hy1, hy2, hv => by
    simp only [p411_scan, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hy1 with rfl | hlt
    · have h1 := h.1
      rw [hv] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h1
      tauto
    · exact p411_scan_sound p1 p2 p3 t0 t1 t2 t3 n (x + 1) h.2 y (by omega) (by omega) hv

private lemma p411_prime_mod_ne_zero {q p : ℕ} (hq : q.Prime) (hp : 2 ≤ p) (hpg : p < q) :
    q % p ≠ 0 := by
  intro h
  have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero h
  rcases hq.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

private lemma p411_monotone_mul {t q : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) :
    (t - 1) * q ≤ t * (q - 1) := by
  have h1 : (t - 1) * q + q = t * q := by
    have := Nat.sub_add_cancel ht
    calc (t - 1) * q + q = (t - 1 + 1) * q := by ring
      _ = t * q := by rw [this]
  have h2 : t * (q - 1) + t = t * q := by
    have hq : 1 ≤ q := le_trans ht htq
    have := Nat.sub_add_cancel hq
    calc t * (q - 1) + t = t * (q - 1 + 1) := by ring
      _ = t * q := by rw [this]
  omega

private lemma p411_sort5_ge {U : Finset ℕ} {p1 p2 p3 M t0 t1 t2 t3 t4 : ℕ}
    (hcard : U.card = 5)
    (hM : ∀ r ∈ U, M ≤ r)
    (hv : ∀ r ∈ U, p411_valid3 p1 p2 p3 r = true)
    (ht01 : t0 < t1) (ht12 : t1 < t2) (ht23 : t2 < t3) (ht34 : t3 < t4)
    (hscan : ∀ y, M ≤ y → y < t4 → p411_valid3 p1 p2 p3 y = true →
      y = t0 ∨ y = t1 ∨ y = t2 ∨ y = t3) :
    ∃ q0 q1 q2 q3 q4 : ℕ,
      U = {q0, q1, q2, q3, q4} ∧
      q0 < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q3 < q4 ∧
      t0 ≤ q0 ∧ t1 ≤ q1 ∧ t2 ≤ q2 ∧ t3 ≤ q3 ∧ t4 ≤ q4 := by
  have hlen : (U.sort (· ≤ ·)).length = 5 := by
    rw [Finset.length_sort, hcard]
  have hnd : (U.sort (· ≤ ·)).Pairwise (· ≠ ·) := U.sort_nodup (· ≤ ·)
  have hso : (U.sort (· ≤ ·)).Pairwise (· ≤ ·) := U.pairwise_sort (· ≤ ·)
  have hlt : (U.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hso hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hso i j hi hj hij) (hnd i j hi hj hij)
  rcases hlist : U.sort (· ≤ ·) with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | _⟩⟩⟩⟩⟩
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  swap
  · simp [hlist] at hlen
  rw [hlist] at hlt
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hlt
  rcases hlt with ⟨⟨h01, _, _, _⟩, ⟨h12, _, _⟩, ⟨h23, _⟩, ⟨h34, _⟩⟩
  have hmem : ∀ x, x ∈ U ↔ x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 ∨ x = q4 := by
    intro x
    rw [← Finset.mem_sort (r := (· ≤ ·)), hlist]
    simp
  have hUeq : U = {q0, q1, q2, q3, q4} := by
    ext x; simp [hmem]
  have hM0 : M ≤ q0 := hM q0 ((hmem q0).mpr (by tauto))
  have hv0 : p411_valid3 p1 p2 p3 q0 = true := hv q0 ((hmem q0).mpr (by tauto))
  have hv1 : p411_valid3 p1 p2 p3 q1 = true := hv q1 ((hmem q1).mpr (by tauto))
  have hv2 : p411_valid3 p1 p2 p3 q2 = true := hv q2 ((hmem q2).mpr (by tauto))
  have hv3 : p411_valid3 p1 p2 p3 q3 = true := hv q3 ((hmem q3).mpr (by tauto))
  have hv4 : p411_valid3 p1 p2 p3 q4 = true := hv q4 ((hmem q4).mpr (by tauto))
  have hg0 : t0 ≤ q0 := by
    by_contra hlt0
    have hlt0' : q0 < t0 := Nat.lt_of_not_ge hlt0
    have := hscan q0 hM0 (by omega) hv0
    omega
  have hg1 : t1 ≤ q1 := by
    by_contra hlt1
    have hlt1' : q1 < t1 := Nat.lt_of_not_ge hlt1
    have hq0 := hscan q0 hM0 (by omega) hv0
    have hq1 := hscan q1 (by omega) (by omega) hv1
    omega
  have hg2 : t2 ≤ q2 := by
    by_contra hlt2
    have hlt2' : q2 < t2 := Nat.lt_of_not_ge hlt2
    have hq0 := hscan q0 hM0 (by omega) hv0
    have hq1 := hscan q1 (by omega) (by omega) hv1
    have hq2 := hscan q2 (by omega) (by omega) hv2
    omega
  have hg3 : t3 ≤ q3 := by
    by_contra hlt3
    have hlt3' : q3 < t3 := Nat.lt_of_not_ge hlt3
    have hq0 := hscan q0 hM0 (by omega) hv0
    have hq1 := hscan q1 (by omega) (by omega) hv1
    have hq2 := hscan q2 (by omega) (by omega) hv2
    have hq3 := hscan q3 (by omega) (by omega) hv3
    omega
  have hg4 : t4 ≤ q4 := by
    by_contra hlt4
    have hlt4' : q4 < t4 := Nat.lt_of_not_ge hlt4
    have hq0 := hscan q0 hM0 (by omega) hv0
    have hq1 := hscan q1 (by omega) (by omega) hv1
    have hq2 := hscan q2 (by omega) (by omega) hv2
    have hq3 := hscan q3 (by omega) (by omega) hv3
    have hq4 := hscan q4 (by omega) hlt4' hv4
    omega
  exact ⟨q0, q1, q2, q3, q4, hUeq, h01, h12, h23, h34, hg0, hg1, hg2, hg3, hg4⟩

private lemma p411_card9_tail5_impossible
    {S T : Finset ℕ}
    (h5 : 5 ∈ S) (hn1297 : ¬ (1297 ∈ S))
    (hScard : S.card = 9)
    (hSp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hSndvd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (hTeq : T = S.erase 5)
    (hEq : 6 * (∏ q ∈ T, (q - 1)) = 5 * (∏ q ∈ T, q) + 1)
    (p1 p2 p3 M t0 t1 t2 t3 t4 : ℕ)
    (hp12 : p1 < p2) (hp23 : p2 < p3)
    (hM40 : 40 ≤ M) (hMt4 : M ≤ t4)
    (ht0pos : 1 ≤ t0) (ht01 : t0 < t1) (ht12 : t1 < t2) (ht23 : t2 < t3) (ht34 : t3 < t4)
    (hscan : p411_scan p1 p2 p3 t0 t1 t2 t3 M (t4 - M) = true)
    (hprod : 5 * p1 * p2 * p3 * t0 * t1 * t2 * t3 * t4 + 2 ≤
      6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1))
    (hp1 : p1 ∈ T) (hp2 : p2 ∈ T) (hp3 : p3 ∈ T)
    (hM : ∀ r ∈ T, r ≠ p1 → r ≠ p2 → r ≠ p3 → M ≤ r) : False := by
  have hTsub : T ⊆ S := by rw [hTeq]; exact Finset.erase_subset 5 S
  have hTcard : T.card = 8 := by
    rw [hTeq, Finset.card_erase_of_mem h5, hScard]
  let U : Finset ℕ := ((T.erase p1).erase p2).erase p3
  have hp2_1 : p2 ∈ T.erase p1 := Finset.mem_erase.mpr ⟨by omega, hp2⟩
  have hp3_2 : p3 ∈ (T.erase p1).erase p2 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hp3⟩⟩
  have hUcard : U.card = 5 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem hp3_2, Finset.card_erase_of_mem hp2_1,
      Finset.card_erase_of_mem hp1, hTcard]
  have hUsub : U ⊆ T := by
    dsimp only [U]
    exact (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hUM : ∀ r ∈ U, M ≤ r := by
    intro r hr
    dsimp only [U] at hr
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hr
    exact hM r hr.2.2.2 hr.2.2.1 hr.2.1 hr.1
  have hUv : ∀ r ∈ U, p411_valid3 p1 p2 p3 r = true := by
    intro r hr
    have hrT : r ∈ T := hUsub hr
    have hrS : r ∈ S := hTsub hrT
    have hrp : r.Prime := (hSp r hrS).1
    have hr40 : 40 ≤ r := le_trans hM40 (hUM r hr)
    have hnd5 : ¬ 5 ∣ r - 1 := hSndvd 5 h5 r hrS
    have hnd1 : ¬ p1 ∣ r - 1 := hSndvd p1 (hTsub hp1) r hrS
    have hnd2 : ¬ p2 ∣ r - 1 := hSndvd p2 (hTsub hp2) r hrS
    have hnd3 : ¬ p3 ∣ r - 1 := hSndvd p3 (hTsub hp3) r hrS
    have hne1297 : r ≠ 1297 := fun h => hn1297 (h ▸ hrS)
    simp only [p411_valid3, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hne1297⟩, ?_⟩, ?_⟩, ?_⟩
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · exact p411_prime_mod_ne_zero hrp (by omega) (by omega)
    · intro h; exact hnd5 (Nat.dvd_of_mod_eq_zero h)
    · intro h; exact hnd1 (Nat.dvd_of_mod_eq_zero h)
    · intro h; exact hnd2 (Nat.dvd_of_mod_eq_zero h)
    · intro h; exact hnd3 (Nat.dvd_of_mod_eq_zero h)
  have hscan' : ∀ y, M ≤ y → y < t4 → p411_valid3 p1 p2 p3 y = true →
      y = t0 ∨ y = t1 ∨ y = t2 ∨ y = t3 := by
    intro y hy1 hy2 hyv
    exact p411_scan_sound p1 p2 p3 t0 t1 t2 t3 (t4 - M) M hscan y hy1 (by omega) hyv
  rcases p411_sort5_ge hUcard hUM hUv ht01 ht12 ht23 ht34 hscan' with
    ⟨q0, q1, q2, q3, q4, hUeq, hq01, hq12, hq23, hq34, hg0, hg1, hg2, hg3, hg4⟩
  have hprod_split_sub : ∏ q ∈ T, (q - 1) = (p1 - 1) * (p2 - 1) * (p3 - 1) * ∏ q ∈ U, (q - 1) := by
    have h1 := Finset.mul_prod_erase T (fun q => q - 1) hp1
    have h2 := Finset.mul_prod_erase (T.erase p1) (fun q => q - 1) hp2_1
    have h3 := Finset.mul_prod_erase ((T.erase p1).erase p2) (fun q => q - 1) hp3_2
    dsimp only [U]
    rw [← h1, ← h2, ← h3]; ring
  have hprod_split : ∏ q ∈ T, q = p1 * p2 * p3 * ∏ q ∈ U, q := by
    have h1 := Finset.mul_prod_erase T (fun q => q) hp1
    have h2 := Finset.mul_prod_erase (T.erase p1) (fun q => q) hp2_1
    have h3 := Finset.mul_prod_erase ((T.erase p1).erase p2) (fun q => q) hp3_2
    dsimp only [U]
    rw [← h1, ← h2, ← h3]; ring
  have hUprod_sub : ∏ q ∈ U, (q - 1) = (q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) := by
    rw [hUeq]
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_singleton]
    ring
  have hUprod : ∏ q ∈ U, q = q0 * q1 * q2 * q3 * q4 := by
    rw [hUeq]
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_singleton]
    ring
  rw [hprod_split_sub, hprod_split, hUprod_sub, hUprod] at hEq
  have hm0 := p411_monotone_mul ht0pos hg0
  have hm1 := p411_monotone_mul (by omega : 1 ≤ t1) hg1
  have hm2 := p411_monotone_mul (by omega : 1 ≤ t2) hg2
  have hm3 := p411_monotone_mul (by omega : 1 ≤ t3) hg3
  have hm4 := p411_monotone_mul (by omega : 1 ≤ t4) hg4
  have hmul :
      ((t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1)) * (q0 * q1 * q2 * q3 * q4) ≤
      (t0 * t1 * t2 * t3 * t4) * ((q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1)) := by
    have h01 := Nat.mul_le_mul hm0 hm1
    have h012 := Nat.mul_le_mul h01 hm2
    have h0123 := Nat.mul_le_mul h012 hm3
    have h01234 := Nat.mul_le_mul h0123 hm4
    calc ((t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1)) * (q0 * q1 * q2 * q3 * q4)
        = (t0 - 1) * q0 * ((t1 - 1) * q1) * ((t2 - 1) * q2) * ((t3 - 1) * q3) * ((t4 - 1) * q4) := by ring
      _ ≤ t0 * (q0 - 1) * (t1 * (q1 - 1)) * (t2 * (q2 - 1)) * (t3 * (q3 - 1)) * (t4 * (q4 - 1)) := h01234
      _ = (t0 * t1 * t2 * t3 * t4) * ((q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1)) := by ring
  have hQgeT : t0 * t1 * t2 * t3 * t4 ≤ q0 * q1 * q2 * q3 * q4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hg0 hg1) hg2) hg3) hg4
  have hTpos : 0 < t0 * t1 * t2 * t3 * t4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
  set P := p1 * p2 * p3
  set Tprod := t0 * t1 * t2 * t3 * t4
  set Qprod := q0 * q1 * q2 * q3 * q4
  have hprod' : 5 * P * Tprod + 2 ≤
      6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * ((t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1)) := by
    calc 5 * P * Tprod + 2
        = 5 * p1 * p2 * p3 * t0 * t1 * t2 * t3 * t4 + 2 := by dsimp only [P, Tprod]; ring
      _ ≤ 6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1) := hprod
      _ = 6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * ((t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1)) := by ring
  have hstep1 : (5 * P * Tprod + 2) * Qprod ≤
      (6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * ((t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1))) * Qprod :=
    Nat.mul_le_mul_right Qprod hprod'
  have hstep2 :
      (6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * ((t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1))) * Qprod ≤
      Tprod * (6 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * ((q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1)))) := by
    have hmul' := Nat.mul_le_mul_left (6 * (p1 - 1) * (p2 - 1) * (p3 - 1)) hmul
    calc (6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * ((t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1))) * Qprod
        = 6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (((t0 - 1) * (t1 - 1) * (t2 - 1) * (t3 - 1) * (t4 - 1)) * Qprod) := by ring
      _ ≤ 6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (Tprod * ((q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1))) := hmul'
      _ = Tprod * (6 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * ((q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1)))) := by ring
  have hcomb : (5 * P * Tprod + 2) * Qprod ≤ Tprod * (5 * (P * Qprod) + 1) := by
    have hle := le_trans hstep1 hstep2
    have hEq' : 6 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * ((q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1))) =
        5 * (P * Qprod) + 1 := by
      dsimp only [P, Qprod]
      convert hEq using 2
    rw [hEq'] at hle
    exact hle
  have hL : (5 * P * Tprod + 2) * Qprod = Tprod * (5 * (P * Qprod)) + 2 * Qprod := by ring
  have hR : Tprod * (5 * (P * Qprod) + 1) = Tprod * (5 * (P * Qprod)) + Tprod := by ring
  rw [hL, hR] at hcomb
  omega


theorem p411_5n7_card9_r5_tail_bounds :
    ∀ S T : Finset ℕ, 5 ∈ S → ¬ (37 ∈ S) → ¬ (1297 ∈ S) → S.card = 9 → (∀ q ∈ S, q.Prime ∧ 5 ≤ q) → (∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) → T = S.erase 5 → 6 * (∏ q ∈ T, (q - 1)) = 5 * (∏ q ∈ T, q) + 1 → ¬ ((13 ∈ T ∧ 17 ∈ T ∧ 29 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 17 → r ≠ 29 → 740 ≤ r) ∨ (13 ∈ T ∧ 17 ∈ T ∧ 43 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 17 → r ≠ 43 → 258 ≤ r) ∨ (13 ∈ T ∧ 17 ∈ T ∧ 47 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 17 → r ≠ 47 → 228 ≤ r) ∨ (13 ∈ T ∧ 17 ∈ T ∧ 59 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 17 → r ≠ 59 → 180 ≤ r) ∨ (13 ∈ T ∧ 17 ∈ T ∧ 67 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 17 → r ≠ 67 → 174 ≤ r) ∨ (13 ∈ T ∧ 17 ∈ T ∧ 73 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 17 → r ≠ 73 → 164 ≤ r) ∨ (13 ∈ T ∧ 17 ∈ T ∧ 83 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 17 → r ≠ 83 → 140 ≤ r) ∨ (13 ∈ T ∧ 17 ∈ T ∧ 89 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 17 → r ≠ 89 → 140 ≤ r) ∨ (13 ∈ T ∧ 17 ∈ T ∧ 97 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 17 → r ≠ 97 → 140 ≤ r) ∨ (13 ∈ T ∧ 19 ∈ T ∧ 23 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 19 → r ≠ 23 → 1284 ≤ r) ∨ (13 ∈ T ∧ 19 ∈ T ∧ 29 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 19 → r ≠ 29 → 368 ≤ r) ∨ (13 ∈ T ∧ 19 ∈ T ∧ 43 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 19 → r ≠ 43 → 180 ≤ r) ∨ (13 ∈ T ∧ 19 ∈ T ∧ 47 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 19 → r ≠ 47 → 174 ≤ r) ∨ (13 ∈ T ∧ 19 ∈ T ∧ 59 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 19 → r ≠ 59 → 140 ≤ r) ∨ (13 ∈ T ∧ 19 ∈ T ∧ 67 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 19 → r ≠ 67 → 138 ≤ r) ∨ (13 ∈ T ∧ 19 ∈ T ∧ 73 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 19 → r ≠ 73 → 128 ≤ r) ∨ (13 ∈ T ∧ 19 ∈ T ∧ 83 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 19 → r ≠ 83 → 114 ≤ r) ∨ (13 ∈ T ∧ 23 ∈ T ∧ 29 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 23 → r ≠ 29 → 198 ≤ r) ∨ (13 ∈ T ∧ 23 ∈ T ∧ 43 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 23 → r ≠ 43 → 114 ≤ r) ∨ (13 ∈ T ∧ 23 ∈ T ∧ 59 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 23 → r ≠ 59 → 108 ≤ r) ∨ (13 ∈ T ∧ 23 ∈ T ∧ 67 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 23 → r ≠ 67 → 104 ≤ r) ∨ (13 ∈ T ∧ 29 ∈ T ∧ 43 ∈ T ∧ ∀ r ∈ T, r ≠ 13 → r ≠ 29 → r ≠ 43 → 104 ≤ r) ∨ (17 ∈ T ∧ 19 ∈ T ∧ 23 ∈ T ∧ ∀ r ∈ T, r ≠ 17 → r ≠ 19 → r ≠ 23 → 198 ≤ r) ∨ (17 ∈ T ∧ 19 ∈ T ∧ 29 ∈ T ∧ ∀ r ∈ T, r ≠ 17 → r ≠ 19 → r ≠ 29 → 128 ≤ r) ∨ (17 ∈ T ∧ 19 ∈ T ∧ 43 ∈ T ∧ ∀ r ∈ T, r ≠ 17 → r ≠ 19 → r ≠ 43 → 98 ≤ r) ∨ (17 ∈ T ∧ 19 ∈ T ∧ 47 ∈ T ∧ ∀ r ∈ T, r ≠ 17 → r ≠ 19 → r ≠ 47 → 90 ≤ r) ∨ (17 ∈ T ∧ 19 ∈ T ∧ 53 ∈ T ∧ ∀ r ∈ T, r ≠ 17 → r ≠ 19 → r ≠ 53 → 84 ≤ r) ∨ (17 ∈ T ∧ 23 ∈ T ∧ 29 ∈ T ∧ ∀ r ∈ T, r ≠ 17 → r ≠ 23 → r ≠ 29 → 98 ≤ r) ∨ (17 ∈ T ∧ 23 ∈ T ∧ 43 ∈ T ∧ ∀ r ∈ T, r ≠ 17 → r ≠ 23 → r ≠ 43 → 80 ≤ r) ∨ (19 ∈ T ∧ 23 ∈ T ∧ 29 ∈ T ∧ ∀ r ∈ T, r ≠ 19 → r ≠ 23 → r ≠ 29 → 90 ≤ r)) := by
  intro S T h5 _hn37 hn1297 hScard hSp hSndvd hTeq hEq hdisj
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 17 29 740 743 757 769 773 787 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 17 43 258 263 269 277 283 293 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 17 47 228 229 233 257 263 269 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 17 59 180 193 197 199 223 227 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 17 67 174 179 193 197 199 223 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 17 73 164 167 173 179 193 197 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 17 83 140 149 163 173 179 193 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 17 89 140 149 163 167 173 193 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 17 97 140 149 163 167 173 179 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 19 23 1284 1303 1307 1319 1367 1373 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 19 29 368 373 379 383 389 397 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 19 43 180 193 197 199 223 227 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 19 47 174 179 193 197 199 223 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 19 59 140 149 163 167 173 179 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 19 67 138 139 149 163 167 173 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 19 73 128 137 139 149 163 167 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 19 83 114 127 137 139 149 163 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 23 29 198 199 223 227 229 239 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 23 43 114 127 137 149 163 167 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 23 59 108 109 113 127 137 149 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 23 67 104 107 109 113 127 137 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 13 29 43 104 107 109 113 127 137 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 17 19 23 198 199 223 227 233 257 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 17 19 29 128 139 149 157 163 167 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 17 19 43 98 107 109 113 127 139 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 17 19 47 90 97 107 109 113 127 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 17 19 53 84 89 97 109 113 127 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 17 23 29 98 107 109 113 127 149 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩ | hdisj
  · exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 17 23 43 80 83 89 97 107 109 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM
  rcases hdisj with ⟨hp1, hp2, hp3, hM⟩
  exact p411_card9_tail5_impossible h5 hn1297 hScard hSp hSndvd hTeq hEq 19 23 29 90 97 103 107 109 113 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp1 hp2 hp3 hM

#print axioms p411_5n7_card9_r5_tail_bounds

end KernelReflectNT
