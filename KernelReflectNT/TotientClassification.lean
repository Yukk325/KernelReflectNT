import Mathlib

/-!
# KernelReflectNT.TotientClassification

End-to-end pure-kernel certified classification of all finite sets `S` of primes `≥ 5`
with `|S| ≤ 5`, pairwise non-divisibility `∀ q r ∈ S, ¬ q ∣ r - 1`, and the Erdős #411
totient equation:
  `3 * ∏ q ∈ S, (q - 1) = 2 * (∏ q ∈ S, q + 1)`.

## Main Results (all verified in Lean 4 pure kernel, 0 `sorry`, 0 `native_decide`)
- `erdos411_totient_card1`: `|S| = 1 → S = {5}`
- `erdos411_totient_card2`: `|S| = 2 → S = {5, 7}`
- `erdos411_totient_card3`: `|S| = 3 → S = {5, 7, 37}`
- `erdos411_totient_card4`: `|S| = 4 → S = {5, 7, 37, 1297}`
- `erdos411_totient_card5`: `|S| = 5 → False`
- `erdos411_totient_classification_le_five`: Unified classification for all `1 ≤ |S| ≤ 5`.
-/

namespace KernelReflectNT

/-! ### 1. Fast Pure-`Nat` Candidate Prime Filter -/

private def noSmallDiv37' (q : ℕ) : Bool :=
  q % 2 != 0 && q % 3 != 0 && q % 5 != 0 && q % 7 != 0 &&
  q % 11 != 0 && q % 13 != 0 && q % 17 != 0 && q % 19 != 0 &&
  q % 23 != 0 && q % 29 != 0 && q % 31 != 0 && q % 37 != 0

def isCandPrime (n : ℕ) : Bool :=
  if n ≤ 37 then
    n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19 ||
    n == 23 || n == 29 || n == 31 || n == 37
  else
    noSmallDiv37' n

private lemma prime_mod_ne_zero' {q p : ℕ} (hq : q.Prime) (hp : 2 ≤ p) (hpg : p < q) :
    q % p ≠ 0 := by
  intro h
  rcases hq.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h) with rfl | rfl <;> omega

lemma isCandPrime_of_prime {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    isCandPrime q = true := by
  unfold isCandPrime
  split_ifs with h37
  · have hsmall : ∀ x ≤ 37, 5 ≤ x → x.Prime →
        (x == 5 || x == 7 || x == 11 || x == 13 || x == 17 || x == 19 ||
         x == 23 || x == 29 || x == 31 || x == 37) = true := by decide
    exact hsmall q h37 h5 hq
  · have h38 : 38 ≤ q := by omega
    simp only [noSmallDiv37', Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)
    · exact prime_mod_ne_zero' hq (by omega) (by omega)

/-! ### 2. Pure-`Nat` Egyptian-Fraction / Bernoulli Product Bounds -/

private def prodSub1 : List ℕ → ℕ
  | [] => 1
  | x :: xs => (x - 1) * prodSub1 xs

private def prodId : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * prodId xs

private lemma prodSub1_pos : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) → 0 < prodSub1 L
  | [], _ => by simp [prodSub1]
  | x :: xs, h => by
    simp only [prodSub1]
    have hx : 2 ≤ x := h x (by simp)
    have hxs : 0 < prodSub1 xs := prodSub1_pos xs (fun y hy => h y (by simp [hy]))
    exact Nat.mul_pos (by omega) hxs

private lemma prodSub1_le_prodId : ∀ L : List ℕ, prodSub1 L ≤ prodId L
  | [] => le_refl 1
  | x :: xs => Nat.mul_le_mul (Nat.sub_le x 1) (prodSub1_le_prodId xs)

private lemma bernoulli_prod_lower (q : ℕ) :
    ∀ L : List ℕ, (∀ x ∈ L, q ≤ x) →
      (q - L.length) * prodId L ≤ q * prodSub1 L
  | [], _ => by simp [prodId, prodSub1]
  | x :: xs, h => by
    have hqx : q ≤ x := h x (by simp)
    have ih := bernoulli_prod_lower q xs (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, prodId, prodSub1]
    by_cases hlen : xs.length + 1 ≤ q
    · have hstep : (q - (xs.length + 1)) * x ≤ (q - xs.length) * (x - 1) := by
        have h1 : (q - (xs.length + 1)) + 1 = q - xs.length := by omega
        have h2 : (x - 1) + 1 = x := by omega
        zify [show xs.length + 1 ≤ q by omega, show xs.length ≤ q by omega, show 1 ≤ x by omega]
        nlinarith
      calc (q - (xs.length + 1)) * (x * prodId xs)
          = ((q - (xs.length + 1)) * x) * prodId xs := by ring
        _ ≤ ((q - xs.length) * (x - 1)) * prodId xs := Nat.mul_le_mul_right _ hstep
        _ = (x - 1) * ((q - xs.length) * prodId xs) := by ring
        _ ≤ (x - 1) * (q * prodSub1 xs) := Nat.mul_le_mul_left _ ih
        _ = q * ((x - 1) * prodSub1 xs) := by ring
    · have hz : q - (xs.length + 1) = 0 := by omega
      rw [hz, zero_mul]
      exact Nat.zero_le _

private lemma prodId_ge_sq_of_len_ge_two :
    ∀ L : List ℕ, 2 ≤ L.length → ∀ q, 1 ≤ q → (∀ x ∈ L, q ≤ x) → q * q ≤ prodId L
  | [], h, _, _, _ => by simp at h
  | [_], h, _, _, _ => by simp at h
  | x :: y :: xs, _, q, hq1, h => by
    simp only [prodId]
    have hx : q ≤ x := h x (by simp)
    have hy : q ≤ y := h y (by simp)
    have hxs : 1 ≤ prodId xs := by
      have : ∀ M : List ℕ, (∀ z ∈ M, 1 ≤ z) → 1 ≤ prodId M := by
        intro M
        induction M with
        | nil => intro _; simp [prodId]
        | cons z zs ih =>
          intro hz
          simp only [prodId]
          exact Nat.mul_pos (hz z (by simp)) (ih (fun w hw => hz w (by simp [hw])))
      exact this xs (fun z hz => le_trans hq1 (h z (by simp [hz])))
    calc q * q ≤ x * y := Nat.mul_le_mul hx hy
      _ = x * y * 1 := (mul_one _).symm
      _ ≤ x * y * prodId xs := Nat.mul_le_mul_left _ hxs
      _ = x * (y * prodId xs) := by ring

private lemma totient_head_bounds {a b q : ℕ} {rest : List ℕ}
    (hq5 : 5 ≤ q)
    (hrest_ge : ∀ x ∈ rest, q ≤ x)
    (hrest_ne : rest ≠ [])
    (hEq : a * ((q - 1) * prodSub1 rest) = b * (q * prodId rest) + 2) :
    b < a ∧ a < (a - b) * q ∧ (a - b) * q ≤ (rest.length + 1) * a := by
  have hL_ge : ∀ x ∈ q :: rest, q ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_refl x
    · exact hrest_ge x hx
  have hsub_pos : 0 < prodSub1 (q :: rest) :=
    prodSub1_pos (q :: rest) (fun x hx => le_trans (by omega : 2 ≤ q) (hL_ge x hx))
  have hle_id : prodSub1 (q :: rest) ≤ prodId (q :: rest) := prodSub1_le_prodId (q :: rest)
  have hba : b < a := by
    by_contra h
    have hab : a ≤ b := Nat.le_of_not_lt h
    have h1 : a * prodSub1 (q :: rest) ≤ b * prodId (q :: rest) := Nat.mul_le_mul hab hle_id
    simp only [prodSub1, prodId] at h1
    omega
  have hlow : a < (a - b) * q := by
    have hrest_pos : 0 < prodSub1 rest :=
      prodSub1_pos rest (fun x hx => le_trans (by omega : 2 ≤ q) (hrest_ge x hx))
    have hrest_le : prodSub1 rest ≤ prodId rest := prodSub1_le_prodId rest
    have h1 : b * q * prodSub1 rest < a * (q - 1) * prodSub1 rest := by
      have hle : b * q * prodSub1 rest ≤ b * q * prodId rest := Nat.mul_le_mul_left _ hrest_le
      have heq' : a * (q - 1) * prodSub1 rest = b * q * prodId rest + 2 := by
        calc a * (q - 1) * prodSub1 rest = a * ((q - 1) * prodSub1 rest) := by ring
          _ = b * (q * prodId rest) + 2 := hEq
          _ = b * q * prodId rest + 2 := by ring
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
    have hlen2 : 2 ≤ (q :: rest).length := by
      cases rest with
      | nil => contradiction
      | cons _ _ => simp
    have hbern := bernoulli_prod_lower q (q :: rest) hL_ge
    simp only [List.length_cons, prodId, prodSub1] at hbern
    have hmul := Nat.mul_le_mul_left a hbern
    have hEq' : a * (q * ((q - 1) * prodSub1 rest)) = q * (b * (q * prodId rest) + 2) := by
      calc a * (q * ((q - 1) * prodSub1 rest))
          = q * (a * ((q - 1) * prodSub1 rest)) := by ring
        _ = q * (b * (q * prodId rest) + 2) := by rw [hEq]
    rw [hEq'] at hmul
    have hPge : q * q ≤ q * prodId rest := by
      have := prodId_ge_sq_of_len_ge_two (q :: rest) hlen2 q (by omega) hL_ge
      simpa [prodId] using this
    by_contra hgt
    have hgt' : (rest.length + 1) * a + 1 ≤ (a - b) * q := by omega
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
      have h1 : (b * q + 1) * (q * prodId rest) ≤ a * (q - (rest.length + 1)) * (q * prodId rest) :=
        Nat.mul_le_mul_right _ hcoef
      have h2 : a * (q - (rest.length + 1)) * (q * prodId rest) ≤ q * (b * (q * prodId rest) + 2) := by
        calc a * (q - (rest.length + 1)) * (q * prodId rest)
            = a * ((q - (rest.length + 1)) * (q * prodId rest)) := by ring
          _ ≤ q * (b * (q * prodId rest) + 2) := hmul
      have h3 := le_trans h1 h2
      have hL : (b * q + 1) * (q * prodId rest) = q * (b * (q * prodId rest)) + q * prodId rest := by ring
      have hR : q * (b * (q * prodId rest) + 2) = q * (b * (q * prodId rest)) + 2 * q := by ring
      rw [hL, hR] at h3
      have hqq : 2 * q < q * q := by nlinarith
      omega
    · have hqle : q ≤ rest.length + 1 := by omega
      have h1 : (a - b) * q ≤ a * q := Nat.mul_le_mul_right q (Nat.sub_le a b)
      have h2 : a * q ≤ a * (rest.length + 1) := Nat.mul_le_mul_left a hqle
      have h3 : a * (rest.length + 1) = (rest.length + 1) * a := mul_comm _ _
      omega
  exact ⟨hba, hlow, hup⟩

/-! ### 3. Pure-Kernel Reflective Tree Search Verifier -/

/-- Returns `true` if `x` is compatible with every `p ∈ S` (i.e. `¬ p ∣ x - 1`). -/
def compatWith (S : List ℕ) (x : ℕ) : Bool :=
  S.all (fun p => (x - 1) % p != 0)

/-- Reflective verifier that checks: every valid completion `L` of length `r` (all elements
    strictly increasing `> prev`, `isCandPrime`, compatible with `S`) satisfying
    `a * prodSub1 L = b * prodId L + 2` produces `S.reverse ++ L ∈ allowed`. -/
def checkTree (allowed : List (List ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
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

private lemma checkTree_sound (allowed : List (List ℕ)) :
    ∀ (r : ℕ) (a b prev : ℕ) (S L : List ℕ),
      checkTree allowed r a b prev S = true →
      L.length = r →
      L.Pairwise (· < ·) →
      (∀ x ∈ L, prev < x ∧ 5 ≤ x ∧ isCandPrime x = true) →
      (∀ p ∈ S, ∀ x ∈ L, (x - 1) % p ≠ 0) →
      (∀ x ∈ L, ∀ y ∈ L, x < y → (y - 1) % x ≠ 0) →
      a * prodSub1 L = b * prodId L + 2 →
      S.reverse ++ L ∈ allowed
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _ => by
    simp [checkTree] at hchk
  | 1, a, b, prev, S, L, hchk, hlen, _, hL, hSL, _, hEq => by
    rcases L with _ | ⟨x, _ | _⟩
    · simp at hlen
    · simp only [prodSub1, prodId, mul_one] at hEq
      have hx := hL x (by simp)
      have hba : b < a := by
        by_contra h
        have hab : a ≤ b := Nat.le_of_not_lt h
        have : a * (x - 1) ≤ b * x := Nat.mul_le_mul hab (Nat.sub_le x 1)
        omega
      have hdx : (a - b) * x = a + 2 := by
        have h1 : a * (x - 1) + a = a * x := by
          have := Nat.sub_add_cancel (by omega : 1 ≤ x)
          calc a * (x - 1) + a = a * (x - 1 + 1) := by ring
            _ = a * x := by rw [this]
        have h2 : (a - b) * x + b * x = a * x := by
          have := Nat.sub_add_cancel (le_of_lt hba)
          calc (a - b) * x + b * x = (a - b + b) * x := by ring
            _ = a * x := by rw [this]
        omega
      have hmod : (a + 2) % (a - b) = 0 := by
        rw [← hdx, Nat.mul_mod_right]
      have hdiv : (a + 2) / (a - b) = x := by
        rw [← hdx, Nat.mul_div_cancel_left x (by omega : 0 < a - b)]
      have hcompat : compatWith S x = true := by
        rw [compatWith, List.all_eq_true]
        intro p hp
        simp only [bne_iff_ne, ne_eq]
        exact hSL p hp x (by simp)
      simp only [checkTree, show ¬ a ≤ b by omega, ↓reduceIte, hmod, bne_self_eq_false,
        hdiv, show ¬ x ≤ prev by omega, hx.2.2, hcompat, Bool.not_true, Bool.or_false,
        decide_false, Bool.false_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact hchk
    · simp at hlen
  | r + 2, a, b, prev, S, L, hchk, hlen, hpw, hL, hSL, hLL, hEq => by
    rcases L with _ | ⟨x, rest⟩
    · simp at hlen
    · have hrest_len : rest.length = r + 1 := by simpa using hlen
      have hrest_ne : rest ≠ [] := by
        intro h; rw [h] at hrest_len; simp at hrest_len
      rw [List.pairwise_cons] at hpw
      rcases hpw with ⟨hxlt, hpw_rest⟩
      have hx := hL x (by simp)
      have hrest_ge : ∀ y ∈ rest, x ≤ y := fun y hy => le_of_lt (hxlt y hy)
      simp only [prodSub1, prodId] at hEq
      rcases totient_head_bounds hx.2.1 hrest_ge hrest_ne hEq with ⟨hba, hlow, hup⟩
      have hlo_le : max (prev + 1) (a / (a - b) + 1) ≤ x := by
        have h1 : a / (a - b) < x := by
          have := Nat.div_mul_le_self a (a - b)
          by_contra h
          have hxle : x ≤ a / (a - b) := Nat.le_of_not_lt h
          have : (a - b) * x ≤ (a - b) * (a / (a - b)) := Nat.mul_le_mul_left _ hxle
          rw [mul_comm (a - b) (a / (a - b))] at this
          omega
        omega
      have hx_le_hi : x ≤ ((r + 2) * a) / (a - b) := by
        have hup' : (a - b) * x ≤ (r + 2) * a := by simpa [hrest_len] using hup
        exact (Nat.le_div_iff_mul_le (by omega : 0 < a - b)).mpr (by rw [mul_comm]; exact hup')
      have hcompat : compatWith S x = true := by
        rw [compatWith, List.all_eq_true]
        intro p hp
        simp only [bne_iff_ne, ne_eq]
        exact hSL p hp x (by simp)
      simp only [checkTree, show ¬ a ≤ b by omega, ↓reduceIte,
        show ¬ ((r + 2) * a) / (a - b) < max (prev + 1) (a / (a - b) + 1) by omega] at hchk
      rw [List.all_eq_true] at hchk
      have hx_mem : x ∈ List.range' (max (prev + 1) (a / (a - b) + 1))
          (((r + 2) * a) / (a - b) - max (prev + 1) (a / (a - b) + 1) + 1) := by
        rw [List.mem_range']
        exact ⟨x - max (prev + 1) (a / (a - b) + 1), by omega, by omega⟩
      have hsub := hchk x hx_mem
      simp only [hx.2.2, hcompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsub
      have hEq_next : a * (x - 1) * prodSub1 rest = b * x * prodId rest + 2 := by
        calc a * (x - 1) * prodSub1 rest = a * ((x - 1) * prodSub1 rest) := by ring
          _ = b * (x * prodId rest) + 2 := hEq
          _ = b * x * prodId rest + 2 := by ring
      have hres := checkTree_sound allowed (r + 1) (a * (x - 1)) (b * x) x (x :: S) rest
        hsub hrest_len hpw_rest
        (fun y hy => ⟨hxlt y hy, (hL y (by simp [hy])).2.1, (hL y (by simp [hy])).2.2⟩)
        (fun p hp y hy => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hLL p (by simp) y (by simp [hy]) (hxlt y hy)
          · exact hSL p hp y (by simp [hy]))
        (fun y hy z hz hyz => hLL y (by simp [hy]) z (by simp [hz]) hyz)
        hEq_next
      simpa [List.reverse_cons, List.append_assoc] using hres

/-! ### 4. Bridging `Finset ℕ` to `checkTree` -/

private lemma finset_prod_eq_prodId (S : Finset ℕ) :
    ∏ q ∈ S, q = prodId (S.sort (· ≤ ·)) := by
  have h1 : ∏ q ∈ S, q = (S.sort (· ≤ ·)).prod := by
    rw [← Finset.prod_toList]
    exact (Finset.sort_perm_toList S (· ≤ ·)).prod_eq.symm
  rw [h1]
  have h2 : ∀ L : List ℕ, L.prod = prodId L := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih => simp [prodId, ih]
  exact h2 _

private lemma finset_prod_sub1_eq_prodSub1 (S : Finset ℕ) :
    ∏ q ∈ S, (q - 1) = prodSub1 (S.sort (· ≤ ·)) := by
  have h1 : ∏ q ∈ S, (q - 1) = ((S.sort (· ≤ ·)).map (fun q => q - 1)).prod := by
    rw [← Finset.prod_map_toList]
    exact ((Finset.sort_perm_toList S (· ≤ ·)).map (fun q => q - 1)).prod_eq.symm
  rw [h1]
  have h2 : ∀ L : List ℕ, (L.map (fun q => q - 1)).prod = prodSub1 L := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih => simp [prodSub1, ih]
  exact h2 _

lemma classify_finset_of_checkTree (k : ℕ) (allowed : List (List ℕ))
    (hchk : checkTree allowed k 3 2 3 [] = true)
    (S : Finset ℕ) (hcard : S.card = k)
    (hSp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hSndvd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (hEq : 3 * (∏ q ∈ S, (q - 1)) = 2 * ((∏ q ∈ S, q) + 1)) :
    S.sort (· ≤ ·) ∈ allowed := by
  let L := S.sort (· ≤ ·)
  have hlen : L.length = k := by rw [Finset.length_sort, hcard]
  have hso : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : L.Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  have hpw : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hso hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hso i j hi hj hij) (hnd i j hi hj hij)
  have hmem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hEqL : 3 * prodSub1 L = 2 * prodId L + 2 := by
    rw [← finset_prod_sub1_eq_prodSub1 S, ← finset_prod_eq_prodId S]
    omega
  have hres := checkTree_sound allowed k 3 2 3 [] L hchk hlen hpw
    (fun x hx => by
      have hxS := (hmem x).mp hx
      have hxp := hSp x hxS
      exact ⟨by omega, hxp.2, isCandPrime_of_prime hxp.1 hxp.2⟩)
    (fun _ hp => by simp at hp)
    (fun x hx y hy _ => by
      intro hmod
      exact hSndvd x ((hmem x).mp hx) y ((hmem y).mp hy) (Nat.dvd_of_mod_eq_zero hmod))
    hEqL
  simpa using hres

private lemma finset_eq_of_sort_eq {S : Finset ℕ} {L : List ℕ}
    (h : S.sort (· ≤ ·) = L) : S = L.toFinset := by
  ext x
  rw [← Finset.mem_sort (r := (· ≤ ·)), h, List.mem_toFinset]

/-! ### 5. End-to-End Main Classification Theorems (|S| ≤ 5) -/

theorem erdos411_totient_card1 (S : Finset ℕ) (hcard : S.card = 1)
    (hSp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hSndvd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (hEq : 3 * (∏ q ∈ S, (q - 1)) = 2 * ((∏ q ∈ S, q) + 1)) :
    S = {5} := by
  have h := classify_finset_of_checkTree 1 [[5]] (by decide +kernel) S hcard hSp hSndvd hEq
  simp only [List.mem_singleton] at h
  simpa using finset_eq_of_sort_eq h

theorem erdos411_totient_card2 (S : Finset ℕ) (hcard : S.card = 2)
    (hSp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hSndvd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (hEq : 3 * (∏ q ∈ S, (q - 1)) = 2 * ((∏ q ∈ S, q) + 1)) :
    S = {5, 7} := by
  have h := classify_finset_of_checkTree 2 [[5, 7]] (by decide +kernel) S hcard hSp hSndvd hEq
  simp only [List.mem_singleton] at h
  simpa using finset_eq_of_sort_eq h

theorem erdos411_totient_card3 (S : Finset ℕ) (hcard : S.card = 3)
    (hSp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hSndvd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (hEq : 3 * (∏ q ∈ S, (q - 1)) = 2 * ((∏ q ∈ S, q) + 1)) :
    S = {5, 7, 37} := by
  have h := classify_finset_of_checkTree 3 [[5, 7, 37]] (by decide +kernel) S hcard hSp hSndvd hEq
  simp only [List.mem_singleton] at h
  simpa using finset_eq_of_sort_eq h

theorem erdos411_totient_card4 (S : Finset ℕ) (hcard : S.card = 4)
    (hSp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hSndvd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (hEq : 3 * (∏ q ∈ S, (q - 1)) = 2 * ((∏ q ∈ S, q) + 1)) :
    S = {5, 7, 37, 1297} := by
  have h := classify_finset_of_checkTree 4 [[5, 7, 37, 1297]] (by decide +kernel) S hcard hSp hSndvd hEq
  simp only [List.mem_singleton] at h
  simpa using finset_eq_of_sort_eq h

theorem erdos411_totient_card5 (S : Finset ℕ) (hcard : S.card = 5)
    (hSp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hSndvd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (hEq : 3 * (∏ q ∈ S, (q - 1)) = 2 * ((∏ q ∈ S, q) + 1)) :
    False := by
  have h := classify_finset_of_checkTree 5 [] (by decide +kernel) S hcard hSp hSndvd hEq
  simp at h

/-- Unified End-to-End Classification Theorem for `1 ≤ |S| ≤ 5`. -/
theorem erdos411_totient_classification_le_five (S : Finset ℕ)
    (h1 : 1 ≤ S.card) (h5 : S.card ≤ 5)
    (hSp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q)
    (hSndvd : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (hEq : 3 * (∏ q ∈ S, (q - 1)) = 2 * ((∏ q ∈ S, q) + 1)) :
    S = {5} ∨ S = {5, 7} ∨ S = {5, 7, 37} ∨ S = {5, 7, 37, 1297} := by
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  rcases hcases with hc | hc | hc | hc | hc
  · exact Or.inl (erdos411_totient_card1 S hc hSp hSndvd hEq)
  · exact Or.inr (Or.inl (erdos411_totient_card2 S hc hSp hSndvd hEq))
  · exact Or.inr (Or.inr (Or.inl (erdos411_totient_card3 S hc hSp hSndvd hEq)))
  · exact Or.inr (Or.inr (Or.inr (erdos411_totient_card4 S hc hSp hSndvd hEq)))
  · exact False.elim (erdos411_totient_card5 S hc hSp hSndvd hEq)

#print axioms erdos411_totient_classification_le_five

end KernelReflectNT
