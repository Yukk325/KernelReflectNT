import Mathlib

/-!
# Case Study 1 Extension (Post-Submission): Erdős #411 Prefix Algebra

Pure-kernel algebraic lemmas for the Erdős #411 totient equation
3 * ∏_{q ∈ S} (q - 1) = 2 * (∏_{q ∈ S} q + 1):
- qdz411_prefix_square_cap: Sharp quadratic prefix cap on A^2 - B^2.
- qdz411_recover_top_two: Exact divisor-pair recovery of the top two primes x < y
  from the reduced product C = A * B + 2 * D for |S| ≥ 10.

Verified with Lean 4.36.0 (0 sorry, 0 
ative_decide, standard axioms only).
-/

theorem qdz411_prefix_square_cap :
    (∀ (T : Finset ℕ) (m : ℕ), 3 ≤ m → (∀ q ∈ T, Odd q ∧ m ≤ q) →
      (m - 2) * (∏ q ∈ T, q)^2 ≤ (m - 2 + 2*T.card) * (∏ q ∈ T, (q-1))^2 ∧
      (T.Nonempty → m - 2 + 2*T.card ≤ ∏ q ∈ T, q)) →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 5 ≤ q) →
      3*(∏ q ∈ S, (q-1)) = 2*((∏ q ∈ S, q)+1) →
    ∀ U ⊆ S, ∀ m ∈ S \ U, (∀ q ∈ S \ U, m ≤ q) →
      let A := 3 * ∏ q ∈ U, (q-1)
      let B := 2 * ∏ q ∈ U, q
      B < A ∧ A < (A-B)*m ∧
        (A^2-B^2)*(m-2) ≤ 2*(S \ U).card*B^2 + 4*B + 4 := by
  intro hbound S hS heq U hUS m hmT hm_min
  dsimp only
  set T := S \ U
  set A := 3 * ∏ q ∈ U, (q - 1)
  set B := 2 * ∏ q ∈ U, q
  set P := ∏ q ∈ T, q
  set Q := ∏ q ∈ T, (q - 1)
  have hS_eq : U ∪ T = S := Finset.union_sdiff_of_subset hUS
  have hdisj : Disjoint U T := Finset.disjoint_sdiff
  have hprod_q : ∏ q ∈ S, q = (∏ q ∈ U, q) * P := by
    rw [← hS_eq, Finset.prod_union hdisj]
  have hprod_qm1 : ∏ q ∈ S, (q - 1) = (∏ q ∈ U, (q - 1)) * Q := by
    rw [← hS_eq, Finset.prod_union hdisj]
  have hAQ : A * Q = B * P + 2 := by
    calc A * Q = 3 * ((∏ q ∈ U, (q - 1)) * Q) := by ring
      _ = 3 * ∏ q ∈ S, (q - 1) := by rw [← hprod_qm1]
      _ = 2 * ((∏ q ∈ S, q) + 1) := heq
      _ = 2 * ((∏ q ∈ U, q) * P + 1) := by rw [hprod_q]
      _ = B * P + 2 := by ring
  have hmS : m ∈ S := (Finset.mem_sdiff.mp hmT).1
  have hm5 : 5 ≤ m := (hS m hmS).2
  have hT_props : ∀ q ∈ T, Odd q ∧ m ≤ q := by
    intro q hq
    have hqS := (Finset.mem_sdiff.mp hq).1
    refine ⟨(hS q hqS).1.odd_of_ne_two (by have := (hS q hqS).2; omega), hm_min q hq⟩
  have hQ_pos : 0 < Q := Finset.prod_pos (fun q hq => by have := (hS q (Finset.mem_sdiff.mp hq).1).2; omega)
  have hP_pos : 0 < P := Finset.prod_pos (fun q hq => by have := (hS q (Finset.mem_sdiff.mp hq).1).2; omega)
  have hA_pos : 0 < A := Nat.mul_pos (by omega) (Finset.prod_pos (fun q hq => by have := (hS q (hUS hq)).2; omega))
  have hT_split_Q : Q = (m - 1) * ∏ q ∈ T.erase m, (q - 1) := (Finset.mul_prod_erase T (fun q => q - 1) hmT).symm
  have hT_split_P : P = m * ∏ q ∈ T.erase m, q := (Finset.mul_prod_erase T id hmT).symm
  have hle_er : ∏ q ∈ T.erase m, (q - 1) ≤ ∏ q ∈ T.erase m, q :=
    Finset.prod_le_prod (fun q _ => Nat.sub_le q 1)
  have hpos_erQ : 0 < ∏ q ∈ T.erase m, (q - 1) :=
    Finset.prod_pos (fun q hq => by have := (hS q (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1).2; omega)
  have hpos_erP : 0 < ∏ q ∈ T.erase m, q := lt_of_lt_of_le hpos_erQ hle_er
  have hQ_lt_P : Q < P := by
    rw [hT_split_Q, hT_split_P]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (m - 1) hle_er)
      (Nat.mul_lt_mul_of_pos_right (by omega : m - 1 < m) hpos_erP)
  have hBA : B < A := by
    have h1 : B * P < A * P := by
      calc B * P < B * P + 2 := by omega
        _ = A * Q := hAQ.symm
        _ < A * P := Nat.mul_lt_mul_of_pos_left hQ_lt_P hA_pos
    exact Nat.lt_of_mul_lt_mul_right h1
  have hAm : A < (A - B) * m := by
    have h1 : (B * m) * ∏ q ∈ T.erase m, (q - 1) < (A * (m - 1)) * ∏ q ∈ T.erase m, (q - 1) := by
      calc (B * m) * ∏ q ∈ T.erase m, (q - 1)
          ≤ (B * m) * ∏ q ∈ T.erase m, q := Nat.mul_le_mul_left _ hle_er
        _ = B * P := by rw [hT_split_P]; ring
        _ < B * P + 2 := by omega
        _ = A * Q := hAQ.symm
        _ = (A * (m - 1)) * ∏ q ∈ T.erase m, (q - 1) := by rw [hT_split_Q]; ring
    have h2 : B * m < A * (m - 1) := Nat.lt_of_mul_lt_mul_right h1
    have h3 : (A - B) * m = A * m - B * m := Nat.sub_mul A B m
    have h4 : A * (m - 1) = A * m - A := Nat.mul_sub_one A m
    omega
  refine ⟨hBA, hAm, ?_⟩
  rcases hbound T m (by omega) hT_props with ⟨hsq, hne_bound⟩
  have hP_ge : m - 2 + 2 * T.card ≤ P := hne_bound ⟨m, hmT⟩
  have h1 : (m - 2) * (A * P) ^ 2 ≤ (m - 2 + 2 * T.card) * (A * Q) ^ 2 := by
    have ha : (m - 2) * (A * P) ^ 2 = A ^ 2 * ((m - 2) * P ^ 2) := by ring
    have hb : (m - 2 + 2 * T.card) * (A * Q) ^ 2 = A ^ 2 * ((m - 2 + 2 * T.card) * Q ^ 2) := by ring
    rw [ha, hb]
    exact Nat.mul_le_mul_left (A ^ 2) hsq
  rw [hAQ] at h1
  have hAB2 : B ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (le_of_lt hBA) 2
  have h2 : (A ^ 2 - B ^ 2) * (m - 2) * P ^ 2 ≤ (2 * T.card * B ^ 2 + 4 * B + 4) * P ^ 2 := by
    have hsub : (A ^ 2 - B ^ 2) * (m - 2) * P ^ 2 + (m - 2) * (B * P) ^ 2 = (m - 2) * (A * P) ^ 2 := by
      have hABeq : (A ^ 2 - B ^ 2) + B ^ 2 = A ^ 2 := Nat.sub_add_cancel hAB2
      calc (A ^ 2 - B ^ 2) * (m - 2) * P ^ 2 + (m - 2) * (B * P) ^ 2
          = ((A ^ 2 - B ^ 2) + B ^ 2) * ((m - 2) * P ^ 2) := by ring
        _ = A ^ 2 * ((m - 2) * P ^ 2) := by rw [hABeq]
        _ = (m - 2) * (A * P) ^ 2 := by ring
    have h3 : (m - 2 + 2 * T.card) * (4 * B * P + 4) ≤ (4 * B + 4) * P ^ 2 := by
      have h4 : (m - 2 + 2 * T.card) * (4 * B * P + 4) ≤ P * (4 * B * P + 4) :=
        Nat.mul_le_mul_right _ hP_ge
      have hP1 : P ≤ P ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_right P hP_pos
      have h5 : P * (4 * B * P + 4) ≤ (4 * B + 4) * P ^ 2 := by
        calc P * (4 * B * P + 4) = 4 * B * P ^ 2 + 4 * P := by ring
          _ ≤ 4 * B * P ^ 2 + 4 * P ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hP1) _
          _ = (4 * B + 4) * P ^ 2 := by ring
      exact le_trans h4 h5
    have hexp : (m - 2 + 2 * T.card) * (B * P + 2) ^ 2 =
        (m - 2) * (B * P) ^ 2 + 2 * T.card * B ^ 2 * P ^ 2 + (m - 2 + 2 * T.card) * (4 * B * P + 4) := by ring
    have hfin : (A ^ 2 - B ^ 2) * (m - 2) * P ^ 2 + (m - 2) * (B * P) ^ 2 ≤
        (2 * T.card * B ^ 2 + 4 * B + 4) * P ^ 2 + (m - 2) * (B * P) ^ 2 := by
      calc (A ^ 2 - B ^ 2) * (m - 2) * P ^ 2 + (m - 2) * (B * P) ^ 2
          = (m - 2) * (A * P) ^ 2 := hsub
        _ ≤ (m - 2 + 2 * T.card) * (B * P + 2) ^ 2 := h1
        _ = (m - 2) * (B * P) ^ 2 + 2 * T.card * B ^ 2 * P ^ 2 + (m - 2 + 2 * T.card) * (4 * B * P + 4) := hexp
        _ ≤ (m - 2) * (B * P) ^ 2 + 2 * T.card * B ^ 2 * P ^ 2 + (4 * B + 4) * P ^ 2 := Nat.add_le_add_left h3 _
        _ = (2 * T.card * B ^ 2 + 4 * B + 4) * P ^ 2 + (m - 2) * (B * P) ^ 2 := by ring
    exact Nat.le_of_add_le_add_right hfin
  exact Nat.le_of_mul_le_mul_right h2 (pow_pos hP_pos 2)

theorem qdz411_recover_top_two :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 5 ≤ q) →
      3*(∏ q ∈ S, (q-1)) = 2*((∏ q ∈ S, q)+1) →
      10 ≤ S.card → ∃ (V : Finset ℕ) (f : ℕ),
      let A := 3 * ∏ q ∈ V, (q-1)
      let B := 2 * ∏ q ∈ V, q
      let D := A-B
      let C := A*B+2*D
      let x := (f+A)/D
      let y := (C/f+A)/D
      8 ≤ V.card ∧ B < A ∧ 0 < f ∧ f*f < C ∧ f ∣ C ∧
        D*x = f+A ∧ D*y = C/f+A ∧ (∀ q ∈ V, q < x) ∧ x < y ∧ S = insert y (insert x V) := by
  intro S hS heq hcard
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  set y := S.max' hSne
  have hyS : y ∈ S := Finset.max'_mem S hSne
  set S1 := S.erase y
  have hS1_card : S1.card = S.card - 1 := Finset.card_erase_of_mem hyS
  have hS1ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  set x := S1.max' hS1ne
  have hxS1 : x ∈ S1 := Finset.max'_mem S1 hS1ne
  have hxS : x ∈ S := Finset.mem_of_mem_erase hxS1
  have hxy_ne : x ≠ y := (Finset.mem_erase.mp hxS1).1
  have hxy_lt : x < y := lt_of_le_of_ne (Finset.le_max' S x hxS) hxy_ne
  set V := S1.erase x
  have hV_card : V.card = S1.card - 1 := Finset.card_erase_of_mem hxS1
  have hV_ge8 : 8 ≤ V.card := by omega
  have hV_lt_x : ∀ q ∈ V, q < x := by
    intro q hq
    have hqS1 := Finset.mem_of_mem_erase hq
    have hqne := (Finset.mem_erase.mp hq).1
    exact lt_of_le_of_ne (Finset.le_max' S1 q hqS1) hqne
  have hx_not_V : x ∉ V := Finset.notMem_erase x S1
  have hy_not_S1 : y ∉ S1 := Finset.notMem_erase y S
  have hy_not_ins : y ∉ insert x V := by
    rw [Finset.insert_erase hxS1]
    exact hy_not_S1
  have hS_ins : S = insert y (insert x V) := by
    rw [Finset.insert_erase hxS1, Finset.insert_erase hyS]
  set A := 3 * ∏ q ∈ V, (q - 1)
  set B := 2 * ∏ q ∈ V, q
  have hprod_q : ∏ q ∈ S, q = y * (x * ∏ q ∈ V, q) := by
    rw [hS_ins, Finset.prod_insert hy_not_ins, Finset.prod_insert hx_not_V]
  have hprod_qm1 : ∏ q ∈ S, (q - 1) = (y - 1) * ((x - 1) * ∏ q ∈ V, (q - 1)) := by
    rw [hS_ins, Finset.prod_insert hy_not_ins, Finset.prod_insert hx_not_V]
  have hmain : A * (x - 1) * (y - 1) = B * x * y + 2 := by
    calc A * (x - 1) * (y - 1)
        = 3 * ((y - 1) * ((x - 1) * ∏ q ∈ V, (q - 1))) := by ring
      _ = 3 * ∏ q ∈ S, (q - 1) := by rw [← hprod_qm1]
      _ = 2 * ((∏ q ∈ S, q) + 1) := heq
      _ = 2 * (y * (x * ∏ q ∈ V, q) + 1) := by rw [hprod_q]
      _ = B * x * y + 2 := by ring
  have hx5 : 5 ≤ x := (hS x hxS).2
  have hy5 : 5 ≤ y := (hS y hyS).2
  have hA_pos : 0 < A := Nat.mul_pos (by omega)
    (Finset.prod_pos (fun q hq => by have := (hS q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).2; omega))
  have hBA : B < A := by
    have h1 : (x - 1) * (y - 1) < x * y :=
      lt_of_le_of_lt (Nat.mul_le_mul_left (x - 1) (Nat.sub_le y 1))
        (Nat.mul_lt_mul_of_pos_right (by omega : x - 1 < x) (by omega))
    have h2 : B * (x * y) < A * (x * y) := by
      calc B * (x * y) = B * x * y := by ring
        _ < B * x * y + 2 := by omega
        _ = A * ((x - 1) * (y - 1)) := by rw [← mul_assoc]; exact hmain.symm
        _ < A * (x * y) := Nat.mul_lt_mul_of_pos_left h1 hA_pos
    exact Nat.lt_of_mul_lt_mul_right h2
  set D := A - B
  have hD_pos : 0 < D := by omega
  have hDx_gt_A : A < D * x := by
    have h1 : (B * x) * (y - 1) < (A * (x - 1)) * (y - 1) := by
      calc (B * x) * (y - 1) ≤ (B * x) * y := Nat.mul_le_mul_left _ (Nat.sub_le y 1)
        _ < B * x * y + 2 := by omega
        _ = (A * (x - 1)) * (y - 1) := hmain.symm
    have h2 : B * x < A * (x - 1) := Nat.lt_of_mul_lt_mul_right h1
    have h3 : D * x = A * x - B * x := Nat.sub_mul A B x
    have h4 : A * (x - 1) = A * x - A := Nat.mul_sub_one A x
    omega
  have hDy_gt_A : A < D * y := lt_trans hDx_gt_A (Nat.mul_lt_mul_of_pos_left hxy_lt hD_pos)
  set f := D * x - A
  set g := D * y - A
  have hf_pos : 0 < f := by omega
  have hfg_lt : f < g := by
    have : D * x < D * y := Nat.mul_lt_mul_of_pos_left hxy_lt hD_pos
    omega
  set C := A * B + 2 * D
  have hfg_eq_C : f * g = C := by
    have hfA : f + A = D * x := Nat.sub_add_cancel (le_of_lt hDx_gt_A)
    have hgA : g + A = D * y := Nat.sub_add_cancel (le_of_lt hDy_gt_A)
    have hDB : D + B = A := Nat.sub_add_cancel (le_of_lt hBA)
    have hmainZ : (A : ℤ) * ((x : ℤ) - 1) * ((y : ℤ) - 1) = (B : ℤ) * x * y + 2 := by
      zify [show 1 ≤ x by omega, show 1 ≤ y by omega] at hmain
      exact hmain
    have hfZ : (f : ℤ) = (D : ℤ) * x - A := by zify at hfA; linarith
    have hgZ : (g : ℤ) = (D : ℤ) * y - A := by zify at hgA; linarith
    have hBZ : (B : ℤ) = (A : ℤ) - D := by zify at hDB; linarith
    dsimp only [C]
    zify
    rw [hfZ, hgZ, hBZ]
    rw [hBZ] at hmainZ
    linear_combination (D : ℤ) * hmainZ
  have hf_dvd_C : f ∣ C := ⟨g, hfg_eq_C.symm⟩
  have hC_div_f : C / f = g := by
    rw [← hfg_eq_C, Nat.mul_div_cancel_left g hf_pos]
  have hf_sq_lt : f * f < C := by
    rw [← hfg_eq_C]
    exact Nat.mul_lt_mul_of_pos_left hfg_lt hf_pos
  refine ⟨V, f, ?_⟩
  dsimp only
  have hx_eq : (f + A) / D = x := by
    have : f + A = D * x := Nat.sub_add_cancel (le_of_lt hDx_gt_A)
    rw [this, Nat.mul_div_cancel_left x hD_pos]
  have hy_eq : (C / f + A) / D = y := by
    rw [hC_div_f]
    have : g + A = D * y := Nat.sub_add_cancel (le_of_lt hDy_gt_A)
    rw [this, Nat.mul_div_cancel_left y hD_pos]
  refine ⟨hV_ge8, hBA, hf_pos, hf_sq_lt, hf_dvd_C, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx_eq]; exact (Nat.sub_add_cancel (le_of_lt hDx_gt_A)).symm
  · rw [hy_eq, hC_div_f]; exact (Nat.sub_add_cancel (le_of_lt hDy_gt_A)).symm
  · rw [hx_eq]; exact hV_lt_x
  · rw [hx_eq, hy_eq]; exact hxy_lt
  · rw [hx_eq, hy_eq]; exact hS_ins
