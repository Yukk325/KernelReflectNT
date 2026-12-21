import Mathlib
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
theorem bench_rec : @Nat.rec (fun _ => ℕ → ℕ) id (fun j recL z => if testW (z + 2 ^ j) then recL (z + 2 ^ j) else recL z) 26 0 = fastCut testW 26 0 :=
  natRec_eq testW 26 0
#print axioms bench_rec
