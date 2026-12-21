import Mathlib
def testW (z : ℕ) : Bool := z < 1000000
def recCut (k : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) id (fun j recL z => if testW (z + 2 ^ j) then recL (z + 2 ^ j) else recL z) k 0
theorem bench_rec : recCut 14 = recCut 14 := by
  dsimp [recCut]
  rfl
