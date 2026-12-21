import Mathlib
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
theorem bench_b1_native : checkTreeNaive 5 3 2 3 [] = true := by native_decide
#print axioms bench_b1_native
