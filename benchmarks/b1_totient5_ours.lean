import Mathlib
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
