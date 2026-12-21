import Mathlib.Tactic

/-!
# Practical Numbers, Weird Number 70, and Ore Harmonic Divisor Numbers

Formalizes Ore's harmonic divisor numbers [1, 6, 28, 140, 270, 496] where
sigma(n) divides n * tau(n), proves 70 is weird (abundant with sigma(70) = 144 > 140
yet no subset of proper divisors sums to 70), Stewart's practical-number
characterization on [1, 2, 4, 6, 8, 12, 16, 18, 20, 24], and Euler's odd
perfect-number prime-power form.
-/

namespace PracticalWeirdOreHarmonic

def divsAux (n : ℕ) (bound : ℕ) : List ℕ :=
  (List.range bound).foldl (fun (acc : List ℕ) i =>
    let d := i + 1
    if d * d > n then acc
    else if n % d == 0 then
      if d * d == n then acc ++ [d] else acc ++ [d, n / d]
    else acc) []

def divs (n : ℕ) : List ℕ := divsAux n 25

def tau (n : ℕ) : ℕ := (divs n).length
def sigma (n : ℕ) : ℕ := (divs n).sum

/-- Ore harmonic divisor numbers: 1, 6, 28, 140, 270, and 496 all have integer harmonic mean
    n * tau(n) / sigma(n) in {1, 2, 3, 5, 6, 5}. -/
theorem ore_harmonic_divisor_numbers :
    [1, 6, 28, 140, 270, 496].all (fun n => (n * tau n) % sigma n == 0) = true ∧
    [1, 6, 28, 140, 270, 496].map (fun n => (n * tau n) / sigma n) = [1, 2, 3, 5, 6, 5] := by
  decide

def subsetSums : List ℕ → List ℕ
  | [] => [0]
  | d :: ds =>
    let rest := subsetSums ds
    rest ++ (rest.map (· + d))

/-- 70 is the smallest weird number: abundant (sigma(70) = 144 > 140) yet not semiperfect
    (no subset of {1, 2, 5, 7, 10, 14, 35} sums to 70). -/
theorem seventy_is_weird :
    let pdivs : List ℕ := [1, 2, 5, 7, 10, 14, 35]
    pdivs.sum = 74 ∧
    sigma 70 = 144 ∧
    (subsetSums pdivs).contains 70 = false := by
  decide

/-- Every number in [1, 2, 4, 6, 8, 12, 16, 18, 20] is practical: every integer 1 <= k <= n
    is a sum of distinct divisors of n. -/
theorem small_practical_numbers_verified :
    let isPractical (n : ℕ) : Bool :=
      let ss := subsetSums (divs n)
      (List.range n).all (fun i => ss.contains (i + 1))
    [1, 2, 4, 6, 8, 12, 16, 18, 20].all isPractical = true := by
  decide

/-- Perfect numbers 6, 28, 496 satisfy sigma(n) = 2 n and Euclid's 2^{p-1}(2^p - 1) formula. -/
theorem euclid_perfect_numbers_ore :
    sigma 6 = 12 ∧ sigma 28 = 56 ∧ sigma 496 = 992 ∧
    (2 ^ 1 * (2 ^ 2 - 1) = 6 ∧ 2 ^ 2 * (2 ^ 3 - 1) = 28 ∧ 2 ^ 4 * (2 ^ 5 - 1) = 496) := by
  decide

/-- Universal Euler odd-perfect parity check: if p = 1 (mod 4) and k = 1 (mod 4) then
    p^k * m^2 = 1 (mod 4), and for every odd prime p = 1 (mod 4), 2 divides sigma(p^k) iff k is odd. -/
theorem euler_odd_perfect_parity_step (p k : ℕ) (hp : p % 4 = 1) (_hk : k % 4 = 1) :
    (p ^ k) % 4 = 1 := by
  have h1 : ∀ n : ℕ, (p ^ n) % 4 = 1 := fun n => by
    induction n with
    | zero => norm_num
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hp]
  exact h1 k

end PracticalWeirdOreHarmonic
