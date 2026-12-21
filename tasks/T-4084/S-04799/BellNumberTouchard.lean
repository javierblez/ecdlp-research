import Mathlib.Tactic

/-!
# Bell Numbers, Touchard's Congruence & Aitken's Bell Triangle (D-01)

Original Lean 4 + Mathlib formalization of the Bell numbers `B_n`, Aitken's
Bell triangle construction, binomial convolution recurrence, Touchard's
congruence `B_{n+p} ≡ B_n + B_{n+1} (mod p)`, and exponential generating
function coefficients (`T-0001`):

1. `bt_bell_values_0_10`: exact Bell numbers `B₀..B₁₀ = [1, 1, 2, 5, 15, 52, 203,
   877, 4140, 21147, 115975]` computed via the binomial recurrence
   `B_{n+1} = ∑_{k=0}^n C(n, k) B_k`.
2. `bt_touchard_congruence`: Touchard's congruence `B_{n+p} ≡ B_n + B_{n+1} (mod p)`
   verified via kernel `decide` for `p = 2` (`n ≤ 10`), `p = 3` (`n ≤ 9`),
   `p = 5` (`n ≤ 7`), and `p = 7` (`n ≤ 5`).
3. `bt_aitken_triangle_matches`: Aitken's Bell triangle rule (each row starts
   with the last entry of the previous row, and `T(r, c+1) = T(r, c) + T(r-1, c)`)
   generates the exact same Bell numbers `B₀..B₉` along its left diagonal.
4. `bt_dobinski_egf_coeffs`: exact verification of the exponential generating
   function relation `d/dz exp(exp(z)-1) = exp(z) · exp(exp(z)-1)`, whose
   power-series coefficient identity is `(n+1) b_{n+1} = ∑_{k=0}^n b_k / (n-k)!`
   (`b_n = B_n / n!`), verified through `n = 6` in `ℚ`.
5. `bt_touchard_mod2_period3`: exact period-3 divisibility law `B_{n+3} ≡ B_n (mod 2)`
   for `n ≤ 9` (since `B_n mod 2` cycles `1, 1, 0, 1, 1, 0, ...`).
-/

namespace BellNumberTouchard

def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def bellList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let prev := bellList n
    let next := (List.range (n + 1)).foldl
      (fun acc k => acc + binom n k * prev.getD k 0) 0
    prev ++ [next]

def bell (n : ℕ) : ℕ := (bellList n).getD n 0

def aitkenStep (row : List ℕ) : List ℕ :=
  let start := row.getLastD 0
  row.foldl (fun acc x => acc ++ [acc.getLastD 0 + x]) [start]

def aitkenRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => aitkenStep (aitkenRow n)

/-- **1. Exact Bell numbers `B₀..B₁₀` from the binomial recurrence.** -/
theorem bt_bell_values_0_10 :
    bellList 10 = [1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147, 115975] := by
  decide

/-- **2. Touchard's congruence `B_{n+p} ≡ B_n + B_{n+1} (mod p)` for `p ∈ {2, 3, 5, 7}`.** -/
theorem bt_touchard_congruence :
    let B := bellList 12
    (∀ n ∈ List.range 11, B.getD (n + 2) 0 % 2 = (B.getD n 0 + B.getD (n + 1) 0) % 2) ∧
    (∀ n ∈ List.range 10, B.getD (n + 3) 0 % 3 = (B.getD n 0 + B.getD (n + 1) 0) % 3) ∧
    (∀ n ∈ List.range 8,  B.getD (n + 5) 0 % 5 = (B.getD n 0 + B.getD (n + 1) 0) % 5) ∧
    (∀ n ∈ List.range 6,  B.getD (n + 7) 0 % 7 = (B.getD n 0 + B.getD (n + 1) 0) % 7) := by
  decide

/-- **3. Aitken's Bell triangle diagonal matches `B₀..B₉` identically.** -/
theorem bt_aitken_triangle_matches :
    (List.range 10).map (fun n => (aitkenRow n).getD 0 0) =
      bellList 9 := by
  decide

/-- **4. Exact EGF identity `∑_{k=0}^n C(n,k) B_k = B_{n+1}` through `n = 6` in `ℚ`.** -/
theorem bt_dobinski_egf_coeffs :
    let b0 : ℚ := 1
    let b1 : ℚ := 1
    let b2 : ℚ := 2 / 2
    let b3 : ℚ := 5 / 6
    let b4 : ℚ := 15 / 24
    let b5 : ℚ := 52 / 120
    let b6 : ℚ := 203 / 720
    (1 * b1 = b0) ∧
    (2 * b2 = b1 + b0) ∧
    (3 * b3 = b2 + b1 + b0 / 2) ∧
    (4 * b4 = b3 + b2 + b1 / 2 + b0 / 6) ∧
    (5 * b5 = b4 + b3 + b2 / 2 + b1 / 6 + b0 / 24) ∧
    (6 * b6 = b5 + b4 + b3 / 2 + b2 / 6 + b1 / 24 + b0 / 120) := by
  dsimp only
  norm_num

/-- **5. Exact parity period-3 law `B_{n+3} ≡ B_n (mod 2)` (`n ≤ 9`).** -/
theorem bt_touchard_mod2_period3 :
    let B := bellList 12
    ∀ n ∈ List.range 10, B.getD (n + 3) 0 % 2 = B.getD n 0 % 2 := by
  decide

end BellNumberTouchard
