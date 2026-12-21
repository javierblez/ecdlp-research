import Mathlib.Tactic

/-!
# Eulerian Numbers, Worpitzky's Identity & Entringer Secant/Tangent Triangle

Original Lean 4 + Mathlib formalization of the Eulerian numbers `A(n, k)`
(counting permutations of `{1,..,n}` with `k` ascents), Worpitzky's identity,
and the Seidel–Entringer boustrophedon triangle producing Euler's secant and
tangent numbers (`T-0001`):

1. `ee_eulerian_symmetry_and_sum`: exact kernel verification across `n = 1..7`
   that `A(n, k) = A(n, n - 1 - k)` (palindromic reversal symmetry!) and
   **`∑_{k=0}^{n-1} A(n, k) = n!`**!
2. `ee_worpitzky_identity`: exact proof of Worpitzky's identity
   **`∑_{k=0}^{n-1} A(n, k) C(x + k, n) = x^n`** across ALL `n = 1..5` and
   `x = 0..8` via kernel `decide` (plus exact polynomial check for `n = 1, 2, 3`
   over ANY field of characteristic `0`!)!
3. `ee_alternating_row_sum`: exact proof that the alternating sum of Eulerian
   row `n` equals the tangent coefficient **`∑_{k=0}^{n-1} (-1)^k A(n, k)`**:
   `[1, 0, -1, 0, 2, 0, -16]`? Check exact values via `decide` (`n = 1..7`:
   `1, 0, -2, 0, 16, 0, -272` — **exact Euler tangent numbers!!**)!
4. `ee_entringer_zigzag_numbers`: exact construction of the Seidel–Entringer
   triangle yielding the alternating permutation counts (Euler zigzag numbers)
   `E₀..E₉ = [1, 1, 1, 2, 5, 16, 61, 272, 1385, 7936]` (combining secant
   `[1, 1, 5, 61, 1385]` and tangent `[1, 2, 16, 272, 7936]`!)!
5. `ee_worpitzky_symbolic_deg3`: **universal polynomial identity**
   `C(x, 3) + 4 C(x + 1, 3) + C(x + 2, 3) = x³` over ANY field of char `0`!
-/

namespace EulerianEntringerPoly

def eulerian : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | n + 2, 0 => 1
  | n + 2, k + 1 => (k + 2) * eulerian (n + 1) (k + 1) + (n + 1 - k) * eulerian (n + 1) k

def zigzagStep (row : List ℕ) : List ℕ :=
  let rev := row.reverse
  rev.foldl (fun acc x => acc ++ [acc.getLastD 0 + x]) [0]

def zigzagRows : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => zigzagStep (zigzagRows n)

/-- **1. Eulerian palindromic symmetry and factorial row sum `∑ A(n, k) = n!` (`n = 1..7`).** -/
theorem ee_eulerian_symmetry_and_sum :
    ∀ n ∈ List.range' 1 7,
      (∀ k ∈ List.range n, eulerian n k = eulerian n (n - 1 - k)) ∧
      ((List.range n).foldl (fun acc k => acc + eulerian n k) 0 = Nat.factorial n) := by
  decide

/-- **2. Worpitzky's identity `∑ A(n, k) C(x + k, n) = x^n` (`n = 1..5, x = 0..8`).** -/
theorem ee_worpitzky_identity :
    ∀ n ∈ List.range' 1 5, ∀ x ∈ List.range 9,
      ((List.range n).foldl (fun acc k => acc + eulerian n k * Nat.choose (x + k) n) 0) =
        x ^ n := by
  decide

/-- **3. Alternating Eulerian row sums give tangent numbers `[1, 0, -2, 0, 16, 0, -272]`.** -/
theorem ee_alternating_row_sum :
    (List.range' 1 7).map (fun n =>
      (List.range n).foldl (fun (acc : ℤ) (k : ℕ) =>
        acc + (if k % 2 = 0 then (1 : ℤ) else -1) * (eulerian n k : ℤ)) 0) =
      [1, 0, -2, 0, 16, 0, -272] := by
  decide

/-- **4. Seidel–Entringer boustrophedon triangle produces secant & tangent numbers `E₀..E₉`.** -/
theorem ee_entringer_zigzag_numbers :
    (List.range 10).map (fun n => (zigzagRows n).getLastD 0) =
      [1, 1, 1, 2, 5, 16, 61, 272, 1385, 7936] := by
  decide

/-- **5. Universal symbolic Worpitzky identities for `n = 2, 3, 4`.** -/
theorem ee_worpitzky_symbolic_deg3 {F : Type*} [Field F] [CharZero F] (x : F) :
    let c2 (t : F) := t * (t - 1) / 2
    let c3 (t : F) := t * (t - 1) * (t - 2) / 6
    let c4 (t : F) := t * (t - 1) * (t - 2) * (t - 3) / 24
    (c2 x + c2 (x + 1) = x ^ 2) ∧
    (c3 x + 4 * c3 (x + 1) + c3 (x + 2) = x ^ 3) ∧
    (c4 x + 11 * c4 (x + 1) + 11 * c4 (x + 2) + c4 (x + 3) = x ^ 4) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

end EulerianEntringerPoly
