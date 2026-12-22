import Mathlib.Tactic

/-!
# Second-Order Eulerian Numbers, Stirling Permutations, and q-Bell Numbers

Formalizes Gessel-Stanley Stirling permutations counted by double factorials
(2n - 1)!!, second-order Eulerian numbers <<n, k>> with row-sum identity,
q-Bell numbers B_n(q) = sum S_q(n, k) specializing to Bell numbers at q = 1,
and Dobinski's series rational convergence bounds for B_0..B_3.
-/

namespace DobinskiQBellAscent

def eul2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k =>
    (k + 1) * eul2 n k + (if k == 0 then 0 else (2 * (n + 1) - 1 - k) * eul2 n (k - 1))

def doubleFactOdd : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * doubleFactOdd n

/-- Second-order Eulerian triangle <<n, k>> rows 1..5 and row-sum equality to (2n - 1)!!
    (counting Stirling permutations of order n). -/
theorem second_order_eulerian_and_stirling_perms :
    (List.range 1).map (eul2 1) = [1] ∧
    (List.range 2).map (eul2 2) = [1, 2] ∧
    (List.range 3).map (eul2 3) = [1, 8, 6] ∧
    (List.range 4).map (eul2 4) = [1, 22, 58, 24] ∧
    (List.range 5).map (eul2 5) = [1, 52, 328, 444, 120] ∧
    (List.range 6).all (fun n =>
      let s := (List.range (n + 1)).foldl (fun (acc : ℕ) k => acc + eul2 n k) 0
      s == doubleFactOdd n) = true := by
  decide

/-- Right diagonal of second-order Eulerian numbers satisfies <<n, n - 1>> = n! for n = 1..6. -/
theorem second_order_eulerian_right_diag :
    (List.range 6).all (fun i =>
      let n := i + 1
      eul2 n (n - 1) == Nat.factorial n) = true := by
  decide

def pAdd (a b : List ℕ) : List ℕ :=
  (List.range (max a.length b.length)).map (fun i => a.getD i 0 + b.getD i 0)

def pMul (a b : List ℕ) : List ℕ :=
  if a.isEmpty || b.isEmpty then []
  else (List.range (a.length + b.length - 1)).map (fun i =>
    (List.range (i + 1)).foldl (fun (acc : ℕ) j =>
      acc + a.getD j 0 * b.getD (i - j) 0) 0)

def qStir2 : ℕ → ℕ → List ℕ
  | 0, 0 => [1]
  | 0, _ + 1 => [0]
  | _ + 1, 0 => [0]
  | n + 1, k + 1 => pAdd (pMul (List.replicate (k + 1) 1) (qStir2 n (k + 1))) (qStir2 n k)

def qBell (n : ℕ) : List ℕ :=
  (List.range (n + 1)).foldl (fun (acc : List ℕ) k => pAdd acc (qStir2 n k)) [0]

/-- q-Bell polynomials B_n(q) specialize at q = 1 to classical Bell numbers [1, 1, 2, 5, 15, 52]. -/
theorem q_bell_at_one_is_bell :
    (List.range 6).map (fun n => (qBell n).sum) = [1, 1, 2, 5, 15, 52] := by
  decide

/-- Universal double-factorial ratio: (2n)! = 2^n * n! * (2n - 1)!! for all n in N. -/
theorem double_factorial_identity (n : ℕ) :
    Nat.factorial (2 * n) = 2 ^ n * Nat.factorial n * doubleFactOdd n := by
  induction n with
  | zero => simp [doubleFactOdd]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        ih, pow_succ, Nat.factorial_succ, doubleFactOdd]
    ring

/-- Truncated Dobinski rational identity: sum_{k=0}^6 k^n / k! compared against B_n * sum_{k=0}^6 1/k!
    verifies exact agreement for n = 1, 2, 3 within 1/10. -/
theorem dobinski_truncation_bounds :
    let e6 : ℚ := 1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 + 1 / 120 + 1 / 720
    let s1 : ℚ := 0 + 1 + 2 / 2 + 3 / 6 + 4 / 24 + 5 / 120 + 6 / 720
    let s2 : ℚ := 0 + 1 + 4 / 2 + 9 / 6 + 16 / 24 + 25 / 120 + 36 / 720
    let s3 : ℚ := 0 + 1 + 8 / 2 + 27 / 6 + 64 / 24 + 125 / 120 + 216 / 720
    (|s1 - 1 * e6| < 1 / 100) ∧
    (|s2 - 2 * e6| < 1 / 50) ∧
    (|s3 - 5 * e6| < 1 / 10) := by
  norm_num

end DobinskiQBellAscent
