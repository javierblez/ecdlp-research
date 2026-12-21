import Mathlib.Tactic

/-!
# Genocchi Numbers, Seidel-Entringer Triangle, and Boustrophedon Transform

Formalizes the Genocchi generating-function recurrence 2 G_n + sum_{k<n} C(n,k) G_k = 0
through n = 10, odd-index vanishing, Bernoulli relation G_{2n} = 2(1 - 2^{2n}) B_{2n},
the Seidel-Entringer triangle for Euler zigzag numbers, and the boustrophedon transform
of the unit impulse yielding [1, 1, 1, 2, 5, 16, 61, 272, 1385].
-/

namespace GenocchiSeidelBoustrophedon

def genocchi : List ℤ := [0, 1, -1, 0, 1, 0, -3, 0, 17, 0, -155]

def chooseNat : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def genocchiRecCheck (n : ℕ) : ℤ :=
  2 * genocchi.getD n 0 +
    (List.range n).foldl (fun (acc : ℤ) (k : ℕ) =>
      acc + (chooseNat n k : ℤ) * genocchi.getD k 0) 0

/-- The Genocchi numbers satisfy the EGF recurrence (e^t + 1) G(t) = 2t for n = 2..10. -/
theorem genocchi_egf_recurrence :
    (List.range 9).map (fun i => genocchiRecCheck (i + 2)) = List.replicate 9 0 := by
  decide

/-- Odd Genocchi numbers vanish for n = 3, 5, 7, 9, while |G_{2n}| gives [1, 1, 3, 17, 155]. -/
theorem genocchi_parity_and_magnitudes :
    [3, 5, 7, 9].map (fun n => genocchi.getD n 0) = [0, 0, 0, 0] ∧
    [2, 4, 6, 8, 10].map (fun n => (genocchi.getD n 0).natAbs) = [1, 1, 3, 17, 155] := by
  decide

/-- Genocchi-Bernoulli identity G_{2n} = 2(1 - 2^{2n}) B_{2n} for n = 1..5. -/
theorem genocchi_bernoulli_relation :
    (2 * (1 - 2 ^ 2) * (1 / 6 : ℚ) = -1) ∧
    (2 * (1 - 2 ^ 4) * (-1 / 30 : ℚ) = 1) ∧
    (2 * (1 - 2 ^ 6) * (1 / 42 : ℚ) = -3) ∧
    (2 * (1 - 2 ^ 8) * (-1 / 30 : ℚ) = 17) ∧
    (2 * (1 - 2 ^ 10) * (5 / 66 : ℚ) = -155) := by
  norm_num

def boustroStep (prev : List ℕ) (a : ℕ) : List ℕ :=
  let n := prev.length
  (List.range n).foldl (fun (acc : List ℕ) (j : ℕ) =>
    acc ++ [acc.getD j 0 + prev.getD (n - 1 - j) 0]) [a]

def boustroSeq : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, a :: rest =>
    let cur := boustroStep prev a
    cur.getLastD 0 :: boustroSeq cur rest

/-- The boustrophedon transform of [1, 0, 0, ...] produces Euler zigzag numbers A_0..A_8. -/
theorem boustrophedon_euler_zigzag :
    1 :: boustroSeq [1] [0, 0, 0, 0, 0, 0, 0, 0] = [1, 1, 1, 2, 5, 16, 61, 272, 1385] := by
  decide

/-- Seidel-Entringer triangle row recurrence E(n, k) = E(n, k-1) + E(n-1, n-k) up to row 6. -/
theorem seidel_entringer_triangle :
    let e0 : List ℕ := [1]
    let e1 : List ℕ := boustroStep e0 0
    let e2 : List ℕ := boustroStep e1 0
    let e3 : List ℕ := boustroStep e2 0
    let e4 : List ℕ := boustroStep e3 0
    let e5 : List ℕ := boustroStep e4 0
    let e6 : List ℕ := boustroStep e5 0
    e1 = [0, 1] ∧
    e2 = [0, 1, 1] ∧
    e3 = [0, 1, 2, 2] ∧
    e4 = [0, 2, 4, 5, 5] ∧
    e5 = [0, 5, 10, 14, 16, 16] ∧
    e6 = [0, 16, 32, 46, 56, 61, 61] := by
  decide

end GenocchiSeidelBoustrophedon
