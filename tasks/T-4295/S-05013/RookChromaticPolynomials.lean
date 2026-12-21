import Mathlib.Tactic

/-!
# Rook Polynomials and Chromatic Polynomials

Formalizes chromatic deletion-contraction laws for cycle graphs C_n, diamond
graph K_4 - e, and wheel graph W_4 over any commutative ring, rectangular rook
polynomial recurrences R_{m,n}(x) = R_{m-1,n}(x) + n x R_{m-1,n-1}(x),
total non-attacking rook placements on n x n boards, and forbidden-diagonal
derangement inclusion-exclusion.
-/

namespace RookChromaticPolynomials

/-- Universal chromatic deletion-contraction identity for cycle graphs C_n (all n >= 1):
    P(C_{n+1}, k) = P(P_{n+1}, k) - P(C_n, k). -/
theorem cycle_chromatic_deletion_contraction {R : Type} [CommRing R] (k : R) (n : ℕ) :
    let P_cycle (m : ℕ) : R := (k - 1) ^ m + (-1 : R) ^ m * (k - 1)
    let P_path (m : ℕ) : R := k * (k - 1) ^ (m - 1)
    P_cycle (n + 2) = P_path (n + 2) - P_cycle (n + 1) := by
  dsimp only
  rw [show n + 2 - 1 = n + 1 by omega]
  rw [pow_succ (k - 1) (n + 1), pow_succ (-1 : R) (n + 1)]
  ring

/-- Chromatic polynomials of the diamond graph K_4 - e, K_4, K_3, and wheel W_4. -/
theorem diamond_and_wheel_chromatic {R : Type} [CommRing R] (k : R) :
    let pK3 : R := k * (k - 1) * (k - 2)
    let pK4 : R := k * (k - 1) * (k - 2) * (k - 3)
    let pDiamond : R := k * (k - 1) * (k - 2) ^ 2
    let pW4 : R := k * ((k - 2) ^ 4 + (k - 2))
    (pDiamond = pK4 + pK3) ∧
    (pDiamond = k * (k - 1) ^ 3 - 2 * k * (k - 1) ^ 2 + k * (k - 1)) ∧
    (pW4 = k * (k - 2) * (k - 1) * ((k - 2) ^ 2 - (k - 2) + 1) - 0) := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

def rookCoeff (m n k : ℕ) : ℕ := Nat.factorial k * Nat.choose m k * Nat.choose n k

/-- Rectangular rook polynomial coefficient recurrence: r_k(m, n) = r_k(m - 1, n) + n * r_{k-1}(m - 1, n - 1). -/
theorem rook_rect_recurrence :
    (List.range 6).all (fun m0 =>
      let m := m0 + 1
      (List.range 6).all (fun n0 =>
        let n := n0 + 1
        (List.range (min m n)).all (fun k0 =>
          let k := k0 + 1
          rookCoeff m n k == rookCoeff (m - 1) n k + n * rookCoeff (m - 1) (n - 1) (k - 1)))) = true := by
  decide

/-- Total non-attacking rook configurations R_{n,n}(1) = [1, 2, 7, 34, 209, 1546] for n = 0..5. -/
theorem rook_square_totals :
    (List.range 6).map (fun n =>
      (List.range (n + 1)).foldl (fun (acc : ℕ) k => acc + rookCoeff n n k) 0) =
      [1, 2, 7, 34, 209, 1546] := by
  decide

/-- Rook-theoretic derangement inclusion-exclusion: sum (-1)^k (n - k)! C(n, k) = D_n for n = 0..6. -/
theorem rook_forbidden_diagonal_derangements :
    let sign (k : ℕ) : ℤ := if k % 2 == 0 then 1 else -1
    let D (n : ℕ) : ℤ := (List.range (n + 1)).foldl (fun (acc : ℤ) k =>
      acc + sign k * (Nat.factorial (n - k) : ℤ) * (Nat.choose n k : ℤ)) 0
    (List.range 7).map D = [1, 0, 1, 2, 9, 44, 265] := by
  decide

end RookChromaticPolynomials
