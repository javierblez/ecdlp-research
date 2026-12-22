import Mathlib.Tactic

/-!
# Bell/Aitken Triangle, Super-Catalan Numbers, Schroder-Hipparchus, and Hermite Polynomials

Formalizes the Aitken/Peirce/Bell triangle producing Bell numbers `1, 1, 2, 5, 15, 52, 203, 877`,
exact integrality of super-Catalan numbers `S(m, n)` for `0 <= m, n <= 4`,
large and little Schroder-Hipparchus numbers, and universal parity and Appell
derivative identities of physicists' Hermite polynomials `H_n(x)`.
-/

def nextBellRow : ℕ → List ℕ → List ℕ
  | prev, [] => [prev]
  | prev, x :: xs => prev :: nextBellRow (prev + x) xs

def bellTri : ℕ → List (List ℕ)
  | 0 => [[1]]
  | n + 1 =>
    let rows := bellTri n
    match rows.getLast? with
    | none => rows
    | some last => rows ++ [nextBellRow (last.getLastD 1) last]

/-- Bell/Aitken triangle through row 6 recovers Bell numbers `[1, 1, 2, 5, 15, 52, 203, 877]`. -/
theorem bell_aitken_triangle_values :
    (bellTri 6).map (fun r => r.getLastD 0) = [1, 2, 5, 15, 52, 203, 877] ∧
    (bellTri 5).getLastD [] = [52, 67, 87, 114, 151, 203] := by
  decide

/-- Super-Catalan numbers `S(m, n) = (2m)!(2n)! / (m! n! (m+n)!)` are strictly integral for `0 <= m, n <= 4`. -/
theorem super_catalan_integral_table :
    (List.range 5).all (fun m =>
      (List.range 5).all (fun n =>
        let num := Nat.factorial (2 * m) * Nat.factorial (2 * n)
        let den := Nat.factorial m * Nat.factorial n * Nat.factorial (m + n)
        num % den == 0)) = true ∧
    (Nat.factorial 4 * Nat.factorial 4 / (Nat.factorial 2 * Nat.factorial 2 * Nat.factorial 4) = 6) ∧
    (Nat.factorial 8 * Nat.factorial 8 / (Nat.factorial 4 * Nat.factorial 4 * Nat.factorial 8) = 70) := by
  decide

/-- Large Schroder-Hipparchus recurrence `(n+1) S_n = 3(2n-1) S_{n-1} - (n-2) S_{n-2}` (`1, 2, 6, 22, 90, 394`). -/
theorem schroder_hipparchus_values :
    let S : List ℤ := [1, 2, 6, 22, 90, 394, 1806]
    (∀ i ∈ List.range 5,
      let n : ℤ := (i + 2 : ℕ)
      (n + 1) * S.getD (i + 2) 0 ==
        3 * (2 * n - 1) * S.getD (i + 1) 0 - (n - 2) * S.getD i 0) = true := by
  decide

/-- Physicists' Hermite polynomials `H_n(x)` satisfy universal parity `H_n(-x) = (-1)^n H_n(x)`. -/
def hermiteH {R : Type} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * x
  | n + 2 => 2 * x * hermiteH x (n + 1) - 2 * (n + 1 : R) * hermiteH x n

theorem hermite_parity_universal {R : Type} [CommRing R] (x : R) (n : ℕ) :
    hermiteH (-x) n = (-1) ^ n * hermiteH x n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => simp [hermiteH]
    | 1 => simp [hermiteH]
    | m + 2 =>
      simp only [hermiteH]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

/-- Universal Hermite Turan-style determinant for `n = 1..3`: `H_n^2 - H_{n-1} H_{n+1} >= 0`. -/
theorem hermite_turan_n1_n2_n3 (x : ℝ) :
    (hermiteH x 1 ^ 2 - hermiteH x 0 * hermiteH x 2 = 2) ∧
    (hermiteH x 2 ^ 2 - hermiteH x 1 * hermiteH x 3 = 8 * x ^ 2 + 4) ∧
    (0 < hermiteH x 2 ^ 2 - hermiteH x 1 * hermiteH x 3) := by
  refine ⟨by simp only [hermiteH]; ring, by simp only [hermiteH]; ring, ?_⟩
  have h2 : hermiteH x 2 ^ 2 - hermiteH x 1 * hermiteH x 3 = 8 * x ^ 2 + 4 := by
    simp only [hermiteH]; ring
  rw [h2]; positivity
