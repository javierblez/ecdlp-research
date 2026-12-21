import Mathlib.Tactic

/-!
# Morgan-Voyce Ladder Polynomials and Matrix Power Laws

Formalizes Morgan-Voyce polynomials b_n(x) and B_n(x), their coupled ladder
recurrences, universal 2 x 2 transfer matrix power factorization over any
commutative ring, exact Cassini determinant law b_n(x) b_{n-1}(x) - x B_{n-1}(x)^2 = 1,
and Fibonacci bisection specializations b_n(1) = F_{2n+1}, B_n(1) = F_{2n+2}.
-/

namespace MorganVoyceDicksonPoly

def mvSmall {R : Type} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | 1 => 1 + x
  | n + 2 => (2 + x) * mvSmall x (n + 1) - mvSmall x n

def mvBig {R : Type} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | 1 => 2 + x
  | n + 2 => (2 + x) * mvBig x (n + 1) - mvBig x n

def mvMat {R : Type} [CommRing R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![1 + x, x], ![1, 1]]

/-- Universal coupled ladder difference laws: b_{n+1} - b_n = x B_n and B_{n+1} - B_n = b_{n+1}. -/
theorem morgan_voyce_ladder_differences {R : Type} [CommRing R] (x : R) (n : ℕ) :
    mvSmall x (n + 1) - mvSmall x n = x * mvBig x n ∧
    mvBig x (n + 1) - mvBig x n = mvSmall x (n + 1) := by
  induction n with
  | zero => simp [mvSmall, mvBig]; ring
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    constructor
    · rw [mvSmall]; linear_combination h1 - x * h2
    · rw [mvBig, mvSmall]; linear_combination (1 + x) * h2 - h1

/-- Universal transfer matrix power factorization:
    [[1+x, x], [1, 1]]^{n+1} = [[b_{n+1}(x), x B_n(x)], [B_n(x), b_n(x)]]. -/
theorem morgan_voyce_matrix_power {R : Type} [CommRing R] (x : R) (n : ℕ) :
    mvMat x ^ (n + 1) = ![![mvSmall x (n + 1), x * mvBig x n], ![mvBig x n, mvSmall x n]] := by
  induction n with
  | zero =>
    rw [pow_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mvMat, mvSmall, mvBig]
  | succ k ih =>
    have hdiff := morgan_voyce_ladder_differences x (k + 1)
    have hstep1 : mvSmall x (k + 2) = (1 + x) * mvSmall x (k + 1) + x * mvBig x k := by
      have hk := (morgan_voyce_ladder_differences x k).2
      linear_combination hdiff.1 + x * hk
    have hstep2 : mvBig x (k + 1) = mvSmall x (k + 1) + mvBig x k := by
      have hk := (morgan_voyce_ladder_differences x k).2
      linear_combination hk
    have hstep0 : mvSmall x (k + 1) = mvSmall x k + x * mvBig x k := by
      have hk := (morgan_voyce_ladder_differences x k).1
      linear_combination hk
    rw [pow_succ', ih]
    ext i j
    fin_cases i <;> fin_cases j
    · change ∑ t : Fin 2, mvMat x 0 t * ![![mvSmall x (k + 1), x * mvBig x k], ![mvBig x k, mvSmall x k]] t 0 = mvSmall x (k + 2)
      simp [Fin.sum_univ_two, mvMat]; linear_combination -hstep1
    · change ∑ t : Fin 2, mvMat x 0 t * ![![mvSmall x (k + 1), x * mvBig x k], ![mvBig x k, mvSmall x k]] t 1 = x * mvBig x (k + 1)
      simp [Fin.sum_univ_two, mvMat]; linear_combination -x * hstep0 - x * hstep2
    · change ∑ t : Fin 2, mvMat x 1 t * ![![mvSmall x (k + 1), x * mvBig x k], ![mvBig x k, mvSmall x k]] t 0 = mvBig x (k + 1)
      simp [Fin.sum_univ_two, mvMat]; linear_combination -hstep2
    · change ∑ t : Fin 2, mvMat x 1 t * ![![mvSmall x (k + 1), x * mvBig x k], ![mvBig x k, mvSmall x k]] t 1 = mvSmall x (k + 1)
      simp [Fin.sum_univ_two, mvMat]; linear_combination -hstep0

/-- Universal Morgan-Voyce Cassini identity: b_{n+1}(x) b_n(x) - x B_n(x)^2 = 1. -/
theorem morgan_voyce_cassini {R : Type} [CommRing R] (x : R) (n : ℕ) :
    mvSmall x (n + 1) * mvSmall x n - x * mvBig x n ^ 2 = 1 := by
  have hdet1 : (mvMat x).det = 1 := by
    rw [Matrix.det_fin_two]; simp [mvMat]
  have hdetn : (mvMat x ^ (n + 1)).det = 1 := by
    rw [Matrix.det_pow, hdet1, one_pow]
  have hmp := morgan_voyce_matrix_power x n
  have h00 : (mvMat x ^ (n + 1)) 0 0 = mvSmall x (n + 1) := by rw [hmp]; rfl
  have h01 : (mvMat x ^ (n + 1)) 0 1 = x * mvBig x n := by rw [hmp]; rfl
  have h10 : (mvMat x ^ (n + 1)) 1 0 = mvBig x n := by rw [hmp]; rfl
  have h11 : (mvMat x ^ (n + 1)) 1 1 = mvSmall x n := by rw [hmp]; rfl
  rw [Matrix.det_fin_two, h00, h01, h10, h11] at hdetn
  linear_combination hdetn

/-- Fibonacci bisection specialization: b_n(1) = F_{2n+1} and B_n(1) = F_{2n+2} for n = 0..6. -/
theorem morgan_voyce_fibonacci_bisection :
    (List.range 7).map (mvSmall (1 : ℤ)) = [1, 2, 5, 13, 34, 89, 233] ∧
    (List.range 7).map (mvBig (1 : ℤ)) = [1, 3, 8, 21, 55, 144, 377] := by
  decide

/-- Binomial explicit expansion of b_3(x) and B_3(x): sum C(n+k, 2k) x^k and C(n+k+1, 2k+1) x^k. -/
theorem morgan_voyce_explicit_degree_3 {R : Type} [CommRing R] (x : R) :
    mvSmall x 3 = 1 + 6 * x + 5 * x ^ 2 + x ^ 3 ∧
    mvBig x 3 = 4 + 10 * x + 6 * x ^ 2 + x ^ 3 := by
  simp only [mvSmall, mvBig]
  constructor <;> ring

end MorganVoyceDicksonPoly
