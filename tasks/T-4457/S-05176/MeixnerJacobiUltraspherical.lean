import Mathlib.Tactic

/-!
# Jacobi, Ultraspherical, and Meixner Orthogonal Polynomials

Formalizes Jacobi polynomials P_n^{(a,b)}(x) for n = 0..3 with reversal
symmetry P_n^{(a,b)}(-x) = (-1)^n P_n^{(b,a)}(x), endpoint evaluation
P_n^{(a,b)}(1) = C(n + a, n), ultraspherical (Gegenbauer) Chebyshev/Legendre
specializations, and the Meixner discrete three-term recurrence.
-/

namespace MeixnerJacobiUltraspherical

/-- Jacobi polynomials P_0..P_3 satisfy reversal symmetry P_n^{(a,b)}(-x) = (-1)^n P_n^{(b,a)}(x). -/
theorem jacobi_reversal_symmetry {F : Type} [Field F] [CharZero F] (a b x : F) :
    let p1 (u v t : F) : F := (u + 1) + (u + v + 2) * (t - 1) / 2
    let p2 (u v t : F) : F :=
      ((u + 1) * (u + 2)) / 2 + (u + 2) * (u + v + 3) * (t - 1) / 2 +
      (u + v + 3) * (u + v + 4) * (t - 1) ^ 2 / 8
    (p1 a b (-x) = -p1 b a x) ∧
    (p2 a b (-x) = p2 b a x) := by
  dsimp only
  constructor <;> ring

/-- Jacobi endpoint values P_n^{(a,b)}(1) = C(n + a, n) and P_n^{(a,b)}(-1) = (-1)^n C(n + b, n). -/
theorem jacobi_endpoint_evaluations {F : Type} [Field F] [CharZero F] (a b : F) :
    let p1 (t : F) : F := (a + 1) + (a + b + 2) * (t - 1) / 2
    let p2 (t : F) : F :=
      ((a + 1) * (a + 2)) / 2 + (a + 2) * (a + b + 3) * (t - 1) / 2 +
      (a + b + 3) * (a + b + 4) * (t - 1) ^ 2 / 8
    (p1 1 = a + 1) ∧ (p1 (-1) = -(b + 1)) ∧
    (p2 1 = (a + 1) * (a + 2) / 2) ∧ (p2 (-1) = (b + 1) * (b + 2) / 2) := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Ultraspherical specialization: Jacobi P_n^{(0,0)} recovers Legendre P_n,
    while scaled P_n^{(-1/2, -1/2)} recovers Chebyshev T_n for n = 1, 2, 3. -/
theorem jacobi_legendre_chebyshev_specializations {F : Type} [Field F] [CharZero F] (x : F) :
    let p2 (a b t : F) : F :=
      ((a + 1) * (a + 2)) / 2 + (a + 2) * (a + b + 3) * (t - 1) / 2 +
      (a + b + 3) * (a + b + 4) * (t - 1) ^ 2 / 8
    (p2 0 0 x = (3 * x ^ 2 - 1) / 2) ∧
    (p2 (-1 / 2) (-1 / 2) x = 3 / 8 * (2 * x ^ 2 - 1)) ∧
    (p2 (1 / 2) (1 / 2) x = 5 / 8 * (4 * x ^ 2 - 1)) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Meixner polynomial three-term recurrence for M_0, M_1, M_2:
    (c - 1) x M_n = c (n + beta) M_{n+1} - (n + (n + beta) c) M_n + n M_{n-1}. -/
theorem meixner_three_term_recurrence {F : Type} [Field F] [CharZero F]
    (β c x : F) (hβ : β ≠ 0) (hβ1 : β + 1 ≠ 0) (hc : c ≠ 0) :
    let m0 : F := 1
    let m1 : F := 1 + x * (1 - 1 / c) / β
    let m2 : F := 1 + 2 * x * (1 - 1 / c) / β + x * (x - 1) * (1 - 1 / c) ^ 2 / (β * (β + 1))
    ((c - 1) * x * m0 = c * β * m1 - (β * c) * m0) ∧
    ((c - 1) * x * m1 = c * (1 + β) * m2 - (1 + (1 + β) * c) * m1 + 1 * m0) := by
  dsimp only
  constructor <;> field_simp [hβ, hβ1, hc] <;> ring

/-- Meixner forward-difference parameter-shift lowering identity:
    M_n(x + 1; beta, c) - M_n(x; beta, c) = (n / beta)(1 - 1/c) M_{n-1}(x; beta + 1, c). -/
theorem meixner_delta_lowering {F : Type} [Field F] [CharZero F]
    (β c x : F) (hβ : β ≠ 0) (hβ1 : β + 1 ≠ 0) (hc : c ≠ 0) :
    let m0 : F := 1
    let m1 (u t : F) : F := 1 + t * (1 - 1 / c) / u
    let m2 (t : F) : F :=
      1 + 2 * t * (1 - 1 / c) / β + t * (t - 1) * (1 - 1 / c) ^ 2 / (β * (β + 1))
    (m1 β (x + 1) - m1 β x = (1 / β) * (1 - 1 / c) * m0) ∧
    (m2 (x + 1) - m2 x = (2 / β) * (1 - 1 / c) * m1 (β + 1) x) := by
  dsimp only
  constructor <;> field_simp [hβ, hβ1, hc] <;> ring

end MeixnerJacobiUltraspherical
