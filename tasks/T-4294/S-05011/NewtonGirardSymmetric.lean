import Mathlib.Tactic

/-!
# Newton-Girard Symmetric Polynomial Identities and Waring's Formula

Formalizes the universal Newton-Girard relations linking elementary symmetric
polynomials e_1..e_4 and power sums p_1..p_5 in four variables over any
commutative ring, Waring's closed formula expressing p_3 and p_4 via e_k,
the Cayley-Hamilton quartic annihilation law, and the discriminant product identity.
-/

namespace NewtonGirardSymmetric

def e1 {R : Type} [CommRing R] (a b c d : R) : R := a + b + c + d
def e2 {R : Type} [CommRing R] (a b c d : R) : R :=
  a * b + a * c + a * d + b * c + b * d + c * d
def e3 {R : Type} [CommRing R] (a b c d : R) : R :=
  a * b * c + a * b * d + a * c * d + b * c * d
def e4 {R : Type} [CommRing R] (a b c d : R) : R := a * b * c * d
def pSum {R : Type} [CommRing R] (k : ℕ) (a b c d : R) : R :=
  a ^ k + b ^ k + c ^ k + d ^ k

/-- Universal Newton-Girard identities for p_1, p_2, p_3, p_4 in four variables. -/
theorem newton_girard_p1_to_p4 {R : Type} [CommRing R] (a b c d : R) :
    pSum 1 a b c d = e1 a b c d ∧
    pSum 2 a b c d = e1 a b c d * pSum 1 a b c d - 2 * e2 a b c d ∧
    pSum 3 a b c d = e1 a b c d * pSum 2 a b c d - e2 a b c d * pSum 1 a b c d + 3 * e3 a b c d ∧
    pSum 4 a b c d =
      e1 a b c d * pSum 3 a b c d - e2 a b c d * pSum 2 a b c d +
      e3 a b c d * pSum 1 a b c d - 4 * e4 a b c d := by
  simp only [pSum, e1, e2, e3, e4]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Universal Newton-Girard recurrence for p_5 and p_6 (where e_5 = e_6 = 0 in four variables). -/
theorem newton_girard_p5_p6 {R : Type} [CommRing R] (a b c d : R) :
    pSum 5 a b c d =
      e1 a b c d * pSum 4 a b c d - e2 a b c d * pSum 3 a b c d +
      e3 a b c d * pSum 2 a b c d - e4 a b c d * pSum 1 a b c d ∧
    pSum 6 a b c d =
      e1 a b c d * pSum 5 a b c d - e2 a b c d * pSum 4 a b c d +
      e3 a b c d * pSum 3 a b c d - e4 a b c d * pSum 2 a b c d := by
  simp only [pSum, e1, e2, e3, e4]
  constructor <;> ring

/-- Waring's explicit formulas for p_3 and p_4 in terms of e_1, e_2, e_3, e_4. -/
theorem waring_power_sum_formulas {R : Type} [CommRing R] (a b c d : R) :
    pSum 3 a b c d = e1 a b c d ^ 3 - 3 * e1 a b c d * e2 a b c d + 3 * e3 a b c d ∧
    pSum 4 a b c d =
      e1 a b c d ^ 4 - 4 * e1 a b c d ^ 2 * e2 a b c d +
      2 * e2 a b c d ^ 2 + 4 * e1 a b c d * e3 a b c d - 4 * e4 a b c d := by
  simp only [pSum, e1, e2, e3, e4]
  constructor <;> ring

/-- Vieta's factorization of the monic quartic implies Cayley-Hamilton power-sum annihilation. -/
theorem vieta_quartic_factorization {R : Type} [CommRing R] (x a b c d : R) :
    (x - a) * (x - b) * (x - c) * (x - d) =
      x ^ 4 - e1 a b c d * x ^ 3 + e2 a b c d * x ^ 2 - e3 a b c d * x + e4 a b c d := by
  simp only [e1, e2, e3, e4]
  ring

/-- Universal 3-variable cubic discriminant identity matching the Hankel determinant of power sums. -/
theorem discriminant_power_sum_matrix_3 {R : Type} [CommRing R] (a b c : R) :
    ((a - b) * (a - c) * (b - c)) ^ 2 =
      (a ^ 0 + b ^ 0 + c ^ 0) * ((a ^ 2 + b ^ 2 + c ^ 2) * (a ^ 4 + b ^ 4 + c ^ 4) -
        (a ^ 3 + b ^ 3 + c ^ 3) ^ 2) -
      (a ^ 1 + b ^ 1 + c ^ 1) * ((a ^ 1 + b ^ 1 + c ^ 1) * (a ^ 4 + b ^ 4 + c ^ 4) -
        (a ^ 2 + b ^ 2 + c ^ 2) * (a ^ 3 + b ^ 3 + c ^ 3)) +
      (a ^ 2 + b ^ 2 + c ^ 2) * ((a ^ 1 + b ^ 1 + c ^ 1) * (a ^ 3 + b ^ 3 + c ^ 3) -
        (a ^ 2 + b ^ 2 + c ^ 2) ^ 2) := by
  ring

end NewtonGirardSymmetric
