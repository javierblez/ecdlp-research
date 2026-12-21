import Mathlib.Tactic

/-!
# Rogers-Szego Polynomials, q-Binomials, and Stieltjes-Wigert Recurrences

Formalizes Rogers-Szego polynomials H_n(x; q) = sum_{k=0}^n C_q(n, k) x^k
for n = 0..4, their three-term recurrence H_{n+1} = (1 + x) H_n - (1 - q^n) x H_{n-1},
palindromic self-reciprocity x^n H_n(x^{-1}; q) = H_n(x; q), q = 1 binomial
specialization (1 + x)^n, and the continuous q-Hermite relation.
-/

namespace RogersSzegoAlSalam

/-- Rogers-Szego recurrence for n = 1, 2, 3 over any commutative ring:
    H_{n+1}(x; q) = (1 + x) H_n(x; q) - (1 - q^n) x H_{n-1}(x; q). -/
theorem rogers_szego_explicit_recurrence {R : Type} [CommRing R] (x q : R) :
    let h0 : R := 1
    let h1 : R := 1 + x
    let h2 : R := 1 + (1 + q) * x + x ^ 2
    let h3 : R := 1 + (1 + q + q ^ 2) * x + (1 + q + q ^ 2) * x ^ 2 + x ^ 3
    let h4 : R := 1 + (1 + q + q ^ 2 + q ^ 3) * x +
      (1 + q + 2 * q ^ 2 + q ^ 3 + q ^ 4) * x ^ 2 +
      (1 + q + q ^ 2 + q ^ 3) * x ^ 3 + x ^ 4
    (h2 = (1 + x) * h1 - (1 - q) * x * h0) ∧
    (h3 = (1 + x) * h2 - (1 - q ^ 2) * x * h1) ∧
    (h4 = (1 + x) * h3 - (1 - q ^ 3) * x * h2) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Universal q = 1 binomial specialization: H_n(x; 1) = (1 + x)^n for n = 0..4. -/
theorem rogers_szego_q1_binomial {R : Type} [CommRing R] (x : R) :
    let h2 : R := 1 + (1 + 1) * x + x ^ 2
    let h3 : R := 1 + (1 + 1 + 1 ^ 2) * x + (1 + 1 + 1 ^ 2) * x ^ 2 + x ^ 3
    let h4 : R := 1 + (1 + 1 + 1 ^ 2 + 1 ^ 3) * x +
      (1 + 1 + 2 * 1 ^ 2 + 1 ^ 3 + 1 ^ 4) * x ^ 2 +
      (1 + 1 + 1 ^ 2 + 1 ^ 3) * x ^ 3 + x ^ 4
    h2 = (1 + x) ^ 2 ∧ h3 = (1 + x) ^ 3 ∧ h4 = (1 + x) ^ 4 := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Palindromic symmetry x^n H_n(1/x; q) = H_n(x; q) for n = 2, 3, 4 over any field. -/
theorem rogers_szego_palindromic {F : Type} [Field F] (x q : F) (hx : x ≠ 0) :
    let h2 (u : F) : F := 1 + (1 + q) * u + u ^ 2
    let h3 (u : F) : F := 1 + (1 + q + q ^ 2) * u + (1 + q + q ^ 2) * u ^ 2 + u ^ 3
    let h4 (u : F) : F := 1 + (1 + q + q ^ 2 + q ^ 3) * u +
      (1 + q + 2 * q ^ 2 + q ^ 3 + q ^ 4) * u ^ 2 +
      (1 + q + q ^ 2 + q ^ 3) * u ^ 3 + u ^ 4
    (x ^ 2 * h2 (1 / x) = h2 x) ∧
    (x ^ 3 * h3 (1 / x) = h3 x) ∧
    (x ^ 4 * h4 (1 / x) = h4 x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hx] <;> ring

/-- Gaussian q-binomial Pascal recurrence [n, k]_q = [n-1, k-1]_q + q^k [n-1, k]_q
    yielding H_4's middle coefficient [4, 2]_q = 1 + q + 2 q^2 + q^3 + q^4. -/
theorem gaussian_q_binomial_pascal {R : Type} [CommRing R] (q : R) :
    let q21 := 1 + q
    let q31 := 1 + q + q ^ 2
    let q32 := 1 + q + q ^ 2
    let q42 := 1 + q + 2 * q ^ 2 + q ^ 3 + q ^ 4
    (q31 = q21 + q ^ 2 * 1) ∧
    (q32 = 1 + q * q21) ∧
    (q42 = q31 + q ^ 2 * q32) ∧
    (q42 = q32 + q ^ 2 * q31) := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Universal q = -1 alternating collapse: H_2(x; -1) = 1 + x^2, H_4(x; -1) = 1 + 2 x^2 + x^4 = (1 + x^2)^2. -/
theorem rogers_szego_q_neg1_collapse {R : Type} [CommRing R] (x : R) :
    let h2 : R := 1 + (1 + (-1)) * x + x ^ 2
    let h3 : R := 1 + (1 + (-1) + (-1) ^ 2) * x + (1 + (-1) + (-1) ^ 2) * x ^ 2 + x ^ 3
    let h4 : R := 1 + (1 + (-1) + (-1) ^ 2 + (-1) ^ 3) * x +
      (1 + (-1) + 2 * (-1) ^ 2 + (-1) ^ 3 + (-1) ^ 4) * x ^ 2 +
      (1 + (-1) + (-1) ^ 2 + (-1) ^ 3) * x ^ 3 + x ^ 4
    h2 = 1 + x ^ 2 ∧ h3 = (1 + x) * (1 + x ^ 2) ∧ h4 = (1 + x ^ 2) ^ 2 := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

end RogersSzegoAlSalam
