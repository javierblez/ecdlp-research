import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B27F_2

private lemma pow_taylor_mod_sq {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    ∃ q : R, u ^ m = 1 + (m : R) * (u - 1) + (u - 1) ^ 2 * q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨u * q + (k : R), ?_⟩
    rw [pow_succ', hq, Nat.cast_succ]
    ring

/-- Universal `BLS-(6*m)` & `BN` Cofactor-Subgroup Bezout Coprimality Theorem:
    1. Over ANY `CommRing R` and EVERY `m : ℕ`: explicit Bezout identity proving `(u - 1)^2` and
       `r_{BLS-(6*m)}(u) = u^(2*m) - u^m + 1` generate the unit ideal `(1)`.
    2. Over `ℤ`: for EVERY `u : ℤ`, `r_BN(u) % 12 = 1` and `r_BN(u) - 6*u*(6*u^3 + 6*u^2 + 3*u + 1) = 1`,
       proving `gcd(r_BN, 2*p_BN - r_BN) = 1` universally! -/
theorem universal_cofactor_bezout_coprimality {R : Type*} [CommRing R] (u : R) (m : ℕ) (uz : ℤ) :
    let rBN := 36 * uz ^ 4 + 36 * uz ^ 3 + 18 * uz ^ 2 + 6 * uz + 1
    (∃ A : R, A * (u - 1) ^ 2 + (1 - (m : R) * (u - 1)) * (u ^ (2 * m) - u ^ m + 1) = 1) ∧
    (rBN - 6 * uz * (6 * uz ^ 3 + 6 * uz ^ 2 + 3 * uz + 1) = 1) ∧
    (rBN % 12 = 1) := by
  dsimp only
  refine ⟨?_, by ring, ?_⟩
  · rcases pow_taylor_mod_sq u m with ⟨q, hq⟩
    have h2m : u ^ (2 * m) = (u ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    set M : R := (m : R)
    refine ⟨M ^ 2 - (1 - M * (u - 1)) * (M ^ 2 + (1 + 2 * M * (u - 1)) * q + (u - 1) ^ 2 * q ^ 2), ?_⟩
    rw [h2m, hq]
    ring
  · have hpar : ∃ q : ℤ, uz = 2 * q ∨ uz = 2 * q + 1 := ⟨uz / 2, by omega⟩
    rcases hpar with ⟨q, rfl | rfl⟩
    · have hdec : 36 * (2 * q) ^ 4 + 36 * (2 * q) ^ 3 + 18 * (2 * q) ^ 2 + 6 * (2 * q) + 1 =
          12 * (48 * q ^ 4 + 24 * q ^ 3 + 6 * q ^ 2 + q) + 1 := by ring
      rw [hdec]; omega
    · have hdec : 36 * (2 * q + 1) ^ 4 + 36 * (2 * q + 1) ^ 3 + 18 * (2 * q + 1) ^ 2 + 6 * (2 * q + 1) + 1 =
          12 * (48 * q ^ 4 + 120 * q ^ 3 + 114 * q ^ 2 + 49 * q + 8) + 1 := by ring
      rw [hdec]; omega

end B27F_2
