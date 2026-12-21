import Mathlib.Tactic.Ring

namespace B24B_1

def rBLS3m {R : Type*} [CommRing R] (m : ℕ) (u : R) : R := u ^ (2 * m) + u ^ m + 1
def pBLS3m_3 {R : Type*} [CommRing R] (m : ℕ) (u : R) : R := (u - 1) ^ 2 * rBLS3m m u + 3 * u

private lemma dvd_pow_sub_pow {R : Type*} [CommRing R] (r a b : R) (k : ℕ) :
    r ∣ ((a * r + b) ^ k - b ^ k) := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ n ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨a * (a * r + b) ^ n + b * q, ?_⟩
      calc (a * r + b) ^ (n + 1) - b ^ (n + 1)
          = a * r * (a * r + b) ^ n + b * ((a * r + b) ^ n - b ^ n) := by ring
        _ = a * r * (a * r + b) ^ n + b * (r * q) := by rw [hq]
        _ = r * (a * (a * r + b) ^ n + b * q) := by ring

/-- Universal `BLS-(3*m)` Unified Odd-Embedding-Degree Theorem (`∀ m : ℕ`, covering `BLS3`, `BLS9`,
    `BLS27`, ...) over ANY `CommRing R`:
    1. Cornacchia: `4 * (3*p) = 3*(u + 1)^2 + ((u - 1)*(2*u^m + 1))^2`.
    2. Subgroup order: `3*p + 3 - 3*(u + 1) = (u - 1)^2 * r`.
    3. Embedding degree `3*m`: `r ∣ ((3*p)^(3*m) - 3^(3*m))`.
    4. Scalar cube root `u^m` and optimal GLV basis `v1 = (-u^m, 1), v2 = (1, 1 + u^m)`. -/
theorem universal_bls3m_unified_laws {R : Type*} [CommRing R] (m : ℕ) (u : R) :
    let r := rBLS3m m u
    let p3 := pBLS3m_3 m u
    (4 * p3 = 3 * (u + 1) ^ 2 + ((u - 1) * (2 * u ^ m + 1)) ^ 2) ∧
    (p3 + 3 - 3 * (u + 1) = (u - 1) ^ 2 * r) ∧
    (r ∣ (p3 ^ (3 * m) - 3 ^ (3 * m))) ∧
    ((u ^ m) ^ 2 + u ^ m + 1 = r) ∧
    ((-u ^ m) * (1 + u ^ m) - 1 * 1 = -r ∧ (-u ^ m) + u ^ m * 1 = 0 ∧ 1 + u ^ m * (1 + u ^ m) = r) := by
  dsimp only
  have h2m : u ^ (2 * m) = (u ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have h3m : u ^ (3 * m) = (u ^ m) ^ 3 := by rw [mul_comm, pow_mul]
  refine ⟨?_, by unfold pBLS3m_3 rBLS3m; ring, ?_, ?_, ⟨?_, by ring, ?_⟩⟩
  · unfold pBLS3m_3 rBLS3m; rw [h2m]; ring
  · rcases dvd_pow_sub_pow (rBLS3m m u) ((u - 1) ^ 2) (3 * u) (3 * m) with ⟨q, hq⟩
    have hpow : (3 * u) ^ (3 * m) - 3 ^ (3 * m) = 3 ^ (3 * m) * (u ^ m - 1) * rBLS3m m u := by
      unfold rBLS3m
      rw [mul_pow, h3m, h2m]; ring
    refine ⟨q + 3 ^ (3 * m) * (u ^ m - 1), ?_⟩
    calc pBLS3m_3 m u ^ (3 * m) - 3 ^ (3 * m)
        = (((u - 1) ^ 2 * rBLS3m m u + 3 * u) ^ (3 * m) - (3 * u) ^ (3 * m)) +
          ((3 * u) ^ (3 * m) - 3 ^ (3 * m)) := by unfold pBLS3m_3; ring
      _ = rBLS3m m u * q + 3 ^ (3 * m) * (u ^ m - 1) * rBLS3m m u := by rw [hq, hpow]
      _ = rBLS3m m u * (q + 3 ^ (3 * m) * (u ^ m - 1)) := by ring
  · unfold rBLS3m; rw [h2m]
  · unfold rBLS3m; rw [h2m]; ring
  · unfold rBLS3m; rw [h2m]; ring

end B24B_1
