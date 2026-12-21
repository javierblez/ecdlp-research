import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B28F_1

private lemma dvd_sub_pow {R : Type*} [CommRing R] (r a b : R) (h : r ∣ (a - b)) (j : ℕ) :
    r ∣ (a ^ j - b ^ j) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rcases h with ⟨q1, hq1⟩
    rcases ih with ⟨q2, hq2⟩
    refine ⟨q1 * a ^ k + b * q2, ?_⟩
    calc a ^ (k + 1) - b ^ (k + 1)
        = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by rw [pow_succ, pow_succ]; ring
      _ = (r * q1) * a ^ k + b * (r * q2) := by rw [hq1, hq2]
      _ = r * (q1 * a ^ k + b * q2) := by ring

/-- Universal `BLS-(6*m)` Optimal-Ate Loop Congruence & Full `6*m`-Embedding Divisibility Theorem
    (`∀ m, j : ℕ`) over ANY `CommRing R`. -/
theorem universal_bls6m_optimal_ate_loop {R : Type*} [CommRing R] (u : R) (m j : ℕ) :
    let r := u ^ (2 * m) - u ^ m + 1
    let p3 := (u - 1) ^ 2 * r + 3 * u
    (r ∣ (p3 ^ j - (3 * u) ^ j)) ∧
    (u ^ (3 * m) + 1 = (u ^ m + 1) * r) ∧
    (u ^ (6 * m) - 1 = (u ^ (3 * m) - 1) * (u ^ m + 1) * r) ∧
    (r ∣ (p3 ^ (3 * m) + 3 ^ (3 * m))) ∧
    (r ∣ (p3 ^ (6 * m) - 3 ^ (6 * m))) := by
  dsimp only
  set r := u ^ (2 * m) - u ^ m + 1
  set p3 := (u - 1) ^ 2 * r + 3 * u
  have h1 : r ∣ (p3 - 3 * u) := ⟨(u - 1) ^ 2, by dsimp only [p3]; ring⟩
  have hj : ∀ k : ℕ, r ∣ (p3 ^ k - (3 * u) ^ k) := dvd_sub_pow r p3 (3 * u) h1
  have h2m : u ^ (2 * m) = (u ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have h3m : u ^ (3 * m) = (u ^ m) ^ 3 := by rw [mul_comm, pow_mul]
  have h6m : u ^ (6 * m) = (u ^ (3 * m)) ^ 2 := by
    have : 6 * m = 3 * m * 2 := by omega
    rw [this, pow_mul]
  have hu3 : u ^ (3 * m) + 1 = (u ^ m + 1) * r := by
    dsimp only [r]; rw [h3m, h2m]; ring
  have hu6 : u ^ (6 * m) - 1 = (u ^ (3 * m) - 1) * (u ^ m + 1) * r := by
    calc u ^ (6 * m) - 1 = (u ^ (3 * m)) ^ 2 - 1 := by rw [h6m]
      _ = (u ^ (3 * m) - 1) * (u ^ (3 * m) + 1) := by ring
      _ = (u ^ (3 * m) - 1) * ((u ^ m + 1) * r) := by rw [hu3]
      _ = (u ^ (3 * m) - 1) * (u ^ m + 1) * r := by ring
  refine ⟨hj j, hu3, hu6, ?_, ?_⟩
  · rcases hj (3 * m) with ⟨q, hq⟩
    refine ⟨q + 3 ^ (3 * m) * (u ^ m + 1), ?_⟩
    calc p3 ^ (3 * m) + 3 ^ (3 * m)
        = (p3 ^ (3 * m) - (3 * u) ^ (3 * m)) + 3 ^ (3 * m) * (u ^ (3 * m) + 1) := by
            rw [mul_pow]; ring
      _ = r * q + 3 ^ (3 * m) * ((u ^ m + 1) * r) := by rw [hq, hu3]
      _ = r * (q + 3 ^ (3 * m) * (u ^ m + 1)) := by ring
  · rcases hj (6 * m) with ⟨q, hq⟩
    refine ⟨q + 3 ^ (6 * m) * (u ^ (3 * m) - 1) * (u ^ m + 1), ?_⟩
    calc p3 ^ (6 * m) - 3 ^ (6 * m)
        = (p3 ^ (6 * m) - (3 * u) ^ (6 * m)) + 3 ^ (6 * m) * (u ^ (6 * m) - 1) := by
            rw [mul_pow]; ring
      _ = r * q + 3 ^ (6 * m) * ((u ^ (3 * m) - 1) * (u ^ m + 1) * r) := by rw [hq, hu6]
      _ = r * (q + 3 ^ (6 * m) * (u ^ (3 * m) - 1) * (u ^ m + 1)) := by ring

end B28F_1
