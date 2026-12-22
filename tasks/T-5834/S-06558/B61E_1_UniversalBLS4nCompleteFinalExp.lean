import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B61E_1

def geomSum {R : Type*} [CommRing R] (a b : R) : ℕ → R
  | 0 => 0
  | k + 1 => geomSum a b k * a + b ^ k

private theorem geomSum_mul_sub {R : Type*} [CommRing R] (a b : R) :
    ∀ k : ℕ, (a - b) * geomSum a b k = a ^ k - b ^ k := by
  intro k
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
      unfold geomSum
      calc (a - b) * (geomSum a b k * a + b ^ k)
          = ((a - b) * geomSum a b k) * a + (a - b) * b ^ k := by ring
        _ = (a ^ k - b ^ k) * a + (a - b) * b ^ k := by rw [ih]
        _ = a ^ (k + 1) - b ^ (k + 1) := by rw [pow_succ, pow_succ]; ring

/-- Universal `BLS-(4*n)` (`k = 4*n, j = 1728, D = 1`, ALL `s : R` and ALL `n : ℕ`) Complete Division-Free
    Easy+Hard `(p^(4n) - 1) / r` Final-Exponentiation Factorization over ANY `CommRing R`. -/
theorem universal_bls4n_complete_final_exp {R : Type*} [CommRing R] (s : R) (n : ℕ) :
    let u := 2 * s + 1
    let R_BLS := u ^ (2 * n) + 1
    let p := (s + 1) ^ 2 + s ^ 2 * u ^ (2 * n)
    let Q := geomSum p u (2 * n)
    (p - u = s ^ 2 * R_BLS) ∧
    (p ^ (2 * n) - u ^ (2 * n) = R_BLS * (s ^ 2 * Q)) ∧
    (p ^ (2 * n) + 1 = R_BLS * (s ^ 2 * Q + 1)) ∧
    (p ^ (4 * n) - 1 = (p ^ (2 * n) - 1) * (p ^ (2 * n) + 1)) ∧
    (p ^ (4 * n) - 1 = R_BLS * ((p ^ (2 * n) - 1) * (s ^ 2 * Q + 1))) := by
  dsimp only
  set u := 2 * s + 1
  set R_BLS := u ^ (2 * n) + 1
  set p := (s + 1) ^ 2 + s ^ 2 * u ^ (2 * n)
  set Q := geomSum p u (2 * n)
  have hlin : p - u = s ^ 2 * R_BLS := by dsimp only [p, u, R_BLS]; ring
  have hpow : p ^ (2 * n) - u ^ (2 * n) = R_BLS * (s ^ 2 * Q) := by
    calc p ^ (2 * n) - u ^ (2 * n) = (p - u) * Q := (geomSum_mul_sub p u (2 * n)).symm
      _ = (s ^ 2 * R_BLS) * Q := by rw [hlin]
      _ = R_BLS * (s ^ 2 * Q) := by ring
  have hhard : p ^ (2 * n) + 1 = R_BLS * (s ^ 2 * Q + 1) := by
    calc p ^ (2 * n) + 1 = (p ^ (2 * n) - u ^ (2 * n)) + R_BLS := by dsimp only [R_BLS]; ring
      _ = R_BLS * (s ^ 2 * Q) + R_BLS := by rw [hpow]
      _ = R_BLS * (s ^ 2 * Q + 1) := by ring
  have heasy : p ^ (4 * n) - 1 = (p ^ (2 * n) - 1) * (p ^ (2 * n) + 1) := by
    have h4 : 4 * n = 2 * n + 2 * n := by omega
    rw [h4, pow_add]; ring
  refine ⟨hlin, hpow, hhard, heasy, ?_⟩
  rw [heasy, hhard]; ring

end B61E_1
