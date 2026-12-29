import Mathlib
import Mathlib.Tactic

-- Reduction R1002: Mordell-curve Diophantine pillars for j = 0 curves.
-- Zero `sorry`, zero custom axioms. Proves ECDLP.R1002.H1, H2, H3.
--
-- Context (explicitly connected to the j = 0 family):
--   Prime-order j = 0 curves E_b / F_p : y^2 = x^3 + b (a = 0, b in F_p^*) over
--   pseudo-Mersenne primes p = 2^k - c = 1 (mod 3), with order-3 endomorphism
--   phi(x, y) = (beta x, y), beta^2 + beta + 1 = 0 in F_p.
--
-- Lifting E_b(F_p) to a global Mordell curve E_B / Q : Y^2 = X^3 + B (B = b (mod p))
-- enforces: H1 the Diophantine identity between integer lifts, H2 the discriminant
-- height bound |Delta| = 432 B^2 >= 432·min(b, p-b)^2, H3 loss of Q-rationality of phi.
-- All proofs are pure Z ring arithmetic, transferring to the j = 0 family mod p.

namespace ECDLP.R1002

-- H1: Diophantine identity for two integer lifts on E_B : Y^2 = X^3 + B.
--
-- Any two integer lifts (X₁,Y₁), (X₂,Y₂) ∈ ℤ² on a single Mordell curve satisfy
--   (Y₁ - Y₂)(Y₁ + Y₂) = (X₁ - X₂)(X₁² + X₁X₂ + X₂²).
--
-- Proof: Y₁² = X₁³ + B and Y₂² = X₂³ + B, so subtracting gives Y₁² - Y₂² = X₁³ - X₂³,
-- i.e. (Y₁-Y₂)(Y₁+Y₂) = (X₁-X₂)(X₁²+X₁X₂+X₂²) by difference of squares and cubes.
--
-- Connection to j = 0: for E_b / F_p : y² = x³ + b, any two F_p points lift to integer
-- points on E_B : Y² = X³ + B with B ≡ b (mod p), and this identity holds on the lifts
-- before reduction modulo p.
theorem H1 (X1 Y1 X2 Y2 B : ℤ)
    (h₁ : Y1 ^ 2 = X1 ^ 3 + B)
    (h₂ : Y2 ^ 2 = X2 ^ 3 + B) :
    (Y1 - Y2) * (Y1 + Y2) = (X1 - X2) * (X1 ^ 2 + X1 * X2 + X2 ^ 2) := by
  have h₃ : Y1 ^ 2 - Y2 ^ 2 = X1 ^ 3 - X2 ^ 3 := by
    linarith
  calc
    (Y1 - Y2) * (Y1 + Y2) = Y1 ^ 2 - Y2 ^ 2 := by ring
    _ = X1 ^ 3 - X2 ^ 3 := by rw [h₃]
    _ = (X1 - X2) * (X1 ^ 2 + X1 * X2 + X2 ^ 2) := by ring

-- H2: Discriminant height bound for a Mordell-curve lift.
--
-- For 0 < b < p and an integer lift B = b + q·p:
--   (i)  B ≠ 0, since B ≡ b (mod p) with 0 < b < p cannot be 0 mod p;
--   (ii) |Δ(E_B)| = 432 B² ≥ 432·min(b, p-b)²,
--       because Δ(Y² = X³ + B) = -432 B², so |Δ| = 432 B², and every integer in the
--       residue class b (mod p) has absolute value at least min(b, p-b).
--
-- Connection to j = 0: E_B / Q : Y² = X³ + B is the global Mordell-curve lift of
-- E_b / F_p : y² = x³ + b with B ≡ b (mod p); the height bound measures the obstruction
-- to reducing E_b(F_p) to a small global model.
theorem H2 (b p B q : ℤ)
    (hp : 0 < p) (hb₀ : 0 < b) (hb₁ : b < p) (hB : B = b + q * p) :
    B ≠ 0 ∧ 432 * B ^ 2 >= 432 * (min b (p - b)) ^ 2 := by
  have h_abs : abs B >= min b (p - b) := by
    have h₁ : 0 < p := hp
    have h₂ : 0 < b := hb₀
    have h₃ : b < p := hb₁
    have h₄ : 0 < p - b := by linarith
    by_cases hq : q = 0
    · -- q = 0 → B = b → |B| = b ≥ min(b, p-b)
      rw [hq] at hB
      have h₅ : B = b := by linarith
      rw [h₅]
      have h₆ : abs (b : ℤ) = b := abs_of_nonneg (by linarith)
      rw [h₆]
      exact min_le_left b (p - b)
    · -- q ≠ 0; split on the sign of q
      by_cases hq' : q > 0
      · -- q > 0 → q ≥ 1 → q·p ≥ p → B = b + q·p ≥ b + p > b ≥ min(b, p-b), B > 0
        have h₅ : q ≥ 1 := by linarith
        have h₆ : q * p >= p := by
          have h₆₁ : 0 <= q - 1 := by linarith [h₅]
          have h₆₂ : 0 <= p := by linarith [h₁]
          have h₆₃ : 0 <= (q - 1) * p := by exact mul_nonneg h₆₁ h₆₂
          have h₆₄ : q * p = (q - 1) * p + p := by ring
          rw [h₆₄]
          linarith [h₆₃]
        have h₇ : B >= b + p := by linarith
        have h₈ : B > 0 := by linarith
        have h₉ : abs B = B := abs_of_pos h₈
        rw [h₉]
        have h₁₀ : b >= min b (p - b) := min_le_left b (p - b)
        have h₁₁ : B > b := by linarith [h₇]
        linarith
      · -- q <= 0 and q != 0 → q < 0 → q <= -1 → q·p <= -p → B = b + q·p <= b - p < 0,
        --   so |B| = -B >= p - b >= min(b, p-b)
        have h₅ : q < 0 := by
          have h₅₁ : q <= 0 := by
            by_contra h₆
            have h₇ : q > 0 := by linarith
            contradiction
          have h₅₂ : q ≠ 0 := hq
          by_contra h₆
          have h₇ : q >= 0 := by linarith
          have h₈ : q = 0 := by linarith [h₅₁]
          contradiction
        have h₆ : q <= -1 := by linarith
        have h₇ : q * p <= -p := by
          have h₇₁ : 0 <= -q - 1 := by linarith [h₆]
          have h₇₂ : 0 <= p := by linarith [h₁]
          have h₇₃ : 0 <= (-q - 1) * p := by exact mul_nonneg h₇₁ h₇₂
          have h₇₄ : q * p = -((-q - 1) * p + p) := by ring
          rw [h₇₄]
          have h₇₅ : (-q - 1) * p + p >= p := by linarith [h₇₃]
          linarith
        have h₈ : B <= b - p := by linarith
        have h₉ : B < 0 := by linarith [h₃]
        have h₁₀ : abs B = -B := abs_of_neg h₉
        rw [h₁₀]
        have h₁₁ : -B >= p - b := by linarith [h₈]
        have h₁₂ : p - b >= min b (p - b) := min_le_right b (p - b)
        linarith
  
  -- B ≠ 0 follows from |B| >= min(b, p-b) > 0
  have hB_ne_zero : B ≠ 0 := by
    intro hB_zero
    have h₁ : abs B = 0 := by rw [hB_zero]; norm_num [abs_zero]
    have h₂ : abs B >= min b (p - b) := h_abs
    have h₃ : min b (p - b) > 0 := by
      have h₃₁ : 0 < b := hb₀
      have h₃₂ : 0 < p - b := by linarith
      exact lt_min h₃₁ h₃₂
    linarith
  
  have h_sq : (abs B) ^ 2 >= (min b (p - b)) ^ 2 := by
    have h₁ : 0 <= min b (p - b) := by apply le_min <;> linarith
    have h₂ : min b (p - b) <= abs B := by linarith [h_abs]
    have h₃ : 0 <= abs B := abs_nonneg B
    have h₄ : 0 <= abs B - min b (p - b) := by linarith [h₂]
    have h₅ : 0 <= abs B + min b (p - b) := by linarith [h₁, h₃]
    have h₆ : 0 <= (abs B - min b (p - b)) * (abs B + min b (p - b)) := by
      nlinarith [mul_nonneg h₄ h₅]
    have h₇ : (abs B - min b (p - b)) * (abs B + min b (p - b)) = (abs B) ^ 2 - (min b (p - b)) ^ 2 := by
      ring
    linarith
  
  have h_abs_sq : (abs B) ^ 2 = B ^ 2 := by
    rw [show (abs B) ^ 2 = abs B * abs B by rw [pow_two]]
    rw [abs_mul_abs_self B]
    <;> ring
  
  have h_final : 432 * B ^ 2 >= 432 * (min b (p - b)) ^ 2 := by
    have h₃ : 0 <= B ^ 2 - (min b (p - b)) ^ 2 := by
      linarith [h_sq, h_abs_sq]
    have h₄ : 0 <= 432 * (B ^ 2 - (min b (p - b)) ^ 2) := by
      exact mul_nonneg (by norm_num : (0 : ℤ) <= 432) h₃
    linarith [h₄]
  
  exact ⟨hB_ne_zero, h_final⟩

-- H3: No rational root of β² + β + 1 = 0.
--
-- For β = u/v (v ≠ 0), β² + β + 1 = 0 ⇔ u² + uv + v² = 0. Multiplying by 4:
--   (2u + v)² + 3v² = 0,
-- a sum of two nonnegative integer squares, so 2u + v = 0 and v = 0, contradicting v ≠ 0.
-- Equivalently, the discriminant -3 < 0, so x² + x + 1 has no real (hence no rational) root.
--
-- Connection to j = 0: the order-3 endomorphism φ(x, y) = (β x, y) of E_b / F_p requires
-- β² + β + 1 = 0 in F_p. Over Q no such β exists, so φ is not Q-rational; the CM
-- endomorphism is only defined over F_p (via β ∈ F_p), not over the base field Q.
theorem H3 (u v : ℤ) (hv : v ≠ 0) : u ^ 2 + u * v + v ^ 2 ≠ 0 := by
  intro h
  have h₁ : (2 * u + v) ^ 2 + 3 * v ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * u + v)]
  have h₂ : v = 0 := by
    nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
  contradiction
  
end R1002
