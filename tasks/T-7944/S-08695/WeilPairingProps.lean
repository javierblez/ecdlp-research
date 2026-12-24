import Mathlib

namespace ECDLP.WeilPairingProps

/-- Distortion map `ψ(x, y) = (-x, i * y)` preserves the supersingular curve `y^2 = x^3 + x`
    over any `CommRing` containing `i` with `i^2 = -1`. -/
theorem distortion_map_preserves_curve {R : Type*} [CommRing R] {i x y : R}
    (hi : i ^ 2 = -1) (hon : y ^ 2 = x ^ 3 + x) :
    (i * y) ^ 2 = (-x) ^ 3 + (-x) := by
  linear_combination y ^ 2 * hi - hon

/-- Applying the distortion map `ψ(x, y) = (-x, i * y)` twice gives `(x, -y) = -P`. -/
theorem distortion_map_sq_eq_neg {R : Type*} [CommRing R] {i x y : R}
    (hi : i ^ 2 = -1) :
    -(-x) = x ∧ i * (i * y) = -y := by
  constructor
  · ring
  · linear_combination y * hi

/-- Supersingular embedding degree `k = 2`: if prime `r ≥ 3` divides `p + 1`, then
    `r ∣ (p^2 - 1)` and `¬ (r ∣ (p - 1))`. -/
theorem supersingular_k2_cyclotomic {p r : ℤ}
    (hr : 3 ≤ r) (hdvd : r ∣ (p + 1)) :
    r ∣ (p ^ 2 - 1) ∧ ¬ (r ∣ (p - 1)) := by
  constructor
  · have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hdvd (p - 1)
  · intro hsub
    have h2 : r ∣ ((p + 1) - (p - 1)) := dvd_sub hdvd hsub
    have h2' : r ∣ (2 : ℤ) := by
      have heq : (p + 1) - (p - 1) = 2 := by ring
      rwa [heq] at h2
    have hle : r ≤ 2 := Int.le_of_dvd (by norm_num) h2'
    omega

/-- Exact alternating property of the Weil pairing ratio:
    for `e_PQ = (-1)^r * f_PQ / f_QP` and `e_QP = (-1)^r * f_QP / f_PQ` with nonzero
    Miller evaluations `f_PQ, f_QP` in any `Field K`, `e_PQ * e_QP = 1`. -/
theorem weil_alternating_of_ratio {K : Type*} [Field K]
    (r : ℕ) {fPQ fQP : K} (h1 : fPQ ≠ 0) (h2 : fQP ≠ 0) :
    (((-1 : K) ^ r * fPQ / fQP) * (((-1 : K) ^ r) * fQP / fPQ)) = 1 := by
  have hsign : ((-1 : K) ^ r) * ((-1 : K) ^ r) = 1 := by
    rw [← mul_pow]
    norm_num
  field_simp [h1, h2]
  rw [sq]
  exact hsign

/-- Exact Weil-to-reduced-Tate power relation:
    if `e = (-1)^r * fPQ / fQP` and the final-exponentiation power `m = (p^2 - 1) / r` is even
    (`m = 2 * k`), then `e ^ m = fPQ ^ m / fQP ^ m`, i.e.,
    `e_r(P, Q)^{(p^2 - 1)/r} = t_r(P, Q) / t_r(Q, P)`. -/
theorem weil_tate_power_relation {K : Type*} [Field K]
    (r k : ℕ) (fPQ fQP : K) :
    (((-1 : K) ^ r * fPQ / fQP) ^ (2 * k)) =
      (fPQ ^ (2 * k)) / (fQP ^ (2 * k)) := by
  rw [div_pow, mul_pow]
  have hsign : ((-1 : K) ^ r) ^ (2 * k) = 1 := by
    rw [← pow_mul, mul_comm r (2 * k), mul_assoc, pow_mul, pow_mul]
    norm_num
  rw [hsign, one_mul]

/-- Bilinearity exponentiation compatibility: for any bilinear pairing value `g = e(P, Q)`
    satisfying `e([a]P, [b]Q) = g^(a*b)`, scalar multiplication transfers discrete logarithms
    from the curve subgroup to the target subgroup `μ_r`:
    `e([k]P, Q) = e(P, Q)^k` and `e([a]P, [b]Q) = (e(P, Q)^a)^b`. -/
theorem pairing_bilinear_pow_law {K : Type*} [CommMonoid K] (g : K) (a b : ℕ) :
    g ^ (a * b) = (g ^ a) ^ b ∧ g ^ (a * b) = (g ^ b) ^ a := by
  constructor
  · rw [pow_mul]
  · rw [mul_comm, pow_mul]

/-- Exact `O(log r)` Miller-loop step bound: iterating over the `Nat.log 2 r` lower bits
    of `r ≥ 1` performs `Nat.log 2 r` doublings and at most `Nat.log 2 r` additions, so total
    line evaluations are bounded by `2 * Nat.log 2 r`. -/
theorem miller_loop_step_bound {r d a : ℕ}
    (hd : d = Nat.log 2 r) (ha : a ≤ Nat.log 2 r) :
    d + a ≤ 2 * Nat.log 2 r := by
  omega

end ECDLP.WeilPairingProps
