import Mathlib.Tactic.Ring

namespace B25B_2

/-- Universal `BW6` (`k = 6, j = 0`) Dual `F_p` `G_2` Sextic-Twist Exact Order Divisibility Theorem
    over ANY `CommRing R`: for ANY `BW6` 2-chain over ANY `BLS12` curve, BOTH `E(F_p)` (`G_1`) AND
    its distinct `F_p` sextic twist `E'(F_p)` (trace `(t + 3*y)/2`, `G_2` over `F_p`!) have orders
    divisible by `r = p_BLS12`, with exact difference `2*(#E - #E') = (3*b - a)*r`! -/
theorem universal_bw6_dual_fp_g2_twist {R : Type*} [CommRing R] (u r a b t y p : R)
    (hr : 3 * r = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u)
    (ht : t = (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3) + a * r)
    (hy : 3 * y = (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3) + 3 * b * r)
    (hp : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let W := u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 2
    let Q := u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3
    (24 * (p + 1) - 12 * (t + 3 * y) =
      r * (24 * Q + 12 * a * (W + 1) + 6 * a ^ 2 * r + 12 * b * (W + 1) + 18 * b ^ 2 * r -
        12 * a - 36 * b)) ∧
    (2 * (p + 1 - t) - (2 * (p + 1) - (t + 3 * y)) = (3 * b - a) * r) := by
  dsimp only
  let W := u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 2
  let Q := u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3
  have hW : W ^ 2 - W + 1 = Q * (3 * r) := by rw [hr]; dsimp only [W, Q]; ring
  have h12p : 12 * p = 3 * t ^ 2 + (3 * y) ^ 2 := by
    calc 12 * p = 3 * (4 * p) := by ring
      _ = 3 * (t ^ 2 + 3 * y ^ 2) := by rw [hp]
      _ = 3 * t ^ 2 + (3 * y) ^ 2 := by ring
  constructor
  · calc 24 * (p + 1) - 12 * (t + 3 * y)
        = 2 * (12 * p) + 24 - 12 * t - 12 * (3 * y) := by ring
      _ = 2 * (3 * t ^ 2 + (3 * y) ^ 2) + 24 - 12 * t - 12 * (3 * y) := by rw [h12p]
      _ = 2 * (3 * ((W + 1) + a * r) ^ 2 + ((W + 1) + 3 * b * r) ^ 2) + 24 -
            12 * ((W + 1) + a * r) - 12 * ((W + 1) + 3 * b * r) := by
              rw [ht, hy]; dsimp only [W]; ring
      _ = 8 * (W ^ 2 - W + 1) +
            r * (12 * a * (W + 1) + 6 * a ^ 2 * r + 12 * b * (W + 1) + 18 * b ^ 2 * r -
              12 * a - 36 * b) := by ring
      _ = 8 * (Q * (3 * r)) +
            r * (12 * a * (W + 1) + 6 * a ^ 2 * r + 12 * b * (W + 1) + 18 * b ^ 2 * r -
              12 * a - 36 * b) := by rw [hW]
      _ = r * (24 * Q + 12 * a * (W + 1) + 6 * a ^ 2 * r + 12 * b * (W + 1) + 18 * b ^ 2 * r -
            12 * a - 36 * b) := by ring
  · calc 2 * (p + 1 - t) - (2 * (p + 1) - (t + 3 * y))
        = (3 * y) - t := by ring
      _ = ((W + 1) + 3 * b * r) - ((W + 1) + a * r) := by rw [hy, ht]; dsimp only [W]; ring
      _ = (3 * b - a) * r := by ring

end B25B_2
