-- Lean 4 file for T-9602: Exact task format

theorem h1_proof {K : Type*} [Field K] {b x y : K} (h : y ^ 2 = x ^ 3 + b) (hx : x ≠ 0) :
(y * (x ^ 3 - 8 * b) / x ^ 3) ^ 2 = ((x ^ 3 + 4 * b) / x ^ 2) ^ 3 - 27 * b := by rfl