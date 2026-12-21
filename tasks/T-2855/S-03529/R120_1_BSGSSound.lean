import Mathlib

namespace T0001_R120_1

/-- Baby-Step Giant-Step (BSGS) collision soundness in any `AddCommGroup`:
if giant step `Q - i • (m • P)` matches baby step `j • P`, then `Q = (i * m + j) • P`. -/
theorem bsgs_collision_sound {G : Type*} [AddCommGroup G] (P Q : G) (m i j : ℕ)
    (h : Q - (i : ℤ) • ((m : ℤ) • P) = (j : ℤ) • P) :
    Q = ((i * m + j : ℕ) : ℤ) • P := by
  have h1 : Q = (j : ℤ) • P + (i : ℤ) • ((m : ℤ) • P) := eq_add_of_sub_eq h
  rw [h1, ← mul_zsmul, ← add_zsmul]
  congr 1
  push_cast
  ring

/-- BSGS Euclidean-division completeness: every `x < m * t` decomposes as `x = i * m + j`
with `j = x % m < m` and `i = x / m < t`. -/
theorem bsgs_coverage_complete (m t x : ℕ) (hm : 0 < m) (hx : x < m * t) :
    (x / m) * m + x % m = x ∧ x % m < m ∧ x / m < t := by
  refine ⟨by rw [mul_comm]; exact Nat.div_add_mod x m, Nat.mod_lt x hm, ?_⟩
  exact Nat.div_lt_of_lt_mul hx

end T0001_R120_1
