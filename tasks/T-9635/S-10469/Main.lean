import Mathlib.Tactic

/-- Twisted Edwards curve equation `a * x^2 + y^2 = 1 + d * x^2 * y^2` over a field. -/
def OnTwEd {K : Type*} [Field K] (a d x y : K) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- x-coordinate of the unified twisted Edwards addition law. -/
def edAddX {K : Type*} [Field K] (d x1 y1 x2 y2 : K) : K :=
  (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2)

/-- y-coordinate of the unified twisted Edwards addition law. -/
def edAddY {K : Type*} [Field K] (a d x1 y1 x2 y2 : K) : K :=
  (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2)

/-- Addition soundness: the sum of two on-curve points is on the curve,
provided both denominators in the unified formula are nonzero. This holds
over any field, with no nonsingularity, square, or characteristic hypothesis.
The proof clears denominators and uses a polynomial identity in the two
curve equations; the identity is proved separately in characteristic 2
(where the symmetric identity would need a factor 1/2) and otherwise. -/
theorem edAdd_sound {K : Type*} [Field K] (a d x1 y1 x2 y2 : K)
    (h1 : OnTwEd a d x1 y1) (h2 : OnTwEd a d x2 y2)
    (hp : 1 + d * x1 * x2 * y1 * y2 ≠ 0)
    (hm : 1 - d * x1 * x2 * y1 * y2 ≠ 0) :
    OnTwEd a d (edAddX d x1 y1 x2 y2) (edAddY a d x1 y1 x2 y2) := by
  unfold OnTwEd at h1 h2
  unfold OnTwEd edAddX edAddY
  have key : a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2
      + (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2
      - (1 - (d * x1 * x2 * y1 * y2) ^ 2) ^ 2
      - d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 = 0 := by
    by_cases hchar : (2 : K) = 0
    · linear_combination (y2^4 + d*y1^2*x2^2*y2^4 + d^2*x2^4*y2^4 + d^2*y1^2*x2^4*y2^4 + d^3*x1^2*y1^2*x2^4*y2^4 + a*x2^2 + a*x2^2*y2^2 + a*d*x2^4*y2^2 + a*d*y1^2*x2^4*y2^2 + a*d*x1^2*x2^2*y2^2) * h1 + (1 + y2^2 + y1^2*y2^2 + d*x2^2*y2^2 + d*y1^4*x2^2*y2^2 + a*x1^2*y2^2 + a*d*x1^2*x2^2*y2^2 + a*d*x1^2*y1^2*x2^2 + a*d*x1^2*y1^2*x2^2*y2^2 + a*d^2*x1^4*y1^2*x2^2*y2^2) * h2 + (y1^2*y2^2 - y1^2*y2^4 + d*x2^2*y2^2 + d*y1^2*x2^2*y2^4 - d*y1^4*x2^2*y2^4 + d^2*x2^4*y2^4 + d^2*x1^2*y1^2*x2^2*y2^2 + d^2*x1^2*y1^4*x2^2*y2^4 + d^3*x1^2*y1^2*x2^4*y2^4 - a*y1^2*x2^2*y2^2 + a*x1^2*y2^2 - a*x1^2*y2^4 - a*d*y1^4*x2^4*y2^2 + a*d*x1^2*x2^2*y2^2 + a*d*x1^2*y1^2*x2^2 - 2*a*d*x1^2*y1^2*x2^2*y2^2 - a*d*x1^2*y1^2*x2^2*y2^4 + a*d^2*x1^2*y1^2*x2^4*y2^2 + a*d^2*x1^2*y1^4*x2^4*y2^2 + a*d^2*x1^4*y1^2*x2^2*y2^2 - a^2*x1^2*x2^2*y2^2 - a^2*d*x1^2*x2^4*y2^2 - a^2*d*x1^2*y1^2*x2^4 - a^2*d*x1^2*y1^2*x2^4*y2^2 - a^2*d*x1^4*x2^2*y2^2) * hchar
    · have key2 : 2 * (a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2
          + (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2
          - (1 - (d * x1 * x2 * y1 * y2) ^ 2) ^ 2
          - d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2) = 0 := by
        linear_combination (1 + y2^2 - d*x2^2*y2^2 + 2*d*y1^2*x2^2 - 4*d*y1^2*x2^2*y2^2 - 2*d*x1^2*y2^2 + 2*d*x1^2*y2^4 + 2*d^2*y1^2*x2^4*y2^2 - 2*d^2*x1^2*x2^2*y2^4 - d^2*x1^2*y1^2*x2^2*y2^2 + d^2*x1^2*y1^2*x2^2*y2^4 + d^3*x1^2*y1^2*x2^4*y2^4 + a*x2^2 - 2*a*d*y1^2*x2^4 + a*d^2*x1^2*y1^2*x2^4*y2^2) * h1 + (1 + y1^2 - d*x1^2*y1^2 + 2*d*x1^2*y2^2 - 4*d*x1^2*y1^2*y2^2 - 2*d*y1^2*x2^2 + 2*d*y1^4*x2^2 + 2*d^2*x1^4*y1^2*y2^2 - 2*d^2*x1^2*y1^4*x2^2 - d^2*x1^2*y1^2*x2^2*y2^2 + d^2*x1^2*y1^4*x2^2*y2^2 + d^3*x1^4*y1^4*x2^2*y2^2 + a*x1^2 - 2*a*d*x1^4*y2^2 + a*d^2*x1^4*y1^2*x2^2*y2^2) * h2
      exact (mul_eq_zero.mp key2).resolve_left hchar
  have hp2 : (1 + d * x1 * x2 * y1 * y2) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have hm2 : (1 - d * x1 * x2 * y1 * y2) ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hden : (1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 ≠ 0 :=
    mul_ne_zero hp2 hm2
  simp only [div_pow]
  rw [← mul_div_assoc, div_add_div _ _ hp2 hm2]
  rw [show d * ((x1 * y2 + y1 * x2) ^ 2 / (1 + d * x1 * x2 * y1 * y2) ^ 2)
        * ((y1 * y2 - a * x1 * x2) ^ 2 / (1 - d * x1 * x2 * y1 * y2) ^ 2)
      = (d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2)
        / ((1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2) by
    rw [mul_div_assoc' d ((x1 * y2 + y1 * x2) ^ 2) ((1 + d * x1 * x2 * y1 * y2) ^ 2), div_mul_div_comm]]
  rw [one_add_div hden, div_eq_div_iff hden hden]
  linear_combination ((1 + d * x1 * x2 * y1 * y2) ^ 2
    * (1 - d * x1 * x2 * y1 * y2) ^ 2) * key

theorem edAddX_comm {K : Type*} [Field K] (d x1 y1 x2 y2 : K) :
    edAddX d x1 y1 x2 y2 = edAddX d x2 y2 x1 y1 := by
  unfold edAddX
  congr 1 <;> ring

theorem edAddY_comm {K : Type*} [Field K] (a d x1 y1 x2 y2 : K) :
    edAddY a d x1 y1 x2 y2 = edAddY a d x2 y2 x1 y1 := by
  unfold edAddY
  congr 1 <;> ring

theorem onTwEd_zero_one {K : Type*} [Field K] (a d : K) :
    OnTwEd a d 0 1 := by
  simp [OnTwEd]

theorem edAddX_neutral {K : Type*} [Field K] (d x y : K) :
    edAddX d x y 0 1 = x := by
  simp [edAddX]

theorem edAddY_neutral {K : Type*} [Field K] (a d x y : K) :
    edAddY a d x y 0 1 = y := by
  simp [edAddY]

theorem onTwEd_neg {K : Type*} [Field K] (a d x y : K)
    (h : OnTwEd a d x y) : OnTwEd a d (-x) y := by
  simpa [OnTwEd] using h

theorem edAddX_inverse {K : Type*} [Field K] (d x y : K) :
    edAddX d x y (-x) y = 0 := by
  unfold edAddX
  rw [show x * y + y * (-x) = 0 by ring]
  simp

theorem edAddY_inverse {K : Type*} [Field K] (a d x y : K)
    (h : OnTwEd a d x y) (hden : 1 + d * x ^ 2 * y ^ 2 ≠ 0) :
    edAddY a d x y (-x) y = 1 := by
  unfold OnTwEd at h
  unfold edAddY
  rw [div_eq_one_iff_eq (by
    have : (1 : K) - d * x * (-x) * y * y = 1 + d * x ^ 2 * y ^ 2 := by ring
    rw [this]
    exact hden)]
  linear_combination h
