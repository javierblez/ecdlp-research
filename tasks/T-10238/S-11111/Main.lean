import Mathlib

namespace T10238

variable {X Y b p : Int}

/-- Lift quantity B = Y^2 - X^3 for integer representatives X, Y of a point on
y^2 = x^3 + b. -/
def B (X Y : Int) : Int := Y^2 - X^3

/-- General short Weierstrass discriminant Delta(a, b) = -16 * (4*a^3 + 27*b^2). -/
def Delta (a b : Int) : Int := -16 * (4 * a^3 + 27 * b^2)

/-- A point (X, Y) on y^2 = x^3 + b over F_p gives Y^2 = X^3 + b modulo p,
so the lift quantity B = Y^2 - X^3 satisfies B = b (mod p). -/
theorem lift_congr (X Y b p : Int) (h : p ∣ (Y^2 - X^3 - b)) :
    (B X Y) ≡ b [ZMOD p] := by
  have h2 : p ∣ b - (Y^2 - X^3) := by
    rcases h with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hneg : b - (Y^2 - X^3) = -(Y^2 - X^3 - b) := by ring
    rw [hneg, hk]
    ring
  exact (Int.modEq_iff_dvd.mpr h2)

/-- For the model y^2 = x^3 + B (a = 0), Delta = -432 * B^2. -/
theorem delta_short (B : Int) : Delta 0 B = -432 * B^2 := by
  unfold Delta
  ring

end T10238
