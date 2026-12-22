import Mathlib.Tactic

/-- Projective round trip for the Fermat cubic `U^3 + V^3 = d W^3` and the
`j = 0` curve `Y^2 = X^3 - 432 d^2`.

The forward map uses the cleared coordinates `12 d W` and `36 d (U - V)`,
with denominator `U + V`. The inverse map is `U = 36 d + Y`, `V = 36 d - Y`,
`W = 6 X`. Composing them multiplies each coordinate by `72 d`. -/
theorem fermat_weierstrass_roundtrip {R : Type*} [CommRing R] (U V W d X Y : R) :
    36 * d * (U + V) + 36 * d * (U - V) = 72 * d * U ∧
      36 * d * (U + V) - 36 * d * (U - V) = 72 * d * V ∧
        6 * (12 * d * W) = 72 * d * W ∧
          (36 * d + Y) + (36 * d - Y) = 72 * d ∧
            12 * d * (6 * X) = 72 * d * X ∧
              36 * d * ((36 * d + Y) - (36 * d - Y)) = 72 * d * Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
