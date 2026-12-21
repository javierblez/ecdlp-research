import Mathlib.Tactic.Ring

namespace B11A_2

/-- Exact Montgomery-to-Twisted-Edwards birational equivalence (Curve25519 → Ed25519) in
    cleared-denominator form over ANY `CommRing R`: for `u = x/y`, `v = (x - 1)/(x + 1)`,
    `a = (A + 2)/B`, `d = (A - 2)/B`, the twisted Edwards equation
    `((A+2)/B)*(x/y)^2 + ((x-1)/(x+1))^2 = 1 + ((A-2)/B)*(x/y)^2*((x-1)/(x+1))^2`
    holds identically whenever `B*y^2 = x^3 + A*x^2 + x`. -/
theorem montgomery_to_twisted_edwards {R : Type*} [CommRing R] (A B x y : R)
    (h : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    (A + 2) * x ^ 2 * (x + 1) ^ 2 + B * y ^ 2 * (x - 1) ^ 2 =
      B * y ^ 2 * (x + 1) ^ 2 + (A - 2) * x ^ 2 * (x - 1) ^ 2 := by
  calc
    (A + 2) * x ^ 2 * (x + 1) ^ 2 + B * y ^ 2 * (x - 1) ^ 2
        = B * y ^ 2 * (x + 1) ^ 2 + (A - 2) * x ^ 2 * (x - 1) ^ 2 +
          4 * x * ((x ^ 3 + A * x ^ 2 + x) - B * y ^ 2) := by ring
    _ = B * y ^ 2 * (x + 1) ^ 2 + (A - 2) * x ^ 2 * (x - 1) ^ 2 +
          4 * x * ((x ^ 3 + A * x ^ 2 + x) - (x ^ 3 + A * x ^ 2 + x)) := by rw [h]
    _ = B * y ^ 2 * (x + 1) ^ 2 + (A - 2) * x ^ 2 * (x - 1) ^ 2 := by ring

/-- Exact cleared-denominator round-trip inverse: setting `U = x*(x + 1)`, `V = y*(x - 1)`,
    `W = y*(x + 1)` (representing `u = U/W`, `v = V/W`), the inverse map `x = (W + V)/(W - V)`
    and `y = (W + V)*W/((W - V)*U)` satisfies `(W + V) = 2*x*y`, `(W - V) = 2*y`, and
    `x*(W - V) = W + V`, `y*((W - V)*U) = (W + V)*W`. -/
theorem montgomery_edwards_roundtrip {R : Type*} [CommRing R] (x y : R) :
    let U := x * (x + 1)
    let V := y * (x - 1)
    let W := y * (x + 1)
    x * (W - V) = W + V ∧ y * ((W - V) * U) = (W + V) * W := by
  dsimp only
  exact ⟨by ring, by ring⟩

end B11A_2
