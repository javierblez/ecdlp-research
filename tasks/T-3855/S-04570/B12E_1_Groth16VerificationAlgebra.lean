import Mathlib.Tactic.Ring

namespace B12E_1

/-- Groth16 (EUROCRYPT 2016) zero-knowledge blinded verification completeness over ANY `CommRing R`:
    given QAP satisfaction `α*b + β*a + a*b = L*γ + w*δ` (where `L` aggregates public-input wires
    and `w*δ` absorbs private wires plus `h(x)*t(x)`), blinding `A = α + a + r*δ`, `B = β + b + s*δ`,
    `C = w + s*A + r*B - r*s*δ` satisfies `A * B = α * β + L * γ + C * δ` for ALL blinders `r, s`. -/
theorem groth16_completeness {R : Type*} [CommRing R]
    (alpha beta gamma delta a b L w r s : R)
    (hqap : alpha * b + beta * a + a * b = L * gamma + w * delta) :
    let A := alpha + a + r * delta
    let B := beta + b + s * delta
    let C := w + s * A + r * B - r * s * delta
    A * B = alpha * beta + L * gamma + C * delta := by
  dsimp only
  calc
    (alpha + a + r * delta) * (beta + b + s * delta)
        = alpha * beta + (alpha * b + beta * a + a * b) +
          (s * (alpha + a + r * delta) + r * (beta + b + s * delta) - r * s * delta) * delta := by ring
    _ = alpha * beta + (L * gamma + w * delta) +
          (s * (alpha + a + r * delta) + r * (beta + b + s * delta) - r * s * delta) * delta := by rw [hqap]
    _ = alpha * beta + L * gamma +
          (w + s * (alpha + a + r * delta) + r * (beta + b + s * delta) - r * s * delta) * delta := by ring

/-- Groth16 proof rerandomization invariance: given ANY valid Groth16 proof `(A, B, C)` with
    `A * B = α * β + L * γ + C * δ`, rerandomizing by `(dr, ds)` to `A' = A + dr*δ`, `B' = B + ds*δ`,
    `C' = C + ds*A + dr*B + dr*ds*δ` preserves the exact verification equation identically. -/
theorem groth16_rerandomization {R : Type*} [CommRing R]
    (alpha beta gamma delta L A B C dr ds : R)
    (hver : A * B = alpha * beta + L * gamma + C * delta) :
    let A' := A + dr * delta
    let B' := B + ds * delta
    let C' := C + ds * A + dr * B + dr * ds * delta
    A' * B' = alpha * beta + L * gamma + C' * delta := by
  dsimp only
  calc (A + dr * delta) * (B + ds * delta)
      = A * B + (ds * A + dr * B + dr * ds * delta) * delta := by ring
    _ = (alpha * beta + L * gamma + C * delta) +
        (ds * A + dr * B + dr * ds * delta) * delta := by rw [hver]
    _ = alpha * beta + L * gamma + (C + ds * A + dr * B + dr * ds * delta) * delta := by ring

end B12E_1
