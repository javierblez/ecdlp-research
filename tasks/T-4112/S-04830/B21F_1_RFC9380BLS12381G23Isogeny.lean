import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B21F_1

/-- Official IETF RFC 9380 Section 8.8.2 `BLS12-381 G2` hash-to-curve 3-isogeny
    `E'_2 : y^2 = x^3 + 240*u*x + 1012*(1 + u) → E_{G2} : Y^2 = X^3 + 4*(1 + u)` (with `u^2 = -1`,
    kernel `x0 = -6 + 6*u`, scaled by `(1/9, 1/27)` from Vélu codomain `b' = 2916*(1 + u)`). -/
def rfc9380G2Iso3 {F : Type*} [Field F] (u : F) (P : F × F) : F × F :=
  let d := P.1 + 6 - 6 * u
  ((P.1 + 48 * u / d + 16 * (1 + u) / d ^ 2) / 9,
   P.2 * (1 - 48 * u / d ^ 2 - 32 * (1 + u) / d ^ 3) / 27)

/-- IETF RFC 9380 Section 8.8.2 `BLS12-381 G2` 3-Isogeny Theorem over ANY `Field F` (`2, 3 ≠ 0`, `u^2 = -1`):
    1. Non-singular auxiliary curve `E'_2`: `4*(240*u)^3 + 27*(1012*(1 + u))^2 = 7776*u ≠ 0`.
    2. Exact 3-torsion kernel: `x0 = -6 + 6*u` satisfies `ψ_3(x0) = 0` on `E'_2`.
    3. Exact codomain landing: for EVERY `(x, y)` on `E'_2` with `x + 6 - 6*u ≠ 0`,
       `rfc9380G2Iso3 u (x, y)` lies EXACTLY on `BLS12-381 G2 : Y^2 = X^3 + 4*(1 + u)`! -/
theorem rfc9380_bls12381_g2_3isogeny {F : Type*} [Field F] (u x y : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hu : u ^ 2 = -1)
    (hpt : y ^ 2 = x ^ 3 + 240 * u * x + 1012 * (1 + u))
    (hd : x + 6 - 6 * u ≠ 0) :
    let A : F := 240 * u
    let B : F := 1012 * (1 + u)
    let x0 : F := -6 + 6 * u
    let Q := rfc9380G2Iso3 u (x, y)
    (4 * A ^ 3 + 27 * B ^ 2 = 7776 * u) ∧
    (3 * x0 ^ 4 + 6 * A * x0 ^ 2 + 12 * B * x0 - A ^ 2 = 0) ∧
    (Q.2 ^ 2 = Q.1 ^ 3 + 4 * (1 + u)) := by
  dsimp only
  have hu3 : u ^ 3 = -u := by calc u ^ 3 = u ^ 2 * u := by ring
    _ = -1 * u := by rw [hu]
    _ = -u := by ring
  have hu4 : u ^ 4 = 1 := by calc u ^ 4 = (u ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hu]
    _ = 1 := by ring
  have hΔ : 4 * (240 * u) ^ 3 + 27 * (1012 * (1 + u)) ^ 2 = 7776 * u := by
    calc 4 * (240 * u) ^ 3 + 27 * (1012 * (1 + u)) ^ 2
        = 55296000 * u ^ 3 + 27651888 * u ^ 2 + 55303776 * u + 27651888 := by ring
      _ = 55296000 * (-u) + 27651888 * (-1) + 55303776 * u + 27651888 := by rw [hu3, hu]
      _ = 7776 * u := by ring
  have hpsi3 : 3 * (-6 + 6 * u) ^ 4 + 6 * (240 * u) * (-6 + 6 * u) ^ 2 +
      12 * (1012 * (1 + u)) * (-6 + 6 * u) - (240 * u) ^ 2 = 0 := by
    ring_nf
    simp only [hu, hu3, hu4]
    ring
  refine ⟨hΔ, hpsi3, ?_⟩
  have h9 : (9 : F) ≠ 0 := by rw [show (9 : F) = 3 ^ 2 by ring]; exact pow_ne_zero 2 h3
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  have hu5 : u ^ 5 = u := by calc u ^ 5 = u ^ 4 * u := by ring
    _ = 1 * u := by rw [hu4]
    _ = u := by ring
  have hu6 : u ^ 6 = -1 := by calc u ^ 6 = (u ^ 2) ^ 3 := by ring
    _ = (-1) ^ 3 := by rw [hu]
    _ = -1 := by ring
  have hu7 : u ^ 7 = -u := by calc u ^ 7 = u ^ 6 * u := by ring
    _ = -1 * u := by rw [hu6]
    _ = -u := by ring
  unfold rfc9380G2Iso3; dsimp only
  set d := x + 6 - 6 * u
  have hd' : d ≠ 0 := hd
  field_simp
  dsimp only [d]
  rw [hpt]
  ring_nf
  simp only [hu, hu3, hu4, hu5, hu6, hu7]
  ring

end B21F_1
