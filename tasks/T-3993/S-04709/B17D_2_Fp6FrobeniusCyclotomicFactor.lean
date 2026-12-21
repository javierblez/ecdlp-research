import Mathlib.Tactic.Ring

namespace B17D_2

/-- Sextic Frobenius trace `t_6 = t^6 - 6*p*t^4 + 9*p^2*t^2 - 2*p^3` and exact characteristic
    polynomial `(π^6)^2 - t_6*π^6 + p^6 = 0` for any Frobenius endomorphism `π^2 = t*π - p`
    over ANY `CommRing R`. -/
theorem frobenius_sextic_charpoly {R : Type*} [CommRing R] (pi t p : R)
    (hchar : pi ^ 2 = t * pi - p) :
    let t6 := t ^ 6 - 6 * p * t ^ 4 + 9 * p ^ 2 * t ^ 2 - 2 * p ^ 3
    (pi ^ 3 = (t ^ 2 - p) * pi - p * t) ∧
    ((pi ^ 6) ^ 2 - t6 * (pi ^ 6) + p ^ 6 = 0) := by
  have hpi3 : pi ^ 3 = (t ^ 2 - p) * pi - p * t := by
    calc pi ^ 3 = pi ^ 2 * pi := by ring
      _ = (t * pi - p) * pi := by rw [hchar]
      _ = t * pi ^ 2 - p * pi := by ring
      _ = t * (t * pi - p) - p * pi := by rw [hchar]
      _ = (t ^ 2 - p) * pi - p * t := by ring
  have hpi6 : pi ^ 6 = (t ^ 5 - 4 * p * t ^ 3 + 3 * p ^ 2 * t) * pi -
      p * (t ^ 4 - 3 * p * t ^ 2 + p ^ 2) := by
    calc pi ^ 6 = (pi ^ 3) ^ 2 := by ring
      _ = ((t ^ 2 - p) * pi - p * t) ^ 2 := by rw [hpi3]
      _ = (t ^ 2 - p) ^ 2 * pi ^ 2 - 2 * p * t * (t ^ 2 - p) * pi + p ^ 2 * t ^ 2 := by ring
      _ = (t ^ 2 - p) ^ 2 * (t * pi - p) - 2 * p * t * (t ^ 2 - p) * pi + p ^ 2 * t ^ 2 := by rw [hchar]
      _ = (t ^ 5 - 4 * p * t ^ 3 + 3 * p ^ 2 * t) * pi - p * (t ^ 4 - 3 * p * t ^ 2 + p ^ 2) := by ring
  refine ⟨hpi3, ?_⟩
  rw [hpi6]
  set A := t ^ 5 - 4 * p * t ^ 3 + 3 * p ^ 2 * t
  set B := p * (t ^ 4 - 3 * p * t ^ 2 + p ^ 2)
  set t6 := t ^ 6 - 6 * p * t ^ 4 + 9 * p ^ 2 * t ^ 2 - 2 * p ^ 3
  calc (A * pi - B) ^ 2 - t6 * (A * pi - B) + p ^ 6
      = A ^ 2 * pi ^ 2 - A * (2 * B + t6) * pi + (B ^ 2 + t6 * B + p ^ 6) := by ring
    _ = A ^ 2 * (t * pi - p) - A * (2 * B + t6) * pi + (B ^ 2 + t6 * B + p ^ 6) := by rw [hchar]
    _ = 0 := by simp only [A, B, t6]; ring

/-- Complete 4-factor cyclotomic group-order decomposition of `#E(F_{p^6}) = p^6 + 1 - t_6`
    (corresponding to `π^6 - 1 = (π - 1)(π + 1)(π^2 + π + 1)(π^2 - π + 1)`) AND its exact
    `j = 0` Cornacchia splitting of the `Φ_3` and `Φ_6` factors into the 4 cubic/sextic twists! -/
theorem fp6_cyclotomic_4factor_and_j0_split {R : Type*} [CommRing R] (p t y : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let t6 := t ^ 6 - 6 * p * t ^ 4 + 9 * p ^ 2 * t ^ 2 - 2 * p ^ 3
    let N3 := p ^ 2 - p + 1 + t ^ 2 + t * (p + 1)
    let N6 := p ^ 2 - p + 1 + t ^ 2 - t * (p + 1)
    (p ^ 6 + 1 - t6 = (p + 1 - t) * (p + 1 + t) * N3 * N6) ∧
    (4 * N3 = (2 * p + 2 + t - 3 * y) * (2 * p + 2 + t + 3 * y)) ∧
    (4 * N6 = (2 * p + 2 - t - 3 * y) * (2 * p + 2 - t + 3 * y)) := by
  dsimp only
  have hN3 : 4 * (p ^ 2 - p + 1 + t ^ 2 + t * (p + 1)) =
      (2 * p + 2 + t - 3 * y) * (2 * p + 2 + t + 3 * y) := by
    calc 4 * (p ^ 2 - p + 1 + t ^ 2 + t * (p + 1))
        = (2 * p + 2 + t) ^ 2 + 3 * (t ^ 2 - 4 * p) := by ring
      _ = (2 * p + 2 + t) ^ 2 + 3 * (t ^ 2 - (t ^ 2 + 3 * y ^ 2)) := by rw [hcm]
      _ = (2 * p + 2 + t - 3 * y) * (2 * p + 2 + t + 3 * y) := by ring
  have hN6 : 4 * (p ^ 2 - p + 1 + t ^ 2 - t * (p + 1)) =
      (2 * p + 2 - t - 3 * y) * (2 * p + 2 - t + 3 * y) := by
    calc 4 * (p ^ 2 - p + 1 + t ^ 2 - t * (p + 1))
        = (2 * p + 2 - t) ^ 2 + 3 * (t ^ 2 - 4 * p) := by ring
      _ = (2 * p + 2 - t) ^ 2 + 3 * (t ^ 2 - (t ^ 2 + 3 * y ^ 2)) := by rw [hcm]
      _ = (2 * p + 2 - t - 3 * y) * (2 * p + 2 - t + 3 * y) := by ring
  exact ⟨by ring, hN3, hN6⟩

end B17D_2
