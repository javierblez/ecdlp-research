import Mathlib.Tactic.Ring

namespace B16F_2

/-- Quartic Frobenius trace `t_4 = t^4 - 4*p*t^2 + 2*p^2` and exact characteristic polynomial
    `π^8 - t_4*π^4 + p^4 = 0` for any element `π` satisfying `π^2 = t*π - p` over ANY `CommRing R`. -/
theorem frobenius_quartic_charpoly {R : Type*} [CommRing R] (pi t p : R)
    (hchar : pi ^ 2 = t * pi - p) :
    let t4 := t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2
    (pi ^ 4 = (t ^ 3 - 2 * p * t) * pi - p * (t ^ 2 - p)) ∧
    ((pi ^ 4) ^ 2 - t4 * (pi ^ 4) + p ^ 4 = 0) := by
  have hpi3 : pi ^ 3 = (t ^ 2 - p) * pi - p * t := by
    calc pi ^ 3 = pi ^ 2 * pi := by ring
      _ = (t * pi - p) * pi := by rw [hchar]
      _ = t * pi ^ 2 - p * pi := by ring
      _ = t * (t * pi - p) - p * pi := by rw [hchar]
      _ = (t ^ 2 - p) * pi - p * t := by ring
  have hpi4 : pi ^ 4 = (t ^ 3 - 2 * p * t) * pi - p * (t ^ 2 - p) := by
    calc pi ^ 4 = pi ^ 3 * pi := by ring
      _ = ((t ^ 2 - p) * pi - p * t) * pi := by rw [hpi3]
      _ = (t ^ 2 - p) * pi ^ 2 - p * t * pi := by ring
      _ = (t ^ 2 - p) * (t * pi - p) - p * t * pi := by rw [hchar]
      _ = (t ^ 3 - 2 * p * t) * pi - p * (t ^ 2 - p) := by ring
  refine ⟨hpi4, ?_⟩
  rw [hpi4]
  calc ((t ^ 3 - 2 * p * t) * pi - p * (t ^ 2 - p)) ^ 2 -
        (t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2) * ((t ^ 3 - 2 * p * t) * pi - p * (t ^ 2 - p)) + p ^ 4
      = (t ^ 3 - 2 * p * t) ^ 2 * pi ^ 2 -
        (t ^ 3 - 2 * p * t) * (2 * p * (t ^ 2 - p) + (t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2)) * pi +
        (p ^ 2 * (t ^ 2 - p) ^ 2 + (t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2) * p * (t ^ 2 - p) + p ^ 4) := by ring
    _ = (t ^ 3 - 2 * p * t) ^ 2 * (t * pi - p) -
        (t ^ 3 - 2 * p * t) * (2 * p * (t ^ 2 - p) + (t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2)) * pi +
        (p ^ 2 * (t ^ 2 - p) ^ 2 + (t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2) * p * (t ^ 2 - p) + p ^ 4) := by rw [hchar]
    _ = 0 := by ring

/-- Exact 3-factor `F_{p^4}` elliptic-curve group-order decomposition and `j = 0` Cornacchia
    representation over ANY `CommRing R`:
    1. `#E(F_{p^4}) = p^4 + 1 - t_4 = #E(F_p) * #E_quad(F_p) * (p^2 + 1 + t^2 - 2*p)`,
       where `#E(F_{p^2}) = #E(F_p) * #E_quad(F_p)` and the new quartic cofactor is `p^2 + 1 + t^2 - 2*p`.
    2. For ANY ordinary `j = 0` curve (`4*p = t^2 + 3*y^2`), the quartic cofactor satisfies
       `4 * (p^2 + 1 + t^2 - 2*p) = (2*p + 2)^2 - 12*y^2` AND `p^2 + 1 + t^2 - 2*p = (p - 1)^2 + t^2`
       (always a sum of two squares, strictly positive whenever `p ≠ 1` or `t ≠ 0`!). -/
theorem fp4_order_factorization_and_j0_cm {R : Type*} [CommRing R] (p t y : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let t4 := t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2
    (p ^ 4 + 1 - t4 = (p + 1 - t) * (p + 1 + t) * (p ^ 2 + 1 + t ^ 2 - 2 * p)) ∧
    (p ^ 2 + 1 + t ^ 2 - 2 * p = (p - 1) ^ 2 + t ^ 2) ∧
    (4 * (p ^ 2 + 1 + t ^ 2 - 2 * p) = (2 * p + 2) ^ 2 - 12 * y ^ 2) := by
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  calc 4 * (p ^ 2 + 1 + t ^ 2 - 2 * p)
      = 4 * p ^ 2 + 4 - 8 * p + 4 * (t ^ 2 + 3 * y ^ 2) - 12 * y ^ 2 := by ring
    _ = 4 * p ^ 2 + 4 - 8 * p + 4 * (4 * p) - 12 * y ^ 2 := by rw [← hcm]
    _ = (2 * p + 2) ^ 2 - 12 * y ^ 2 := by ring

end B16F_2
