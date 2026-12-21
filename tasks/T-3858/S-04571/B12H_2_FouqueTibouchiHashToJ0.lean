import Mathlib.Tactic.Ring

namespace B12H_2

/-- Exact Fouque-Tibouchi (LATINCRYPT 2012) / Shallue-van de Woestijne constant-time hash-to-curve
    identity for `j = 0` curves `y^2 = x^3 + b` (`b = c^2 - 1`, e.g., `BN254` with `c = 2, b = 3`)
    over ANY `CommRing R` with `z^2 = -3` (`√(-3)`):
    the three cleared-denominator candidate values `F1, F2, F3` satisfy
    `F1 * F2 = -64 * c^4 * F3` and `3 * F1 * F2 * F3 = (8 * c^2 * z * F3)^2` (so in every finite
    field `F_p` with `-3` a square, `((x1^3+b)*(x2^3+b)*(x3^3+b))` is ALWAYS a square and at least
    one of `x1, x2, x3` yields a valid curve point!). -/
theorem fouque_tibouchi_j0_hash_to_curve {R : Type*} [CommRing R] (c t z : R)
    (hz : z ^ 2 = -3) :
    let b := c ^ 2 - 1
    let D := c ^ 2 + t ^ 2
    let N1 := (-1 + z) * D - 2 * z * t ^ 2
    let N2 := (-1 - z) * D + 2 * z * t ^ 2
    let N3 := 3 * t ^ 2 - D ^ 2
    let F1 := N1 ^ 3 + b * (2 * D) ^ 3
    let F2 := N2 ^ 3 + b * (2 * D) ^ 3
    let F3 := N3 ^ 3 + b * (3 * t ^ 2) ^ 3
    F1 * F2 = -64 * c ^ 4 * F3 ∧
    3 * F1 * F2 * F3 = (8 * c ^ 2 * z * F3) ^ 2 := by
  dsimp only
  set b : R := c ^ 2 - 1
  set D : R := c ^ 2 + t ^ 2
  set N1 : R := (-1 + z) * D - 2 * z * t ^ 2
  set N2 : R := (-1 - z) * D + 2 * z * t ^ 2
  set N3 : R := 3 * t ^ 2 - D ^ 2
  set F1 : R := N1 ^ 3 + b * (2 * D) ^ 3
  set F2 : R := N2 ^ 3 + b * (2 * D) ^ 3
  set F3 : R := N3 ^ 3 + b * (3 * t ^ 2) ^ 3
  have hsum : N1 + N2 = -2 * D := by dsimp only [N1, N2]; ring
  have hprod : N1 * N2 = D ^ 2 + 3 * (D - 2 * t ^ 2) ^ 2 := by
    dsimp only [N1, N2]
    calc ((-1 + z) * D - 2 * z * t ^ 2) * ((-1 - z) * D + 2 * z * t ^ 2)
        = D ^ 2 - z ^ 2 * (D - 2 * t ^ 2) ^ 2 := by ring
      _ = D ^ 2 - (-3) * (D - 2 * t ^ 2) ^ 2 := by rw [hz]
      _ = D ^ 2 + 3 * (D - 2 * t ^ 2) ^ 2 := by ring
  have hmain : F1 * F2 = -64 * c ^ 4 * F3 := by
    have hexp : F1 * F2 = (N1 * N2) ^ 3 + b * (2 * D) ^ 3 * ((N1 + N2) ^ 3 - 3 * (N1 + N2) * (N1 * N2)) +
        b ^ 2 * (2 * D) ^ 6 := by
      dsimp only [F1, F2]; ring
    rw [hexp, hsum, hprod]
    dsimp only [F3, N3, b, D]
    ring
  refine ⟨hmain, ?_⟩
  calc 3 * F1 * F2 * F3 = 3 * (F1 * F2) * F3 := by ring
    _ = 3 * (-64 * c ^ 4 * F3) * F3 := by rw [hmain]
    _ = 64 * c ^ 4 * (-3) * F3 ^ 2 := by ring
    _ = 64 * c ^ 4 * z ^ 2 * F3 ^ 2 := by rw [hz]
    _ = (8 * c ^ 2 * z * F3) ^ 2 := by ring

end B12H_2
