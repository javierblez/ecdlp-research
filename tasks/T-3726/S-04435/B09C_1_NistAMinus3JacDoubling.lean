import Mathlib.Tactic.Ring

namespace B09C_1

/-- Bernstein-Lange `dbl-2001-b` Jacobian doubling specialized to NIST curves `a = -3`
    (`P-256`, `P-384`, `P-521`), factoring `M = 3*(X - Z^2)*(X + Z^2)` to save squarings. -/
def nistDbl {R : Type*} [CommRing R] (X Y Z : R) : R × R × R :=
  let delta := Z ^ 2
  let M := 3 * (X - delta) * (X + delta)
  let S := 4 * X * Y ^ 2
  let X3 := M ^ 2 - 2 * S
  let Y3 := M * (S - X3) - 8 * Y ^ 4
  let Z3 := 2 * Y * Z
  (X3, Y3, Z3)

/-- Factored slope identity `3*(X - Z^2)*(X + Z^2) = 3*X^2 - 3*Z^4` and exact curve closure of
    `nistDbl` on `Y^2 = X^3 - 3*X*Z^4 + b*Z^6` over any `CommRing R`. -/
theorem nistDbl_curve_closure {R : Type*} [CommRing R] (b X Y Z : R)
    (h : Y ^ 2 = X ^ 3 - 3 * X * Z ^ 4 + b * Z ^ 6) :
    let res := nistDbl X Y Z
    3 * (X - Z ^ 2) * (X + Z ^ 2) = 3 * X ^ 2 - 3 * Z ^ 4 ∧
    res.2.1 ^ 2 = res.1 ^ 3 - 3 * res.1 * res.2.2 ^ 4 + b * res.2.2 ^ 6 := by
  unfold nistDbl
  dsimp only
  refine ⟨by ring, ?_⟩
  have hbZ6 : b * Z ^ 6 = Y ^ 2 - X ^ 3 + 3 * X * Z ^ 4 := by
    have := congrArg (· - (X ^ 3 - 3 * X * Z ^ 4)) h
    calc b * Z ^ 6 = (X ^ 3 - 3 * X * Z ^ 4 + b * Z ^ 6) - (X ^ 3 - 3 * X * Z ^ 4) := by ring
      _ = Y ^ 2 - (X ^ 3 - 3 * X * Z ^ 4) := this.symm
      _ = Y ^ 2 - X ^ 3 + 3 * X * Z ^ 4 := by ring
  calc
    (3 * (X - Z ^ 2) * (X + Z ^ 2) *
        (4 * X * Y ^ 2 - ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 2 * (4 * X * Y ^ 2))) -
        8 * Y ^ 4) ^ 2
        = ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 -
          3 * ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
          64 * Y ^ 6 * (Y ^ 2 - X ^ 3 + 3 * X * Z ^ 4) := by ring
    _ = ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 -
        3 * ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
        64 * Y ^ 6 * (b * Z ^ 6) := by rw [← hbZ6]
    _ = ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 -
        3 * ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
        b * (2 * Y * Z) ^ 6 := by ring

/-- Exact projective Jacobian rescaling of `nistDbl`: scaling `(X, Y, Z)` by `(λ^2, λ^3, λ)`
    scales `(X3, Y3, Z3)` by `(λ^8, λ^12, λ^4)`. -/
theorem nistDbl_jacobian_scale {R : Type*} [CommRing R] (X Y Z lam : R) :
    let res := nistDbl X Y Z
    nistDbl (lam ^ 2 * X) (lam ^ 3 * Y) (lam * Z) =
      (lam ^ 8 * res.1, lam ^ 12 * res.2.1, lam ^ 4 * res.2.2) := by
  unfold nistDbl
  dsimp only
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

end B09C_1
