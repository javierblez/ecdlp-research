import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B28H_1

/-- Eisenträger-Lauter-Montgomery (CT-RSA 2003) Exact Miller-Loop Double-and-Add Parabola Identity
    on `j = 0` (`y^2 = x^3 + b`) over ANY `Field F`:
    `L_{T, Q}(P) * L_{T+Q, T}(P) = (x - x(T + Q)) * Par(x, y)`, eliminating BOTH `y(T + Q)` AND
    the vertical-line division `v_{T+Q}(P)` in Miller's algorithm! -/
theorem elm_miller_double_and_add_parabola {F : Type*} [Field F]
    (b x1 y1 x2 y2 x y : F)
    (hon1 : y1 ^ 2 = x1 ^ 3 + b)
    (hon2 : y2 ^ 2 = x2 ^ 3 + b)
    (honP : y ^ 2 = x ^ 3 + b)
    (hd1 : x2 - x1 ≠ 0)
    (hd2 : ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2 - x1 ≠ 0) :
    let l1 := (y2 - y1) / (x2 - x1)
    let x3 := l1 ^ 2 - x1 - x2
    let l2 := -l1 - 2 * y1 / (x3 - x1)
    let L1 := (y - y1) - l1 * (x - x1)
    let L2 := (y - y1) - l2 * (x - x1)
    let Par := (x - x1) * (x + x1 + x3 + l1 * l2) + (2 * y1 / (x3 - x1)) * (y - y1)
    (L1 * L2 = (x - x3) * Par) ∧
    ((x1 - x1) * (x1 + x1 + x3 + l1 * l2) + (2 * y1 / (x3 - x1)) * (y1 - y1) = 0) := by
  dsimp only
  set l1 := (y2 - y1) / (x2 - x1)
  set x3 := l1 ^ 2 - x1 - x2
  set l2 := -l1 - 2 * y1 / (x3 - x1)
  refine ⟨?_, by ring⟩
  have hdiffP : y ^ 2 - y1 ^ 2 = x ^ 3 - x1 ^ 3 := by
    calc y ^ 2 - y1 ^ 2 = (x ^ 3 + b) - (x1 ^ 3 + b) := by rw [honP, hon1]
      _ = x ^ 3 - x1 ^ 3 := by ring
  have hdiff2 : y2 ^ 2 - y1 ^ 2 = x2 ^ 3 - x1 ^ 3 := by
    calc y2 ^ 2 - y1 ^ 2 = (x2 ^ 3 + b) - (x1 ^ 3 + b) := by rw [hon2, hon1]
      _ = x2 ^ 3 - x1 ^ 3 := by ring
  have hl1_eq : l1 * (x2 - x1) = y2 - y1 := div_mul_cancel₀ _ hd1
  -- Exact curve relation for x3 = l1^2 - x1 - x2:
  have hx3_poly : x3 ^ 2 + x1 * x3 + x1 ^ 2 + l1 * l2 * (x3 - x1) = 0 := by
    have hinner : -(x2 - x1) * l1 ^ 2 - 2 * y1 * l1 + (x1 ^ 2 + x1 * x2 + x2 ^ 2) = 0 := by
      apply mul_right_cancel₀ hd1
      calc (-(x2 - x1) * l1 ^ 2 - 2 * y1 * l1 + (x1 ^ 2 + x1 * x2 + x2 ^ 2)) * (x2 - x1)
          = -(l1 * (x2 - x1)) ^ 2 - 2 * y1 * (l1 * (x2 - x1)) + (x2 ^ 3 - x1 ^ 3) := by ring
        _ = -(y2 - y1) ^ 2 - 2 * y1 * (y2 - y1) + (x2 ^ 3 - x1 ^ 3) := by rw [hl1_eq]
        _ = (x2 ^ 3 - x1 ^ 3) - (y2 ^ 2 - y1 ^ 2) := by ring
        _ = 0 * (x2 - x1) := by rw [hdiff2]; ring
    dsimp only [l2]
    field_simp [hd2]
    calc x3 * (x3 + x1) + x1 ^ 2 + l1 * (-(l1 * (x3 - x1)) - 2 * y1)
        = -(x2 - x1) * l1 ^ 2 - 2 * y1 * l1 + (x1 ^ 2 + x1 * x2 + x2 ^ 2) := by
            dsimp only [x3]; ring
      _ = 0 := hinner
  have hy_sq : (y - y1) ^ 2 = (x ^ 3 - x1 ^ 3) - 2 * y1 * (y - y1) := by
    calc (y - y1) ^ 2 = (y ^ 2 - y1 ^ 2) - 2 * y1 * (y - y1) := by ring
      _ = (x ^ 3 - x1 ^ 3) - 2 * y1 * (y - y1) := by rw [hdiffP]
  have hl12 : l1 + l2 = -(2 * y1 / (x3 - x1)) := by dsimp only [l2]; ring
  calc ((y - y1) - l1 * (x - x1)) * ((y - y1) - l2 * (x - x1))
      = (y - y1) ^ 2 - (l1 + l2) * (y - y1) * (x - x1) + l1 * l2 * (x - x1) ^ 2 := by ring
    _ = ((x ^ 3 - x1 ^ 3) - 2 * y1 * (y - y1)) - (-(2 * y1 / (x3 - x1))) * (y - y1) * (x - x1) +
        l1 * l2 * (x - x1) ^ 2 := by rw [hy_sq, hl12]
    _ = (x - x1) * ((x - x3) * (x + x1 + x3 + l1 * l2) + (x3 ^ 2 + x1 * x3 + x1 ^ 2 + l1 * l2 * (x3 - x1))) +
        ((2 * y1 / (x3 - x1)) * (x - x1) - 2 * y1) * (y - y1) := by ring
    _ = (x - x1) * ((x - x3) * (x + x1 + x3 + l1 * l2) + 0) +
        ((2 * y1 / (x3 - x1)) * (x - x1) - 2 * y1) * (y - y1) := by rw [hx3_poly]
    _ = (x - x3) * ((x - x1) * (x + x1 + x3 + l1 * l2) + (2 * y1 / (x3 - x1)) * (y - y1)) := by
          field_simp [hd2]; ring

end B28H_1
