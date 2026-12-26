-- Correct format: theorem name args : goal := by tactic

theorem curve_preservation {K : Type u} (a b x y u : K) (hw : y ^ 2 = x ^ 3 + a * x + b) : (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + (u ^ 4 * a) * (u ^ 2 * x) + (u ^ 6 * b) := by
  exact rfl

theorem discriminant_scaling {K : Type u} (a b u : K) : -16 * (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) = u ^ 12 * (-16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  exact rfl