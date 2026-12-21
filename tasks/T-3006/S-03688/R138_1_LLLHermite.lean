import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R138.1: 3D LLL Hermite Factor Bound from Lovasz Condition
In an LLL-reduced 3D basis with Lovasz parameter `delta = 3/4` (`n0 <= 2 * n1` and `n1 <= 2 * n2`),
we have `n0 <= 4 * n2` and `n0^3 <= 8 * (n0 * n1 * n2) = 2^(3*(3-1)/2) * det(L)^2`.
-/

theorem lll_3d_hermite_factor
    (n0 n1 n2 : ℕ)
    (h01 : n0 ≤ 2 * n1)
    (h12 : n1 ≤ 2 * n2) :
    n0 ≤ 4 * n2 ∧ n0 * n0 * n0 ≤ 8 * (n0 * n1 * n2) := by
  have h02 : n0 ≤ 4 * n2 := by omega
  refine ⟨h02, ?_⟩
  have hprod : n0 * n0 ≤ (2 * n1) * (4 * n2) := Nat.mul_le_mul h01 h02
  have h3 : n0 * (n0 * n0) ≤ n0 * ((2 * n1) * (4 * n2)) := Nat.mul_le_mul_left n0 hprod
  calc n0 * n0 * n0 = n0 * (n0 * n0) := by ring
    _ ≤ n0 * ((2 * n1) * (4 * n2)) := h3
    _ = 8 * (n0 * n1 * n2) := by ring
