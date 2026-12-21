import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# R179.2: Pollard-Rho Group Collision Discrete-Log Extraction
Proves in any `AddCommGroup G` that if `Q = k • P` and a Pollard-rho walk
yields a collision `a1 • P + b1 • Q = a2 • P + b2 • Q`, then
`((a1 - a2) + (b1 - b2) * k) • P = 0`.
-/

theorem pollard_rho_collision_extract {G : Type*} [AddCommGroup G]
    (P Q : G) (a1 b1 a2 b2 k : ℤ)
    (hQ : Q = k • P) (hcol : a1 • P + b1 • Q = a2 • P + b2 • Q) :
    ((a1 - a2) + (b1 - b2) * k) • P = 0 := by
  have h0 : (a1 • P + b1 • (k • P)) - (a2 • P + b2 • (k • P)) = 0 := by
    rw [← hQ]; exact sub_eq_zero.mpr hcol
  rw [add_zsmul, sub_zsmul, mul_zsmul, sub_zsmul, ← h0]
  abel
