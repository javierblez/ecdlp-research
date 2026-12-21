import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R136_j0.2: Exact GLV Babai Lattice Linear-Combination Identity
Over any commutative ring `R`, subtracting `c1*(v11, v12) + c2*(v21, v22)`
from `(k, 0)` shifts `k1 + k2*lam` by `-c1*(v11 + v12*lam) - c2*(v21 + v22*lam)`.
-/

theorem glv_lattice_linear_identity {R : Type*} [CommRing R]
    (k c1 c2 v11 v12 v21 v22 lam : R) :
    (k - c1 * v11 - c2 * v21) + (-c1 * v12 - c2 * v22) * lam =
      k - c1 * (v11 + v12 * lam) - c2 * (v21 + v22 * lam) := by
  ring
