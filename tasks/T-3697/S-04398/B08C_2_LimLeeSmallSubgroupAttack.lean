import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B08C_2

/-- Lim-Lee small-subgroup projection: multiplying victim output `S = d•(P_r + T_m)` by subgroup
    order `r` annihilates the honest component `P_r` (`r•P_r = 0`) and isolates `d•(r•T_m)`. -/
theorem lim_lee_project_torsion {G : Type*} [AddCommGroup G]
    (P_r T_m : G) (r d : ℤ) (hPr : r • P_r = 0) :
    r • (d • (P_r + T_m)) = d • (r • T_m) := by
  rw [zsmul_add, zsmul_add, ← mul_zsmul, Int.mul_comm r d, mul_zsmul P_r d r, hPr, zsmul_zero,
      zero_add, ← mul_zsmul, ← mul_zsmul, Int.mul_comm]

/-- Small-subgroup residue leakage: if `m•T_m = 0` and `m ∣ (d - d0)`, then the projected
    output `r•(d•(P_r + T_m))` equals `d0•(r•T_m)`, leaking `d mod m` directly. -/
theorem lim_lee_leaks_mod_m {G : Type*} [AddCommGroup G]
    (P_r T_m : G) (r m d d0 : ℤ)
    (hPr : r • P_r = 0) (hTm : m • T_m = 0) (hcong : m ∣ d - d0) :
    r • (d • (P_r + T_m)) = d0 • (r • T_m) := by
  rw [lim_lee_project_torsion P_r T_m r d hPr]
  rcases hcong with ⟨q, hq⟩
  have hd : d = d0 + q * m := by linarith
  rw [hd, add_zsmul, ← mul_zsmul, ← mul_zsmul]
  have hzero : (q * m * r) • T_m = 0 := by
    have heq : q * m * r = (q * r) * m := by ring
    rw [heq, mul_zsmul T_m (q * r) m, hTm, zsmul_zero]
  rw [hzero, add_zero, mul_zsmul]

end B08C_2
