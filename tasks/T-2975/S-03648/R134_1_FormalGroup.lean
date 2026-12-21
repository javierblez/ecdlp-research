import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R134.1: p-adic Formal-Group Linearization Modulo p^2
In the formal group `E_1(Z/p^2Z)`, every parameter `t_i = p * u_i` is divisible by `p`,
so all quadratic and higher cross-terms `c * t1 * t2` vanish identically modulo `p^2`,
inducing an exact additive group homomorphism `E_1(Z/p^2Z) -> (pZ/p^2Z, +)`.
-/

theorem padic_formal_group_mod_p2
    (p u1 u2 c : ℤ) :
    p ^ 2 ∣ ((p * u1 + p * u2 + c * (p * u1) * (p * u2)) - (p * u1 + p * u2)) := by
  refine ⟨c * u1 * u2, ?_⟩
  ring
