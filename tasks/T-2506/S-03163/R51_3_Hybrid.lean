import Mathlib

namespace T2506_R51_3

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul; rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

/-- **Heavy-orbit match recovery**:
if canonical `G_6` representative `[u_a]([a]P)` matches `[u_Q]Q` where `u_Q ≠ 0`
(`u_a, u_Q ∈ G_6`), then `[(u_a / u_Q) * a]P = Q`. -/
theorem heavy_orbit_match_recovery (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (a u_a u_Q : ZMod r) (huQ : u_Q ≠ 0)
    (hmatch : ecMul u_a (ecMul a P) = ecMul u_Q Q) :
    ecMul ((u_a / u_Q) * a) P = Q := by
  have h1 := congrArg (ecMul u_Q⁻¹) hmatch
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ huQ, ecMul_one] at h1
  rw [← ecMul_mul P hordP, ← ecMul_mul P hordP] at h1
  have hsc : u_Q⁻¹ * (u_a * a) = (u_a / u_Q) * a := by
    rw [div_eq_mul_inv]; ring
  rw [hsc] at h1
  exact h1

/-- **Hybrid expected-cost dominance**:
if heavy-orbit checking hits with probability `p_hit ∈ [0, 1]` at cost `C_heavy` and falls
back to `G_6`-rho at cost `C_rho` with `C_heavy ≤ C_rho`, then expected hybrid cost
`p_hit * C_heavy + (1 - p_hit) * (C_heavy + C_rho) = C_heavy + (1 - p_hit) * C_rho`. -/
theorem hybrid_expected_cost_eq (p_hit C_heavy C_rho : ℚ) :
    p_hit * C_heavy + (1 - p_hit) * (C_heavy + C_rho) = C_heavy + (1 - p_hit) * C_rho := by
  ring

end T2506_R51_3
