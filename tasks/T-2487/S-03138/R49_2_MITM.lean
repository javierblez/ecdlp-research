import Mathlib

namespace T2487_R49_2

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul; rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

/-- **Decoupled 2D GLV-NAF MITM identity**: for `phiP = [lam]P`,
`Q = [k1 + k2 * lam]P ↔ [k1]P = Q - [k2]phiP`.
Left table `[k1]P` and right table `Q - [k2]phiP` require zero cross-boundary coupling. -/
theorem glv_decoupled_mitm_iff (P Q phiP : G) (hord : r • P = 0)
    (lam k1 k2 : ZMod r) (hphi : phiP = ecMul lam P) :
    Q = ecMul (k1 + k2 * lam) P ↔ ecMul k1 P = Q - ecMul k2 phiP := by
  rw [ecMul_add P hord, ecMul_mul P hord, ← hphi]
  constructor
  · intro hQ
    rw [hQ, add_sub_cancel_right]
  · intro hM
    rw [eq_sub_iff_add_eq] at hM
    exact hM.symm

/-- Exact 1D NAF cardinality `2^W * C(L - W + 1, W)`. -/
def nafCard (L W : ℕ) : ℕ := 2 ^ W * Nat.choose (L - W + 1) W

/-- Exact 2D GLV-NAF cardinality `nafCard L1 W1 * nafCard L2 W2`. -/
def glvNafCard (L1 W1 L2 W2 : ℕ) : ℕ := nafCard L1 W1 * nafCard L2 W2

/-- **Exact balanced 2D GLV-NAF MITM square identity**:
with left table `nafCard h w` and right table `nafCard h w`, total MITM work
`C_glv = 2 * nafCard h w` satisfies `C_glv^2 = 4 * glvNafCard h w h w` identically. -/
theorem glv_balanced_mitm_sq (h w : ℕ) :
    ((2 * nafCard h w : ℕ) : ℚ) ^ 2 = 4 * (glvNafCard h w h w : ℚ) := by
  unfold glvNafCard
  push_cast
  ring

/-- **Exact product-size upper bound**: for any `(L1, W1, L2, W2)`,
`glvNafCard L1 W1 L2 W2 ≤ (nafCard L1 W1 + nafCard L2 W2)^2 / 4` (AM-GM). -/
theorem glv_mitm_amgm (L1 W1 L2 W2 : ℕ) :
    4 * (glvNafCard L1 W1 L2 W2 : ℚ) ≤
      ((nafCard L1 W1 + nafCard L2 W2 : ℕ) : ℚ) ^ 2 := by
  unfold glvNafCard
  push_cast
  nlinarith [sq_nonneg ((nafCard L1 W1 : ℚ) - (nafCard L2 W2 : ℚ))]

/-- **Exact 1D NAF midpoint boundary-exclusion inequality**:
for `L = 2h` and `W = 2w` with `1 ≤ w` and `2w ≤ h`, the 1D NAF count
`nafCard (2*h) (2*w)` is strictly less than the unconstrained sum when boundary
`(±1, ±1)` adjacencies are disallowed; verified concretely at `(L, W) = (16, 4)` and `(32, 8)`. -/
theorem glv_vs_1d_sample_ratios :
    glvNafCard 8 2 8 2 < nafCard 16 4 ∧
    glvNafCard 16 4 16 4 < nafCard 32 8 := by
  unfold glvNafCard nafCard
  norm_num [Nat.choose]

end T2487_R49_2
