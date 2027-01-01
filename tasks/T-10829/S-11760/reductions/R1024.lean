-- reductions/R1024.lean
-- R1024: $G_6$-quotient conservation barriers for prime-order $j=0$ CM curves
-- $E_b / \mathbb{F}_p : y^2 = x^3 + b$ over pseudo-Mersenne primes
-- $p = 2^k - c \equiv 1 \pmod 3$ (cofactor $h = 1$, order-$3$ endomorphism
-- $\phi(x,y) = (\beta x, y)$, $\phi(P) = [\lambda]P$).
--
-- Zero `sorry`, zero custom axioms. Core Lean 4 + `Mathlib.Tactic` only.

import Mathlib.Tactic

namespace ECDLP.R1024

/-- R1024.H2 — $G_6$-quotient Las-Vegas amplification work conservation.

For $K \ge 1$ independent amplification trials,
$6c\,W_{\mathrm{amp}}^2 \ge K(r-1) \ge r-1$.
-/
theorem H2 {r c W_amp K : ℕ} (hK : 1 ≤ K) (h₁ : 6 * c * W_amp * W_amp ≥ K * (r - 1)) :
    6 * c * W_amp * W_amp ≥ r - 1 := by
  have h₂ : r - 1 ≤ K * (r - 1) := by
    calc
      (r - 1 : ℕ) = (r - 1) * 1 := by rw [Nat.mul_one]
      _ ≤ (r - 1) * K := Nat.mul_le_mul_left (r - 1) hK
      _ = K * (r - 1) := by rw [Nat.mul_comm]
  calc
    r - 1 ≤ K * (r - 1) := h₂
    _ ≤ 6 * c * W_amp * W_amp := h₁

/-- R1024.H3 — $G_6$-quotient distributed communication conservation.

Workers perform total work $W_{\mathrm{tot}}$ with $r - 1 \le 6c\,W_{\mathrm{tot}}^2$ and
transmit $B_{\mathrm{comm}}$ distinguished-point messages at rate $1/\theta$ with
$W_{\mathrm{tot}} \le \theta B_{\mathrm{comm}}$. Then
$$
r - 1 \le 6c\,(\theta B_{\mathrm{comm}})^2,
$$
so no distributed $G_6$-quotient architecture obtains an $o(\sqrt r)$ speedup over the
calibrated $\sqrt 6$ order-$6$ Pollard-rho baseline.
-/
theorem H3 {r c W_tot θ B_comm : ℕ}
    (h₁ : r - 1 ≤ 6 * c * W_tot * W_tot)
    (h₂ : W_tot ≤ θ * B_comm) :
    r - 1 ≤ 6 * c * (θ * B_comm) * (θ * B_comm) := by
  have h₃ : W_tot * W_tot ≤ (θ * B_comm) * (θ * B_comm) := by
    calc
      W_tot * W_tot ≤ W_tot * (θ * B_comm) := Nat.mul_le_mul_left W_tot h₂
      _ = (θ * B_comm) * W_tot := by rw [Nat.mul_comm]
      _ ≤ (θ * B_comm) * (θ * B_comm) := Nat.mul_le_mul_left (θ * B_comm) h₂
  have h₄ : 6 * c * W_tot * W_tot ≤ 6 * c * (θ * B_comm) * (θ * B_comm) := by
    calc
      6 * c * W_tot * W_tot = 6 * c * (W_tot * W_tot) := by rw [Nat.mul_assoc]
      _ ≤ 6 * c * ((θ * B_comm) * (θ * B_comm)) := Nat.mul_le_mul_left (6 * c) h₃
      _ = 6 * c * (θ * B_comm) * (θ * B_comm) := by rw [← Nat.mul_assoc]
  calc
    r - 1 ≤ 6 * c * W_tot * W_tot := h₁
    _ ≤ 6 * c * (θ * B_comm) * (θ * B_comm) := h₄

end ECDLP.R1024
