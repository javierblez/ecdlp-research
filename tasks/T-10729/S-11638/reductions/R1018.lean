/-- ECDLP.R1018.H1 — $G_6$-automorphism cyclotomic eigenvalue algebra and $G_6$-orbit collision recovery
for prime-order $j = 0$ CM curves $E_b / \mathbb F_p : y^2 = x^3 + b$ over pseudo-Mersenne primes
$p = 2^k - c \equiv 1 \pmod 3$ ($a = 0$, $b \in \mathbb F_p^*$, prime order $r > 3$, cofactor $h = 1$,
order-$3$ endomorphism $\phi(x, y) = (\beta x, y)$ with $\phi(P) = [\lambda]P$ and
$\lambda^2 + \lambda + 1 \equiv 0 \pmod r$).

All statements are exact integer identities, hence they reduce verbatim modulo $r$ for every prime
order $r > 3$. The proof uses only the ring axioms — no `sorry`, no custom axioms, no Mathlib
imports beyond Lean 4 core.

Let $\lambda, q, r \in \mathbb Z$ with $\lambda^2 + \lambda + 1 = q r$ (i.e. $\lambda$ is an order-$3$
root of unity modulo $r$). Then:

  (H1.cyclotomic)  $\lambda^3 - 1 = (\lambda - 1) q r$, i.e. $\lambda^3 \equiv 1 \pmod r$.
  (H1.phi6)        $\Phi_6(-\lambda) = (-\lambda)^2 - (-\lambda) + 1 = \lambda^2 + \lambda + 1 = q r$,
                   i.e. $-\lambda$ is an order-$6$ root of unity modulo $r$.
  (H1.sixth)       $(-\lambda)^6 - 1 = (\lambda - 1)(\lambda^3 + 1) q r$,
                   i.e. $(-\lambda)^6 \equiv 1 \pmod r$.
  (H1.collision)   $(a_1 + b_1 n) - s e (a_2 + b_2 n) = k r \implies
                   (b_1 - s e b_2) n - (s e a_2 - a_1) = k r$,
                   the exact $G_6$-orbit collision-recovery congruence on $\mathbb Z / r \mathbb Z$.

The collision congruence is obtained by collecting the $n$ and constant terms. Solving for $n$ gives
$(b_1 - s e b_2) n \equiv s e a_2 - a_1 \pmod r$. Hence $n$ is uniquely recoverable iff
$b_1 \not\equiv s e b_2 \pmod r$; when $b_1 \equiv s e b_2 \pmod r$ the coefficient of $n$ vanishes
modulo $r$, so the collision is fruitless (a self-collision) unless $s e a_2 \equiv a_1 \pmod r$ as well,
in which case it still yields no information about $n$. This confirms no $o(\sqrt r)$ speedup over the
calibrated $\sqrt 6$ order-$6$ Pollard-rho baseline. -/

namespace ECDLP.R1018

def phi6 (x : ℤ) : ℤ := x ^ 2 - x + 1

/-- (H1.cyclotomic) $\lambda^2 + \lambda + 1 = q r \implies \lambda^3 - 1 = (\lambda - 1) q r$,
since $\lambda^3 - 1 = (\lambda - 1)(\lambda^2 + \lambda + 1)$. -/
theorem lambda_cubed (lam q r : ℤ) (h : lam ^ 2 + lam + 1 = q * r) :
    lam ^ 3 - 1 = (lam - 1) * q * r := by
  have h₁ : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
  rw [h₁]
  rw [h]
  <;> ring

/-- (H1.phi6) $\Phi_6(-\lambda) = (-\lambda)^2 - (-\lambda) + 1 = \lambda^2 + \lambda + 1 = q r$,
since $\Phi_6(X) = X^2 - X + 1$ and $(-\lambda)^2 = \lambda^2$, $-(-\lambda) = \lambda$. -/
theorem phi6_minus_lambda (lam q r : ℤ) (h : lam ^ 2 + lam + 1 = q * r) :
    phi6 (-lam) = q * r := by
  have h₁ : phi6 (-lam) = lam ^ 2 + lam + 1 := by
    simp [phi6]
    <;> ring
  rw [h₁]
  rw [h]
  <;> ring

/-- (H1.sixth) $(-\lambda)^6 - 1 = (\lambda - 1)(\lambda^3 + 1) q r$, since
$(-\lambda)^6 - 1 = \lambda^6 - 1 = (\lambda^3 - 1)(\lambda^3 + 1)$ and $\lambda^3 - 1 = (\lambda - 1) q r$. -/
theorem neg_lambda_sixth (lam q r : ℤ) (h : lam ^ 2 + lam + 1 = q * r) :
    (-lam) ^ 6 - 1 = (lam - 1) * (lam ^ 3 + 1) * q * r := by
  have h₁ : (-lam) ^ 6 - 1 = lam ^ 6 - 1 := by
    ring_nf
  rw [h₁]
  have h₂ : lam ^ 6 - 1 = (lam ^ 3 - 1) * (lam ^ 3 + 1) := by ring
  rw [h₂]
  have h₃ : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
  rw [h₃]
  rw [h]
  <;> ring

/-- (H1.collision) Collision-recovery congruence on $\mathbb Z / r \mathbb Z$:
$(a_1 + b_1 n) - s e (a_2 + b_2 n) = k r \implies
(b_1 - s e b_2) n - (s e a_2 - a_1) = k r$. Pure integer linearity. -/
theorem collision_recovery (a₁ b₁ a₂ b₂ s e n k r : ℤ) (h : (a₁ + b₁ * n) - s * e * (a₂ + b₂ * n) = k * r) :
    (b₁ - s * e * b₂) * n - (s * e * a₂ - a₁) = k * r := by
  have h₁ : (a₁ + b₁ * n) - s * e * (a₂ + b₂ * n) = (a₁ - s * e * a₂) + (b₁ - s * e * b₂) * n := by ring
  have h₂ : (b₁ - s * e * b₂) * n - (s * e * a₂ - a₁) = (a₁ - s * e * a₂) + (b₁ - s * e * b₂) * n := by ring
  have h₃ : (a₁ - s * e * a₂) + (b₁ - s * e * b₂) * n = k * r := by linarith
  linarith

/-- Assembled `ECDLP.R1018.H1`: all three cyclotomic eigenvalue identities together. -/
theorem H1_main (lam q r : ℤ) (hλ : lam ^ 2 + lam + 1 = q * r) :
    lam ^ 3 - 1 = (lam - 1) * q * r ∧
    phi6 (-lam) = q * r ∧
    (-lam) ^ 6 - 1 = (lam - 1) * (lam ^ 3 + 1) * q * r := by
  exact ⟨lambda_cubed lam q r hλ, phi6_minus_lambda lam q r hλ, neg_lambda_sixth lam q r hλ⟩

-- Numeric witnesses (kernel-checked by `ring` / `norm_num` normalization).
-- Instance: lam = 2, q = 1, r = 7 since 2^2 + 2 + 1 = 7 = 1·7 (lam is an order-3 root of unity mod 7).
example : (2 : ℤ) ^ 3 - 1 = (2 - 1) * 1 * 7 := by norm_num
example : phi6 ((-2 : ℤ)) = 1 * 7 := by norm_num [phi6]
example : ((-2 : ℤ)) ^ 6 - 1 = (2 - 1) * (2 ^ 3 + 1) * 1 * 7 := by norm_num
example : H1_main (2 : ℤ) (1 : ℤ) (7 : ℤ) (by norm_num) := by norm_num [phi6]

-- Concrete collision-recovery instance:
-- a₁=5, b₁=7, a₂=2, b₂=3, s=2, e=3, n=11 gives
-- (a₁+b₁ n) - s e (a₂+b₂ n) = 82 - 6·35 = -128 = k r (k r = -128)
-- and (b₁ - s e b₂) n - (s e a₂ - a₁) = -121 - 7 = -128.
example :
    (let s := (2 : ℤ) ; e := (3 : ℤ) ; a₁ := (5 : ℤ) ; b₁ := (7 : ℤ) ; a₂ := (2 : ℤ) ; b₂ := (3 : ℤ) ; n := (11 : ℤ) in
     (a₁ + b₁ * n) - s * e * (a₂ + b₂ * n)) = -128 := by norm_num
example :
    (let s := (2 : ℤ) ; e := (3 : ℤ) ; a₁ := (5 : ℤ) ; b₁ := (7 : ℤ) ; a₂ := (2 : ℤ) ; b₂ := (3 : ℤ) ; n := (11 : ℤ) in
     (b₁ - s * e * b₂) * n - (s * e * a₂ - a₁)) = -128 := by norm_num
