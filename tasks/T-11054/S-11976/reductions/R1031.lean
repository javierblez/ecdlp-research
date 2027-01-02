import Mathlib.Tactic
open Int

/--!
# T-11054: R1031 Step 1 — $G_6$-orbit minimal polynomial factorization and $u = y^2$ compression (`ECDLP.R1031.H1`)

Zero-`sorry`, zero-custom-axiom Lean 4 formalization of `ECDLP.R1031.H1`. Only `Mathlib.Tactic`
and standard integer arithmetic are used (no custom axioms, no `Mathlib.Polynomial`).

Family parameters (exact, evidence status: verified algebraic identities over `ℤ`):
* $E_b / \mathbb{F}_p : y^2 = x^3 + b$  ($a = 0$, $b \in \mathbb{F}_p^*$), pseudo-Mersenne prime
  $p = 2^k - c \equiv 1 \pmod 3$, prime order $r = \#E_b(\mathbb{F}_p) > 3$, cofactor $h = 1$.
* Order-$3$ endomorphism $\phi(x, y) = (\beta x, y)$ with $\beta^2 + \beta + 1 \equiv 0 \pmod p$.
* Automorphism group $G_6 = \langle -1, \phi \rangle$.

Orbit polynomials (indeterminate quantified as an integer variable):
* $P_{\mathrm{orb}}(X; x, \beta) = (X - x)(X - \beta x)(X - \beta^2 x)$
* $Q_{\mathrm{orb}}(Y; y) = (Y - y)(Y + y)$

`ECDLP.R1031.H1` proves:
1. $P_{\mathrm{orb}}(X) - (X^3 - x^3) = (\beta^2 + \beta + 1)(-xX^2 + \beta x^2 X - (\beta - 1)x^3)$
   exactly, hence $p \mid (\beta^2+\beta+1) \Rightarrow p \mid (P_{\mathrm{orb}}(X) - (X^3 - x^3))$.
2. $Q_{\mathrm{orb}}(Y) = Y^2 - y^2$ for every $Y$.
3. On the curve $y^2 = x^3 + b$ ($p \mid (y^2 - x^3 - b)$),
   $p \mid (P_{\mathrm{orb}}(X) - (X^3 - (y^2 - b)))$.

All statements are exact integer-polynomial identities/divisibilities over `ℤ`; reduction modulo `p`
gives the claimed congruences, so the entire $G_6$-orbit of $(x, y)$ is uniquely compressed to
the single scalar $u = y^2 \in \mathbb{F}_p$.
-/

-- (1a) Exact divisibility / factorization identity for $P_{\mathrm{orb}}$.
--    $(X-x)(X-\beta x)(X-\beta^2 x) - (X^3 - x^3)
--      = (\beta^2+\beta+1) \cdot (-x X^2 + \beta x^2 X - (\beta-1) x^3)$
theorem ECDLP.R1031.H1_porb_identity (X x β : ℤ) :
    (X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - x ^ 3)
    = (β ^ 2 + β + 1) * (-x * X ^ 2 + β * x ^ 2 * X - (β - 1) * x ^ 3) := by
  ring

-- (1b) Divisibility consequence: $p \mid (\beta^2+\beta+1) \Rightarrow p \mid (P_{\mathrm{orb}}(X) - (X^3 - x^3))$.
theorem ECDLP.R1031.H1_porb_divisibility (p X x β : ℤ) (hp : p ∣ (β ^ 2 + β + 1)) :
    p ∣ ((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - x ^ 3)) := by
  have h : ((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - x ^ 3)) =
      (β ^ 2 + β + 1) * (-x * X ^ 2 + β * x ^ 2 * X - (β - 1) * x ^ 3) := by
    rw [ECDLP.R1031.H1_porb_identity]
  rw [h]
  -- If $p$ divides $\beta^2+\beta+1$ then it divides the product $(\beta^2+\beta+1) \cdot S$.
  exact dvd_mul_of_dvd_left hp _

-- (2) $Q_{\mathrm{orb}}(Y) = (Y - y)(Y + y) = Y^2 - y^2$ (difference of squares).
theorem ECDLP.R1031.H1_qorb_identity (Y y : ℤ) :
    (Y - y) * (Y + y) = Y ^ 2 - y ^ 2 := by
  ring

-- (3) Curve consequence: on $y^2 = x^3 + b$ ($p \mid (y^2 - x^3 - b)$),
--     $p \mid (P_{\mathrm{orb}}(X) - (X^3 - (y^2 - b)))$.
theorem ECDLP.R1031.H1_curve_consequence (p X x β y b : ℤ)
    (hp : p ∣ (β ^ 2 + β + 1))
    (hcurve : p ∣ (y ^ 2 - x ^ 3 - b)) :
    p ∣ ((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - (y ^ 2 - b))) := by
  have h₁ : p ∣ ((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - x ^ 3)) :=
    ECDLP.R1031.H1_porb_divisibility p X x β hp
  -- $(X^3 - x^3) - (X^3 - (y^2-b)) = (y^2 - b) - x^3 = y^2 - x^3 - b$, divisible by $p$.
  have h₂ : p ∣ ((X ^ 3 - x ^ 3) - (X ^ 3 - (y ^ 2 - b))) := by
    have h₃ : ((X ^ 3 - x ^ 3) - (X ^ 3 - (y ^ 2 - b))) = (y ^ 2 - b) - x ^ 3 := by ring
    rw [h₃]
    -- $(y^2 - b) - x^3 = y^2 - x^3 - b$, and $p \mid (y^2 - x^3 - b)$ by hypothesis.
    have h₄ : (y ^ 2 - b - x ^ 3 : ℤ) = y ^ 2 - x ^ 3 - b := by ring
    rw [h₄]
    exact hcurve
  -- $p \mid A$ and $p \mid B \Rightarrow p \mid (A + B)$, where the sum telescopes.
  have h₃ : p ∣ (((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - x ^ 3)) +
                ((X ^ 3 - x ^ 3) - (X ^ 3 - (y ^ 2 - b)))) := by
    exact dvd_add h₁ h₂
  have h₄ : (((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - x ^ 3)) +
             ((X ^ 3 - x ^ 3) - (X ^ 3 - (y ^ 2 - b)))) =
              ((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - (y ^ 2 - b))) := by
    ring
  rw [h₄] at h₃
  exact h₃

-- Combined statement of `ECDLP.R1031.H1` with evidence labels.
theorem ECDLP.R1031.H1 (p X x β y b : ℤ)
    (hp : p ∣ (β ^ 2 + β + 1))
    (hcurve : p ∣ (y ^ 2 - x ^ 3 - b)) :
    ( p ∣ ((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - x ^ 3))                      -- H1.(1): orbit minimal-polynomial factorization (verified)
    ∧ (∀ (Y : ℤ), (Y - y) * (Y + y) = Y ^ 2 - y ^ 2)                                        -- H1.(2): $Q_{\mathrm{orb}} = Y^2 - y^2$ (verified)
    ∧ p ∣ ((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - (y ^ 2 - b)))                 -- H1.(3): curve compression consequence (verified)
    ) := by
  constructor
  · -- (1) $p \mid (P_{\mathrm{orb}} - (X^3 - x^3))$
    exact ECDLP.R1031.H1_porb_divisibility p X x β hp
  · constructor
    · -- (2) $Q_{\mathrm{orb}}(Y) = Y^2 - y^2$ for every $Y$
      intro Y
      exact ECDLP.R1031.H1_qorb_identity Y y
    · -- (3) curve consequence
      exact ECDLP.R1031.H1_curve_consequence p X x β y b hp hcurve

-- Main wrapper (`ECDLP.R1031.main` in `reductions/R1031.lean`).
theorem ECDLP.R1031.main (p X x β y b : ℤ)
    (hp : p ∣ (β ^ 2 + β + 1))
    (hcurve : p ∣ (y ^ 2 - x ^ 3 - b)) :
    ( p ∣ ((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - x ^ 3))
    ∧ (∀ (Y : ℤ), (Y - y) * (Y + y) = Y ^ 2 - y ^ 2)
    ∧ p ∣ ((X - x) * (X - β * x) * (X - β ^ 2 * x) - (X ^ 3 - (y ^ 2 - b))) ) := by
  exact ECDLP.R1031.H1 p X x β y b hp hcurve
