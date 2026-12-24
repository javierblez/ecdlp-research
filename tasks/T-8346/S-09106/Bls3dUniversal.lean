import Mathlib.Tactic

/-!
# T-8346: Universal odd-embedding-degree BLS-$3 d$ integrality and Cornacchia CM norm

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R402J0`.

For every $d \in \mathbb{N}$ and $u \in \mathbb{Z}$ with $x = 3 u + 1$:
  * `3 ∣ (x^(2d) + x^d + 1)` (BLS-$3 d$ order integrality), and
  * whenever `3 * r = x^(2d) + x^d + 1`,
    `4 * (9 * u^2 * r + x) - (x + 1)^2 = 3 * (u * (2 * x^d + 1))^2`
    (universal $D = 3$, $j = 0$ Cornacchia CM norm identity).

This unifies BLS3 ($d = 1$), BLS9 ($d = 3$), BLS15 ($d = 5$), BLS21 ($d = 7$),
and every odd embedding-degree member of the BLS-$3 d$ tower simultaneously.
-/

namespace ECDLP.R402J0

/-- BLS-$3 d$ seed parameter $x(u) = 3 u + 1$. -/
def bls3dX (u : ℤ) : ℤ := 3 * u + 1

/-- **T-8346 target theorem `ECDLP.R402J0.H1`**: for all $d \in \mathbb{N}$ and
$u \in \mathbb{Z}$ with $x = 3 u + 1$, the BLS-$3 d$ order polynomial
$x^{2d} + x^d + 1$ is divisible by $3$, and conditional on
$3 r = x^{2d} + x^d + 1$ the Cornacchia $D = 3$ CM norm identity
$4 (9 u^2 r + x) - (x + 1)^2 = 3 (u (2 x^d + 1))^2$ holds. -/
theorem H1 (d : ℕ) (u : ℤ) :
    let x : ℤ := 3 * u + 1
    3 ∣ (x ^ (2 * d) + x ^ d + 1) ∧
    (∀ r : ℤ, 3 * r = x ^ (2 * d) + x ^ d + 1 →
      4 * (9 * u ^ 2 * r + x) - (x + 1) ^ 2 =
        3 * (u * (2 * x ^ d + 1)) ^ 2) := by
  intro x
  have hpow : x ^ (2 * d) = (x ^ d) ^ 2 := by
    rw [show 2 * d = d + d by omega, pow_add]
    ring
  have hxd : x ^ d ≡ 1 [ZMOD 3] := by
    have hx1 : x ≡ 1 [ZMOD 3] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-u, ?_⟩
      dsimp only [x]
      ring
    simpa using hx1.pow d
  have hdvd : 3 ∣ (x ^ (2 * d) + x ^ d + 1) := by
    have h2 : x ^ (2 * d) ≡ 1 [ZMOD 3] := by
      rw [hpow]
      simpa using hxd.pow 2
    have hsum : x ^ (2 * d) + x ^ d + 1 ≡ 0 [ZMOD 3] := by
      have hadd : x ^ (2 * d) + x ^ d + 1 ≡ 1 + 1 + 1 [ZMOD 3] :=
        (h2.add hxd).add (Int.ModEq.refl 1)
      have hzero : (1 + 1 + 1 : ℤ) ≡ 0 [ZMOD 3] := by norm_num
      exact hadd.trans hzero
    exact Int.modEq_zero_iff_dvd.mp hsum
  refine ⟨hdvd, ?_⟩
  intro r hr
  calc
    4 * (9 * u ^ 2 * r + x) - (x + 1) ^ 2
        = 12 * u ^ 2 * (3 * r) + 4 * x - (x + 1) ^ 2 := by ring
    _ = 12 * u ^ 2 * (x ^ (2 * d) + x ^ d + 1) + 4 * x - (x + 1) ^ 2 := by
          rw [hr]
    _ = 12 * u ^ 2 * ((x ^ d) ^ 2 + x ^ d + 1) + 4 * x - (x + 1) ^ 2 := by
          rw [hpow]
    _ = 3 * (u * (2 * x ^ d + 1)) ^ 2 := by
          dsimp only [x]
          ring

/-- Unconditional universal $D = 3$ Cornacchia CM norm identity with
$p = 9 u^2 r + x$ and $t = x + 1$. -/
theorem bls3d_cornacchia (d : ℕ) (u r : ℤ)
    (hr : 3 * r = bls3dX u ^ (2 * d) + bls3dX u ^ d + 1) :
    4 * (9 * u ^ 2 * r + bls3dX u) - (bls3dX u + 1) ^ 2 =
      3 * (u * (2 * bls3dX u ^ d + 1)) ^ 2 := by
  simpa [bls3dX] using (H1 d u).2 r (by simpa [bls3dX] using hr)

/-- Exact factorization of the $d = 5$ (BLS15) order numerator:
$x^{10} + x^5 + 1 = 3 (3 u^2 + 3 u + 1) \Phi_{15}(x)$ for $x = 3 u + 1$. -/
theorem bls3d_d5_order_factor (u : ℤ) :
    bls3dX u ^ 10 + bls3dX u ^ 5 + 1 =
      3 * (3 * u ^ 2 + 3 * u + 1) *
        (bls3dX u ^ 8 - bls3dX u ^ 7 + bls3dX u ^ 5 - bls3dX u ^ 4 +
          bls3dX u ^ 3 - bls3dX u + 1) := by
  dsimp only [bls3dX]
  ring

/-- Exact factorization of the $d = 7$ (BLS21) order numerator:
$x^{14} + x^7 + 1 = 3 (3 u^2 + 3 u + 1) \Phi_{21}(x)$ for $x = 3 u + 1$. -/
theorem bls3d_d7_order_factor (u : ℤ) :
    bls3dX u ^ 14 + bls3dX u ^ 7 + 1 =
      3 * (3 * u ^ 2 + 3 * u + 1) *
        (bls3dX u ^ 12 - bls3dX u ^ 11 + bls3dX u ^ 9 - bls3dX u ^ 8 +
          bls3dX u ^ 6 - bls3dX u ^ 4 + bls3dX u ^ 3 - bls3dX u + 1) := by
  dsimp only [bls3dX]
  ring

end ECDLP.R402J0
