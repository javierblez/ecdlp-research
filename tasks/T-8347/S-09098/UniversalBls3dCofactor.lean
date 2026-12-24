import Mathlib.Tactic

/-!
# T-8347 companion: universal BLS-3d G_1 cofactor 9u^2 and coprimality u | (r-1)

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R402J0`
proving `ECDLP.R402J0.H2`: for all `d : ℕ` and `u, r : ℤ` with
`3*r = (3u+1)^(2d) + (3u+1)^d + 1`, setting `x = 3u+1`,
`p = 9u^2*r + x`, `t = x + 1`, one has `p + 1 - t = 9u^2*r` and
`u | (r - 1)` (certifying `gcd(r,u)=1` for every `d,u`).
-/

namespace ECDLP.R402J0

/-- BLS-3d seed parameter `x(u) = 3*u + 1`. -/
def bls3X (u : ℤ) : ℤ := 3 * u + 1

/-- BLS-3d base-field prime polynomial `p(u,r) = 9*u^2*r + x`. -/
def bls3P (u r : ℤ) : ℤ := 9 * u ^ 2 * r + bls3X u

/-- BLS-3d Frobenius trace `t(u) = x + 1`. -/
def bls3T (u : ℤ) : ℤ := bls3X u + 1

/-- **T-8347 target theorem `ECDLP.R402J0.H2`**: BLS-3d G_1 cofactor
factorization `p + 1 - t = 9*u^2*r` and universal coprimality `u | (r - 1)`. -/
theorem H2 (d : ℕ) (u r : ℤ)
    (h : 3 * r = (3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d + 1) :
    bls3P u r + 1 - bls3T u = 9 * u ^ 2 * r ∧
    u ∣ (r - 1) := by
  constructor
  · dsimp only [bls3P, bls3T, bls3X]
    ring
  · have hx : (3 * u + 1) ≡ 1 [ZMOD 3 * u] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      ring
    have hpow2 : (3 * u + 1) ^ (2 * d) ≡ 1 [ZMOD 3 * u] := by
      simpa using hx.pow (2 * d)
    have hpowd : (3 * u + 1) ^ d ≡ 1 [ZMOD 3 * u] := by
      simpa using hx.pow d
    have hsum : (3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d + 1 ≡ 3 [ZMOD 3 * u] := by
      have h12 : (3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d ≡ 2 [ZMOD 3 * u] := by
        simpa using hpow2.add hpowd
      simpa using h12.add (Int.ModEq.refl (1 : ℤ))
    have hr : 3 * r ≡ 3 [ZMOD 3 * u] := by
      rw [h]
      exact hsum
    have h3u' : (3 * u) ∣ 3 * (r - 1) := by
      have hneg : (3 * u) ∣ -(3 * r - 3) := by
        have heq : -(3 * r - 3) = 3 - 3 * r := by ring
        rw [heq]
        exact Int.modEq_iff_dvd.mp hr
      have hpos : (3 * u) ∣ 3 * r - 3 := dvd_neg.mp hneg
      have heq : 3 * (r - 1) = 3 * r - 3 := by ring
      rwa [heq]
    rcases h3u' with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hcancel : 3 * (r - 1) = 3 * (u * q) := by
      rw [hq]
      ring
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hcancel

/-- Explicit cofactor factorization using the defined BLS-3d polynomials. -/
theorem H2_cofactor_identity (d : ℕ) (u r : ℤ)
    (h : 3 * r = (3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d + 1) :
    bls3P u r + 1 - bls3T u = 9 * u ^ 2 * r :=
  (H2 d u r h).1

/-- Coprimality consequence: if also `3 ∤ u`, then `IsCoprime (bls3R) u`
follows from `u | (r - 1)`; here we expose the exact divisor `u | (r - 1)`. -/
theorem H2_u_dvd_r_sub_one (d : ℕ) (u r : ℤ)
    (h : 3 * r = (3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d + 1) :
    u ∣ (r - 1) :=
  (H2 d u r h).2

end ECDLP.R402J0
