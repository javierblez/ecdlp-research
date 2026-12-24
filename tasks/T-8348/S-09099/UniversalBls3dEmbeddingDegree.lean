import Mathlib.Tactic

/-!
# T-8348 companion: universal BLS-3d cyclotomic divisibility r | (p^(2d)+p^d+1)

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R402J0`
proving `ECDLP.R402J0.H3`: for all `d : ℕ`, `u, p, r : ℤ` with
`3*r = (3u+1)^(2d) + (3u+1)^d + 1` and `p = 9*u^2*r + 3u + 1`,
`r | (p^(2d) + p^d + 1)` and
`p^(3d) - 1 = (p^d - 1)*(p^(2d) + p^d + 1)`.
-/

namespace ECDLP.R402J0

/-- BLS-3d seed parameter `x(u) = 3*u + 1`. -/
def bls3X (u : ℤ) : ℤ := 3 * u + 1

/-- BLS-3d base-field prime polynomial `p(u,r) = 9*u^2*r + x`. -/
def bls3P (u r : ℤ) : ℤ := 9 * u ^ 2 * r + bls3X u

/-- **T-8348 target theorem `ECDLP.R402J0.H3`**: universal BLS-3d cyclotomic
divisibility and factorization for all `d : ℕ`. -/
theorem H3 (d : ℕ) (u p r : ℤ)
    (h3r : 3 * r = (3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d + 1)
    (hp : p = bls3P u r) :
    r ∣ (p ^ (2 * d) + p ^ d + 1) ∧
    p ^ (3 * d) - 1 = (p ^ d - 1) * (p ^ (2 * d) + p ^ d + 1) := by
  have hxr : r ∣ ((3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d + 1) := by
    refine ⟨3, ?_⟩
    linarith
  have hp_eq : p - (3 * u + 1) = 9 * u ^ 2 * r := by
    rw [hp]
    dsimp only [bls3P, bls3X]
    ring
  have hmod : p ≡ 3 * u + 1 [ZMOD r] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-9 * u ^ 2, by linarith⟩
  have hphi : p ^ (2 * d) + p ^ d + 1 ≡
      (3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d + 1 [ZMOD r] := by
    have h2 : p ^ (2 * d) ≡ (3 * u + 1) ^ (2 * d) [ZMOD r] := hmod.pow (2 * d)
    have hd : p ^ d ≡ (3 * u + 1) ^ d [ZMOD r] := hmod.pow d
    exact (h2.add hd).add (Int.ModEq.refl 1)
  have hzero : (3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d + 1 ≡ 0 [ZMOD r] :=
    Int.modEq_zero_iff_dvd.mpr hxr
  have hdvd : r ∣ (p ^ (2 * d) + p ^ d + 1) :=
    Int.modEq_zero_iff_dvd.mp (hphi.trans hzero)
  have h2 : p ^ (2 * d) = (p ^ d) ^ 2 := by
    rw [show 2 * d = d + d by omega, pow_add, sq]
  have h3 : p ^ (3 * d) = (p ^ d) ^ 3 := by
    rw [show 3 * d = d + (2 * d) by omega, pow_add, h2]
    ring
  refine ⟨hdvd, ?_⟩
  rw [h3, h2]
  ring

/-- Congruence form of the BLS-3d cyclotomic divisibility. -/
theorem H3_phi_modEq (d : ℕ) (u p r : ℤ)
    (h3r : 3 * r = (3 * u + 1) ^ (2 * d) + (3 * u + 1) ^ d + 1)
    (hp : p = bls3P u r) :
    p ^ (2 * d) + p ^ d + 1 ≡ 0 [ZMOD r] :=
  Int.modEq_zero_iff_dvd.mpr (H3 d u p r h3r hp).1

end ECDLP.R402J0
