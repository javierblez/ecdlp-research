import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B12F_1

/-- Gallant-Lambert-Vanstone (CRYPTO 2001) 2D Babai scalar decomposition over `ℤ`:
    given short kernel basis `v1 = (a1, b1)`, `v2 = (a2, b2)` (`a1*b2 - a2*b1 = n > 0`,
    `n ∣ a1 + λ*b1`, `n ∣ a2 + λ*b2`), rounding `c1 ≈ b2*k/n`, `c2 ≈ -b1*k/n` to within `1/2`
    gives `k1 = k - c1*a1 - c2*a2`, `k2 = -c1*b1 - c2*b2` satisfying:
    (1) `n ∣ (k1 + λ*k2 - k)` (exact scalar reconstruction `k1•P + k2•φ(P) = k•P`), and
    (2) `2 * |k1| ≤ |a1| + |a2|` and `2 * |k2| ≤ |b1| + |b2|` (tight half-width GLV bounds!). -/
theorem glv_babai_decomp_and_bound (n lam a1 b1 a2 b2 k c1 c2 : ℤ)
    (hn : 0 < n)
    (hdet : a1 * b2 - a2 * b1 = n)
    (hker1 : n ∣ a1 + lam * b1)
    (hker2 : n ∣ a2 + lam * b2)
    (he1 : -(n) ≤ 2 * (b2 * k - n * c1) ∧ 2 * (b2 * k - n * c1) ≤ n)
    (he2 : -(n) ≤ 2 * (-b1 * k - n * c2) ∧ 2 * (-b1 * k - n * c2) ≤ n) :
    let k1 := k - c1 * a1 - c2 * a2
    let k2 := -c1 * b1 - c2 * b2
    n ∣ (k1 + lam * k2 - k) ∧
    2 * |k1| ≤ |a1| + |a2| ∧
    2 * |k2| ≤ |b1| + |b2| := by
  dsimp only
  set k1 : ℤ := k - c1 * a1 - c2 * a2
  set k2 : ℤ := -c1 * b1 - c2 * b2
  set e1 : ℤ := b2 * k - n * c1
  set e2 : ℤ := -b1 * k - n * c2
  have hk1_id : n * (2 * k1) = (2 * e1) * a1 + (2 * e2) * a2 := by
    dsimp only [k1, e1, e2]
    calc n * (2 * (k - c1 * a1 - c2 * a2))
        = (a1 * b2 - a2 * b1) * (2 * k) - 2 * n * (c1 * a1 + c2 * a2) := by rw [hdet]; ring
      _ = (2 * (b2 * k - n * c1)) * a1 + (2 * (-b1 * k - n * c2)) * a2 := by ring
  have hk2_id : n * (2 * k2) = (2 * e1) * b1 + (2 * e2) * b2 := by
    dsimp only [k2, e1, e2]
    ring
  have hmul_bound : ∀ (x A : ℤ), -n ≤ x → x ≤ n → -(n * |A|) ≤ x * A ∧ x * A ≤ n * |A| := by
    intro x A hx1 hx2
    by_cases hA : 0 ≤ A
    · rw [abs_of_nonneg hA]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [abs_of_neg (lt_of_not_ge hA)]; exact ⟨by nlinarith, by nlinarith⟩
  have hlin_bound : ∀ (u A B : ℤ), n * (2 * u) = (2 * e1) * A + (2 * e2) * B →
      2 * |u| ≤ |A| + |B| := by
    intro u A B hid
    have h1 := hmul_bound (2 * e1) A he1.1 he1.2
    have h2 := hmul_bound (2 * e2) B he2.1 he2.2
    have hlo : -(n * (|A| + |B|)) ≤ n * (2 * u) := by linarith
    have hhi : n * (2 * u) ≤ n * (|A| + |B|) := by linarith
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]; nlinarith
    · rw [abs_of_neg (lt_of_not_ge hu)]; nlinarith
  refine ⟨?_, hlin_bound k1 a1 a2 hk1_id, hlin_bound k2 b1 b2 hk2_id⟩
  obtain ⟨q1, hq1⟩ := hker1
  obtain ⟨q2, hq2⟩ := hker2
  refine ⟨-(c1 * q1 + c2 * q2), ?_⟩
  calc k1 + lam * k2 - k
      = -(c1 * (a1 + lam * b1) + c2 * (a2 + lam * b2)) := by dsimp only [k1, k2]; ring
    _ = -(c1 * (n * q1) + c2 * (n * q2)) := by rw [hq1, hq2]
    _ = n * -(c1 * q1 + c2 * q2) := by ring

end B12F_1
