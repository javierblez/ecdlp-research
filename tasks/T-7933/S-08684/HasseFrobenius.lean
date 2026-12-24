import Mathlib

/-!
# T-7933 (Hasse-Frobenius.1): Hasse positivity and extension-order factorizations

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the Lucas-Frobenius
trace recurrence `T_0 = 2`, `T_1 = t`, `T_{m+2} = t T_{m+1} - p T_m` and the
resulting extension-field order factorizations:
- `hasse_order_pos`: if `t^2 ≤ 4p` and `2 ≤ p`, then `p + 1 - t > 0`;
- `hasse_twist_product_bound`: `(p+1-t)(p+1+t) = (p+1)^2 - t^2` lies between
  `(p-1)^2` and `(p+1)^2` under Hasse's bound;
- `frob_ext2_order_factor`: `p^2 + 1 - T_2 = (p+1-t)(p+1+t)`;
- `frob_ext3_order_factor`: `p^3 + 1 - T_3 = (p+1-t)(p^2 + pt + t^2 + t - p + 1)`;
- `frob_ext4_order_factor` (required extension):
  `p^4 + 1 - T_4 = (p^2 + 1 - T_2)(p^2 + 1 + T_2)`.
-/

namespace HasseFrobenius

/-- Lucas-Frobenius trace recurrence for the eigenvalues `α, β` with
`α + β = t` and `αβ = p`: `T_0 = 2`, `T_1 = t`,
`T_{m+2} = t * T_{m+1} - p * T_m`. -/
def frobTrace (p t : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | m + 2 => t * frobTrace p t (m + 1) - p * frobTrace p t m

@[simp] theorem frobTrace_zero (p t : ℤ) : frobTrace p t 0 = 2 := rfl
@[simp] theorem frobTrace_one (p t : ℤ) : frobTrace p t 1 = t := rfl

/-- `T_2 = t^2 - 2p`. -/
theorem frobTrace_two (p t : ℤ) : frobTrace p t 2 = t ^ 2 - 2 * p := by
  simp only [frobTrace]; ring

/-- `T_3 = t^3 - 3pt`. -/
theorem frobTrace_three (p t : ℤ) : frobTrace p t 3 = t ^ 3 - 3 * p * t := by
  simp only [frobTrace]; ring

/-- `T_4 = t^4 - 4pt^2 + 2p^2`. -/
theorem frobTrace_four (p t : ℤ) :
    frobTrace p t 4 = t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2 := by
  simp only [frobTrace]; ring

/-- Hasse positivity: if `2 ≤ p` and `t^2 ≤ 4p`, then the group order
`N = p + 1 - t` is strictly positive. -/
theorem hasse_order_pos {p t : ℤ} (hp : 2 ≤ p) (ht : t ^ 2 ≤ 4 * p) :
    0 < p + 1 - t := by
  by_contra hle
  have hle' : p + 1 ≤ t := by omega
  have hsq : (p + 1) ^ 2 ≤ t ^ 2 := by
    have hppos : 0 ≤ p + 1 := by omega
    have hlepos : 0 ≤ t := by omega
    nlinarith
  have hgap : (p - 1) ^ 2 = (p + 1) ^ 2 - 4 * p := by ring
  have hpos : 0 < (p - 1) ^ 2 := by
    have : 1 ≤ p - 1 := by omega
    nlinarith [sq_nonneg (p - 1)]
  omega

/-- Hasse twist-product bound: for `t^2 ≤ 4p`, the product
`#E · #E^twist = (p+1-t)(p+1+t) = (p+1)^2 - t^2` lies in
`[(p-1)^2, (p+1)^2]`. -/
theorem hasse_twist_product_bound (p t : ℤ) (ht : t ^ 2 ≤ 4 * p) :
    (p + 1 - t) * (p + 1 + t) = (p + 1) ^ 2 - t ^ 2 ∧
    (p - 1) ^ 2 ≤ (p + 1 - t) * (p + 1 + t) ∧
    (p + 1 - t) * (p + 1 + t) ≤ (p + 1) ^ 2 := by
  have heq : (p + 1 - t) * (p + 1 + t) = (p + 1) ^ 2 - t ^ 2 := by ring
  have hleft : (p - 1) ^ 2 ≤ (p + 1) ^ 2 - t ^ 2 := by
    have : (p + 1) ^ 2 - 4 * p = (p - 1) ^ 2 := by ring
    omega
  have hright : (p + 1) ^ 2 - t ^ 2 ≤ (p + 1) ^ 2 := by
    have : 0 ≤ t ^ 2 := sq_nonneg t
    omega
  exact ⟨heq, by rw [heq]; exact hleft, by rw [heq]; exact hright⟩

/-- `F_{p^2}` order factorization:
`p^2 + 1 - T_2 = (p + 1 - t) * (p + 1 + t)`. -/
theorem frob_ext2_order_factor (p t : ℤ) :
    p ^ 2 + 1 - frobTrace p t 2 = (p + 1 - t) * (p + 1 + t) := by
  rw [frobTrace_two]
  ring

/-- `F_{p^3}` order factorization:
`p^3 + 1 - T_3 = (p + 1 - t) * (p^2 + p*t + t^2 + t - p + 1)`. -/
theorem frob_ext3_order_factor (p t : ℤ) :
    p ^ 3 + 1 - frobTrace p t 3 =
      (p + 1 - t) * (p ^ 2 + p * t + t ^ 2 + t - p + 1) := by
  rw [frobTrace_three]
  ring

/-- **Required `F_{p^4}` order factorization**:
`p^4 + 1 - T_4 = (p^2 + 1 - T_2) * (p^2 + 1 + T_2)`. -/
theorem frob_ext4_order_factor (p t : ℤ) :
    p ^ 4 + 1 - frobTrace p t 4 =
      (p ^ 2 + 1 - frobTrace p t 2) * (p ^ 2 + 1 + frobTrace p t 2) := by
  rw [frobTrace_four, frobTrace_two]
  ring

/-- Explicit expanded form of the `F_{p^4}` order. -/
theorem frob_ext4_order_factor_expanded (p t : ℤ) :
    p ^ 4 + 1 - frobTrace p t 4 =
      (p + 1 - t) * (p + 1 + t) * (p ^ 2 + 1 + t ^ 2 - 2 * p) := by
  rw [frobTrace_four]
  ring

/-- Bundled Hasse-Frobenius package. -/
theorem hasse_frobenius_bundle :
    (∀ p t : ℤ, 2 ≤ p → t ^ 2 ≤ 4 * p → 0 < p + 1 - t) ∧
    (∀ p t : ℤ, t ^ 2 ≤ 4 * p →
      (p + 1 - t) * (p + 1 + t) = (p + 1) ^ 2 - t ^ 2 ∧
      (p - 1) ^ 2 ≤ (p + 1 - t) * (p + 1 + t) ∧
      (p + 1 - t) * (p + 1 + t) ≤ (p + 1) ^ 2) ∧
    (∀ p t : ℤ, p ^ 2 + 1 - frobTrace p t 2 = (p + 1 - t) * (p + 1 + t)) ∧
    (∀ p t : ℤ, p ^ 3 + 1 - frobTrace p t 3 =
      (p + 1 - t) * (p ^ 2 + p * t + t ^ 2 + t - p + 1)) ∧
    (∀ p t : ℤ, p ^ 4 + 1 - frobTrace p t 4 =
      (p ^ 2 + 1 - frobTrace p t 2) * (p ^ 2 + 1 + frobTrace p t 2)) :=
  ⟨@hasse_order_pos, hasse_twist_product_bound, frob_ext2_order_factor,
    frob_ext3_order_factor, frob_ext4_order_factor⟩

end HasseFrobenius
