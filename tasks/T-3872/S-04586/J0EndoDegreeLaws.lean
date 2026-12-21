import Mathlib.Tactic

/-!
# Endomorphism Degree Laws on `j = 0` Curves `End(E_b) = ℤ[ω]` (D-06/D-07)

Original Lean 4 + Mathlib formalization of the exact algebraic degree function
`deg(a + b*ω) = a^2 - a*b + b^2` on the `j = 0` CM endomorphism ring (`T-0104`):

1. `deg_mul`: exact multiplicativity `deg(α * β) = deg(α) * deg(β)`.
2. `deg_pos_of_ne_zero`: every nonzero endomorphism `α ≠ (0, 0)` has `deg(α) ≥ 1`.
3. `deg_int_scalar`: for integer multiplication `[n] = (n, 0)`, `deg([n]) = n^2`
   (matching the elliptic-curve theorem `deg([n]) = n^2`!).
4. `deg_units_eq_one`: `deg(α) = 1` holds for all 6 automorphisms `±1, ±ω, ±ω^2`.
5. `deg_ramified_three`: `deg(1 - ω) = 3` and `deg((1 - ω)^k) = 3^k` (tower of
   degree-`3^k` endomorphisms on `j = 0` curves!).
6. `deg_frob_minus_one_eq_card`: for Frobenius `π` with `deg(π) = p` and
   `Tr(π) = t`, `deg(π - 1) = p + 1 - t` (`#E(F_p)`) and `deg(π + 1) = p + 1 + t`
   (`#E'(F_p)`), and `deg(π - m) = p + m^2 - m * t`!
-/

namespace J0EndoDegreeLaws

/-- Eisenstein multiplication. -/
def eMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Endomorphism degree `deg(a + b*ω) = a^2 - a*b + b^2`. -/
def eDeg {R : Type*} [CommRing R] (x : R × R) : R :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- **1. Multiplicativity of endomorphism degree**: `deg(α * β) = deg(α) * deg(β)`. -/
theorem deg_mul {R : Type*} [CommRing R] (α β : R × R) :
    eDeg (eMul α β) = eDeg α * eDeg β := by
  unfold eDeg eMul; ring

/-- **2. Positivity**: every nonzero endomorphism has degree `≥ 1`. -/
theorem deg_pos_of_ne_zero {α : ℤ × ℤ} (hne : α ≠ (0, 0)) :
    1 ≤ eDeg α := by
  have hnn : 0 ≤ eDeg α := by unfold eDeg; nlinarith [sq_nonneg (2 * α.1 - α.2), sq_nonneg α.2]
  by_contra h
  have h0 : eDeg α = 0 := by omega
  unfold eDeg at h0
  have hb2 : α.2 ^ 2 = 0 := by nlinarith [sq_nonneg (2 * α.1 - α.2), sq_nonneg α.2]
  have hb : α.2 = 0 := sq_eq_zero_iff.mp hb2
  have ha2 : α.1 ^ 2 = 0 := by rw [hb] at h0; linarith
  have ha : α.1 = 0 := sq_eq_zero_iff.mp ha2
  exact hne (Prod.ext ha hb)

/-- **3. Degree of multiplication-by-`n` map**: `deg([n]) = n^2`. -/
theorem deg_int_scalar {R : Type*} [CommRing R] (n : R) :
    eDeg (n, 0) = n ^ 2 := by
  unfold eDeg; ring

/-- **4. All 6 automorphisms in `G_6` have degree `1`**. -/
theorem deg_units_eq_one {R : Type*} [CommRing R] :
    eDeg ((1 : R), 0) = 1 ∧ eDeg ((-1 : R), 0) = 1 ∧
      eDeg ((0 : R), 1) = 1 ∧ eDeg ((0 : R), -1) = 1 ∧
      eDeg ((1 : R), 1) = 1 ∧ eDeg ((-1 : R), -1) = 1 := by
  unfold eDeg
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **5. Degree tower of `(1 - ω)^k`**: `deg((1 - ω)^k) = 3^k`. -/
theorem deg_ramified_three :
    let ePow : ℕ → ℤ × ℤ := fun k => Nat.rec (1, 0) (fun _ acc => eMul (1, -1) acc) k
    ∀ k : ℕ, eDeg (ePow k) = 3 ^ k := by
  intro ePow k
  induction k with
  | zero => simp [ePow, eDeg]
  | succ n ih =>
    change eDeg (eMul (1, -1) (ePow n)) = 3 ^ (n + 1)
    rw [deg_mul, ih, show eDeg ((1 : ℤ), -1) = 3 by unfold eDeg; norm_num, pow_succ']

/-- **6. General Frobenius shift degree**: `deg(π - m) = p + m^2 - m*t`
(specializing to `#E(F_p)` at `m = 1` and `#E'(F_p)` at `m = -1`). -/
theorem deg_frob_minus_one_eq_card {R : Type*} [CommRing R] {p t π : R}
    (hchar : π ^ 2 - t * π + p = 0) (m : R) :
    (π - m) * ((t - π) - m) = p + m ^ 2 - m * t ∧
      p + (1 : R) ^ 2 - 1 * t = p + 1 - t ∧
      p + (-1 : R) ^ 2 - (-1) * t = p + 1 + t := by
  refine ⟨by linear_combination -hchar, by ring, by ring⟩

end J0EndoDegreeLaws