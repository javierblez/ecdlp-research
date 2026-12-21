import Mathlib.Tactic

/-!
# Elliptic Curve Weil Zeta-Polynomial, Functional Equation, and Twist Order Identities (D-05)

Original Lean 4 + Mathlib formalization of the exact algebraic laws of the
elliptic-curve zeta-function numerator `L(T) = 1 - t*T + q*T^2`:

1. `weil_poly_orders`: `L(1) = q + 1 - t` (`#E(F_q)`) and `L(-1) = q + 1 + t` (`#E'(F_q)`).
2. `weil_functional_eq`: over any `Field F` with `q ≠ 0, T ≠ 0`,
   `q * T^2 * L(1 / (q * T)) = L(T)` (exact functional equation of the zeta function).
3. `weil_hasse_disc_nonpos`: if `α, β : ℝ` satisfy `α + β = t`, `α * β = q`, and
   `t^2 ≤ 4 * q`, then `(α - β)^2 ≤ 0`, forcing `α = β` whenever real Frobenius roots occur.
4. `weil_maximal_minimal_orders`: for `q = s^2` and `t = -2*s`, `#E(F_q) = (s + 1)^2`
   and `#E'(F_q) = (s - 1)^2` (maximal/minimal Hasse-Weil curves).
5. `weil_supersingular_zero_trace`: when `t = 0`, `#E(F_q) = #E'(F_q) = q + 1` and
   `#E(F_{q^2}) = (q + 1)^2` (with `t_2 = t^2 - 2*q = -2*q`).
6. `weil_cubic_trace_divides`: `t_3 = t^3 - 3*q*t` satisfies `t ∣ t_3` and
   `(q + 1 - t) ∣ (q^3 + 1 - t_3)` identically over any `CommRing R`!
-/

namespace FrobeniusTwistWeil

/-- Elliptic-curve zeta-function numerator `L(T) = 1 - t*T + q*T^2`. -/
def weilL {R : Type*} [CommRing R] (q t T : R) : R :=
  1 - t * T + q * T ^ 2

/-- **1. Evaluation at `±1` recovers `#E(F_q)` and its quadratic twist `#E'(F_q)`**. -/
theorem weil_poly_orders {R : Type*} [CommRing R] (q t : R) :
    weilL q t 1 = q + 1 - t ∧ weilL q t (-1) = q + 1 + t := by
  unfold weilL
  constructor <;> ring

/-- **2. Exact functional equation of the elliptic-curve zeta polynomial**. -/
theorem weil_functional_eq {F : Type*} [Field F] {q t T : F}
    (hq : q ≠ 0) (hT : T ≠ 0) :
    q * T ^ 2 * weilL q t (1 / (q * T)) = weilL q t T := by
  unfold weilL
  field_simp [hq, hT]
  ring

/-- **3. Hasse bound forces complex-conjugate Frobenius roots** (real only at `α = β`). -/
theorem weil_hasse_disc_nonpos {α β q t : ℝ}
    (hsum : α + β = t) (hprod : α * β = q) (hhasse : t ^ 2 ≤ 4 * q) :
    α = β := by
  have hsq : (α - β) ^ 2 = t ^ 2 - 4 * q := by
    rw [← hsum, ← hprod]; ring
  have h0 : (α - β) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- **4. Maximal and minimal Hasse-Weil curve orders** for `q = s^2, t = -2s`. -/
theorem weil_maximal_minimal_orders {R : Type*} [CommRing R] (s : R) :
    weilL (s ^ 2) (-2 * s) 1 = (s + 1) ^ 2 ∧
      weilL (s ^ 2) (-2 * s) (-1) = (s - 1) ^ 2 := by
  unfold weilL
  constructor <;> ring

/-- **5. Zero-trace supersingular curve orders** over `F_q` and `F_{q^2}`. -/
theorem weil_supersingular_zero_trace {R : Type*} [CommRing R] (q : R) :
    weilL q 0 1 = q + 1 ∧
      weilL q 0 (-1) = q + 1 ∧
      (q ^ 2 + 1) - (0 ^ 2 - 2 * q) = (q + 1) ^ 2 := by
  unfold weilL
  refine ⟨by ring, by ring, by ring⟩

/-- **6. Cubic Frobenius extension trace and order divisibility**. -/
theorem weil_cubic_trace_divides {R : Type*} [CommRing R] (q t : R) :
    let t3 := t ^ 3 - 3 * q * t
    t ∣ t3 ∧ (q + 1 - t) ∣ (q ^ 3 + 1 - t3) := by
  dsimp only
  constructor
  · exact ⟨t ^ 2 - 3 * q, by ring⟩
  · exact ⟨q ^ 2 + q * t + t ^ 2 - q + t + 1, by ring⟩

end FrobeniusTwistWeil
