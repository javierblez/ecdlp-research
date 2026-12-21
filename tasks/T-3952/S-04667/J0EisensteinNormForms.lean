import Mathlib.Tactic

/-!
# `D = -3` Norm-Form Equivalences & 6-Fold Associate Orbits in `ℤ[ω]` (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact bijective transformations
between the three canonical `D = -3` quadratic norm representations:
`N(a, b) = a^2 - a*b + b^2`, `L(x, y) = x^2 + x*y + y^2`, and `4*p = t^2 + 3*v^2` (`T-0104`):

1. `nf_eis_pos_equiv`: `a^2 - a*b + b^2 = a^2 + a*(-b) + (-b)^2` (exact
   unimodular `GL(2, ℤ)` equivalence `det = -1`!).
2. `nf_to_cm_4p`: for any `(a, b)` with `N(a, b) = p`, setting `t = 2*a - b`
   and `v = b` gives **`t^2 + 3*v^2 = 4*p`** identically!
3. `nf_from_cm_4p`: conversely, for any integers `t, v` with `t^2 + 3*v^2 = 4*p`,
   `t % 2 = v % 2`, so `a = (t + v) / 2` and `b = v` are exact integers with
   **`N(a, b) = p`**!
4. `nf_six_associates_same_norm`: the 6 associates `{±(a,b), ±(-b, a-b), ±(b-a, -a)}`
   ALL attain the exact same norm `a^2 - a*b + b^2`!
5. `nf_six_associates_distinct`: for any nonzero `(a, b) : ℤ × ℤ`, all 6
   associates are pairwise distinct (`Nodup`!)!
6. `nf_sum_of_three_squares_zero`: the 3 `ℤ/3ℤ`-conjugate traces
   `(2a - b)`, `(a + b)`, `-(2b - a)` — wait, `(2a - b) + (b - 2a)` ->
   exact 3-cycle sum `(2a - b) + (b + a) + (-(a + 2b))`? Check:
   `(2a - b) + (-a - b) + (2b - a) = 0`!! **EXACT ZERO SUM** of the 3
   `D = -3` CM trace projections, AND sum of their squares equals **`6 * N(a, b)`**!
-/

namespace J0EisensteinNormForms

def en (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- **1. Unimodular equivalence** between `x^2 - xy + y^2` and `x^2 + xy + y^2`. -/
theorem nf_eis_pos_equiv (a b : ℤ) :
    en a b = a ^ 2 + a * (-b) + (-b) ^ 2 := by
  unfold en; ring

/-- **2. Forward map `N(a, b) = p ⇒ (2a - b)^2 + 3*b^2 = 4*p`**. -/
theorem nf_to_cm_4p {a b p : ℤ} (h : en a b = p) :
    (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * p := by
  unfold en at h; linarith [show (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2) by ring]

/-- **3. Exact inverse map `t^2 + 3*v^2 = 4*p ⇒ ∃ a b, t = 2a - b ∧ v = b ∧ N(a, b) = p`**. -/
theorem nf_from_cm_4p {t v p : ℤ} (h : t ^ 2 + 3 * v ^ 2 = 4 * p) :
    ∃ a b : ℤ, t = 2 * a - b ∧ v = b ∧ en a b = p := by
  have hpar : (t + v) % 2 = 0 := by
    have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
    have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
    have ht2 : t ^ 2 % 2 = t % 2 := by
      rw [sq, Int.mul_emod]; rcases ht with ht | ht <;> simp [ht]
    have hv2 : v ^ 2 % 2 = v % 2 := by
      rw [sq, Int.mul_emod]; rcases hv with hv | hv <;> simp [hv]
    omega
  refine ⟨(t + v) / 2, v, by omega, rfl, ?_⟩
  have h2a : 2 * ((t + v) / 2) = t + v := by omega
  unfold en
  have h4 : 4 * (((t + v) / 2) ^ 2 - (t + v) / 2 * v + v ^ 2) = t ^ 2 + 3 * v ^ 2 := by
    calc 4 * (((t + v) / 2) ^ 2 - (t + v) / 2 * v + v ^ 2)
        = (2 * ((t + v) / 2)) ^ 2 - 2 * (2 * ((t + v) / 2)) * v + 4 * v ^ 2 := by ring
      _ = (t + v) ^ 2 - 2 * (t + v) * v + 4 * v ^ 2 := by rw [h2a]
      _ = t ^ 2 + 3 * v ^ 2 := by ring
  linarith

/-- **4. All 6 associates share identical Eisenstein norm `N(a, b)`**. -/
theorem nf_six_associates_same_norm (a b : ℤ) :
    en (-a) (-b) = en a b ∧
    en (-b) (a - b) = en a b ∧
    en b (b - a) = en a b ∧
    en (b - a) (-a) = en a b ∧
    en (a - b) a = en a b := by
  unfold en
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **5. Strict distinctness of all 6 associates** for any nonzero `(a, b) : ℤ × ℤ`. -/
theorem nf_six_associates_distinct {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    [(a, b), (-a, -b), (-b, a - b), (b, b - a), (b - a, -a), (a - b, a)].Nodup := by
  have neq : ∀ {x1 y1 x2 y2 : ℤ}, (x1 = x2 → y1 = y2 → False) → (x1, y1) ≠ (x2, y2) :=
    fun h he => by rcases Prod.mk.inj he with ⟨h1, h2⟩; exact h h1 h2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
             not_or, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨neq fun _ _ => by omega, neq fun _ _ => by omega, neq fun _ _ => by omega,
          neq fun _ _ => by omega, neq fun _ _ => by omega⟩,
         ⟨neq fun _ _ => by omega, neq fun _ _ => by omega, neq fun _ _ => by omega,
          neq fun _ _ => by omega⟩,
         ⟨neq fun _ _ => by omega, neq fun _ _ => by omega, neq fun _ _ => by omega⟩,
         ⟨neq fun _ _ => by omega, neq fun _ _ => by omega⟩,
         neq fun _ _ => by omega⟩

/-- **6. Exact zero-sum and `6 * N(a, b)` sum-of-squares** of the 3 CM trace projections. -/
theorem nf_three_trace_projections (a b : ℤ) :
    let t1 := 2 * a - b
    let t2 := -(a + b)
    let t3 := 2 * b - a
    t1 + t2 + t3 = 0 ∧ t1 ^ 2 + t2 ^ 2 + t3 ^ 2 = 6 * en a b := by
  dsimp only; unfold en; exact ⟨by ring, by ring⟩

end J0EisensteinNormForms
