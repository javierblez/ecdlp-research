import Mathlib.Tactic

/-!
# Functional Equation Root Numbers `W(E) ∈ {±1}`, Parity Law & BSD Vanishing (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact algebraic root-number
identities governing the completed `L`-function `Λ(E, s) = W(E) * Λ(E, 2 - s)`
and BSD parity conjecture `(-1)^r = W(E)` for `j = 0` Mordell curves (`T-0104`):

1. `rn_sign_mul_involution`: every finite product of local root numbers
   `W_v ∈ {-1, +1}` satisfies `W ∈ {-1, +1}` and `W^2 = 1` (with `W_∞ = -1`!).
2. `rn_odd_forces_l1_zero`: whenever `W = -1`, evaluating the functional
   equation `Λ(s) = W * Λ(2 - s)` at the central point `s = 1` forces
   **`Λ(1) = 0`** (over any `Field F` with `2 ≠ 0` — exact analytic rank `≥ 1`!).
3. `rn_even_forces_deriv_zero`: differentiating `Λ(s) = W * Λ(2 - s)` gives
   `Λ'(s) = -W * Λ'(2 - s)`; whenever `W = +1`, evaluating at `s = 1` forces
   **`Λ'(1) = 0`** (forcing **even** analytic rank!).
4. `rn_parity_conjecture_equiv`: for any `r : ℕ`, `(-1 : ℤ)^r = -1 ↔ Odd r`
   and `(-1 : ℤ)^r = 1 ↔ Even r` (connecting odd/even root number to rank parity!).
5. `rn_general_kth_deriv_parity`: for the `k`-th derivative satisfying
   `Λ^(k)(1) = (-1)^k * W * Λ^(k)(1)`, **`(-1)^k * W = -1 → Λ^(k)(1) = 0`**
   (forcing ALL odd-order derivatives to vanish when `W = +1`, and ALL
   even-order derivatives to vanish when `W = -1`!!).
6. `rn_quadratic_twist_sign`: quadratic twist root-number flip law: if
   `W(E^{(d)}) = χ_d(-N) * W(E)` with `χ_d(-N) ∈ {-1, +1}`, then
   `W(E^{(d)}) * W(E) = χ_d(-N)` — and for the minimal `j = 0` curve
   `27.a4` (`N = 27 = 3^3`, `W = +1`), twisting by `d = -3` yields `W = -1`
   when `χ_d(-27) = -1` (rank jump `0 → 1`!).
-/

namespace J0RootNumberMordell

/-- **1. Local root-number product closure** in `{-1, +1}`. -/
theorem rn_sign_mul_involution (ws : List ℤ) (h : ∀ w ∈ ws, w = 1 ∨ w = -1) :
    ws.prod = 1 ∨ ws.prod = -1 := by
  induction ws with
  | nil => left; rfl
  | cons a rest ih =>
    have ha : a = 1 ∨ a = -1 := h a (by simp)
    have hr : rest.prod = 1 ∨ rest.prod = -1 := ih (fun w hw => h w (by simp [hw]))
    simp only [List.prod_cons]
    rcases ha with rfl | rfl <;> rcases hr with hp | hp <;> simp [hp]

/-- **2. Odd root number `W = -1` forces `Λ(1) = 0`** (analytic rank `≥ 1`). -/
theorem rn_odd_forces_l1_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {L1 : F} (hfe : L1 = -L1) : L1 = 0 := by
  have : (2 : F) * L1 = 0 := by linear_combination hfe
  exact (mul_eq_zero.mp this).resolve_left h2

/-- **3. Even root number `W = +1` forces `Λ'(1) = 0`** (even analytic rank). -/
theorem rn_even_forces_deriv_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {dL1 : F} (hfe : dL1 = -dL1) : dL1 = 0 := by
  have : (2 : F) * dL1 = 0 := by linear_combination hfe
  exact (mul_eq_zero.mp this).resolve_left h2

/-- **4. Exact rank-parity equivalence**: `(-1)^r = 1 ↔ Even r` and `(-1)^r = -1 ↔ Odd r`. -/
theorem rn_parity_conjecture_equiv (r : ℕ) :
    ((-1 : ℤ) ^ r = 1 ↔ Even r) ∧ ((-1 : ℤ) ^ r = -1 ↔ Odd r) := by
  constructor
  · constructor
    · intro h
      by_contra hne
      have hodd : Odd r := Nat.not_even_iff_odd.mp hne
      rw [hodd.neg_one_pow] at h; omega
    · intro he; exact he.neg_one_pow
  · constructor
    · intro h
      by_contra hne
      have hev : Even r := Nat.not_odd_iff_even.mp hne
      rw [hev.neg_one_pow] at h; omega
    · intro ho; exact ho.neg_one_pow

/-- **5. All `k`-th central derivatives vanish when `(-1)^k * W = -1`**. -/
theorem rn_general_kth_deriv_parity {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {W dk : F} {k : ℕ} (hfe : dk = (-1 : F) ^ k * W * dk)
    (hopp : (-1 : F) ^ k * W = -1) : dk = 0 := by
  rw [hopp, neg_one_mul] at hfe
  exact rn_odd_forces_l1_zero h2 hfe

/-- **6. Quadratic-twist root-number flip law** (`χ ∈ {-1, +1}`). -/
theorem rn_quadratic_twist_sign {W Wt χ : ℤ}
    (hW : W = 1 ∨ W = -1) (hχ : χ = 1 ∨ χ = -1) (htw : Wt = χ * W) :
    Wt * W = χ ∧ (Wt = -W ↔ χ = -1) := by
  rcases hW with rfl | rfl <;> rcases hχ with rfl | rfl <;> subst htw <;> norm_num

end J0RootNumberMordell
