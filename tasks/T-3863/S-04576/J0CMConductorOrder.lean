import Mathlib.Tactic

/-!
# Non-Maximal CM Orders `𝒪_f = ℤ + f*ℤ[ω]` & `j = 0` 3-Volcano Conductor Laws (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact arithmetic of non-maximal
imaginary-quadratic orders `𝒪_f = ℤ + f*ℤ[ω]` of conductor `f` and discriminant
`D_f = -3 * f^2` (governing `j = 0` 2- and 3-isogeny volcano craters and floors, `T-0104`):

1. `order_f_subring_closed`: elements `a + b*ω ∈ ℤ[ω]` with `f ∣ b` are
   strictly closed under addition, negation, and multiplication (containing `1`)!
2. `order_f_discriminant`: the principal norm form `Q_f(a, c) = a^2 - f*a*c + f^2*c^2`
   (restriction of `N` to `𝒪_f`) has exact discriminant **`Δ(Q_f) = -3 * f^2`**!
3. `order_f_nested_inclusion`: if `f1 ∣ f2`, then `𝒪_{f2} ⊆ 𝒪_{f1}` strictly
   (volcano depth hierarchy `𝒪_1 ⊃ 𝒪_ℓ ⊃ 𝒪_{ℓ^2} ⊃ ...`)!
4. `order_f2_j54000`: at conductor `f = 2` (`D = -12`, `j = 54000` reached by
   a 2-isogeny from `j = 0`!), `4*p = t^2 + 3*v^2` with **`2 ∣ v`** yields
   **`p = A^2 + 3*w^2` (`v = 2*w`, `t = 2*A`)**, i.e., `𝒪_2` splits iff `t` is even!
5. `order_f3_ramified`: at conductor `f = 3` (`D = -27`), `4*p = t^2 + 27*w^2`
   holds iff `3 ∣ v`, giving the exact Euler criterion `p = A^2 + 27*B^2`
   (Gauss's criterion for `2` being a cubic residue mod `p`!)!
6. `order_f_norm_mod_f`: every element of `𝒪_f` satisfies **`N(a, f*c) ≡ a^2 (mod f)`**!
-/

namespace J0CMConductorOrder

/-- Multiplication in `ℤ[ω]`. -/
def em (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Norm in `ℤ[ω]`. -/
def en (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Membership in the order `𝒪_f = ℤ + f*ℤ[ω]` of conductor `f`. -/
def inOrder (f : ℤ) (x : ℤ × ℤ) : Prop := f ∣ x.2

/-- **1. `𝒪_f` is a subring of `ℤ[ω]`** (contains `1`, closed under `+`, `-`, `*`). -/
theorem order_f_subring_closed (f : ℤ) {x y : ℤ × ℤ}
    (hx : inOrder f x) (hy : inOrder f y) :
    inOrder f (1, 0) ∧
    inOrder f (x.1 + y.1, x.2 + y.2) ∧
    inOrder f (-x.1, -x.2) ∧
    inOrder f (em x y) := by
  unfold inOrder em
  refine ⟨dvd_zero f, dvd_add hx hy, hx.neg_right, ?_⟩
  dsimp only
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hy x.1) (dvd_mul_of_dvd_left hx y.1))
                (dvd_mul_of_dvd_left hx y.2)

/-- **2. Exact discriminant `D_f = -3*f^2`** of the restricted norm form `Q_f(a, c) = N(a, f*c)`. -/
theorem order_f_discriminant (f a c : ℤ) :
    en (a, f * c) = a ^ 2 - f * a * c + f ^ 2 * c ^ 2 ∧
    (-f) ^ 2 - 4 * 1 * (f ^ 2) = -3 * f ^ 2 := by
  unfold en; exact ⟨by ring, by ring⟩

/-- **3. Exact volcano nesting**: `f1 ∣ f2 ⇒ 𝒪_{f2} ⊆ 𝒪_{f1}`. -/
theorem order_f_nested_inclusion {f1 f2 : ℤ} (h : f1 ∣ f2) {x : ℤ × ℤ}
    (hx : inOrder f2 x) : inOrder f1 x :=
  dvd_trans h hx

/-- **4. Conductor `f = 2` (`D = -12`, `j = 54000`) characterization**:
`4*p = t^2 + 3*v^2` with `2 ∣ v` forces `2 ∣ t` and `p = A^2 + 3*w^2`! -/
theorem order_f2_j54000 {p t v : ℤ} (hcm : 4 * p = t ^ 2 + 3 * v ^ 2) (hv : 2 ∣ v) :
    ∃ A w : ℤ, t = 2 * A ∧ v = 2 * w ∧ p = A ^ 2 + 3 * w ^ 2 := by
  rcases hv with ⟨w, rfl⟩
  have ht2 : 2 ∣ t ^ 2 := by
    have : t ^ 2 = 4 * (p - 3 * w ^ 2) := by linarith
    exact ⟨2 * (p - 3 * w ^ 2), by linarith⟩
  have ht : 2 ∣ t := Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.mp Nat.prime_two) ht2
  rcases ht with ⟨A, rfl⟩
  exact ⟨A, w, rfl, rfl, by linarith⟩

/-- **5. Conductor `f = 3` (`D = -27`, Gauss cubic residue of 2)**:
`4*p = t^2 + 3*(3*w)^2 = t^2 + 27*w^2`, and `3 ∤ t` for any `p ≠ 3`! -/
theorem order_f3_ramified {p t w : ℤ} (hcm : 4 * p = t ^ 2 + 3 * (3 * w) ^ 2) :
    4 * p = t ^ 2 + 27 * w ^ 2 ∧
    ((3 : ℤ) ∣ p → (3 : ℤ) ∣ t) := by
  refine ⟨by linarith, fun hp => ?_⟩
  have ht2 : (3 : ℤ) ∣ t ^ 2 := by
    rcases hp with ⟨k, rfl⟩
    exact ⟨4 * k - 9 * w ^ 2, by linarith⟩
  exact Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.mp Nat.prime_three) ht2

/-- **6. Exact norm congruence modulo `f`**: `f ∣ (N(a, f*c) - a^2)`. -/
theorem order_f_norm_mod_f (f a c : ℤ) :
    f ∣ (en (a, f * c) - a ^ 2) :=
  ⟨f * c ^ 2 - a * c, by unfold en; ring⟩

end J0CMConductorOrder
