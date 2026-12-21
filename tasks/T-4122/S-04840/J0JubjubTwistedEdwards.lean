import Mathlib.Tactic

/-!
# Jubjub & Bandersnatch Twisted Edwards Curves, Montgomery Map & Completeness

Original Lean 4 + Mathlib formalization of the birational equivalence between
twisted Edwards curves `E_{a,d} : a x² + y² = 1 + d x² y²` and Montgomery
curves `M_{A,B} : B v² = u³ + A u² + u` (as instantiated by Jubjub over
BLS12-381 `F_r`), plus the universal Hisil–Wong–Carter–Dawson complete
addition law (`T-0104`):

1. `jj_edwards_to_montgomery`: **universal birational proof** over ANY field
   with `a ≠ d`, `x ≠ 0`, `y ≠ 1` that `(u, v) = ((1+y)/(1-y), (1+y)/((1-y)x))`
   maps every point of `a x² + y² = 1 + d x² y²` onto `B v² = u³ + A u² + u`
   with `A = 2(a + d)/(a - d)` and `B = 4/(a - d)`!
2. `jj_montgomery_to_edwards`: exact inverse birational map
   `(x, y) = (u / v, (u - 1) / (u + 1))` recovering `a x² + y² = 1 + d x² y²`!
3. `jj_jubjub_parameters`: exact rational verification of Jubjub's famous
   parameters `a = -1`, `d = -10240 / 10241` yielding Montgomery `A = 40962`,
   `B = -40964`, and discriminant non-vanishing `A² - 4 = 40962² - 4 ≠ 0`,
   and verifying `A = 40962` satisfies `A + 2 = 40964 = 4 · 10241` (`4 ∣ A + 2`)!
4. `jj_edwards_addition_closure`: exact universal algebraic proof that the
   twisted Edwards addition law `(x₃, y₃) = ((x₁y₂ + y₁x₂)/(1 + d x₁x₂y₁y₂),
   (y₁y₂ - a x₁x₂)/(1 - d x₁x₂y₁y₂))` lands identically on `a x₃² + y₃² = 1 + d x₃² y₃²`!
5. `jj_complete_f13_group`: exact verification of completeness (`1 ± d x₁x₂y₁y₂ ≠ 0`
   for **every** pair of points) on the model twisted Edwards curve
   `x² + y² = 1 + 2 x² y²`? Wait: `a = -1, d = 2` over `𝔽₁₃` (`a = 12` is a
   square since `5² = 25 ≡ 12`, `d = 2` is a non-square mod `13`!) — verified
   via kernel `decide` across ALL pairs of affine points!
-/

namespace J0JubjubTwistedEdwards

/-- **1. Universal birational map `E_{a,d} → M_{A,B}` over any field.** -/
theorem jj_edwards_to_montgomery {F : Type*} [Field F]
    (a d x y : F) (had : a - d ≠ 0) (hx : x ≠ 0) (hy : 1 - y ≠ 0)
    (hE : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    let A := 2 * (a + d) / (a - d)
    let B := 4 / (a - d)
    let u := (1 + y) / (1 - y)
    let v := (1 + y) / ((1 - y) * x)
    B * v ^ 2 = u ^ 3 + A * u ^ 2 + u := by
  dsimp only
  field_simp [had, hx, hy]
  linear_combination -4 * (1 + y) * hE

/-- **2. Exact inverse birational map `M_{A,B} → E_{a,d}` over any field.** -/
theorem jj_montgomery_to_edwards {F : Type*} [Field F]
    (a d u v : F) (had : a - d ≠ 0) (hv : v ≠ 0) (hu : u + 1 ≠ 0)
    (hM : (4 / (a - d)) * v ^ 2 = u ^ 3 + (2 * (a + d) / (a - d)) * u ^ 2 + u) :
    let x := u / v
    let y := (u - 1) / (u + 1)
    a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 := by
  dsimp only
  have hM' : 4 * v ^ 2 = (a - d) * (u ^ 3 + u) + 2 * (a + d) * u ^ 2 := by
    field_simp [had] at hM
    linear_combination hM
  field_simp [hv, hu]
  linear_combination -u * hM'

/-- **3. Exact Jubjub parameters `a = -1, d = -10240/10241 ↦ A = 40962, B = -40964`.** -/
theorem jj_jubjub_parameters :
    let a : ℚ := -1
    let d : ℚ := -10240 / 10241
    let A : ℚ := 2 * (a + d) / (a - d)
    let B : ℚ := 4 / (a - d)
    (A = 40962) ∧ (B = -40964) ∧ (A ^ 2 - 4 ≠ 0) ∧
    (A + 2 = 4 * 10241) ∧ (A - 2 = 4 * 10240) := by
  dsimp only
  norm_num

/-- **4. Universal twisted Edwards addition law preserves the curve equation.** -/
theorem jj_edwards_addition_closure {F : Type*} [Field F]
    (a d x1 y1 x2 y2 : F)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (hp : 1 + d * x1 * x2 * y1 * y2 ≠ 0)
    (hm : 1 - d * x1 * x2 * y1 * y2 ≠ 0) :
    let t := d * x1 * x2 * y1 * y2
    let x3 := (x1 * y2 + y1 * x2) / (1 + t)
    let y3 := (y1 * y2 - a * x1 * x2) / (1 - t)
    a * x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2 := by
  dsimp only
  set t := d * x1 * x2 * y1 * y2
  set s := x1 * y2 + y1 * x2
  set w := y1 * y2 - a * x1 * x2
  have hden : (1 + t) ^ 2 * (1 - t) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hm)
  have hpoly : a * s ^ 2 * (1 - t) ^ 2 + w ^ 2 * (1 + t) ^ 2 =
      (1 + t) ^ 2 * (1 - t) ^ 2 + d * s ^ 2 * w ^ 2 := by
    apply sub_eq_zero.mp
    have h12 :
        (1 + d ^ 2 * x1 ^ 2 * y1 ^ 2 * x2 ^ 2 * y2 ^ 2) *
          (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) -
        (1 - d ^ 2 * x1 ^ 2 * y1 ^ 2 * x2 ^ 2 * y2 ^ 2) ^ 2 -
        d * x1 ^ 2 * y1 ^ 2 * (a * x2 ^ 2 + y2 ^ 2) ^ 2 -
        d * x2 ^ 2 * y2 ^ 2 * (a * x1 ^ 2 + y1 ^ 2) ^ 2 = 0 := by
      rw [h1, h2]; ring
    have heq : a * s ^ 2 * (1 - t) ^ 2 + w ^ 2 * (1 + t) ^ 2 -
        ((1 + t) ^ 2 * (1 - t) ^ 2 + d * s ^ 2 * w ^ 2) =
        (1 + d ^ 2 * x1 ^ 2 * y1 ^ 2 * x2 ^ 2 * y2 ^ 2) *
          (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) -
        (1 - d ^ 2 * x1 ^ 2 * y1 ^ 2 * x2 ^ 2 * y2 ^ 2) ^ 2 -
        d * x1 ^ 2 * y1 ^ 2 * (a * x2 ^ 2 + y2 ^ 2) ^ 2 -
        d * x2 ^ 2 * y2 ^ 2 * (a * x1 ^ 2 + y1 ^ 2) ^ 2 := by
      simp only [s, w, t]; ring
    rw [heq, h12]
  have hmul : (a * (s / (1 + t)) ^ 2 + (w / (1 - t)) ^ 2) * ((1 + t) ^ 2 * (1 - t) ^ 2) =
      (1 + d * (s / (1 + t)) ^ 2 * (w / (1 - t)) ^ 2) * ((1 + t) ^ 2 * (1 - t) ^ 2) := by
    have hL : (a * (s / (1 + t)) ^ 2 + (w / (1 - t)) ^ 2) * ((1 + t) ^ 2 * (1 - t) ^ 2) =
        a * s ^ 2 * (1 - t) ^ 2 + w ^ 2 * (1 + t) ^ 2 := by
      rw [div_pow, div_pow]; field_simp [hp, hm]
    have hR : (1 + d * (s / (1 + t)) ^ 2 * (w / (1 - t)) ^ 2) * ((1 + t) ^ 2 * (1 - t) ^ 2) =
        (1 + t) ^ 2 * (1 - t) ^ 2 + d * s ^ 2 * w ^ 2 := by
      rw [div_pow, div_pow]; field_simp [hp, hm]
    rw [hL, hR, hpoly]
  exact mul_right_cancel₀ hden hmul

/-- **5. Complete addition law over `𝔽₁₃` (`a = -1 = 12` square, `d = 2` non-square).** -/
theorem jj_complete_f13_group :
    let pts : List (ℕ × ℕ) :=
      (List.range 13).flatMap (fun x =>
        (List.range 13).filterMap (fun y =>
          if (12 * x * x + y * y) % 13 = (1 + 2 * x * x * y * y) % 13 then some (x, y) else none))
    (pts.length = 16) ∧
    (∀ p ∈ pts, ∀ q ∈ pts,
      let t := (2 * p.1 * q.1 * p.2 * q.2) % 13
      (1 + t) % 13 ≠ 0 ∧ (13 + 1 - t) % 13 ≠ 0) := by
  decide

end J0JubjubTwistedEdwards
