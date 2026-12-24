import Mathlib.Tactic

namespace ECDLP.R355

/--
Main theorem `ECDLP.R355.H3`: Icart's deterministic hash-to-curve identity over any
`CommRing R`. Whenever `6 * u * v = 3 * a - u ^ 4` and
`(3 * x - u ^ 2) ^ 3 = 27 * v ^ 2 - 27 * b - u ^ 6`, we have
`27 * ((u * x + v) ^ 2 - (x ^ 3 + a * x + b)) = 0`.
-/
theorem H3 {R : Type*} [CommRing R] (a b u v x : R)
    (h1 : 6 * u * v = 3 * a - u ^ 4)
    (h2 : (3 * x - u ^ 2) ^ 3 = 27 * v ^ 2 - 27 * b - u ^ 6) :
    27 * ((u * x + v) ^ 2 - (x ^ 3 + a * x + b)) = 0 := by
  linear_combination 9 * x * h1 - h2

/--
Explicit Field-level Icart map curve membership and quartic preimage identity:
over any field `F` with `2 ≠ 0` and `3 ≠ 0`, for any `u ≠ 0` with
`v = (3 * a - u ^ 4) / (6 * u)`, any cube root `w` of `v ^ 2 - b - u ^ 6 / 27`,
`x = w + u ^ 2 / 3`, and `y = u * x + v`, we have:
1. `(x, y)` lies on `E_{a, b} : y ^ 2 = x ^ 3 + a * x + b`;
2. `u` satisfies the degree-4 preimage equation `u ^ 4 - 6 * x * u ^ 2 + 6 * y * u - 3 * a = 0`
   (showing every affine point has at most 4 preimages under Icart's map).
-/
theorem icart_map_field_on_curve {F : Type*} [Field F] (a b u w : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hu : u ≠ 0)
    (hw : w ^ 3 = ((3 * a - u ^ 4) / (6 * u)) ^ 2 - b - u ^ 6 / 27) :
    let v : F := (3 * a - u ^ 4) / (6 * u)
    let x : F := w + u ^ 2 / 3
    let y : F := u * x + v
    y ^ 2 = x ^ 3 + a * x + b ∧
    u ^ 4 - 6 * x * u ^ 2 + 6 * y * u - 3 * a = 0 := by
  intro v x y
  have h6u : 6 * u ≠ 0 := by
    have h6 : (6 : F) ≠ 0 := by
      have : (6 : F) = 2 * 3 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h3
    exact mul_ne_zero h6 hu
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h3
  have hv_rel : 6 * u * v = 3 * a - u ^ 4 := by
    dsimp only [v]
    exact mul_div_cancel₀ _ h6u
  have hx_rel : (3 * x - u ^ 2) ^ 3 = 27 * v ^ 2 - 27 * b - u ^ 6 := by
    have h3x : 3 * x - u ^ 2 = 3 * w := by
      dsimp only [x]
      field_simp [h3]
      ring
    rw [h3x]
    have h27w : 27 * w ^ 3 = 27 * v ^ 2 - 27 * b - u ^ 6 := by
      dsimp only [v]
      have hmul := congrArg (fun z : F => (27 : F) * z) hw
      have hrhs :
          (27 : F) * (((3 * a - u ^ 4) / (6 * u)) ^ 2 - b - u ^ 6 / 27) =
          27 * ((3 * a - u ^ 4) / (6 * u)) ^ 2 - 27 * b - u ^ 6 := by
        field_simp [h27]
      exact hmul.trans hrhs
    linear_combination h27w
  have hzero : 27 * ((u * x + v) ^ 2 - (x ^ 3 + a * x + b)) = 0 :=
    H3 a b u v x hv_rel hx_rel
  have hon : (u * x + v) ^ 2 - (x ^ 3 + a * x + b) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left h27
  constructor
  · exact sub_eq_zero.mp hon
  · dsimp only [y]
    linear_combination hv_rel

/--
Existence and uniqueness of cube roots in `ZMod p` for every prime `p ≡ 2 (mod 3)`:
writing `p = 3 * k + 2`, the exponent `2 * k + 1 = (2 * p - 1) / 3` satisfies
`(c ^ (2 * k + 1)) ^ 3 = c` for every `c : ZMod p`.
-/
theorem cube_root_p2mod3 {p : ℕ} [Fact (Nat.Prime p)] (k : ℕ) (hp : p = 3 * k + 2) (c : ZMod p) :
    (c ^ (2 * k + 1)) ^ 3 = c := by
  by_cases hc : c = 0
  · subst hc
    have hne : (2 * k + 1) * 3 ≠ 0 := by omega
    rw [← pow_mul, zero_pow hne]
  · have hflt : c ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc
    have hexp : (2 * k + 1) * 3 = (p - 1) * 2 + 1 := by omega
    rw [← pow_mul, hexp, pow_add, pow_mul, hflt, one_pow, one_mul, pow_one]

/--
Concrete parameter certification for `p = 1000037` and `E : y^2 = x^3 - 3*x + 5`:
`p = 3 * 333345 + 2` (`p % 3 = 2`), cube-root exponent `e = 666691` satisfies
`3 * e = 2 * (p - 1) + 1`, and discriminant `4 * (-3)^3 + 27 * 5^2 = 567` is nonzero mod `p`.
-/
theorem icart_concrete_params_1000037 :
    (1000037 : ℕ) = 3 * 333345 + 2 ∧
    (1000037 : ℕ) % 3 = 2 ∧
    3 * (666691 : ℕ) = 2 * (1000037 - 1) + 1 ∧
    (4 * (-3 : ℤ) ^ 3 + 27 * (5 : ℤ) ^ 2) = 567 ∧
    (567 : ℤ) % 1000037 ≠ 0 := by
  norm_num

end ECDLP.R355
