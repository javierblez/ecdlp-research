import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

namespace ECDLP.R407J0

/-- Exponent arithmetic for `p = 3 * m + 2`: `3 * (2 * m + 1) = (p - 1) * 2 + 1`. -/
theorem cube_inv_exp (p m : ℕ) (hp : p = 3 * m + 2) :
    3 * (2 * m + 1) = (p - 1) * 2 + 1 := by
  omega

/-- Forward cancellation `(x ^ 3) ^ (2 * m + 1) = x` in `ZMod p` for prime `p = 3 * m + 2`. -/
theorem cube_pow_inv {p m : ℕ} [Fact p.Prime] (hp : p = 3 * m + 2) (x : ZMod p) :
    (x ^ 3) ^ (2 * m + 1) = x := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by omega : 2 * m + 1 ≠ 0)]
  · have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
    calc
      (x ^ 3) ^ (2 * m + 1) = x ^ (3 * (2 * m + 1)) := by rw [← pow_mul]
      _ = x ^ ((p - 1) * 2 + 1) := by rw [cube_inv_exp p m hp]
      _ = (x ^ (p - 1)) ^ 2 * x := by rw [pow_add, pow_mul, pow_one]
      _ = 1 ^ 2 * x := by rw [hflt]
      _ = x := by ring

/-- Reverse cancellation `(x ^ (2 * m + 1)) ^ 3 = x` in `ZMod p` for prime `p = 3 * m + 2`. -/
theorem inv_pow_cube {p m : ℕ} [Fact p.Prime] (hp : p = 3 * m + 2) (x : ZMod p) :
    (x ^ (2 * m + 1)) ^ 3 = x := by
  calc
    (x ^ (2 * m + 1)) ^ 3 = x ^ ((2 * m + 1) * 3) := by rw [← pow_mul]
    _ = x ^ (3 * (2 * m + 1)) := by rw [mul_comm]
    _ = (x ^ 3) ^ (2 * m + 1) := by rw [pow_mul]
    _ = x := cube_pow_inv hp x

/-- Bijectivity of `x ↦ x ^ 3` on `ZMod p` for any prime `p = 3 * m + 2`. -/
theorem cube_bijective {p m : ℕ} [Fact p.Prime] (hp : p = 3 * m + 2) :
    Function.Bijective (fun x : ZMod p => x ^ 3) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y : ZMod p => y ^ (2 * m + 1), ?_, ?_⟩
  · intro x
    exact cube_pow_inv hp x
  · intro y
    exact inv_pow_cube hp y

/-- Unique affine abscissa `x = (y ^ 2 - b) ^ (2 * m + 1)` on `E_b : y ^ 2 = x ^ 3 + b`
    for every `y : ZMod p` when `p = 3 * m + 2` is prime. -/
theorem unique_x_for_y {p m : ℕ} [Fact p.Prime] (hp : p = 3 * m + 2) (b y : ZMod p) :
    ∃! x : ZMod p, y ^ 2 = x ^ 3 + b ∧ x = (y ^ 2 - b) ^ (2 * m + 1) := by
  refine ⟨(y ^ 2 - b) ^ (2 * m + 1), ?_, ?_⟩
  · refine ⟨?_, rfl⟩
    rw [inv_pow_cube hp (y ^ 2 - b)]
    ring
  · intro x hx
    exact hx.2

/-- Explicit bijection between `ZMod p` and the affine point set of `E_b : y^2 = x^3 + b`. -/
def affineEquiv {p m : ℕ} [Fact p.Prime] (hp : p = 3 * m + 2) (b : ZMod p) :
    ZMod p ≃ { P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + b } where
  toFun y := ⟨((y ^ 2 - b) ^ (2 * m + 1), y), by
    dsimp only
    rw [inv_pow_cube hp (y ^ 2 - b)]
    ring⟩
  invFun P := P.1.2
  left_inv y := rfl
  right_inv P := by
    rcases P with ⟨⟨x, y⟩, hP⟩
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      have hsub : y ^ 2 - b = x ^ 3 := by
        rw [hP]
        ring
      rw [hsub]
      exact cube_pow_inv hp x
    · rfl

/-- Exact affine point count `|{ (x, y) ∈ F_p^2 | y^2 = x^3 + b }| = p`. -/
theorem card_affine_curve {p m : ℕ} [Fact p.Prime] (hp : p = 3 * m + 2) (b : ZMod p) :
    Fintype.card { P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + b } = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← Fintype.card_congr (affineEquiv hp b), ZMod.card p]

/-- Exact projective group order `|E_b(F_p)| = p + 1` (affine points plus point at infinity). -/
theorem card_projective_curve {p m : ℕ} [Fact p.Prime] (hp : p = 3 * m + 2) (b : ZMod p) :
    Fintype.card (Option { P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + b }) = p + 1 := by
  rw [Fintype.card_option, card_affine_curve hp b]

/-- Main theorem `ECDLP.R407J0.H1`: cubic bijection on `ZMod p` for prime `p = 3 * m + 2`,
    unique `x = (y^2 - b)^(2*m+1)` for every `y`, and exact order `|E_b(F_p)| = p + 1`. -/
theorem H1 {p m : ℕ} [Fact p.Prime] (hp : p = 3 * m + 2) (b : ZMod p) :
    (∀ x : ZMod p, (x ^ 3) ^ (2 * m + 1) = x ∧ (x ^ (2 * m + 1)) ^ 3 = x) ∧
    Function.Bijective (fun x : ZMod p => x ^ 3) ∧
    (∀ y : ZMod p,
      let x := (y ^ 2 - b) ^ (2 * m + 1)
      y ^ 2 = x ^ 3 + b ∧ ∀ x' : ZMod p, y ^ 2 = x' ^ 3 + b → x' = x) ∧
    Fintype.card (Option { P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + b }) = p + 1 := by
  refine ⟨fun x => ⟨cube_pow_inv hp x, inv_pow_cube hp x⟩, cube_bijective hp, ?_,
    card_projective_curve hp b⟩
  intro y
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [inv_pow_cube hp (y ^ 2 - b)]
    ring
  · intro x' hx'
    have hsub : y ^ 2 - b = x' ^ 3 := by
      rw [hx']
      ring
    rw [hsub, cube_pow_inv hp x']

end ECDLP.R407J0
