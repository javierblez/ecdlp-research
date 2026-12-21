import Mathlib

namespace R91_1_CubeBijection

/-- Exact cube-map inversion on `ZMod p` for every prime `p ≡ 2 (mod 3)`:
`3 * ((2*p - 1)/3) = 2*p - 1 = 2*(p - 1) + 1`, so `(x^3)^((2*p - 1)/3) = x` for ALL `x : ZMod p`. -/
theorem cube_map_left_inv (p : ℕ) [hp : Fact p.Prime] (hmod : p % 3 = 2) (x : ZMod p) :
    (x ^ 3) ^ ((2 * p - 1) / 3) = x := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hexp : 3 * ((2 * p - 1) / 3) = 2 * (p - 1) + 1 := by omega
  rw [← pow_mul, hexp]
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (by omega)]
  · rw [pow_add, pow_one, mul_comm 2 (p - 1), pow_mul, ZMod.pow_card_sub_one_eq_one hx,
        one_pow, one_mul]

/-- Injectivity of `x ↦ x^3 + b` on `ZMod p` when `p ≡ 2 (mod 3)`. -/
theorem cube_plus_b_injective (p : ℕ) [Fact p.Prime] (hmod : p % 3 = 2) (b : ZMod p) :
    Function.Injective (fun x : ZMod p => x ^ 3 + b) := by
  intro x y hxy
  have h3 : x ^ 3 = y ^ 3 := add_right_cancel hxy
  have := congrArg (fun z : ZMod p => z ^ ((2 * p - 1) / 3)) h3
  simpa only [cube_map_left_inv p hmod] using this

end R91_1_CubeBijection
