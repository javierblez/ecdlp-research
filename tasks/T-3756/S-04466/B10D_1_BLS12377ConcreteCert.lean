import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B10D_1

/-- Exact `BLS12-377` (`j = 0`, `y^2 = x^3 + 1`, Zexe/Aleo) seed parameter `u`. -/
def u377 : ℤ := 9586122913090633729
def r377 : ℤ := u377 ^ 4 - u377 ^ 2 + 1
def t377 : ℤ := u377 + 1
def p377 : ℤ := ((u377 - 1) ^ 2 * r377) / 3 + u377
def y377 : ℤ := ((u377 - 1) * (2 * u377 ^ 2 - 1)) / 3

/-- Machine-checked `BLS12-377` concrete parameter certificate: exact 3-divisibility,
    `r ∣ (p + 1 - t)`, CM norm `4*p = t^2 + 3*y^2`, `p ≡ 1 (mod 3)`, and `p ≡ u (mod r)`. -/
theorem bls12_377_concrete_cert :
    ((u377 - 1) ^ 2 * r377) % 3 = 0 ∧
    (p377 + 1 - t377) % r377 = 0 ∧
    4 * p377 = t377 ^ 2 + 3 * y377 ^ 2 ∧
    p377 % 3 = 1 ∧
    (p377 - u377) % r377 = 0 := by
  unfold p377 y377 t377 r377 u377
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact `k = 12` embedding-degree divisibility `r377 ∣ (p377^4 - p377^2 + 1)`. -/
theorem bls12_377_r_dvd_phi12 : r377 ∣ (p377 ^ 4 - p377 ^ 2 + 1) := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero bls12_377_concrete_cert.2.2.2.2
  have hp : p377 = u377 + r377 * k := by
    have := congrArg (· + u377) hk
    simpa [sub_add_cancel, add_comm] using this
  have hr : u377 ^ 4 - u377 ^ 2 + 1 = r377 := rfl
  rw [hp]
  refine ⟨1 + k * (4 * u377 ^ 3 - 2 * u377 + r377 * k * (6 * u377 ^ 2 - 1) +
      4 * u377 * r377 ^ 2 * k ^ 2 + r377 ^ 3 * k ^ 3), ?_⟩
  calc (u377 + r377 * k) ^ 4 - (u377 + r377 * k) ^ 2 + 1
      = (u377 ^ 4 - u377 ^ 2 + 1) +
        r377 * (k * (4 * u377 ^ 3 - 2 * u377 + r377 * k * (6 * u377 ^ 2 - 1) +
          4 * u377 * r377 ^ 2 * k ^ 2 + r377 ^ 3 * k ^ 3)) := by ring
    _ = r377 + r377 * (k * (4 * u377 ^ 3 - 2 * u377 + r377 * k * (6 * u377 ^ 2 - 1) +
          4 * u377 * r377 ^ 2 * k ^ 2 + r377 ^ 3 * k ^ 3)) := by rw [hr]
    _ = r377 * (1 + k * (4 * u377 ^ 3 - 2 * u377 + r377 * k * (6 * u377 ^ 2 - 1) +
          4 * u377 * r377 ^ 2 * k ^ 2 + r377 ^ 3 * k ^ 3)) := by ring

end B10D_1
