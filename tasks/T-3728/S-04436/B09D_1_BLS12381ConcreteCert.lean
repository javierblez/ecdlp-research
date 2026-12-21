import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B09D_1

/-- Exact `BLS12-381` (`j = 0`, `y^2 = x^3 + 4`) seed parameter `u = -0xd201000000010000`. -/
def uBLS : ℤ := -0xd201000000010000
def rBLS : ℤ := uBLS ^ 4 - uBLS ^ 2 + 1
def tBLS : ℤ := uBLS + 1
def pBLS : ℤ := ((uBLS - 1) ^ 2 * rBLS) / 3 + uBLS
def yBLS : ℤ := ((uBLS - 1) * (2 * uBLS ^ 2 - 1)) / 3

/-- Machine-checked `BLS12-381` concrete parameter certificate: exact divisibility by 3,
    subgroup order `r ∣ #E(F_p)`, exact CM norm `4*p = t^2 + 3*y^2`, `p ≡ 7 (mod 12)`
    (`p ≡ 3 mod 4` and `p ≡ 1 mod 3`), and `p ≡ u (mod r)`. -/
theorem bls12_381_concrete_cert :
    ((uBLS - 1) ^ 2 * rBLS) % 3 = 0 ∧
    (pBLS + 1 - tBLS) % rBLS = 0 ∧
    4 * pBLS = tBLS ^ 2 + 3 * yBLS ^ 2 ∧
    pBLS % 12 = 7 ∧
    (pBLS - uBLS) % rBLS = 0 := by
  unfold pBLS yBLS tBLS rBLS uBLS
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact `k = 12` embedding-degree divisibility `rBLS ∣ (pBLS^4 - pBLS^2 + 1)` derived directly
    from `pBLS ≡ uBLS (mod rBLS)` and `rBLS = uBLS^4 - uBLS^2 + 1`. -/
theorem bls12_381_r_dvd_phi12 : rBLS ∣ (pBLS ^ 4 - pBLS ^ 2 + 1) := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero bls12_381_concrete_cert.2.2.2.2
  have hp : pBLS = uBLS + rBLS * k := by
    have := congrArg (· + uBLS) hk
    simpa [sub_add_cancel, add_comm] using this
  have hr : uBLS ^ 4 - uBLS ^ 2 + 1 = rBLS := rfl
  rw [hp]
  refine ⟨1 + k * (4 * uBLS ^ 3 - 2 * uBLS + rBLS * k * (6 * uBLS ^ 2 - 1) +
      4 * uBLS * rBLS ^ 2 * k ^ 2 + rBLS ^ 3 * k ^ 3), ?_⟩
  calc (uBLS + rBLS * k) ^ 4 - (uBLS + rBLS * k) ^ 2 + 1
      = (uBLS ^ 4 - uBLS ^ 2 + 1) +
        rBLS * (k * (4 * uBLS ^ 3 - 2 * uBLS + rBLS * k * (6 * uBLS ^ 2 - 1) +
          4 * uBLS * rBLS ^ 2 * k ^ 2 + rBLS ^ 3 * k ^ 3)) := by ring
    _ = rBLS + rBLS * (k * (4 * uBLS ^ 3 - 2 * uBLS + rBLS * k * (6 * uBLS ^ 2 - 1) +
          4 * uBLS * rBLS ^ 2 * k ^ 2 + rBLS ^ 3 * k ^ 3)) := by rw [hr]
    _ = rBLS * (1 + k * (4 * uBLS ^ 3 - 2 * uBLS + rBLS * k * (6 * uBLS ^ 2 - 1) +
          4 * uBLS * rBLS ^ 2 * k ^ 2 + rBLS ^ 3 * k ^ 3)) := by ring

end B09D_1
