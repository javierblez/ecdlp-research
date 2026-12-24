import Mathlib.Tactic

namespace ECDLP.R392J0

/-- BLS24 subgroup order polynomial `R_24(z) = z^8 - z^4 + 1`. -/
def R24 (z : ℤ) : ℤ := z ^ 8 - z ^ 4 + 1

/-- Cleared BLS24 prime polynomial `P_{24,3}(z) = 3 p(z) = (z - 1)^2 R_24(z) + 3 z`. -/
def P243 (z : ℤ) : ℤ := (z - 1) ^ 2 * R24 z + 3 * z

/--
Main theorem `ECDLP.R392J0.H2`: BLS24 $G_1$ cofactor factorization and
`z ≡ 1 (mod 3)` integrality over `ℤ`.
Proves:
1. `P_{24,3}(z) + 3 - 3 * (z + 1) = (z - 1)^2 * R_24(z)`,
2. `3 ∣ (z - 1) → 3 ∣ P_{24,3}(z) ∧ 3 ∣ ((z - 1) * (2 * z^4 - 1))`.
-/
theorem H2 (z : ℤ) :
    P243 z + 3 - 3 * (z + 1) = (z - 1) ^ 2 * R24 z ∧
    (3 ∣ (z - 1) → 3 ∣ P243 z ∧ 3 ∣ ((z - 1) * (2 * z ^ 4 - 1))) := by
  constructor
  · dsimp only [P243]
    ring
  · rintro ⟨k, hk⟩
    have hP : P243 z = 3 * (3 * k ^ 2 * R24 z + z) := by
      dsimp only [P243]
      rw [hk]
      ring
    refine ⟨⟨3 * k ^ 2 * R24 z + z, hP⟩, ⟨k * (2 * z ^ 4 - 1), ?_⟩⟩
    rw [hk]
    ring

/--
Exact bidirectional necessity and sufficiency of `z ≡ 1 (mod 3)` for integral `p(z)`:
`3 ∣ P_{24,3}(z) ↔ 3 ∣ (z - 1)` (whenever `z % 3 ∈ {0, 2}`, `P_{24,3}(z) % 3 = 1`).
-/
theorem bls24_integrality_iff (z : ℤ) :
    3 ∣ P243 z ↔ 3 ∣ (z - 1) := by
  constructor
  · intro hP
    have hP0 : P243 z ≡ 0 [ZMOD 3] := Int.modEq_zero_iff_dvd.mpr hP
    have hmod : z ≡ z % 3 [ZMOD 3] := (Int.mod_modEq z 3).symm
    have hP_cong : P243 z ≡ P243 (z % 3) [ZMOD 3] := by
      dsimp only [P243, R24]
      exact (((hmod.sub (Int.ModEq.refl 1)).pow 2).mul
        (((hmod.pow 8).sub (hmod.pow 4)).add (Int.ModEq.refl 1))).add
        ((Int.ModEq.refl 3).mul hmod)
    have hrem : P243 (z % 3) % 3 = 0 := by
      have h0 : P243 (z % 3) ≡ 0 [ZMOD 3] := hP_cong.symm.trans hP0
      simpa [Int.ModEq] using h0
    have hlt : 0 ≤ z % 3 ∧ z % 3 < 3 :=
      ⟨Int.emod_nonneg z (by norm_num), Int.emod_lt_of_pos z (by norm_num)⟩
    have hcases : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0] at hrem
      norm_num [P243, R24] at hrem
    · exact ⟨z / 3, by omega⟩
    · rw [h2] at hrem
      norm_num [P243, R24] at hrem
  · exact fun h => (H2 z).2 h |>.1

/--
Exact cofactor divisibility `9 ∣ (z - 1)^2` under `3 ∣ (z - 1)`,
so `h_1(z) = (z - 1)^2 / 3 = 3 * k^2` is always divisible by `3`.
-/
theorem bls24_cofactor_div_by_three (z : ℤ) (h : 3 ∣ (z - 1)) :
    9 ∣ (z - 1) ^ 2 := by
  rcases h with ⟨k, hk⟩
  refine ⟨k ^ 2, ?_⟩
  rw [hk]
  ring

/--
Unconditional Bézout coprimality of the BLS24 cofactor factor `(z - 1)` and
prime-order polynomial `R_24(z) = z^8 - z^4 + 1`:
`R_24(z) - (z - 1) * (z^7 + z^6 + z^5 + z^4) = 1`,
proving `IsCoprime (z - 1) (R24 z)` and hence `IsCoprime ((z - 1)^2) (R24 z)`
for every `z : ℤ`.
-/
theorem bls24_cofactor_coprime_r (z : ℤ) :
    R24 z - (z - 1) * (z ^ 7 + z ^ 6 + z ^ 5 + z ^ 4) = 1 ∧
    IsCoprime ((z - 1) ^ 2) (R24 z) := by
  have hbez : R24 z - (z - 1) * (z ^ 7 + z ^ 6 + z ^ 5 + z ^ 4) = 1 := by
    dsimp only [R24]
    ring
  refine ⟨hbez, ?_⟩
  have hcop : IsCoprime (z - 1) (R24 z) := by
    refine ⟨-(z ^ 7 + z ^ 6 + z ^ 5 + z ^ 4), 1, ?_⟩
    linear_combination hbez
  exact hcop.pow_left

end ECDLP.R392J0
