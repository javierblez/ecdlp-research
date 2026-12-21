import Mathlib.Data.ZMod.Basic

namespace B20F_1

def eNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

private lemma zmod12_eNorm_image :
    ∀ x y : ZMod 12,
      let v := x ^ 2 - x * y + y ^ 2
      v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 7 ∨ v = 9 := by
  decide

private lemma eNorm_mod12_cases (a b : ℤ) :
    eNorm a b % 12 = 0 ∨ eNorm a b % 12 = 1 ∨ eNorm a b % 12 = 3 ∨
    eNorm a b % 12 = 4 ∨ eNorm a b % 12 = 7 ∨ eNorm a b % 12 = 9 := by
  have h := zmod12_eNorm_image (a : ZMod 12) (b : ZMod 12)
  have hcast : ((a : ZMod 12) ^ 2 - (a : ZMod 12) * (b : ZMod 12) + (b : ZMod 12) ^ 2) =
      ((eNorm a b : ℤ) : ZMod 12) := by
    unfold eNorm; push_cast; rfl
  dsimp only at h
  rw [hcast] at h
  have hval : ∀ c : ℕ, c < 12 → ((eNorm a b : ℤ) : ZMod 12) = (c : ZMod 12) → eNorm a b % 12 = (c : ℤ) := by
    intro c hc heq
    have hsub : ((eNorm a b - (c : ℤ) : ℤ) : ZMod 12) = 0 := by
      push_cast; exact sub_eq_zero.mpr heq
    have hdvd : (12 : ℤ) ∣ (eNorm a b - (c : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hsub
    rcases hdvd with ⟨k, hk⟩
    have h1 : eNorm a b = 12 * k + (c : ℤ) := by omega
    have h0 : (0 : ℤ) ≤ (c : ℤ) := by omega
    have hlt : (c : ℤ) < 12 := by omega
    rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt h0 hlt]
  rcases h with h0 | h1 | h3 | h4 | h7 | h9
  · exact Or.inl (hval 0 (by decide) (by simpa using h0))
  · exact Or.inr (Or.inl (hval 1 (by decide) (by simpa using h1)))
  · exact Or.inr (Or.inr (Or.inl (hval 3 (by decide) (by simpa using h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hval 4 (by decide) (by simpa using h4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hval 7 (by decide) (by simpa using h7))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hval 9 (by decide) (by simpa using h9))))))

/-- Eisenstein Norm Residue Obstructions Theorem over `ℤ`:
    for EVERY `(a, b) : ℤ × ℤ`, `N(a + b*ω) = a^2 - a*b + b^2` satisfies:
    1. `N(a, b) % 3 ≠ 2` (proving NO prime `p ≡ 2 mod 3` splits in `ℤ[ω]`!),
    2. `N(a, b) % 4 ≠ 2` (no Eisenstein norm is `2 mod 4`!),
    3. `N(a, b) % 12 ∈ {0, 1, 3, 4, 7, 9}` (exact mod-12 image of all ordinary `j = 0` orders!). -/
theorem eisenstein_norm_mod_obstructions (a b : ℤ) :
    eNorm a b % 3 ≠ 2 ∧
    eNorm a b % 4 ≠ 2 ∧
    (eNorm a b % 12 = 0 ∨ eNorm a b % 12 = 1 ∨ eNorm a b % 12 = 3 ∨
     eNorm a b % 12 = 4 ∨ eNorm a b % 12 = 7 ∨ eNorm a b % 12 = 9) := by
  have h12 := eNorm_mod12_cases a b
  refine ⟨?_, ?_, h12⟩
  · have h3 : eNorm a b % 3 = (eNorm a b % 12) % 3 := by omega
    rcases h12 with h | h | h | h | h | h <;> omega
  · have h4 : eNorm a b % 4 = (eNorm a b % 12) % 4 := by omega
    rcases h12 with h | h | h | h | h | h <;> omega

end B20F_1
