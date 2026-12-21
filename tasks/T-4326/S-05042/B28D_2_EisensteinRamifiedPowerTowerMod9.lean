import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B28D_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def ePow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => eMul (ePow x k) x

private lemma eNorm_mul (x y : ℤ × ℤ) : eNorm (eMul x y) = eNorm x * eNorm y := by
  unfold eNorm eMul; ring

private lemma mod9_table : ∀ x y : ZMod 9,
    let n := x * x - x * y + y * y
    n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 4 ∨ n = 7 := by decide

/-- Eisenstein Ramified Prime `(1 - ω)^k` Power Tower, `3^k` Norm Scaling, and Exact Mod-9 Norm
    Obstruction Theorem in `ℤ[ω]`. -/
theorem eisenstein_ramified_power_tower_and_mod9 (k : ℕ) (α : ℤ × ℤ) :
    (ePow (1, -1) 2 = (0, -3) ∧ ePow (1, -1) 3 = (-3, -6) ∧ ePow (1, -1) 6 = (-27, 0)) ∧
    (eNorm (eMul (ePow (1, -1) k) α) = 3 ^ k * eNorm α) ∧
    (eNorm α % 9 = 0 ∨ eNorm α % 9 = 1 ∨ eNorm α % 9 = 3 ∨ eNorm α % 9 = 4 ∨ eNorm α % 9 = 7) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · rw [eNorm_mul]
    congr 1
    induction k with
    | zero => unfold ePow eNorm; ring
    | succ m ih =>
      simp only [ePow, eNorm_mul, ih, pow_succ]
      have h3 : eNorm (1, -1) = 3 := by unfold eNorm; ring
      rw [h3]
  · rcases α with ⟨a, b⟩
    unfold eNorm; dsimp only
    set ra := a % 9
    set rb := b % 9
    have hda : a = 9 * (a / 9) + ra := (Int.mul_ediv_add_emod a 9).symm
    have hdb : b = 9 * (b / 9) + rb := (Int.mul_ediv_add_emod b 9).symm
    have hmod : (a ^ 2 - a * b + b ^ 2) % 9 = (ra ^ 2 - ra * rb + rb ^ 2) % 9 := by
      set qa := a / 9; set qb := b / 9
      have hid : a ^ 2 - a * b + b ^ 2 =
          9 * (9 * qa ^ 2 + 2 * qa * ra - 9 * qa * qb - qa * rb - qb * ra + 9 * qb ^ 2 + 2 * qb * rb) +
          (ra ^ 2 - ra * rb + rb ^ 2) := by
        calc a ^ 2 - a * b + b ^ 2
            = (9 * qa + ra) ^ 2 - (9 * qa + ra) * (9 * qb + rb) + (9 * qb + rb) ^ 2 := by rw [← hda, ← hdb]
          _ = _ := by ring
      rw [hid]; omega
    rw [hmod]
    have hra : 0 ≤ ra ∧ ra < 9 := ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a (by omega)⟩
    have hrb : 0 ≤ rb ∧ rb < 9 := ⟨Int.emod_nonneg b (by omega), Int.emod_lt_of_pos b (by omega)⟩
    have hfin : ∀ r1 r2 : ℤ, 0 ≤ r1 → r1 < 9 → 0 ≤ r2 → r2 < 9 →
        let m := (r1 ^ 2 - r1 * r2 + r2 ^ 2) % 9
        m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 7 := by
      intro r1 r2 h1l h1u h2l h2u
      have h1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 ∨ r1 = 3 ∨ r1 = 4 ∨ r1 = 5 ∨ r1 = 6 ∨ r1 = 7 ∨ r1 = 8 := by omega
      have h2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 ∨ r2 = 4 ∨ r2 = 5 ∨ r2 = 6 ∨ r2 = 7 ∨ r2 = 8 := by omega
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hfin ra rb hra.1 hra.2 hrb.1 hrb.2

end B28D_2
