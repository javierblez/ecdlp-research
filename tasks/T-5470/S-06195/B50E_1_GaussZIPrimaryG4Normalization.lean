import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace B50E_1

def gMul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def gNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.2 ^ 2

def g4Unit : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (0, -1)

def IsGaussPrimary (z : ℤ × ℤ) : Prop :=
  z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ (z.1 + z.2) % 4 = 1

/-- Gauss (1832) Primary `G_4`-Unit Normalization in `ℤ[i]` (`j = 1728` CM Ring):
    Existence, Uniqueness, Multiplicative Closure & Exact Odd-Norm Mod-4 Congruence. -/
theorem gauss_zi_primary_g4_normalization :
    (∀ k : Fin 4, gNorm (g4Unit k) = 1) ∧
    (∀ α : ℤ × ℤ, gNorm α % 2 = 1 → gNorm α % 4 = 1) ∧
    (∀ α : ℤ × ℤ, gNorm α % 2 = 1 →
      ∃! k : Fin 4, IsGaussPrimary (gMul (g4Unit k) α)) ∧
    (∀ α β : ℤ × ℤ, IsGaussPrimary α → IsGaussPrimary β → IsGaussPrimary (gMul α β)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> (unfold g4Unit gNorm; rfl)
  · rintro ⟨a, b⟩ hodd
    unfold gNorm at hodd ⊢; dsimp only at hodd ⊢
    set qa := a / 4; set ra := a % 4
    set qb := b / 4; set rb := b % 4
    have ha : a = 4 * qa + ra := (Int.mul_ediv_add_emod a 4).symm
    have hb : b = 4 * qb + rb := (Int.mul_ediv_add_emod b 4).symm
    have hra0 : 0 ≤ ra := Int.emod_nonneg a (by omega)
    have hra1 : ra < 4 := Int.emod_lt_of_pos a (by omega)
    have hrb0 : 0 ≤ rb := Int.emod_nonneg b (by omega)
    have hrb1 : rb < 4 := Int.emod_lt_of_pos b (by omega)
    rw [ha, hb] at hodd ⊢
    have h1 : (4 * qa + ra) ^ 2 + (4 * qb + rb) ^ 2 =
        4 * (4 * qa ^ 2 + 2 * qa * ra + 4 * qb ^ 2 + 2 * qb * rb) + (ra ^ 2 + rb ^ 2) := by ring
    rw [h1] at hodd ⊢
    interval_cases ra <;> interval_cases rb <;> omega
  · rintro ⟨a, b⟩ hodd
    unfold gNorm at hodd; dsimp only at hodd
    set qa := a / 4; set ra := a % 4
    set qb := b / 4; set rb := b % 4
    have ha : a = 4 * qa + ra := (Int.mul_ediv_add_emod a 4).symm
    have hb : b = 4 * qb + rb := (Int.mul_ediv_add_emod b 4).symm
    have hra0 : 0 ≤ ra := Int.emod_nonneg a (by omega)
    have hra1 : ra < 4 := Int.emod_lt_of_pos a (by omega)
    have hrb0 : 0 ≤ rb := Int.emod_nonneg b (by omega)
    have hrb1 : rb < 4 := Int.emod_lt_of_pos b (by omega)
    have hpar : (ra ^ 2 + rb ^ 2) % 2 = 1 := by
      rw [ha, hb] at hodd
      have : (4 * qa + ra) ^ 2 + (4 * qb + rb) ^ 2 =
          4 * (4 * qa ^ 2 + 2 * qa * ra + 4 * qb ^ 2 + 2 * qb * rb) + (ra ^ 2 + rb ^ 2) := by ring
      rw [this] at hodd; omega
    have hcase : (ra % 2 = 1 ∧ rb % 2 = 0 ∧ (ra + rb) % 4 = 1) ∨
        (ra % 2 = 1 ∧ rb % 2 = 0 ∧ (ra + rb) % 4 = 3) ∨
        (ra % 2 = 0 ∧ rb % 2 = 1 ∧ (ra - rb) % 4 = 1) ∨
        (ra % 2 = 0 ∧ rb % 2 = 1 ∧ (ra - rb) % 4 = 3) := by
      interval_cases ra <;> interval_cases rb <;> omega
    rcases hcase with h0 | h1 | h2 | h3
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · unfold IsGaussPrimary gMul g4Unit; dsimp only; rw [ha, hb]; omega
      · intro k hk; fin_cases k
        · rfl
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · unfold IsGaussPrimary gMul g4Unit; dsimp only; rw [ha, hb]; omega
      · intro k hk; fin_cases k
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
        · rfl
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · unfold IsGaussPrimary gMul g4Unit; dsimp only; rw [ha, hb]; omega
      · intro k hk; fin_cases k
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
        · rfl
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
    · refine ⟨⟨3, by omega⟩, ?_, ?_⟩
      · unfold IsGaussPrimary gMul g4Unit; dsimp only; rw [ha, hb]; omega
      · intro k hk; fin_cases k
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
        · unfold IsGaussPrimary gMul g4Unit at hk; dsimp only at hk; rw [ha, hb] at hk; omega
        · rfl
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨ha1, hb1, hs1⟩ ⟨ha2, hb2, hs2⟩
    unfold IsGaussPrimary gMul; dsimp only at ha1 hb1 hs1 ha2 hb2 hs2 ⊢
    set qa1 := a1 / 4; set ra1 := a1 % 4
    set qb1 := b1 / 4; set rb1 := b1 % 4
    set qa2 := a2 / 4; set ra2 := a2 % 4
    set qb2 := b2 / 4; set rb2 := b2 % 4
    have ha1e : a1 = 4 * qa1 + ra1 := (Int.mul_ediv_add_emod a1 4).symm
    have hb1e : b1 = 4 * qb1 + rb1 := (Int.mul_ediv_add_emod b1 4).symm
    have ha2e : a2 = 4 * qa2 + ra2 := (Int.mul_ediv_add_emod a2 4).symm
    have hb2e : b2 = 4 * qb2 + rb2 := (Int.mul_ediv_add_emod b2 4).symm
    have : 0 ≤ ra1 ∧ ra1 < 4 ∧ 0 ≤ rb1 ∧ rb1 < 4 ∧ 0 ≤ ra2 ∧ ra2 < 4 ∧ 0 ≤ rb2 ∧ rb2 < 4 :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
       Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
       Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
       Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    rw [ha1e] at ha1 hs1; rw [hb1e] at hb1 hs1
    rw [ha2e] at ha2 hs2; rw [hb2e] at hb2 hs2
    have hrem1 : (ra1 = 1 ∧ rb1 = 0) ∨ (ra1 = 3 ∧ rb1 = 2) := by omega
    have hrem2 : (ra2 = 1 ∧ rb2 = 0) ∨ (ra2 = 3 ∧ rb2 = 2) := by omega
    rw [ha1e, hb1e, ha2e, hb2e]
    have hre : (4 * qa1 + ra1) * (4 * qa2 + ra2) - (4 * qb1 + rb1) * (4 * qb2 + rb2) =
        4 * (4 * qa1 * qa2 + qa1 * ra2 + ra1 * qa2 - 4 * qb1 * qb2 - qb1 * rb2 - rb1 * qb2) +
        (ra1 * ra2 - rb1 * rb2) := by ring
    have him : (4 * qa1 + ra1) * (4 * qb2 + rb2) + (4 * qb1 + rb1) * (4 * qa2 + ra2) =
        4 * (4 * qa1 * qb2 + qa1 * rb2 + ra1 * qb2 + 4 * qb1 * qa2 + qb1 * ra2 + rb1 * qa2) +
        (ra1 * rb2 + rb1 * ra2) := by ring
    rw [hre, him]
    rcases hrem1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hrem2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      (rw [h1a, h1b, h2a, h2b]; omega)

end B50E_1
