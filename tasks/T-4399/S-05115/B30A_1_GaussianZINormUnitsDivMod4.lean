import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B30A_1

def gMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def gConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1, -x.2)
def gNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + x.2 ^ 2

def gPow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => gMul (gPow x k) x

private lemma gNorm_mul (x y : ℤ × ℤ) : gNorm (gMul x y) = gNorm x * gNorm y := by
  unfold gNorm gMul; ring

/-- Gaussian Integer Ring `ℤ[i]` (`CM D = -4` for `j = 1728`) Arithmetic Theorem:
    norm multiplicativity, 4-unit classification, computable divisibility, `(1 + i)^k` ramification,
    and Fermat's mod-4 obstruction `a^2 + b^2 % 4 ≠ 3`! -/
theorem gaussian_zi_arithmetic :
    (∀ x y : ℤ × ℤ, gNorm (gMul x y) = gNorm x * gNorm y) ∧
    (∀ u : ℤ × ℤ, gNorm u = 1 ↔ u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1)) ∧
    (∀ α β : ℤ × ℤ, gNorm β ≠ 0 →
      ((∃ q : ℤ × ℤ, α = gMul β q) ↔
        (gNorm β ∣ (gMul α (gConj β)).1 ∧ gNorm β ∣ (gMul α (gConj β)).2))) ∧
    (∀ (k : ℕ) (α : ℤ × ℤ), gNorm (gMul (gPow (1, 1) k) α) = 2 ^ k * gNorm α) ∧
    (∀ α : ℤ × ℤ, gNorm α % 4 ≠ 3) := by
  refine ⟨gNorm_mul, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩; unfold gNorm; dsimp only
    constructor
    · intro h
      have ha_lo : -1 ≤ a := by nlinarith
      have ha_hi : a ≤ 1 := by nlinarith
      have hb_lo : -1 ≤ b := by nlinarith
      have hb_hi : b ≤ 1 := by nlinarith
      have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
    · rintro (h | h | h | h) <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring)
  · intro α β hnb
    constructor
    · rintro ⟨q, rfl⟩
      have h : gMul (gMul β q) (gConj β) = (gNorm β * q.1, gNorm β * q.2) := by
        rcases β with ⟨c, d⟩; rcases q with ⟨q1, q2⟩
        unfold gMul gConj gNorm; dsimp only; apply Prod.ext <;> ring
      rw [h]; exact ⟨⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩
    · rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
      refine ⟨(q1, q2), ?_⟩
      have h1 : gMul (gMul α (gConj β)) β = (gNorm β * α.1, gNorm β * α.2) := by
        rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
        unfold gMul gConj gNorm; dsimp only; apply Prod.ext <;> ring
      have h2 : gMul (gMul α (gConj β)) β =
          (gNorm β * (gMul β (q1, q2)).1, gNorm β * (gMul β (q1, q2)).2) := by
        have hp : gMul α (gConj β) = (gNorm β * q1, gNorm β * q2) := Prod.ext hq1 hq2
        rw [hp]; rcases β with ⟨c, d⟩; unfold gMul; dsimp only; apply Prod.ext <;> ring
      have heq := h1.symm.trans h2
      exact Prod.ext (mul_left_cancel₀ hnb (congrArg Prod.fst heq))
        (mul_left_cancel₀ hnb (congrArg Prod.snd heq))
  · intro k α
    rw [gNorm_mul]; congr 1
    induction k with
    | zero => unfold gPow gNorm; ring
    | succ m ih =>
      simp only [gPow, gNorm_mul, ih, pow_succ]
      have h2 : gNorm (1, 1) = 2 := by unfold gNorm; ring
      rw [h2]
  · rintro ⟨a, b⟩; unfold gNorm; dsimp only
    have ha : ∃ q, a = 2 * q ∨ a = 2 * q + 1 := ⟨a / 2, by omega⟩
    have hb : ∃ q, b = 2 * q ∨ b = 2 * q + 1 := ⟨b / 2, by omega⟩
    rcases ha with ⟨qa, rfl | rfl⟩ <;> rcases hb with ⟨qb, rfl | rfl⟩
    · have h : (2 * qa) ^ 2 + (2 * qb) ^ 2 = 4 * (qa ^ 2 + qb ^ 2) := by ring
      rw [h]; omega
    · have h : (2 * qa) ^ 2 + (2 * qb + 1) ^ 2 = 4 * (qa ^ 2 + qb ^ 2 + qb) + 1 := by ring
      rw [h]; omega
    · have h : (2 * qa + 1) ^ 2 + (2 * qb) ^ 2 = 4 * (qa ^ 2 + qa + qb ^ 2) + 1 := by ring
      rw [h]; omega
    · have h : (2 * qa + 1) ^ 2 + (2 * qb + 1) ^ 2 = 4 * (qa ^ 2 + qa + qb ^ 2 + qb) + 2 := by ring
      rw [h]; omega

end B30A_1
