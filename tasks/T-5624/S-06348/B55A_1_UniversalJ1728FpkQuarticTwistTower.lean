import Mathlib.Tactic.Ring

namespace B55A_1

def gSub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def gMul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def gNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.2 ^ 2

def gPow (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => gMul (gPow z k) z

private theorem gMul_assoc (x y z : ℤ × ℤ) : gMul (gMul x y) z = gMul x (gMul y z) := by
  unfold gMul; apply Prod.ext <;> ring

private theorem gMul_one (z : ℤ × ℤ) : gMul z (1, 0) = z := by
  rcases z with ⟨a, b⟩; unfold gMul; apply Prod.ext <;> ring

private theorem gOne_mul (z : ℤ × ℤ) : gMul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; unfold gMul; apply Prod.ext <;> ring

private theorem gNorm_mul (x y : ℤ × ℤ) : gNorm (gMul x y) = gNorm x * gNorm y := by
  unfold gNorm gMul; ring

private theorem gPow_add (z : ℤ × ℤ) (m n : ℕ) : gPow z (m + n) = gMul (gPow z m) (gPow z n) := by
  induction n with
  | zero => simp [gPow, gMul_one]
  | succ n ih => rw [← Nat.add_assoc, gPow, gPow, ih, gMul_assoc]

private theorem gPow_mul (z : ℤ × ℤ) (k m : ℕ) : gPow z (k * m) = gPow (gPow z k) m := by
  induction m with
  | zero => simp [gPow]
  | succ m ih => rw [Nat.mul_succ, gPow_add, gPow, ih]

private theorem gNorm_pow (z : ℤ × ℤ) (k : ℕ) : gNorm (gPow z k) = gNorm z ^ k := by
  induction k with
  | zero => unfold gPow gNorm; ring
  | succ k ih => rw [gPow, gNorm_mul, ih, pow_succ]

/-- Universal `j = 1728` `F_{p^k}` Frobenius Tower & Quartic/Quadratic Twist Order Laws for ALL `k : ℕ`:
    `#E(F_{p^(2k)})`, `#E(F_{p^(4k)})` Twist Products, 4-Twist Sum `4*(p^k + 1)` & Pair Sum `2*(p^(2k) + 1)`. -/
theorem universal_j1728_fpk_quartic_twist_tower (π : ℤ × ℤ) (k : ℕ) :
    let z := gPow π k
    let p := gNorm π
    (gNorm z = p ^ k) ∧
    (∀ m : ℕ, gPow π (k * m) = gPow z m) ∧
    (gNorm (gSub (gPow π (2 * k)) (1, 0)) = gNorm (gSub z (1, 0)) * gNorm (gSub z (-1, 0))) ∧
    (gNorm (gSub (gPow π (4 * k)) (1, 0)) =
      gNorm (gSub z (1, 0)) * gNorm (gSub z (-1, 0)) *
      gNorm (gSub z (0, 1)) * gNorm (gSub z (0, -1))) ∧
    (gNorm (gSub z (1, 0)) + gNorm (gSub z (-1, 0)) +
      gNorm (gSub z (0, 1)) + gNorm (gSub z (0, -1)) = 4 * (p ^ k + 1)) ∧
    (gNorm (gSub z (1, 0)) * gNorm (gSub z (-1, 0)) +
      gNorm (gSub z (0, 1)) * gNorm (gSub z (0, -1)) = 2 * (p ^ (2 * k) + 1)) := by
  dsimp only
  set z := gPow π k
  have hnorm : gNorm z = gNorm π ^ k := gNorm_pow π k
  have h2k : gPow π (2 * k) = gMul z z := by
    rw [mul_comm 2 k, gPow_mul]; simp only [gPow, gOne_mul]; rfl
  have h4k : gPow π (4 * k) = gMul (gMul (gMul z z) z) z := by
    rw [mul_comm 4 k, gPow_mul]; simp only [gPow, gOne_mul]; rfl
  refine ⟨hnorm, fun m => gPow_mul π k m, ?_, ?_, ?_, ?_⟩
  · rw [h2k, ← gNorm_mul]
    congr 1; unfold gMul gSub; apply Prod.ext <;> ring
  · rw [h4k, ← gNorm_mul, ← gNorm_mul, ← gNorm_mul]
    congr 1; unfold gMul gSub; apply Prod.ext <;> ring
  · rw [← hnorm]; unfold gNorm gSub; ring
  · have hp2 : gNorm π ^ (2 * k) = (gNorm π ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
    rw [hp2, ← hnorm]; unfold gNorm gSub; ring

end B55A_1
