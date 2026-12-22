import Mathlib.Tactic.Ring

namespace B54H_1

def eAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def eSub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def eMul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)
def eNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

def ePow (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => eMul (ePow z k) z

private theorem eMul_assoc (x y z : ℤ × ℤ) : eMul (eMul x y) z = eMul x (eMul y z) := by
  unfold eMul; apply Prod.ext <;> ring

private theorem eMul_one (z : ℤ × ℤ) : eMul z (1, 0) = z := by
  rcases z with ⟨a, b⟩; unfold eMul; apply Prod.ext <;> ring

private theorem eOne_mul (z : ℤ × ℤ) : eMul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; unfold eMul; apply Prod.ext <;> ring

private theorem eNorm_mul (x y : ℤ × ℤ) : eNorm (eMul x y) = eNorm x * eNorm y := by
  unfold eNorm eMul; ring

private theorem ePow_add (z : ℤ × ℤ) (m n : ℕ) : ePow z (m + n) = eMul (ePow z m) (ePow z n) := by
  induction n with
  | zero => simp [ePow, eMul_one]
  | succ n ih =>
    rw [← Nat.add_assoc, ePow, ePow, ih, eMul_assoc]

private theorem ePow_mul (z : ℤ × ℤ) (k m : ℕ) : ePow z (k * m) = ePow (ePow z k) m := by
  induction m with
  | zero => simp [ePow]
  | succ m ih =>
    rw [Nat.mul_succ, ePow_add, ePow, ih]

private theorem eNorm_pow (z : ℤ × ℤ) (k : ℕ) : eNorm (ePow z k) = eNorm z ^ k := by
  induction k with
  | zero => unfold ePow eNorm; ring
  | succ k ih => rw [ePow, eNorm_mul, ih, pow_succ]

/-- Universal `j = 0` `F_{p^k}` Frobenius Tower & Sextic/Cubic/Quadratic Twist Order Laws for ALL `k : ℕ`:
    `#E(F_{p^(2k)})`, `#E(F_{p^(3k)})`, `#E(F_{p^(6k)})` Twist Products & Universal 6-Twist Sum `6*(p^k + 1)`. -/
theorem universal_j0_fpk_twist_tower (π : ℤ × ℤ) (k : ℕ) :
    let z := ePow π k
    let p := eNorm π
    (eNorm z = p ^ k) ∧
    (∀ m : ℕ, ePow π (k * m) = ePow z m) ∧
    (eNorm (eSub (ePow π (2 * k)) (1, 0)) = eNorm (eSub z (1, 0)) * eNorm (eSub z (-1, 0))) ∧
    (eNorm (eSub (ePow π (3 * k)) (1, 0)) =
      eNorm (eSub z (1, 0)) * eNorm (eSub z (0, 1)) * eNorm (eSub z (-1, -1))) ∧
    (eNorm (eSub (ePow π (6 * k)) (1, 0)) =
      eNorm (eSub z (1, 0)) * eNorm (eSub z (-1, 0)) *
      eNorm (eSub z (0, 1)) * eNorm (eSub z (0, -1)) *
      eNorm (eSub z (-1, -1)) * eNorm (eSub z (1, 1))) ∧
    (eNorm (eSub z (1, 0)) + eNorm (eSub z (-1, 0)) +
      eNorm (eSub z (0, 1)) + eNorm (eSub z (0, -1)) +
      eNorm (eSub z (-1, -1)) + eNorm (eSub z (1, 1)) = 6 * (p ^ k + 1)) := by
  dsimp only
  set z := ePow π k
  have hnorm : eNorm z = eNorm π ^ k := eNorm_pow π k
  have h2k : ePow π (2 * k) = eMul z z := by
    rw [mul_comm 2 k, ePow_mul]; simp only [ePow, eOne_mul]; rfl
  have h3k : ePow π (3 * k) = eMul (eMul z z) z := by
    rw [mul_comm 3 k, ePow_mul]; simp only [ePow, eOne_mul]; rfl
  have h6k : ePow π (6 * k) = eMul (eMul (eMul (eMul (eMul z z) z) z) z) z := by
    rw [mul_comm 6 k, ePow_mul]; simp only [ePow, eOne_mul]; rfl
  refine ⟨hnorm, fun m => ePow_mul π k m, ?_, ?_, ?_, ?_⟩
  · rw [h2k, ← eNorm_mul]
    congr 1; unfold eMul eSub; apply Prod.ext <;> ring
  · rw [h3k, ← eNorm_mul, ← eNorm_mul]
    congr 1; unfold eMul eSub; apply Prod.ext <;> ring
  · rw [h6k, ← eNorm_mul, ← eNorm_mul, ← eNorm_mul, ← eNorm_mul, ← eNorm_mul]
    congr 1; unfold eMul eSub; apply Prod.ext <;> ring
  · rw [← hnorm]; unfold eNorm eSub; ring

end B54H_1
