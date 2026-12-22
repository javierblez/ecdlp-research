import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B38G_2

def winStep {G : Type*} [AddCommGroup G] (P : G) (acc : G) (w : ℕ × ℕ) : G :=
  ((2 ^ w.1 : ℕ) : ℤ) • acc + (w.2 : ℤ) • P

def totalShift : List (ℕ × ℕ) → ℕ
  | [] => 0
  | w :: ws => w.1 + totalShift ws

def evalWin (acc : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => acc
  | w :: ws => evalWin (acc * 2 ^ w.1 + w.2) ws

private lemma evalWin_shift (a : ℕ) (ws : List (ℕ × ℕ)) :
    evalWin a ws = a * 2 ^ totalShift ws + evalWin 0 ws := by
  induction ws generalizing a with
  | nil => simp [evalWin, totalShift]
  | cons w tl ih =>
    unfold evalWin totalShift
    rw [ih (a * 2 ^ w.1 + w.2), ih (0 * 2 ^ w.1 + w.2)]
    rw [pow_add]
    ring

/-- Variable-Width Zero-Skip Sliding-Window Scalar Multiplication Horner Invariant, Zero-Run
    Coalescing & Stream-Concatenation Theorem over ANY `AddCommGroup G`. -/
theorem sliding_window_zero_skip_invariant {G : Type*} [AddCommGroup G] (P : G) :
    (∀ (ws : List (ℕ × ℕ)) (acc : G),
      ws.foldl (winStep P) acc = ((2 ^ totalShift ws : ℕ) : ℤ) • acc + (evalWin 0 ws : ℤ) • P) ∧
    (∀ (ws1 ws2 : List (ℕ × ℕ)) (s1 s2 d : ℕ) (acc : G),
      (ws1 ++ (s1, 0) :: (s2, d) :: ws2).foldl (winStep P) acc =
      (ws1 ++ (s1 + s2, d) :: ws2).foldl (winStep P) acc) ∧
    (∀ (ws1 ws2 : List (ℕ × ℕ)),
      evalWin 0 (ws1 ++ ws2) = evalWin 0 ws1 * 2 ^ totalShift ws2 + evalWin 0 ws2) := by
  have hfold : ∀ (ws : List (ℕ × ℕ)) (acc : G),
      ws.foldl (winStep P) acc = ((2 ^ totalShift ws : ℕ) : ℤ) • acc + (evalWin 0 ws : ℤ) • P := by
    intro ws
    induction ws with
    | nil => intro acc; simp [totalShift, evalWin]
    | cons w tl ih =>
      intro acc
      simp only [List.foldl_cons, totalShift, evalWin]
      rw [ih, winStep, zsmul_add, ← mul_zsmul, ← mul_zsmul]
      rw [evalWin_shift (0 * 2 ^ w.1 + w.2) tl]
      simp only [zero_mul, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        pow_add, add_zsmul, mul_zsmul]
      have hcomm1 : (2 : ℤ) ^ totalShift tl * (2 : ℤ) ^ w.1 = (2 : ℤ) ^ w.1 * (2 : ℤ) ^ totalShift tl := by ring
      have hcomm2 : (2 : ℤ) ^ totalShift tl * (w.2 : ℤ) = (w.2 : ℤ) * (2 : ℤ) ^ totalShift tl := by ring
      rw [← mul_zsmul, ← mul_zsmul, hcomm1, hcomm2, mul_zsmul, mul_zsmul]
      abel
  refine ⟨hfold, ?_, ?_⟩
  · intro ws1 ws2 s1 s2 d acc
    simp only [List.foldl_append, List.foldl_cons]
    congr 1
    unfold winStep; dsimp only
    simp only [Nat.cast_zero, zero_zsmul, add_zero]
    rw [← mul_zsmul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        pow_add, mul_comm ((2 : ℤ) ^ s2) ((2 : ℤ) ^ s1)]
  · intro ws1 ws2
    have happ : ∀ a : ℕ, evalWin a (ws1 ++ ws2) = evalWin (evalWin a ws1) ws2 := by
      induction ws1 with
      | nil => intro a; rfl
      | cons w tl ih => intro a; exact ih (a * 2 ^ w.1 + w.2)
    rw [happ 0, evalWin_shift]

end B38G_2
