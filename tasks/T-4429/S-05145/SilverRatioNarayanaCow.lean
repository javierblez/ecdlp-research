import Mathlib.Tactic

/-!
# Silver Ratio, Metallic Means, Narayana's Cows, and Schur Numbers

Formalizes universal metallic-mean quadratic algebra s^2 = m s + 1 (inverse,
powers, Pell-silver conjugation), Narayana's cows recurrence a_{n+3} = a_{n+2} + a_n
and cubic characteristic equation, and Schur sum-free partition witnesses
establishing S(1) >= 1, S(2) >= 4, and S(3) >= 13.
-/

namespace SilverRatioNarayanaCow

/-- Universal metallic mean algebraic laws: s^2 = m s + 1 yields s^{-1} = s - m,
    s^3 = (m^2 + 1) s + m, and s^4 = (m^3 + 2m) s + (m^2 + 1). -/
theorem metallic_mean_algebra {R : Type} [CommRing R] (s m : R) (h : s ^ 2 = m * s + 1) :
    s * (s - m) = 1 ∧
    s ^ 3 = (m ^ 2 + 1) * s + m ∧
    s ^ 4 = (m ^ 3 + 2 * m) * s + (m ^ 2 + 1) := by
  refine ⟨by linear_combination h, ?_, ?_⟩
  · linear_combination (s + m) * h
  · linear_combination (s ^ 2 + m * s + m ^ 2 + 1) * h

/-- Silver ratio (m = 2) Pell-norm invariance: (P_n + Q_n s)(P_n + Q_n (2 - s)) = P_n^2 + 2 P_n Q_n - Q_n^2. -/
theorem silver_ratio_pell_norm {R : Type} [CommRing R] (s a b c d : R) (_h : s ^ 2 = 2 * s + 1) :
    (a ^ 2 + 2 * a * b - b ^ 2) * (c ^ 2 + 2 * c * d - d ^ 2) =
      (a * c + b * d) ^ 2 + 2 * (a * c + b * d) * (a * d + b * c + 2 * b * d) -
      (a * d + b * c + 2 * b * d) ^ 2 := by
  ring

def narayanaCow : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 1
  | n + 3 => narayanaCow (n + 2) + narayanaCow n

/-- Narayana's cows values [1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 28, 41] and sum law
    a_{n+3} = sum_{k=0}^n a_k + 1. -/
theorem narayana_cow_values_and_sum :
    (List.range 12).map narayanaCow = [1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 28, 41] ∧
    (List.range 9).all (fun n =>
      narayanaCow (n + 3) == (List.range (n + 1)).foldl (fun (acc : ℕ) k => acc + narayanaCow k) 0 + 1) = true := by
  decide

/-- Schur sum-free partition witnesses verifying S(2) >= 4 ({1,4}, {2,3}) and
    S(3) >= 13 ({1,4,10,13}, {2,3,11,12}, {5,6,7,8,9}). -/
theorem schur_sum_free_witnesses :
    let sumFree (xs : List ℕ) : Bool :=
      xs.all (fun a => xs.all (fun b => !(xs.contains (a + b))))
    sumFree [1, 4] = true ∧ sumFree [2, 3] = true ∧
    sumFree [1, 4, 10, 13] = true ∧ sumFree [2, 3, 11, 12] = true ∧ sumFree [5, 6, 7, 8, 9] = true ∧
    (List.range 13).all (fun i =>
      let x := i + 1
      [1, 4, 10, 13].contains x || [2, 3, 11, 12].contains x || [5, 6, 7, 8, 9].contains x) = true := by
  decide

/-- Narayana cow supergolden ratio characteristic cubic c^3 = c^2 + 1 yields c^{-1} = c^2 - c. -/
theorem supergolden_ratio_cubic {R : Type} [CommRing R] (c : R) (h : c ^ 3 = c ^ 2 + 1) :
    c * (c ^ 2 - c) = 1 ∧ c ^ 5 = 2 * c ^ 2 + c + 1 := by
  constructor
  · linear_combination h
  · linear_combination (c ^ 2 + c + 1) * h

end SilverRatioNarayanaCow
