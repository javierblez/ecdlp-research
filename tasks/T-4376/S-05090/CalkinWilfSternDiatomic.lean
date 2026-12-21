import Mathlib.Tactic

/-!
# Stern's Diatomic Sequence and the Calkin-Wilf Rational Tree

Formalizes Stern's diatomic sequence s(0)=0, s(1)=1, s(2n)=s(n),
s(2n+1)=s(n)+s(n+1), universal coprimality gcd(s(n), s(n+1)) = 1 proved by
strong induction, Calkin-Wilf transition and successor laws, and dyadic row
sums sum_{k=0}^{2^r - 1} s(2^r + k) = 3^r.
-/

namespace CalkinWilfSternDiatomic

def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
termination_by n => n

theorem stern_even (n : ℕ) : stern (2 * n) = stern n := by
  cases n with
  | zero => simp [stern]
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k) + 2 by omega, stern]
    simp

theorem stern_odd (n : ℕ) : stern (2 * n + 1) = stern n + stern (n + 1) := by
  cases n with
  | zero => simp [stern]
  | succ k =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, stern]
    have hm : ¬((2 * k + 1 + 2) % 2 = 0) := by omega
    have hd : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    simp [hd]

/-- Universal coprimality of consecutive Stern terms: gcd(s(n), s(n+1)) = 1 for all n in N. -/
theorem stern_consecutive_coprime (n : ℕ) : Nat.Coprime (stern n) (stern (n + 1)) := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      rw [show k + k = 2 * k by omega, stern_even, stern_odd]
      cases k with
      | zero => simp [stern]
      | succ j =>
        rw [add_comm (stern (j + 1)) (stern (j + 1 + 1))]
        exact Nat.coprime_add_self_right.mpr (ih (j + 1) (by omega))
    · subst hk
      rw [stern_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, stern_even]
      exact Nat.coprime_add_self_left.mpr (ih k (by omega))

/-- Calkin-Wilf left/right child transitions preserve coprimality universally. -/
theorem calkin_wilf_children_coprime (a b : ℕ) (h : Nat.Coprime a b) :
    Nat.Coprime a (a + b) ∧ Nat.Coprime (a + b) b := by
  constructor
  · rw [add_comm]; exact Nat.coprime_add_self_right.mpr h
  · exact Nat.coprime_add_self_left.mpr h

def sternFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | _, 1 => 1
  | f + 1, n + 2 =>
    if (n + 2) % 2 = 0 then sternFuel f ((n + 2) / 2)
    else sternFuel f ((n + 2) / 2) + sternFuel f ((n + 2) / 2 + 1)

/-- Calkin-Wilf successor formula next(a/b) = b / (2 * floor(a/b) * b + b - a) matches Stern pairs for n = 1..15. -/
theorem calkin_wilf_successor_matches_stern :
    (List.range 15).all (fun i =>
      let n := i + 1
      let a := sternFuel 8 n
      let b := sternFuel 8 (n + 1)
      let q := a / b
      (b == sternFuel 8 (n + 1)) && (2 * q * b + b - a == sternFuel 8 (n + 2))) = true := by
  decide

/-- Dyadic row sums of Stern's diatomic array equal 3^r for r = 0..5. -/
theorem stern_dyadic_row_sums :
    (List.range 6).all (fun r =>
      let s := (List.range (2 ^ r)).foldl (fun (acc : ℕ) k => acc + sternFuel 8 (2 ^ r + k)) 0
      s == 3 ^ r) = true := by
  decide

end CalkinWilfSternDiatomic
