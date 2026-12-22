import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B104G_1

def pietrzakState {Gp : Type*} [AddCommGroup Gp] : ℕ → ℕ → (ℕ → ℕ) → Gp × Gp → Gp × Gp
  | 0, _, _, P => P
  | d + 1, k, rs, (X, Y) =>
    let μ := (2 ^ (2 ^ d * k)) • X
    pietrzakState d k (fun j => rs (j + 1)) (rs 0 • X + μ, rs 0 • μ + Y)

/-- `Wesolowski` (EUROCRYPT 2019) & `Pietrzak` (ITCS 2019) Verifiable Delay Function Algebra:
    Single & Batched Wesolowski Verification and `d`-Round Recursive Pietrzak Halving Theorem. -/
theorem wesolowski_and_pietrzak_vdf_algebra
    {Gp : Type*} [AddCommGroup Gp] :
    (∀ (T l q r : ℕ) (X : Gp),
      2 ^ T = q * l + r →
      l • (q • X) + r • X = (2 ^ T) • X) ∧
    (∀ (m T l q r : ℕ) (X Y : ℕ → Gp) (w : ℕ → ℕ),
      2 ^ T = q * l + r →
      (∀ i < m, Y i = (2 ^ T) • X i) →
      let X_agg := ∑ i ∈ Finset.range m, w i • X i
      let Y_agg := ∑ i ∈ Finset.range m, w i • Y i
      let π_agg := q • X_agg
      l • π_agg + r • X_agg = Y_agg ∧
      π_agg = ∑ i ∈ Finset.range m, (w i * q) • X i) ∧
    (∀ (t r : ℕ) (X : Gp),
      let μ := (2 ^ t) • X
      let Y := (2 ^ (2 * t)) • X
      r • μ + Y = (2 ^ t) • (r • X + μ)) ∧
    (∀ (d k : ℕ) (rs : ℕ → ℕ) (X Y : Gp),
      Y = (2 ^ (2 ^ d * k)) • X →
      (pietrzakState d k rs (X, Y)).2 = (2 ^ k) • (pietrzakState d k rs (X, Y)).1) := by
  have hwes : ∀ (T l q r : ℕ) (X : Gp), 2 ^ T = q * l + r → l • (q • X) + r • X = (2 ^ T) • X := by
    intro T l q r X hdiv
    rw [← mul_nsmul', ← add_nsmul, mul_comm q l] at *
    rw [hdiv]
  have hhalve : ∀ (t r : ℕ) (X : Gp),
      r • ((2 ^ t) • X) + (2 ^ (2 * t)) • X = (2 ^ t) • (r • X + (2 ^ t) • X) := by
    intro t r X
    rw [nsmul_add, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul', mul_comm r (2 ^ t),
      ← pow_add, two_mul]
  have hnsmul_sum : ∀ (n M : ℕ) (f : ℕ → Gp),
      n • (∑ i ∈ Finset.range M, f i) = ∑ i ∈ Finset.range M, n • f i := by
    intro n M f
    induction M with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, nsmul_add, ih]
  refine ⟨hwes, ?_, hhalve, ?_⟩
  · intro m T l q r X Y w hdiv hY X_agg Y_agg π_agg
    have hY_agg : Y_agg = (2 ^ T) • X_agg := by
      dsimp only [X_agg, Y_agg]
      rw [hnsmul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hY i (Finset.mem_range.mp hi), ← mul_nsmul', ← mul_nsmul', mul_comm]
    refine ⟨?_, ?_⟩
    · dsimp only [π_agg]
      rw [hY_agg]
      exact hwes T l q r X_agg hdiv
    · dsimp only [π_agg, X_agg]
      rw [hnsmul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← mul_nsmul', mul_comm]
  · intro d
    induction d with
    | zero =>
      intro k rs X Y hY
      simpa [pietrzakState] using hY
    | succ m ih =>
      intro k rs X Y hY
      dsimp only [pietrzakState]
      apply ih k (fun j => rs (j + 1))
      have hexp : 2 ^ (m + 1) * k = 2 * (2 ^ m * k) := by ring
      rw [hY, hexp]
      exact hhalve (2 ^ m * k) (rs 0) X

end B104G_1
