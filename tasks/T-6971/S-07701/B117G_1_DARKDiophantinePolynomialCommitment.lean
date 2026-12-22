import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B117G_1

def evalZ (m : ℕ) (a : ℕ → ℤ) (z : ℤ) : ℤ :=
  ∑ i ∈ Finset.range m, a i * z ^ i

def comZ {Gp : Type*} [AddCommGroup Gp] (m : ℕ) (a : ℕ → ℤ) (q : ℤ) (G : Gp) : Gp :=
  (evalZ m a q) • G

def darkFold {Gp : Type*} [AddCommGroup Gp] (q z : ℤ) (G : Gp) :
    (d : ℕ) → (ℕ → ℤ) → (ℕ → ℤ) → (ℤ × Gp × ℤ)
  | 0, _, a => (a 0, (a 0) • G, a 0)
  | k + 1, αs, a =>
    let m := 2 ^ k
    let a' := fun j => αs 0 * a j + a (m + j)
    darkFold q z G k (fun r => αs (r + 1)) a'

/-- `DARK` (Bünz-Fisch-Szepieniec, EUROCRYPT 2020) Unknown-Order Diophantine `PCS`:
    Halving Split, Folded Homomorphism & `d`-Round Recursive Evaluation Collapse Theorem. -/
theorem dark_diophantine_polynomial_commitment
    {Gp : Type*} [AddCommGroup Gp] :
    (∀ (m : ℕ) (a : ℕ → ℤ) (q z : ℤ) (G : Gp),
      let aL := fun j => a j
      let aR := fun j => a (m + j)
      evalZ (2 * m) a z = evalZ m aL z + z ^ m * evalZ m aR z ∧
      comZ (2 * m) a q G = comZ m aL q G + (q ^ m) • comZ m aR q G) ∧
    (∀ (m : ℕ) (aL aR : ℕ → ℤ) (α q z : ℤ) (G : Gp),
      let a' := fun j => α * aL j + aR j
      evalZ m a' z = α * evalZ m aL z + evalZ m aR z ∧
      comZ m a' q G = α • comZ m aL q G + comZ m aR q G) ∧
    (∀ (d : ℕ) (αs a : ℕ → ℤ) (q z : ℤ) (G : Gp),
      let res := darkFold q z G d αs a
      res.2.1 = res.1 • G ∧ res.2.2 = res.1) := by
  have heval_split : ∀ (m : ℕ) (a : ℕ → ℤ) (z : ℤ),
      evalZ (2 * m) a z = evalZ m a z + z ^ m * evalZ m (fun j => a (m + j)) z := by
    intro m a z
    dsimp only [evalZ]
    have h2 : 2 * m = m + m := two_mul m
    rw [h2, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  have heval_fold : ∀ (m : ℕ) (aL aR : ℕ → ℤ) (α z : ℤ),
      evalZ m (fun j => α * aL j + aR j) z = α * evalZ m aL z + evalZ m aR z := by
    intro m aL aR α z
    dsimp only [evalZ]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · intro m a q z G aL aR
    refine ⟨heval_split m a z, ?_⟩
    dsimp only [comZ, aL, aR]
    rw [heval_split m a q, add_zsmul, mul_zsmul]
  · intro m aL aR α q z G a'
    refine ⟨heval_fold m aL aR α z, ?_⟩
    dsimp only [comZ, a']
    rw [heval_fold m aL aR α q, add_zsmul, mul_zsmul]
  · intro d
    induction d with
    | zero =>
      intro αs a q z G
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro αs a q z G
      dsimp only [darkFold]
      exact ih (fun r => αs (r + 1)) (fun j => αs 0 * a j + a (2 ^ k + j)) q z G

end B117G_1
