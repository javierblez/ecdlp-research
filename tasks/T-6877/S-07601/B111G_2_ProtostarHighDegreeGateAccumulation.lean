import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B111G_2

def homogPoly {F : Type*} [CommRing F] (d : ℕ) (a : ℕ → F) (x u : F) : F :=
  ∑ j ∈ Finset.range (d + 1), a j * x ^ j * u ^ (d - j)

/-- `Protostar` (ASIACRYPT 2023) Arbitrary-Degree Gate Homogenization,
    Cubic/Quartic Cross-Term Slack Folding & Pedersen-Committed Error Accumulation Theorem. -/
theorem protostar_high_degree_gate_accumulation
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (d : ℕ) (a : ℕ → F) (lam x u : F),
      homogPoly d a (lam * x) (lam * u) = lam ^ d * homogPoly d a x u) ∧
    (∀ (a : ℕ → F) (x1 u1 x2 u2 r : F),
      let T1 := a 0 * (3 * u1 ^ 2 * u2) + a 1 * (x2 * u1 ^ 2 + 2 * x1 * u1 * u2) +
                a 2 * (x1 ^ 2 * u2 + 2 * x1 * x2 * u1) + a 3 * (3 * x1 ^ 2 * x2)
      let T2 := a 0 * (3 * u1 * u2 ^ 2) + a 1 * (x1 * u2 ^ 2 + 2 * x2 * u1 * u2) +
                a 2 * (x2 ^ 2 * u1 + 2 * x1 * x2 * u2) + a 3 * (3 * x1 * x2 ^ 2)
      homogPoly 3 a (x1 + r * x2) (u1 + r * u2) =
        homogPoly 3 a x1 u1 + r * T1 + r ^ 2 * T2 + r ^ 3 * homogPoly 3 a x2 u2) ∧
    (∀ (a : ℕ → F) (x1 u1 x2 u2 r : F),
      let Q1 := a 0 * (4 * u1 ^ 3 * u2) + a 1 * (x2 * u1 ^ 3 + 3 * x1 * u1 ^ 2 * u2) +
                a 2 * (2 * x1 * x2 * u1 ^ 2 + 2 * x1 ^ 2 * u1 * u2) +
                a 3 * (x1 ^ 3 * u2 + 3 * x1 ^ 2 * x2 * u1) + a 4 * (4 * x1 ^ 3 * x2)
      let Q2 := a 0 * (6 * u1 ^ 2 * u2 ^ 2) + a 1 * (3 * x2 * u1 ^ 2 * u2 + 3 * x1 * u1 * u2 ^ 2) +
                a 2 * (x2 ^ 2 * u1 ^ 2 + 4 * x1 * x2 * u1 * u2 + x1 ^ 2 * u2 ^ 2) +
                a 3 * (3 * x1 ^ 2 * x2 * u2 + 3 * x1 * x2 ^ 2 * u1) + a 4 * (6 * x1 ^ 2 * x2 ^ 2)
      let Q3 := a 0 * (4 * u1 * u2 ^ 3) + a 1 * (x1 * u2 ^ 3 + 3 * x2 * u1 * u2 ^ 2) +
                a 2 * (2 * x1 * x2 * u2 ^ 2 + 2 * x2 ^ 2 * u1 * u2) +
                a 3 * (x2 ^ 3 * u1 + 3 * x1 * x2 ^ 2 * u2) + a 4 * (4 * x1 * x2 ^ 3)
      homogPoly 4 a (x1 + r * x2) (u1 + r * u2) =
        homogPoly 4 a x1 u1 + r * Q1 + r ^ 2 * Q2 + r ^ 3 * Q3 + r ^ 4 * homogPoly 4 a x2 u2) ∧
    (∀ (d : ℕ) (E1 E2 ρ1 ρ2 r : F) (T τ : ℕ → F) (G H : Gp),
      let CE1 := smul E1 G + smul ρ1 H
      let CE2 := smul E2 G + smul ρ2 H
      let CT := fun k => smul (T k) G + smul (τ k) H
      let E' := E1 + (∑ k ∈ Finset.range (d - 1), r ^ (k + 1) * T k) + r ^ d * E2
      let ρ' := ρ1 + (∑ k ∈ Finset.range (d - 1), r ^ (k + 1) * τ k) + r ^ d * ρ2
      CE1 + (∑ k ∈ Finset.range (d - 1), smul (r ^ (k + 1)) (CT k)) + smul (r ^ d) CE2 =
        smul E' G + smul ρ' H) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (M : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (f i) P) = smul (∑ i ∈ Finset.range M, f i) P := by
    intro M f P
    induction M with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d a lam x u
    dsimp only [homogPoly]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : lam ^ j * lam ^ (d - j) = lam ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [mul_pow, mul_pow]
    calc a j * (lam ^ j * x ^ j) * (lam ^ (d - j) * u ^ (d - j))
        = (lam ^ j * lam ^ (d - j)) * (a j * x ^ j * u ^ (d - j)) := by ring
      _ = lam ^ d * (a j * x ^ j * u ^ (d - j)) := by rw [hpow]
  · intro a x1 u1 x2 u2 r T1 T2
    dsimp only [homogPoly, T1, T2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  · intro a x1 u1 x2 u2 r Q1 Q2 Q3
    dsimp only [homogPoly, Q1, Q2, Q3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  · intro d E1 E2 ρ1 ρ2 r T τ G H CE1 CE2 CT E' ρ'
    dsimp only [CE1, CE2, CT, E', ρ']
    have hCT_sum : (∑ k ∈ Finset.range (d - 1), smul (r ^ (k + 1)) (smul (T k) G + smul (τ k) H)) =
        smul (∑ k ∈ Finset.range (d - 1), r ^ (k + 1) * T k) G +
        smul (∑ k ∈ Finset.range (d - 1), r ^ (k + 1) * τ k) H := by
      rw [← hsumL, ← hsumL, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [haddR, ← hmul, ← hmul]
    rw [hCT_sum, haddR, ← hmul, ← hmul, haddL, haddL, haddL, haddL]
    abel

end B111G_2
