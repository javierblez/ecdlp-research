import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B78G_2

open Finset

def wip {F : Type*} [CommRing F] (m : ℕ) (y : F) (a b : ℕ → F) : F :=
  ∑ i ∈ Finset.range m, a i * b i * y ^ (i + 1)

def wipCom {F Gp : Type*} [CommRing F] [AddCommGroup Gp] (smul : F → Gp → Gp)
    (m : ℕ) (y : F) (G H : ℕ → Gp) (U V : Gp) (a b : ℕ → F) (α : F) : Gp :=
  (∑ i ∈ Finset.range m, smul (a i) (G i)) +
  (∑ i ∈ Finset.range m, smul (b i) (H i)) +
  smul (wip m y a b) U + smul α V

private theorem smul_sum_range {F Gp : Type*} [CommRing F] [AddCommGroup Gp] (smul : F → Gp → Gp)
    (haddR : ∀ (c : F) (P Q : Gp), smul c (P + Q) = smul c P + smul c Q)
    (m : ℕ) (c : F) (f : ℕ → Gp) :
    smul c (∑ i ∈ Finset.range m, f i) = ∑ i ∈ Finset.range m, smul c (f i) := by
  have h0R : smul c 0 = 0 := by
    have h := haddR c 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := smul c 0) (by rw [add_zero]; exact h.symm)
  induction m with
  | zero => simp [h0R]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]

/-- `Bulletproofs+` (Chung-Han-Ju-Kim-Lee, FC 2022) Weighted Inner-Product Argument (`WIP`):
    Asymmetric `y^m`-Weighted Halving, Zero-Knowledge Group Commitment Folding & 3-Challenge Laurent Soundness. -/
theorem bulletproofs_plus_weighted_ipa
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp] (smul : F → Gp → Gp)
    (h1 : ∀ P : Gp, smul 1 P = P)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (m : ℕ) (x x_inv y : F) (a b : ℕ → F), x * x_inv = 1 →
      let a' := fun i => x * a i + x_inv * y ^ m * a (m + i)
      let b' := fun i => x_inv * b i + x * b (m + i)
      wip m y a' b' =
        wip (2 * m) y a b +
        x ^ 2 * (∑ i ∈ Finset.range m, a i * b (m + i) * y ^ (i + 1)) +
        x_inv ^ 2 * (∑ i ∈ Finset.range m, a (m + i) * b i * y ^ (m + i + 1))) ∧
    (∀ (m : ℕ) (x x_inv y y_inv α δL δR : F) (a b : ℕ → F) (G H : ℕ → Gp) (U V : Gp),
      x * x_inv = 1 → y * y_inv = 1 →
      let a' := fun i => x * a i + x_inv * y ^ m * a (m + i)
      let b' := fun i => x_inv * b i + x * b (m + i)
      let G' := fun i => smul x_inv (G i) + smul (x * y_inv ^ m) (G (m + i))
      let H' := fun i => smul x (H i) + smul x_inv (H (m + i))
      let dL := ∑ i ∈ Finset.range m, a i * b (m + i) * y ^ (i + 1)
      let dR := ∑ i ∈ Finset.range m, a (m + i) * b i * y ^ (m + i + 1)
      let L := (∑ i ∈ Finset.range m, smul (y_inv ^ m * a i) (G (m + i))) +
               (∑ i ∈ Finset.range m, smul (b (m + i)) (H i)) + smul dL U + smul δL V
      let R := (∑ i ∈ Finset.range m, smul (y ^ m * a (m + i)) (G i)) +
               (∑ i ∈ Finset.range m, smul (b i) (H (m + i))) + smul dR U + smul δR V
      wipCom smul m y G' H' U V a' b' (α + x ^ 2 * δL + x_inv ^ 2 * δR) =
        wipCom smul (2 * m) y G H U V a b α + smul (x ^ 2) L + smul (x_inv ^ 2) R) ∧
    (∀ (x1 x2 x3 xi1 xi2 xi3 d0 dL dR : F),
      x1 * xi1 = 1 → x2 * xi2 = 1 → x3 * xi3 = 1 →
      d0 + x1 ^ 2 * dL + xi1 ^ 2 * dR = 0 →
      d0 + x2 ^ 2 * dL + xi2 ^ 2 * dR = 0 →
      d0 + x3 ^ 2 * dL + xi3 ^ 2 * dR = 0 →
      let V := (x1 ^ 2 - x2 ^ 2) * (x2 ^ 2 - x3 ^ 2) * (x3 ^ 2 - x1 ^ 2)
      V * dL = 0 ∧ V * dR = 0 ∧ V * d0 = 0) := by
  have hwip : ∀ (m : ℕ) (x x_inv y : F) (a b : ℕ → F), x * x_inv = 1 →
      let a' := fun i => x * a i + x_inv * y ^ m * a (m + i)
      let b' := fun i => x_inv * b i + x * b (m + i)
      wip m y a' b' =
        wip (2 * m) y a b +
        x ^ 2 * (∑ i ∈ Finset.range m, a i * b (m + i) * y ^ (i + 1)) +
        x_inv ^ 2 * (∑ i ∈ Finset.range m, a (m + i) * b i * y ^ (m + i + 1)) := by
    intro m x x_inv y a b hxinv a' b'
    unfold wip
    have h2m : 2 * m = m + m := by omega
    rw [h2m, Finset.sum_range_add]
    have hmul_sum : ∀ (n : ℕ) (c : F) (f : ℕ → F), c * ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, c * f i := by
      intro n c f
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    rw [hmul_sum, hmul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [a', b']
    have hpow : y ^ (m + i + 1) = y ^ m * y ^ (i + 1) := by
      have hexp : m + i + 1 = m + (i + 1) := by omega
      rw [hexp, pow_add]
    rw [hpow]
    calc (x * a i + x_inv * y ^ m * a (m + i)) * (x_inv * b i + x * b (m + i)) * y ^ (i + 1)
        = (x * x_inv) * (a i * b i * y ^ (i + 1)) +
          (x * x_inv) * (a (m + i) * b (m + i) * (y ^ m * y ^ (i + 1))) +
          x ^ 2 * (a i * b (m + i) * y ^ (i + 1)) +
          x_inv ^ 2 * (a (m + i) * b i * (y ^ m * y ^ (i + 1))) := by ring
      _ = a i * b i * y ^ (i + 1) + a (m + i) * b (m + i) * (y ^ m * y ^ (i + 1)) +
          x ^ 2 * (a i * b (m + i) * y ^ (i + 1)) +
          x_inv ^ 2 * (a (m + i) * b i * (y ^ m * y ^ (i + 1))) := by rw [hxinv]; ring
  have hcom : ∀ (m : ℕ) (x x_inv y y_inv α δL δR : F) (a b : ℕ → F) (G H : ℕ → Gp) (U V : Gp),
      x * x_inv = 1 → y * y_inv = 1 →
      let a' := fun i => x * a i + x_inv * y ^ m * a (m + i)
      let b' := fun i => x_inv * b i + x * b (m + i)
      let G' := fun i => smul x_inv (G i) + smul (x * y_inv ^ m) (G (m + i))
      let H' := fun i => smul x (H i) + smul x_inv (H (m + i))
      let dL := ∑ i ∈ Finset.range m, a i * b (m + i) * y ^ (i + 1)
      let dR := ∑ i ∈ Finset.range m, a (m + i) * b i * y ^ (m + i + 1)
      let L := (∑ i ∈ Finset.range m, smul (y_inv ^ m * a i) (G (m + i))) +
               (∑ i ∈ Finset.range m, smul (b (m + i)) (H i)) + smul dL U + smul δL V
      let R := (∑ i ∈ Finset.range m, smul (y ^ m * a (m + i)) (G i)) +
               (∑ i ∈ Finset.range m, smul (b i) (H (m + i))) + smul dR U + smul δR V
      wipCom smul m y G' H' U V a' b' (α + x ^ 2 * δL + x_inv ^ 2 * δR) =
        wipCom smul (2 * m) y G H U V a b α + smul (x ^ 2) L + smul (x_inv ^ 2) R := by
    intro m x x_inv y y_inv α δL δR a b G H U V hxinv hyinv a' b' G' H' dL dR L R
    have hyym : y ^ m * y_inv ^ m = 1 := by rw [← mul_pow, hyinv, one_pow]
    have hGsum : (∑ i ∈ Finset.range m, smul (a' i) (G' i)) =
        (∑ i ∈ Finset.range (2 * m), smul (a i) (G i)) +
        smul (x ^ 2) (∑ i ∈ Finset.range m, smul (y_inv ^ m * a i) (G (m + i))) +
        smul (x_inv ^ 2) (∑ i ∈ Finset.range m, smul (y ^ m * a (m + i)) (G i)) := by
      have h2m : 2 * m = m + m := by omega
      rw [h2m, Finset.sum_range_add, smul_sum_range smul haddR, smul_sum_range smul haddR]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [a', G']
      rw [haddR, haddL, haddL, ← hmul, ← hmul, ← hmul, ← hmul, ← hmul, ← hmul]
      have c1 : x * a i * x_inv = a i := by
        calc x * a i * x_inv = (x * x_inv) * a i := by ring
          _ = a i := by rw [hxinv, one_mul]
      have c2 : x_inv * y ^ m * a (m + i) * (x * y_inv ^ m) = a (m + i) := by
        calc x_inv * y ^ m * a (m + i) * (x * y_inv ^ m) = (x * x_inv) * (y ^ m * y_inv ^ m) * a (m + i) := by ring
          _ = a (m + i) := by rw [hxinv, hyym]; ring
      have c3 : x * a i * (x * y_inv ^ m) = x ^ 2 * (y_inv ^ m * a i) := by ring
      have c4 : x_inv * y ^ m * a (m + i) * x_inv = x_inv ^ 2 * (y ^ m * a (m + i)) := by ring
      rw [c1, c2, c3, c4]; abel
    have hHsum : (∑ i ∈ Finset.range m, smul (b' i) (H' i)) =
        (∑ i ∈ Finset.range (2 * m), smul (b i) (H i)) +
        smul (x ^ 2) (∑ i ∈ Finset.range m, smul (b (m + i)) (H i)) +
        smul (x_inv ^ 2) (∑ i ∈ Finset.range m, smul (b i) (H (m + i))) := by
      have h2m : 2 * m = m + m := by omega
      rw [h2m, Finset.sum_range_add, smul_sum_range smul haddR, smul_sum_range smul haddR]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [b', H']
      rw [haddR, haddL, haddL, ← hmul, ← hmul, ← hmul, ← hmul, ← hmul, ← hmul]
      have c1 : x_inv * b i * x = b i := by
        calc x_inv * b i * x = (x * x_inv) * b i := by ring
          _ = b i := by rw [hxinv, one_mul]
      have c2 : x * b (m + i) * x_inv = b (m + i) := by
        calc x * b (m + i) * x_inv = (x * x_inv) * b (m + i) := by ring
          _ = b (m + i) := by rw [hxinv, one_mul]
      have c3 : x * b (m + i) * x = x ^ 2 * b (m + i) := by ring
      have c4 : x_inv * b i * x_inv = x_inv ^ 2 * b i := by ring
      rw [c1, c2, c3, c4]; abel
    unfold wipCom
    rw [hGsum, hHsum, hwip m x x_inv y a b hxinv]
    dsimp only [L, R, dL, dR]
    rw [haddL, haddL, haddL, haddL, haddR, haddR, haddR, haddR, haddR, haddR,
        hmul, hmul, hmul, hmul]
    abel
  have hvand : ∀ (x1 x2 x3 xi1 xi2 xi3 d0 dL dR : F),
      x1 * xi1 = 1 → x2 * xi2 = 1 → x3 * xi3 = 1 →
      d0 + x1 ^ 2 * dL + xi1 ^ 2 * dR = 0 →
      d0 + x2 ^ 2 * dL + xi2 ^ 2 * dR = 0 →
      d0 + x3 ^ 2 * dL + xi3 ^ 2 * dR = 0 →
      let V := (x1 ^ 2 - x2 ^ 2) * (x2 ^ 2 - x3 ^ 2) * (x3 ^ 2 - x1 ^ 2)
      V * dL = 0 ∧ V * dR = 0 ∧ V * d0 = 0 := by
    intro x1 x2 x3 xi1 xi2 xi3 d0 dL dR h1 h2 h3 e1 e2 e3
    set b1 := x1 ^ 2; set b2 := x2 ^ 2; set b3 := x3 ^ 2
    set bi1 := xi1 ^ 2; set bi2 := xi2 ^ 2; set bi3 := xi3 ^ 2
    have hbi1 : b1 * bi1 = 1 := by dsimp only [b1, bi1]; rw [← mul_pow, h1, one_pow]
    have hbi2 : b2 * bi2 = 1 := by dsimp only [b2, bi2]; rw [← mul_pow, h2, one_pow]
    have hbi3 : b3 * bi3 = 1 := by dsimp only [b3, bi3]; rw [← mul_pow, h3, one_pow]
    have q1 : b1 * d0 + b1 ^ 2 * dL + dR = 0 := by
      calc b1 * d0 + b1 ^ 2 * dL + dR = b1 * (d0 + b1 * dL + bi1 * dR) - dR * (b1 * bi1 - 1) := by ring
        _ = 0 := by rw [e1, hbi1]; ring
    have q2 : b2 * d0 + b2 ^ 2 * dL + dR = 0 := by
      calc b2 * d0 + b2 ^ 2 * dL + dR = b2 * (d0 + b2 * dL + bi2 * dR) - dR * (b2 * bi2 - 1) := by ring
        _ = 0 := by rw [e2, hbi2]; ring
    have q3 : b3 * d0 + b3 ^ 2 * dL + dR = 0 := by
      calc b3 * d0 + b3 ^ 2 * dL + dR = b3 * (d0 + b3 * dL + bi3 * dR) - dR * (b3 * bi3 - 1) := by ring
        _ = 0 := by rw [e3, hbi3]; ring
    refine ⟨?_, ?_, ?_⟩
    · calc (b1 - b2) * (b2 - b3) * (b3 - b1) * dL
          = -((b2 - b3) * (b1 * d0 + b1 ^ 2 * dL + dR) +
              (b3 - b1) * (b2 * d0 + b2 ^ 2 * dL + dR) +
              (b1 - b2) * (b3 * d0 + b3 ^ 2 * dL + dR)) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
    · calc (b1 - b2) * (b2 - b3) * (b3 - b1) * dR
          = -(b2 * b3 * (b2 - b3) * (b1 * d0 + b1 ^ 2 * dL + dR) +
              b3 * b1 * (b3 - b1) * (b2 * d0 + b2 ^ 2 * dL + dR) +
              b1 * b2 * (b1 - b2) * (b3 * d0 + b3 ^ 2 * dL + dR)) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
    · calc (b1 - b2) * (b2 - b3) * (b3 - b1) * d0
          = (b2 ^ 2 - b3 ^ 2) * (b1 * d0 + b1 ^ 2 * dL + dR) +
            (b3 ^ 2 - b1 ^ 2) * (b2 * d0 + b2 ^ 2 * dL + dR) +
            (b1 ^ 2 - b2 ^ 2) * (b3 * d0 + b3 ^ 2 * dL + dR) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
  exact ⟨hwip, hcom, hvand⟩

end B78G_2
