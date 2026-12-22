import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B83G_1

def plonkGate {F : Type*} [CommRing F] (qL qR qO qM qC a b c : ℕ → F) (u : F) (i : ℕ) : F :=
  u * (qL i * a i + qR i * b i + qO i * c i) + qM i * a i * b i + u ^ 2 * qC i

def plonkCross {F : Type*} [CommRing F]
    (qL qR qO qM qC a1 b1 c1 a2 b2 c2 : ℕ → F) (u1 u2 : F) (i : ℕ) : F :=
  u1 * (qL i * a2 i + qR i * b2 i + qO i * c2 i) +
  u2 * (qL i * a1 i + qR i * b1 i + qO i * c1 i) +
  qM i * (a1 i * b2 i + a2 i * b1 i) + 2 * u1 * u2 * qC i

def pedCom {F Gp : Type*} [CommRing F] [AddCommGroup Gp] (smul : F → Gp → Gp)
    (N : ℕ) (G : ℕ → Gp) (H : Gp) (v : ℕ → F) (ρ : F) : Gp :=
  (∑ i ∈ Finset.range N, smul (v i) (G i)) + smul ρ H

/-- `Sangria` (Mohnblatt, 2023) Relaxed-PLONK Folding Scheme Theorem:
    Strict Specialization, Degree-2 Gate Folding, Commitment Homomorphism & 3-Challenge Soundness. -/
theorem sangria_relaxed_plonk_folding
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (qL qR qO qM qC a b c : ℕ → F) (i : ℕ),
      plonkGate qL qR qO qM qC a b c 1 i =
        qL i * a i + qR i * b i + qO i * c i + qM i * a i * b i + qC i) ∧
    (∀ (qL qR qO qM qC a1 b1 c1 e1 a2 b2 c2 e2 : ℕ → F) (u1 u2 r : F) (i : ℕ),
      plonkGate qL qR qO qM qC a1 b1 c1 u1 i = e1 i →
      plonkGate qL qR qO qM qC a2 b2 c2 u2 i = e2 i →
      let a' := fun k => a1 k + r * a2 k
      let b' := fun k => b1 k + r * b2 k
      let c' := fun k => c1 k + r * c2 k
      let T := plonkCross qL qR qO qM qC a1 b1 c1 a2 b2 c2 u1 u2
      plonkGate qL qR qO qM qC a' b' c' (u1 + r * u2) i = e1 i + r * T i + r ^ 2 * e2 i) ∧
    (∀ (N : ℕ) (r ρ1 ρT ρ2 : F) (e1 T e2 : ℕ → F) (G : ℕ → Gp) (H : Gp),
      pedCom smul N G H (fun i => e1 i + r * T i + r ^ 2 * e2 i) (ρ1 + r * ρT + r ^ 2 * ρ2) =
        pedCom smul N G H e1 ρ1 + smul r (pedCom smul N G H T ρT) + smul (r ^ 2) (pedCom smul N G H e2 ρ2)) ∧
    (∀ (r1 r2 r3 d0 d1 d2 : F),
      d0 + r1 * d1 + r1 ^ 2 * d2 = 0 →
      d0 + r2 * d1 + r2 ^ 2 * d2 = 0 →
      d0 + r3 * d1 + r3 ^ 2 * d2 = 0 →
      let V := (r1 - r2) * (r2 - r3) * (r3 - r1)
      V * d2 = 0 ∧ V * d1 = 0 ∧ V * d0 = 0) := by
  have hzeroR : ∀ c : F, smul c 0 = 0 := fun c => by
    have h := haddR c 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul c 0) (by rw [add_zero]; exact h.symm)
  have hsumR : ∀ (N : ℕ) (c : F) (P : ℕ → Gp),
      smul c (∑ i ∈ Finset.range N, P i) = ∑ i ∈ Finset.range N, smul c (P i) := by
    intro N c P
    induction N with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro qL qR qO qM qC a b c i
    unfold plonkGate; ring
  · intro qL qR qO qM qC a1 b1 c1 e1 a2 b2 c2 e2 u1 u2 r i h1 h2 a' b' c' T
    dsimp only [a', b', c', T]
    rw [← h1, ← h2]
    unfold plonkGate plonkCross; ring
  · intro N r ρ1 ρT ρ2 e1 T e2 G H
    unfold pedCom
    rw [haddR, haddR, hsumR, hsumR, haddL, haddL, ← hmul, ← hmul]
    have hsum : (∑ i ∈ Finset.range N, smul (e1 i + r * T i + r ^ 2 * e2 i) (G i)) =
        (∑ i ∈ Finset.range N, smul (e1 i) (G i)) +
        (∑ i ∈ Finset.range N, smul r (smul (T i) (G i))) +
        (∑ i ∈ Finset.range N, smul (r ^ 2) (smul (e2 i) (G i))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [haddL, haddL, hmul, hmul]
    rw [hsum]; abel
  · intro r1 r2 r3 d0 d1 d2 e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · calc (r1 - r2) * (r2 - r3) * (r3 - r1) * d2
          = -((r2 - r3) * (d0 + r1 * d1 + r1 ^ 2 * d2) +
              (r3 - r1) * (d0 + r2 * d1 + r2 ^ 2 * d2) +
              (r1 - r2) * (d0 + r3 * d1 + r3 ^ 2 * d2)) := by ring
        _ = 0 := by rw [e1, e2, e3]; ring
    · calc (r1 - r2) * (r2 - r3) * (r3 - r1) * d1
          = (r2 ^ 2 - r3 ^ 2) * (d0 + r1 * d1 + r1 ^ 2 * d2) +
            (r3 ^ 2 - r1 ^ 2) * (d0 + r2 * d1 + r2 ^ 2 * d2) +
            (r1 ^ 2 - r2 ^ 2) * (d0 + r3 * d1 + r3 ^ 2 * d2) := by ring
        _ = 0 := by rw [e1, e2, e3]; ring
    · calc (r1 - r2) * (r2 - r3) * (r3 - r1) * d0
          = -(r2 * r3 * (r2 - r3) * (d0 + r1 * d1 + r1 ^ 2 * d2) +
              r3 * r1 * (r3 - r1) * (d0 + r2 * d1 + r2 ^ 2 * d2) +
              r1 * r2 * (r1 - r2) * (d0 + r3 * d1 + r3 ^ 2 * d2)) := by ring
        _ = 0 := by rw [e1, e2, e3]; ring

end B83G_1
