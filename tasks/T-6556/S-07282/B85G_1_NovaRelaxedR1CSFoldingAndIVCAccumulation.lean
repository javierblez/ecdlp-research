import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B85G_1

structure RR1CS (F : Type*) where
  a : ℕ → F
  b : ℕ → F
  c : ℕ → F
  e : ℕ → F
  u : F

def crossTerm {F : Type*} [CommRing F] (I1 I2 : RR1CS F) (i : ℕ) : F :=
  I1.a i * I2.b i + I2.a i * I1.b i - I1.u * I2.c i - I2.u * I1.c i

def foldStep {F : Type*} [CommRing F] (r : F) (I1 I2 : RR1CS F) : RR1CS F :=
  { a := fun i => I1.a i + r * I2.a i
    b := fun i => I1.b i + r * I2.b i
    c := fun i => I1.c i + r * I2.c i
    e := fun i => I1.e i + r * crossTerm I1 I2 i + r ^ 2 * I2.e i
    u := I1.u + r * I2.u }

def ivcAcc {F : Type*} [CommRing F] : ℕ → (ℕ → RR1CS F) → (ℕ → F) → RR1CS F
  | 0, inst, _ => inst 0
  | n + 1, inst, r => foldStep (r n) (ivcAcc n inst r) (inst (n + 1))

def pedVec {F Gp : Type*} [AddCommGroup Gp] (smul : F → Gp → Gp)
    (M : ℕ) (v : ℕ → F) (G : ℕ → Gp) (rho : F) (H : Gp) : Gp :=
  (∑ i ∈ Finset.range M, smul (v i) (G i)) + smul rho H

/-- Nova Relaxed-R1CS Folding, Pedersen Commitment Homomorphism, `N`-Step IVC Accumulation &
    3-Challenge Quadratic Vandermonde Extraction Theorem (Kothapalli-Setty-Tzialla, CRYPTO 2022). -/
theorem nova_relaxed_r1cs_folding_and_ivc_accumulation
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (x y : F) (P : Gp), smul (x + y) P = smul x P + smul y P)
    (haddR : ∀ (x : F) (P Q : Gp), smul x (P + Q) = smul x P + smul x Q)
    (hmul : ∀ (x y : F) (P : Gp), smul (x * y) P = smul x (smul y P)) :
    (∀ (m : ℕ) (I1 I2 : RR1CS F) (r rhoE1 rhoE2 rhoT : F) (G : ℕ → Gp) (H : Gp),
      (∀ i, i < m → I1.a i * I1.b i = I1.u * I1.c i + I1.e i) →
      (∀ i, i < m → I2.a i * I2.b i = I2.u * I2.c i + I2.e i) →
      (∀ i, i < m →
        (foldStep r I1 I2).a i * (foldStep r I1 I2).b i =
        (foldStep r I1 I2).u * (foldStep r I1 I2).c i + (foldStep r I1 I2).e i) ∧
      pedVec smul m (foldStep r I1 I2).e G (rhoE1 + r * rhoT + r ^ 2 * rhoE2) H =
        pedVec smul m I1.e G rhoE1 H +
        smul r (pedVec smul m (crossTerm I1 I2) G rhoT H) +
        smul (r ^ 2) (pedVec smul m I2.e G rhoE2 H)) ∧
    (∀ (N m : ℕ) (inst : ℕ → RR1CS F) (r : ℕ → F),
      (∀ k, k ≤ N → ∀ i, i < m → (inst k).a i * (inst k).b i = (inst k).u * (inst k).c i + (inst k).e i) →
      ∀ i, i < m →
        (ivcAcc N inst r).a i * (ivcAcc N inst r).b i =
        (ivcAcc N inst r).u * (ivcAcc N inst r).c i + (ivcAcc N inst r).e i) ∧
    (∀ (I1 I2 : RR1CS F) (T : ℕ → F) (i : ℕ) (r0 r1 r2 inv01 inv02 inv12 : F),
      (r1 - r0) * inv01 = 1 → (r2 - r0) * inv02 = 1 → (r2 - r1) * inv12 = 1 →
      (I1.a i + r0 * I2.a i) * (I1.b i + r0 * I2.b i) =
        (I1.u + r0 * I2.u) * (I1.c i + r0 * I2.c i) + (I1.e i + r0 * T i + r0 ^ 2 * I2.e i) →
      (I1.a i + r1 * I2.a i) * (I1.b i + r1 * I2.b i) =
        (I1.u + r1 * I2.u) * (I1.c i + r1 * I2.c i) + (I1.e i + r1 * T i + r1 ^ 2 * I2.e i) →
      (I1.a i + r2 * I2.a i) * (I1.b i + r2 * I2.b i) =
        (I1.u + r2 * I2.u) * (I1.c i + r2 * I2.c i) + (I1.e i + r2 * T i + r2 ^ 2 * I2.e i) →
      I1.a i * I1.b i = I1.u * I1.c i + I1.e i ∧
      I2.a i * I2.b i = I2.u * I2.c i + I2.e i ∧
      T i = crossTerm I1 I2 i) := by
  have hzeroR : ∀ x : F, smul x 0 = 0 := fun x => by
    have h := haddR x 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul x 0) (by rw [add_zero]; exact h.symm)
  have hsumR : ∀ (M : ℕ) (x : F) (f : ℕ → Gp),
      smul x (∑ i ∈ Finset.range M, f i) = ∑ i ∈ Finset.range M, smul x (f i) := by
    intro M x f
    induction M with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  have hstep : ∀ (I1 I2 : RR1CS F) (r : F) (i : ℕ),
      I1.a i * I1.b i = I1.u * I1.c i + I1.e i →
      I2.a i * I2.b i = I2.u * I2.c i + I2.e i →
      (foldStep r I1 I2).a i * (foldStep r I1 I2).b i =
      (foldStep r I1 I2).u * (foldStep r I1 I2).c i + (foldStep r I1 I2).e i := by
    intro I1 I2 r i h1 h2
    dsimp only [foldStep, crossTerm]
    calc (I1.a i + r * I2.a i) * (I1.b i + r * I2.b i)
        = I1.a i * I1.b i + r * (I1.a i * I2.b i + I2.a i * I1.b i) + r ^ 2 * (I2.a i * I2.b i) := by ring
      _ = (I1.u * I1.c i + I1.e i) + r * (I1.a i * I2.b i + I2.a i * I1.b i) +
            r ^ 2 * (I2.u * I2.c i + I2.e i) := by rw [h1, h2]
      _ = (I1.u + r * I2.u) * (I1.c i + r * I2.c i) +
            (I1.e i + r * (I1.a i * I2.b i + I2.a i * I1.b i - I1.u * I2.c i - I2.u * I1.c i) +
              r ^ 2 * I2.e i) := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro m I1 I2 r rhoE1 rhoE2 rhoT G H h1 h2
    refine ⟨fun i hi => hstep I1 I2 r i (h1 i hi) (h2 i hi), ?_⟩
    unfold pedVec
    dsimp only [foldStep]
    rw [haddR, haddR, hsumR, hsumR]
    have hsum_fold :
        (∑ i ∈ Finset.range m, smul (I1.e i + r * crossTerm I1 I2 i + r ^ 2 * I2.e i) (G i)) =
        (∑ i ∈ Finset.range m, smul (I1.e i) (G i)) +
        (∑ i ∈ Finset.range m, smul r (smul (crossTerm I1 I2 i) (G i))) +
        (∑ i ∈ Finset.range m, smul (r ^ 2) (smul (I2.e i) (G i))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [haddL, haddL, hmul, hmul]
    rw [hsum_fold, haddL, haddL, hmul, hmul]
    abel
  · intro N m inst r hsat
    induction N with
    | zero =>
      intro i hi
      simpa [ivcAcc] using hsat 0 (le_refl 0) i hi
    | succ n ih =>
      intro i hi
      dsimp only [ivcAcc]
      exact hstep (ivcAcc n inst r) (inst (n + 1)) (r n) i
        (ih (fun k hk => hsat k (Nat.le_succ_of_le hk)) i hi)
        (hsat (n + 1) (le_refl (n + 1)) i hi)
  · intro I1 I2 T i r0 r1 r2 inv01 inv02 inv12 h01 h02 h12 he0 he1 he2
    set c0 : F := I1.a i * I1.b i - I1.u * I1.c i - I1.e i
    set c1 : F := crossTerm I1 I2 i - T i
    set c2 : F := I2.a i * I2.b i - I2.u * I2.c i - I2.e i
    have hpoly : ∀ k : F,
        (I1.a i + k * I2.a i) * (I1.b i + k * I2.b i) =
          (I1.u + k * I2.u) * (I1.c i + k * I2.c i) + (I1.e i + k * T i + k ^ 2 * I2.e i) →
        c0 + k * c1 + k ^ 2 * c2 = 0 := by
      intro k hk
      dsimp only [c0, c1, c2, crossTerm]
      have hsub : (I1.a i + k * I2.a i) * (I1.b i + k * I2.b i) -
          ((I1.u + k * I2.u) * (I1.c i + k * I2.c i) + (I1.e i + k * T i + k ^ 2 * I2.e i)) = 0 :=
        sub_eq_zero.mpr hk
      calc I1.a i * I1.b i - I1.u * I1.c i - I1.e i +
            k * (I1.a i * I2.b i + I2.a i * I1.b i - I1.u * I2.c i - I2.u * I1.c i - T i) +
            k ^ 2 * (I2.a i * I2.b i - I2.u * I2.c i - I2.e i)
          = (I1.a i + k * I2.a i) * (I1.b i + k * I2.b i) -
            ((I1.u + k * I2.u) * (I1.c i + k * I2.c i) + (I1.e i + k * T i + k ^ 2 * I2.e i)) := by ring
        _ = 0 := hsub
    have hp0 := hpoly r0 he0
    have hp1 := hpoly r1 he1
    have hp2 := hpoly r2 he2
    have hd1 : c1 + (r1 + r0) * c2 = 0 := by
      have hfac : (r1 - r0) * (c1 + (r1 + r0) * c2) = 0 := by
        calc (r1 - r0) * (c1 + (r1 + r0) * c2)
            = (c0 + r1 * c1 + r1 ^ 2 * c2) - (c0 + r0 * c1 + r0 ^ 2 * c2) := by ring
          _ = 0 - 0 := by rw [hp1, hp0]
          _ = 0 := sub_self 0
      calc c1 + (r1 + r0) * c2
          = ((r1 - r0) * inv01) * (c1 + (r1 + r0) * c2) := by rw [h01, one_mul]
        _ = inv01 * ((r1 - r0) * (c1 + (r1 + r0) * c2)) := by ring
        _ = 0 := by rw [hfac, mul_zero]
    have hd2 : c1 + (r2 + r0) * c2 = 0 := by
      have hfac : (r2 - r0) * (c1 + (r2 + r0) * c2) = 0 := by
        calc (r2 - r0) * (c1 + (r2 + r0) * c2)
            = (c0 + r2 * c1 + r2 ^ 2 * c2) - (c0 + r0 * c1 + r0 ^ 2 * c2) := by ring
          _ = 0 - 0 := by rw [hp2, hp0]
          _ = 0 := sub_self 0
      calc c1 + (r2 + r0) * c2
          = ((r2 - r0) * inv02) * (c1 + (r2 + r0) * c2) := by rw [h02, one_mul]
        _ = inv02 * ((r2 - r0) * (c1 + (r2 + r0) * c2)) := by ring
        _ = 0 := by rw [hfac, mul_zero]
    have hc2 : c2 = 0 := by
      have hfac : (r2 - r1) * c2 = 0 := by
        calc (r2 - r1) * c2
            = (c1 + (r2 + r0) * c2) - (c1 + (r1 + r0) * c2) := by ring
          _ = 0 - 0 := by rw [hd2, hd1]
          _ = 0 := sub_self 0
      calc c2 = ((r2 - r1) * inv12) * c2 := by rw [h12, one_mul]
        _ = inv12 * ((r2 - r1) * c2) := by ring
        _ = 0 := by rw [hfac, mul_zero]
    have hc1 : c1 = 0 := by
      rw [hc2, mul_zero, add_zero] at hd1; exact hd1
    have hc0 : c0 = 0 := by
      rw [hc1, hc2, mul_zero, mul_zero, add_zero, add_zero] at hp0; exact hp0
    refine ⟨?_, ?_, ?_⟩
    · have h : I1.a i * I1.b i - (I1.u * I1.c i + I1.e i) = 0 := by
        calc I1.a i * I1.b i - (I1.u * I1.c i + I1.e i) = c0 := by dsimp only [c0]; ring
          _ = 0 := hc0
      exact sub_eq_zero.mp h
    · have h : I2.a i * I2.b i - (I2.u * I2.c i + I2.e i) = 0 := by
        calc I2.a i * I2.b i - (I2.u * I2.c i + I2.e i) = c2 := by dsimp only [c2]; ring
          _ = 0 := hc2
      exact sub_eq_zero.mp h
    · exact (sub_eq_zero.mp hc1).symm

end B85G_1
