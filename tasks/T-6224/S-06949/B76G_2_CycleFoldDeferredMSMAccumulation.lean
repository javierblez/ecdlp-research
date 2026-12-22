import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B76G_2

open Finset

def ped {F G : Type*} [AddCommGroup G] (smul : F → G → G) (m : ℕ) (H : ℕ → G) (v : ℕ → F) : G :=
  ∑ i ∈ Finset.range m, smul (v i) (H i)

def accG {F G : Type*} [AddCommGroup G] (smul : F → G → G) :
    ℕ → G → (ℕ → F) → (ℕ → G) → G
  | 0, C0, _, _ => C0
  | N + 1, C0, r, U => accG smul N C0 r U + smul (r N) (U N)

def accW {F : Type*} [CommRing F] :
    ℕ → (ℕ → F) → (ℕ → F) → (ℕ → ℕ → F) → ℕ → F
  | 0, w0, _, _, i => w0 i
  | N + 1, w0, r, u, i => accW N w0 r u i + r N * u N i

def cfCross {F2 : Type*} [CommRing F2] (A B C : (ℕ → F2) → (ℕ → F2))
    (uAcc : F2) (Wacc Win : ℕ → F2) (i : ℕ) : F2 :=
  A Wacc i * B Win i + A Win i * B Wacc i - uAcc * C Win i - C Wacc i

def cfU {F2 : Type*} [CommRing F2] : ℕ → F2 → (ℕ → F2) → F2
  | 0, u0, _ => u0
  | N + 1, u0, ρ => cfU N u0 ρ + ρ N

def cfW {F2 : Type*} [CommRing F2] : ℕ → (ℕ → F2) → (ℕ → F2) → (ℕ → ℕ → F2) → ℕ → F2
  | 0, w0, _, _, i => w0 i
  | N + 1, w0, ρ, Win, i => cfW N w0 ρ Win i + ρ N * Win N i

def cfE {F2 : Type*} [CommRing F2] (A B C : (ℕ → F2) → (ℕ → F2)) :
    ℕ → F2 → (ℕ → F2) → (ℕ → F2) → (ℕ → F2) → (ℕ → ℕ → F2) → ℕ → F2
  | 0, _, _, e0, _, _, i => e0 i
  | N + 1, u0, w0, e0, ρ, Win, i =>
      cfE A B C N u0 w0 e0 ρ Win i +
      ρ N * cfCross A B C (cfU N u0 ρ) (cfW N w0 ρ Win) (Win N) i

private theorem ped_add_smul {F G : Type*} [CommRing F] [AddCommGroup G] (smul : F → G → G)
    (haddL : ∀ (a b : F) (P : G), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : G), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : G), smul (a * b) P = smul a (smul b P))
    (m : ℕ) (H : ℕ → G) (v1 v2 : ℕ → F) (r : F) :
    ped smul m H (fun i => v1 i + r * v2 i) = ped smul m H v1 + smul r (ped smul m H v2) := by
  have h0R : smul r 0 = 0 := by
    have h := haddR r 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := smul r 0) (by rw [add_zero]; exact h.symm)
  induction m with
  | zero => unfold ped; simp [h0R]
  | succ m ih =>
    unfold ped at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, haddL, haddR, hmul]
    abel

/-- `CycleFold` (Kothapalli-Setty, 2023) Cycle-of-Curves Deferred MSM Folding, Arbitrary-`N`
    Secondary-Curve Relaxed-R1CS Accumulation & 3-Challenge Vandermonde Soundness Theorem. -/
theorem cyclefold_deferred_msm_accumulation
    {F1 F2 G1 G2 : Type*} [CommRing F1] [CommRing F2] [AddCommGroup G1] [AddCommGroup G2]
    (smul1 : F1 → G1 → G1) (smul2 : F2 → G2 → G2)
    (h1_0 : ∀ P : G1, smul1 0 P = 0)
    (h1_addL : ∀ (a b : F1) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_addR : ∀ (a : F1) (P Q : G1), smul1 a (P + Q) = smul1 a P + smul1 a Q)
    (h1_mul : ∀ (a b : F1) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h2_0 : ∀ P : G2, smul2 0 P = 0)
    (h2_addL : ∀ (a b : F2) (P : G2), smul2 (a + b) P = smul2 a P + smul2 b P)
    (h2_addR : ∀ (a : F2) (P Q : G2), smul2 a (P + Q) = smul2 a P + smul2 a Q)
    (h2_mul : ∀ (a b : F2) (P : G2), smul2 (a * b) P = smul2 a (smul2 b P))
    (A B C : (ℕ → F2) → (ℕ → F2))
    (hA : ∀ (r : F2) (v1 v2 : ℕ → F2) (i : ℕ), A (fun j => v1 j + r * v2 j) i = A v1 i + r * A v2 i)
    (hB : ∀ (r : F2) (v1 v2 : ℕ → F2) (i : ℕ), B (fun j => v1 j + r * v2 j) i = B v1 i + r * B v2 i)
    (hC : ∀ (r : F2) (v1 v2 : ℕ → F2) (i : ℕ), C (fun j => v1 j + r * v2 j) i = C v1 i + r * C v2 i) :
    (∀ (N m1 : ℕ) (H1 : ℕ → G1) (C0 : G1) (w0 r : ℕ → F1) (u : ℕ → ℕ → F1) (U : ℕ → G1),
      accG smul1 N C0 r U = C0 + ∑ t ∈ Finset.range N, smul1 (r t) (U t) ∧
      (C0 = ped smul1 m1 H1 w0 → (∀ t < N, U t = ped smul1 m1 H1 (u t)) →
        accG smul1 N C0 r U = ped smul1 m1 H1 (accW N w0 r u))) ∧
    (∀ (N m2 : ℕ) (H2 : ℕ → G2) (u0 : F2) (w0 e0 ρ : ℕ → F2) (Win : ℕ → ℕ → F2)
      (CW0 CE0 : G2) (CWin CTin : ℕ → G2),
      (∀ i : ℕ, A w0 i * B w0 i = u0 * C w0 i + e0 i) →
      (∀ t < N, ∀ i : ℕ, A (Win t) i * B (Win t) i = C (Win t) i) →
      (∀ i : ℕ, A (cfW N w0 ρ Win) i * B (cfW N w0 ρ Win) i =
        cfU N u0 ρ * C (cfW N w0 ρ Win) i + cfE A B C N u0 w0 e0 ρ Win i) ∧
      (CW0 = ped smul2 m2 H2 w0 → CE0 = ped smul2 m2 H2 e0 →
        (∀ t < N, CWin t = ped smul2 m2 H2 (Win t)) →
        (∀ t < N, CTin t = ped smul2 m2 H2 (cfCross A B C (cfU t u0 ρ) (cfW t w0 ρ Win) (Win t))) →
        accG smul2 N CW0 ρ CWin = ped smul2 m2 H2 (cfW N w0 ρ Win) ∧
        accG smul2 N CE0 ρ CTin = ped smul2 m2 H2 (cfE A B C N u0 w0 e0 ρ Win))) ∧
    (∀ (uAcc ρ1 ρ2 ρ3 : F2) (Wacc Eacc Win T : ℕ → F2) (i : ℕ),
      (A (fun j => Wacc j + ρ1 * Win j) i * B (fun j => Wacc j + ρ1 * Win j) i =
        (uAcc + ρ1) * C (fun j => Wacc j + ρ1 * Win j) i + (Eacc i + ρ1 * T i)) →
      (A (fun j => Wacc j + ρ2 * Win j) i * B (fun j => Wacc j + ρ2 * Win j) i =
        (uAcc + ρ2) * C (fun j => Wacc j + ρ2 * Win j) i + (Eacc i + ρ2 * T i)) →
      (A (fun j => Wacc j + ρ3 * Win j) i * B (fun j => Wacc j + ρ3 * Win j) i =
        (uAcc + ρ3) * C (fun j => Wacc j + ρ3 * Win j) i + (Eacc i + ρ3 * T i)) →
      let V := (ρ1 - ρ2) * (ρ2 - ρ3) * (ρ3 - ρ1)
      V * (A Wacc i * B Wacc i - uAcc * C Wacc i - Eacc i) = 0 ∧
      V * (cfCross A B C uAcc Wacc Win i - T i) = 0 ∧
      V * (A Win i * B Win i - C Win i) = 0) := by
  have hprim : ∀ (N m1 : ℕ) (H1 : ℕ → G1) (C0 : G1) (w0 r : ℕ → F1) (u : ℕ → ℕ → F1) (U : ℕ → G1),
      accG smul1 N C0 r U = C0 + ∑ t ∈ Finset.range N, smul1 (r t) (U t) ∧
      (C0 = ped smul1 m1 H1 w0 → (∀ t < N, U t = ped smul1 m1 H1 (u t)) →
        accG smul1 N C0 r U = ped smul1 m1 H1 (accW N w0 r u)) := by
    intro N
    induction N with
    | zero =>
      intro m1 H1 C0 w0 r u U
      refine ⟨by unfold accG; simp, fun hC0 _ => by exact hC0⟩
    | succ N ih =>
      intro m1 H1 C0 w0 r u U
      obtain ⟨hsum, hped⟩ := ih m1 H1 C0 w0 r u U
      constructor
      · unfold accG; rw [hsum, Finset.sum_range_succ]; abel
      · intro hC0 hU
        change accG smul1 N C0 r U + smul1 (r N) (U N) =
          ped smul1 m1 H1 (fun i => accW N w0 r u i + r N * u N i)
        rw [ped_add_smul smul1 h1_addL h1_addR h1_mul,
            hped hC0 (fun t ht => hU t (Nat.lt_succ_of_lt ht)), hU N (Nat.lt_succ_self N)]
  have hsec : ∀ (N m2 : ℕ) (H2 : ℕ → G2) (u0 : F2) (w0 e0 ρ : ℕ → F2) (Win : ℕ → ℕ → F2)
      (CW0 CE0 : G2) (CWin CTin : ℕ → G2),
      (∀ i : ℕ, A w0 i * B w0 i = u0 * C w0 i + e0 i) →
      (∀ t < N, ∀ i : ℕ, A (Win t) i * B (Win t) i = C (Win t) i) →
      (∀ i : ℕ, A (cfW N w0 ρ Win) i * B (cfW N w0 ρ Win) i =
        cfU N u0 ρ * C (cfW N w0 ρ Win) i + cfE A B C N u0 w0 e0 ρ Win i) ∧
      (CW0 = ped smul2 m2 H2 w0 → CE0 = ped smul2 m2 H2 e0 →
        (∀ t < N, CWin t = ped smul2 m2 H2 (Win t)) →
        (∀ t < N, CTin t = ped smul2 m2 H2 (cfCross A B C (cfU t u0 ρ) (cfW t w0 ρ Win) (Win t))) →
        accG smul2 N CW0 ρ CWin = ped smul2 m2 H2 (cfW N w0 ρ Win) ∧
        accG smul2 N CE0 ρ CTin = ped smul2 m2 H2 (cfE A B C N u0 w0 e0 ρ Win)) := by
    intro N
    induction N with
    | zero =>
      intro m2 H2 u0 w0 e0 ρ Win CW0 CE0 CWin CTin hinit _
      refine ⟨hinit, fun hCW0 hCE0 _ _ => ⟨hCW0, hCE0⟩⟩
    | succ N ih =>
      intro m2 H2 u0 w0 e0 ρ Win CW0 CE0 CWin CTin hinit hsteps
      obtain ⟨hrelN, hbindN⟩ := ih m2 H2 u0 w0 e0 ρ Win CW0 CE0 CWin CTin hinit
        (fun t ht => hsteps t (Nat.lt_succ_of_lt ht))
      constructor
      · intro i
        have hW : cfW (N + 1) w0 ρ Win = fun j => cfW N w0 ρ Win j + ρ N * Win N j := rfl
        have hU : cfU (N + 1) u0 ρ = cfU N u0 ρ + ρ N := rfl
        have hE : cfE A B C (N + 1) u0 w0 e0 ρ Win i =
            cfE A B C N u0 w0 e0 ρ Win i + ρ N * cfCross A B C (cfU N u0 ρ) (cfW N w0 ρ Win) (Win N) i := rfl
        rw [hW, hU, hE, hA, hB, hC]
        unfold cfCross
        have hstepN := hsteps N (Nat.lt_succ_self N) i
        have haccN := hrelN i
        calc (A (cfW N w0 ρ Win) i + ρ N * A (Win N) i) * (B (cfW N w0 ρ Win) i + ρ N * B (Win N) i)
            = A (cfW N w0 ρ Win) i * B (cfW N w0 ρ Win) i +
              ρ N * (A (cfW N w0 ρ Win) i * B (Win N) i + A (Win N) i * B (cfW N w0 ρ Win) i) +
              ρ N ^ 2 * (A (Win N) i * B (Win N) i) := by ring
          _ = (cfU N u0 ρ * C (cfW N w0 ρ Win) i + cfE A B C N u0 w0 e0 ρ Win i) +
              ρ N * (A (cfW N w0 ρ Win) i * B (Win N) i + A (Win N) i * B (cfW N w0 ρ Win) i) +
              ρ N ^ 2 * C (Win N) i := by rw [haccN, hstepN]
          _ = (cfU N u0 ρ + ρ N) * (C (cfW N w0 ρ Win) i + ρ N * C (Win N) i) +
              (cfE A B C N u0 w0 e0 ρ Win i +
                ρ N * (A (cfW N w0 ρ Win) i * B (Win N) i + A (Win N) i * B (cfW N w0 ρ Win) i -
                  cfU N u0 ρ * C (Win N) i - C (cfW N w0 ρ Win) i)) := by ring
      · intro hCW0 hCE0 hCWin hCTin
        obtain ⟨hbW, hbE⟩ := hbindN hCW0 hCE0
          (fun t ht => hCWin t (Nat.lt_succ_of_lt ht))
          (fun t ht => hCTin t (Nat.lt_succ_of_lt ht))
        constructor
        · change accG smul2 N CW0 ρ CWin + smul2 (ρ N) (CWin N) =
            ped smul2 m2 H2 (fun j => cfW N w0 ρ Win j + ρ N * Win N j)
          rw [ped_add_smul smul2 h2_addL h2_addR h2_mul, hbW, hCWin N (Nat.lt_succ_self N)]
        · change accG smul2 N CE0 ρ CTin + smul2 (ρ N) (CTin N) =
            ped smul2 m2 H2 (fun j => cfE A B C N u0 w0 e0 ρ Win j +
              ρ N * cfCross A B C (cfU N u0 ρ) (cfW N w0 ρ Win) (Win N) j)
          rw [ped_add_smul smul2 h2_addL h2_addR h2_mul, hbE, hCTin N (Nat.lt_succ_self N)]
  have hvand : ∀ (uAcc ρ1 ρ2 ρ3 : F2) (Wacc Eacc Win T : ℕ → F2) (i : ℕ),
      (A (fun j => Wacc j + ρ1 * Win j) i * B (fun j => Wacc j + ρ1 * Win j) i =
        (uAcc + ρ1) * C (fun j => Wacc j + ρ1 * Win j) i + (Eacc i + ρ1 * T i)) →
      (A (fun j => Wacc j + ρ2 * Win j) i * B (fun j => Wacc j + ρ2 * Win j) i =
        (uAcc + ρ2) * C (fun j => Wacc j + ρ2 * Win j) i + (Eacc i + ρ2 * T i)) →
      (A (fun j => Wacc j + ρ3 * Win j) i * B (fun j => Wacc j + ρ3 * Win j) i =
        (uAcc + ρ3) * C (fun j => Wacc j + ρ3 * Win j) i + (Eacc i + ρ3 * T i)) →
      let V := (ρ1 - ρ2) * (ρ2 - ρ3) * (ρ3 - ρ1)
      V * (A Wacc i * B Wacc i - uAcc * C Wacc i - Eacc i) = 0 ∧
      V * (cfCross A B C uAcc Wacc Win i - T i) = 0 ∧
      V * (A Win i * B Win i - C Win i) = 0 := by
    intro uAcc ρ1 ρ2 ρ3 Wacc Eacc Win T i e1 e2 e3
    set d0 := A Wacc i * B Wacc i - uAcc * C Wacc i - Eacc i
    set d1 := cfCross A B C uAcc Wacc Win i - T i
    set d2 := A Win i * B Win i - C Win i
    have hpoly : ∀ ρ : F2,
        (A (fun j => Wacc j + ρ * Win j) i * B (fun j => Wacc j + ρ * Win j) i =
          (uAcc + ρ) * C (fun j => Wacc j + ρ * Win j) i + (Eacc i + ρ * T i)) →
        d0 + ρ * d1 + ρ ^ 2 * d2 = 0 := by
      intro ρ heq
      rw [hA, hB, hC] at heq
      dsimp only [d0, d1, d2]; unfold cfCross
      calc A Wacc i * B Wacc i - uAcc * C Wacc i - Eacc i +
            ρ * (A Wacc i * B Win i + A Win i * B Wacc i - uAcc * C Win i - C Wacc i - T i) +
            ρ ^ 2 * (A Win i * B Win i - C Win i)
          = (A Wacc i + ρ * A Win i) * (B Wacc i + ρ * B Win i) -
            ((uAcc + ρ) * (C Wacc i + ρ * C Win i) + (Eacc i + ρ * T i)) := by ring
        _ = 0 := by rw [heq, sub_self]
    have q1 := hpoly ρ1 e1
    have q2 := hpoly ρ2 e2
    have q3 := hpoly ρ3 e3
    refine ⟨?_, ?_, ?_⟩
    · calc (ρ1 - ρ2) * (ρ2 - ρ3) * (ρ3 - ρ1) * d0
          = -(ρ2 * ρ3 * (ρ2 - ρ3) * (d0 + ρ1 * d1 + ρ1 ^ 2 * d2) +
              ρ3 * ρ1 * (ρ3 - ρ1) * (d0 + ρ2 * d1 + ρ2 ^ 2 * d2) +
              ρ1 * ρ2 * (ρ1 - ρ2) * (d0 + ρ3 * d1 + ρ3 ^ 2 * d2)) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
    · calc (ρ1 - ρ2) * (ρ2 - ρ3) * (ρ3 - ρ1) * d1
          = (ρ2 ^ 2 - ρ3 ^ 2) * (d0 + ρ1 * d1 + ρ1 ^ 2 * d2) +
            (ρ3 ^ 2 - ρ1 ^ 2) * (d0 + ρ2 * d1 + ρ2 ^ 2 * d2) +
            (ρ1 ^ 2 - ρ2 ^ 2) * (d0 + ρ3 * d1 + ρ3 ^ 2 * d2) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
    · calc (ρ1 - ρ2) * (ρ2 - ρ3) * (ρ3 - ρ1) * d2
          = -((ρ2 - ρ3) * (d0 + ρ1 * d1 + ρ1 ^ 2 * d2) +
              (ρ3 - ρ1) * (d0 + ρ2 * d1 + ρ2 ^ 2 * d2) +
              (ρ1 - ρ2) * (d0 + ρ3 * d1 + ρ3 ^ 2 * d2)) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
  exact ⟨hprim, hsec, hvand⟩

end B76G_2
