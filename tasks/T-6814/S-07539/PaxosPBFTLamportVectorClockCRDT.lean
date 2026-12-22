import Mathlib.Tactic

/-!
# Paxos Quorum, PBFT Fault Tolerance, Lamport Clock, Vector Clock, and CRDT

Five distributed-systems and consensus theorems:
1. Paxos majority quorum overlap.
2. PBFT 2f+1 quorum f+1 honest intersection.
3. Lamport clock strict monotonicity.
4. Vector clock pointwise max semilattice laws.
5. G-Counter CRDT merge monotonicity.
-/

namespace PaxosPBFTLamportVectorClockCRDT

theorem paxos_overlap (n q1 q2 : ℕ) (h1 : n < 2 * q1) (h2 : n < 2 * q2) :
    n < q1 + q2 ∧ 1 ≤ q1 + q2 - n := by
  omega

theorem pbft_overlap (n f q1 q2 : ℕ)
    (hn : n = 3 * f + 1) (h1 : 2 * f + 1 ≤ q1) (h2 : 2 * f + 1 ≤ q2) :
    f + 1 ≤ q1 + q2 - n := by
  omega

theorem lamport_mono (a b : ℕ) :
    a < max a b + 1 ∧ b < max a b + 1 := by
  omega

theorem vclock_laws {n : ℕ} (u v w : Fin n → ℕ) :
    (fun i => max (u i) (v i)) = (fun i => max (v i) (u i)) ∧
    (fun i => max (max (u i) (v i)) (w i)) = (fun i => max (u i) (max (v i) (w i))) ∧
    (fun i => max (u i) (u i)) = u :=
  ⟨funext fun i => Nat.max_comm (u i) (v i),
   funext fun i => Nat.max_assoc (u i) (v i) (w i),
   funext fun i => Nat.max_self (u i)⟩

theorem gcounter_mono {n : ℕ} (u v : Fin n → ℕ) (i : Fin n) :
    u i ≤ max (u i) (v i) ∧ v i ≤ max (u i) (v i) :=
  ⟨le_max_left _ _, le_max_right _ _⟩

end PaxosPBFTLamportVectorClockCRDT
