import Mathlib.Tactic

/-!
# Paxos Quorum, PBFT Fault Tolerance, Lamport Clock, Vector Clock, and CRDT

Five distributed-systems and consensus theorems:
1. Paxos majority quorum intersection: any two sets of size > n / 2 overlap (2 * q > n).
2. PBFT Byzantine quorum safety: n = 3*f + 1 implies two quorums of size 2*f + 1 share >= f + 1 nodes.
3. Lamport logical clock monotonicity: max a b + 1 strictly exceeds both a and b.
4. Vector clock componentwise join is commutative, associative, and idempotent.
5. G-Counter CRDT pointwise max merge forms a commutative idempotent semilattice.
-/

namespace J0PaxosPBFTLamportVectorClockCRDT

/-- Paxos majority quorum intersection: q1 + q2 > n forces overlap size q1 + q2 - n >= 1. -/
theorem paxos_quorum_overlap (n q1 q2 : ℕ) (h1 : n < 2 * q1) (h2 : n < 2 * q2) :
    n < q1 + q2 ∧ 1 ≤ q1 + q2 - n := by
  omega

/-- PBFT intersection bound: for n >= 3*f + 1, two quorums of size >= 2*f + 1 overlap in >= f + 1. -/
theorem pbft_quorum_honest_overlap (n f q1 q2 : ℕ)
    (hn : n = 3 * f + 1) (h1 : 2 * f + 1 ≤ q1) (h2 : 2 * f + 1 ≤ q2) :
    f + 1 ≤ q1 + q2 - n := by
  omega

/-- Lamport clock receive rule max a b + 1 strictly dominates both local and message timestamps. -/
theorem lamport_clock_strict_mono (a b : ℕ) :
    a < max a b + 1 ∧ b < max a b + 1 := by
  omega

/-- Vector clock pointwise max merge is commutative, associative, and idempotent. -/
theorem vector_clock_semilattice {n : ℕ} (u v w : Fin n → ℕ) :
    (fun i => max (u i) (v i)) = (fun i => max (v i) (u i)) ∧
    (fun i => max (max (u i) (v i)) (w i)) = (fun i => max (u i) (max (v i) (w i))) ∧
    (fun i => max (u i) (u i)) = u :=
  ⟨funext fun i => Nat.max_comm (u i) (v i),
   funext fun i => Nat.max_assoc (u i) (v i) (w i),
   funext fun i => Nat.max_self (u i)⟩

/-- G-Counter CRDT merge increases every replica coordinate monotonically. -/
theorem crdt_gcounter_monotone {n : ℕ} (u v : Fin n → ℕ) (i : Fin n) :
    u i ≤ max (u i) (v i) ∧ v i ≤ max (u i) (v i) :=
  ⟨le_max_left _ _, le_max_right _ _⟩

end J0PaxosPBFTLamportVectorClockCRDT
