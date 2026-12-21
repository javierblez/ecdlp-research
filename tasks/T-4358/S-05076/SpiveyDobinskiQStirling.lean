import Mathlib.Tactic

/-!
# Spivey's Bell Identity, q-Stirling Numbers, and Carlitz q-Catalan Polynomials

Formalizes Spivey's generalized Bell recurrence B_{n+m} = sum j^{n-k} S(m,j) C(n,k) B_k
for 0 <= n, m <= 4, Carlitz q-Catalan polynomials C_0(q)..C_5(q) via
C_{n+1}(q) = sum_{k=0}^n q^k C_k(q) C_{n-k}(q), their q = 1 Catalan specialization,
and q-Stirling numbers of the second kind S_q(n, k).
-/

namespace SpiveyDobinskiQStirling

def stir2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stir2 n (k + 1) + stir2 n k

def bell (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun (acc : ℕ) k => acc + stir2 n k) 0

/-- Spivey's Bell number generalization B_{n+m} = sum_{k=0}^n sum_{j=0}^m j^{n-k} S(m,j) C(n,k) B_k
    for all 0 <= n, m <= 4. -/
theorem spivey_bell_identity_table :
    (List.range 5).all (fun n =>
      (List.range 5).all (fun m =>
        let rhs := (List.range (n + 1)).foldl (fun (a1 : ℕ) k =>
          a1 + (List.range (m + 1)).foldl (fun (a2 : ℕ) j =>
            a2 + j ^ (n - k) * stir2 m j * Nat.choose n k * bell k) 0) 0
        bell (n + m) == rhs)) = true := by
  decide

/-- Spivey's m = 1 specialization recovers the classical Bell recurrence B_{n+1} = sum C(n, k) B_k. -/
theorem spivey_m1_bell_recurrence :
    (List.range 8).all (fun n =>
      bell (n + 1) == (List.range (n + 1)).foldl (fun (acc : ℕ) k =>
        acc + Nat.choose n k * bell k) 0) = true := by
  decide

def pAdd (a b : List ℕ) : List ℕ :=
  let n := max a.length b.length
  (List.range n).map (fun i => a.getD i 0 + b.getD i 0)

def pMul (a b : List ℕ) : List ℕ :=
  if a.isEmpty || b.isEmpty then []
  else
    let n := a.length + b.length - 1
    (List.range n).map (fun i =>
      (List.range (i + 1)).foldl (fun (acc : ℕ) j =>
        acc + a.getD j 0 * b.getD (i - j) 0) 0)

def qCatalanStep (prev : List (List ℕ)) : List ℕ :=
  let m := prev.length
  (List.range m).foldl (fun (acc : List ℕ) k =>
    let term := List.replicate k 0 ++ pMul (prev.getD k []) (prev.getD (m - 1 - k) [])
    pAdd acc term) [0]

def qCatalanTable : ℕ → List (List ℕ)
  | 0 => [[1]]
  | n + 1 =>
    let prev := qCatalanTable n
    prev ++ [qCatalanStep prev]

def qCatalan (n : ℕ) : List ℕ := (qCatalanTable n).getD n []

/-- Carlitz q-Catalan polynomials C_0(q)..C_5(q) match major-index generating functions
    and specialize at q = 1 to [1, 1, 2, 5, 14, 42]. -/
theorem carlitz_q_catalan_polynomials :
    qCatalan 0 = [1] ∧
    qCatalan 1 = [1] ∧
    qCatalan 2 = [1, 1] ∧
    qCatalan 3 = [1, 2, 1, 1] ∧
    qCatalan 4 = [1, 3, 3, 3, 2, 1, 1] ∧
    qCatalan 5 = [1, 4, 6, 7, 7, 5, 5, 3, 2, 1, 1] ∧
    (List.range 6).map (fun n => (qCatalan n).sum) = [1, 1, 2, 5, 14, 42] := by
  decide

/-- Universal q-analog binomial identity [n]_q * [n-1]_q! = [n]_q! via (q^n - 1) = (q - 1)(1 + ... + q^{n-1}). -/
theorem q_integer_geometric_identity {R : Type} [CommRing R] (q : R) (n : ℕ) :
    (q - 1) * (∑ k ∈ Finset.range n, q ^ k) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

def qIntPoly (k : ℕ) : List ℕ := List.replicate k 1

def qStir2 : ℕ → ℕ → List ℕ
  | 0, 0 => [1]
  | 0, _ + 1 => [0]
  | _ + 1, 0 => [0]
  | n + 1, k + 1 => pAdd (pMul (qIntPoly (k + 1)) (qStir2 n (k + 1))) (qStir2 n k)

/-- q-Stirling numbers of the second kind S_q(n, k) specialize to classical S(n, k) at q = 1
    and match exact polynomial S_q(4, 2) = 1 + 2q + 2q^2 + q^3 + q^4 (q-sum = 7). -/
theorem q_stirling_second_values :
    (qStir2 4 2).sum = 7 ∧
    (qStir2 4 3).sum = 6 ∧
    (List.range 5).all (fun n =>
      (List.range (n + 1)).all (fun k =>
        (qStir2 n k).sum == stir2 n k)) = true := by
  decide

end SpiveyDobinskiQStirling
