namespace CubicLineCensus

/-- Abstract incidence data for the five rational projective-line intersection types
    on a smooth plane cubic `E` over a finite field of order `q` with `N = |E(F_q)|`
    rational points and `F = |E(F_q)[3]|` rational inflection points (flexes). -/
structure SmoothCubicIncidence where
  q : Nat
  N : Nat
  F : Nat
  L3 : Nat
  L21 : Nat
  L111 : Nat
  L12 : Nat
  L0 : Nat
  hF_le_N : F ≤ N
  /-- Partition of all `q^2 + q + 1` lines in `P^2(F_q)` into the five intersection types. -/
  hTotal : L3 + L21 + L111 + L12 + L0 = q * q + q + 1
  /-- Each rational flex has a unique triple-contact tangent line. -/
  hFlex : L3 = F
  /-- Each non-flex rational point has a unique tangent line meeting `E` at two distinct points. -/
  hNonFlex : L21 = N - F
  /-- Ordered pairs of distinct rational points: each `1+1+1` line carries 6, each `2+1` line carries 2. -/
  hPairs : 6 * L111 + 2 * L21 = N * (N - 1)
  /-- Point-line incidences `(P, l)`: each of `N` points lies on `q + 1` lines. -/
  hIncidence : L3 + 2 * L21 + 3 * L111 + L12 = N * (q + 1)

namespace SmoothCubicIncidence

theorem two_dvd_mul_pred (n : Nat) : 2 ∣ n * (n - 1) := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hmod with h0 | h1
  · refine ⟨(n / 2) * (n - 1), ?_⟩
    have hn : 2 * (n / 2) = n := by omega
    rw [← Nat.mul_assoc, hn]
  · refine ⟨n * ((n - 1) / 2), ?_⟩
    have hn : 2 * ((n - 1) / 2) = n - 1 := by omega
    rw [Nat.mul_left_comm, hn]

theorem two_mul_div_two_mul_pred (n : Nat) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have hdvd := two_dvd_mul_pred n
  exact Nat.mul_div_cancel' hdvd

/-- Exact formula for flex tangents: `L3 = F`. -/
theorem L3_eq (c : SmoothCubicIncidence) : c.L3 = c.F :=
  c.hFlex

/-- Exact formula for non-flex tangents: `L21 = N - F`. -/
theorem L21_eq (c : SmoothCubicIncidence) : c.L21 = c.N - c.F :=
  c.hNonFlex

/-- Exact `6 * L111` identity over `Nat`: `6 * L111 + 2 * N = N * (N - 1) + 2 * F`. -/
theorem six_mul_L111_nat (c : SmoothCubicIncidence) :
    6 * c.L111 + 2 * c.N = c.N * (c.N - 1) + 2 * c.F := by
  have h1 := c.hPairs
  have h2 := c.hNonFlex
  have h3 := c.hF_le_N
  omega

/-- Exact `6 * L111` identity over `Int`: `6 * L111 = N * (N - 3) + 2 * F`. -/
theorem six_mul_L111_int (c : SmoothCubicIncidence) :
    (6 : Int) * (c.L111 : Int) = (c.N : Int) * ((c.N : Int) - 3) + 2 * (c.F : Int) := by
  have hnat := six_mul_L111_nat c
  cases hN : c.N with
  | zero =>
    have hF0 : c.F = 0 := by
      have := c.hF_le_N
      omega
    rw [hN, hF0] at hnat
    have hL0 : c.L111 = 0 := by omega
    simp [hF0, hL0]
  | succ k =>
    have hsub : (Nat.succ k - 1 : Nat) = k := by omega
    rw [hN, hsub] at hnat
    have hint : ((6 * c.L111 + 2 * Nat.succ k : Nat) : Int) =
        ((Nat.succ k * k + 2 * c.F : Nat) : Int) := congrArg Int.ofNat hnat
    push_cast at hint
    grind

/-- Exact integer divisibility by 6: `6 ∣ N * (N - 3) + 2 * F`. -/
theorem six_dvd_secant_numerator_int (c : SmoothCubicIncidence) :
    (6 : Int) ∣ (c.N : Int) * ((c.N : Int) - 3) + 2 * (c.F : Int) :=
  ⟨(c.L111 : Int), (six_mul_L111_int c).symm⟩

/-- Exact closed-form formula for rational secant triples `L111` over `Int`. -/
theorem L111_eq_int (c : SmoothCubicIncidence) :
    (c.L111 : Int) = ((c.N : Int) * ((c.N : Int) - 3) + 2 * (c.F : Int)) / 6 := by
  rw [← six_mul_L111_int c]
  exact (Int.mul_ediv_cancel_left (c.L111 : Int) (by decide : (6 : Int) ≠ 0)).symm

/-- Exact divisibility and closed-form formula for `L111` over `Nat` when `N ≥ 3`. -/
theorem L111_eq_nat (c : SmoothCubicIncidence) (hN : 3 ≤ c.N) :
    6 ∣ c.N * (c.N - 3) + 2 * c.F ∧ c.L111 = (c.N * (c.N - 3) + 2 * c.F) / 6 := by
  have h6 : 6 * c.L111 = c.N * (c.N - 3) + 2 * c.F := by
    have hnat := six_mul_L111_nat c
    have hmul : c.N * (c.N - 1) = c.N * (c.N - 3) + 2 * c.N := by
      have h1 : c.N - 1 = (c.N - 3) + 2 := by omega
      rw [h1, Nat.mul_add, Nat.mul_comm c.N 2]
    omega
  refine ⟨⟨c.L111, h6.symm⟩, ?_⟩
  rw [← h6]
  exact (Nat.mul_div_right c.L111 (by decide : 0 < 6)).symm

/-- Exact formula for one-rational-point lines: `2 * L12 + N * (N - 1) = 2 * N * q`. -/
theorem two_mul_L12_eq (c : SmoothCubicIncidence) :
    2 * c.L12 + c.N * (c.N - 1) = 2 * (c.N * c.q) := by
  have hinc := c.hIncidence
  have hpairs := c.hPairs
  have hflex := c.hFlex
  have hnonflex := c.hNonFlex
  have hF := c.hF_le_N
  have hNq : c.N * (c.q + 1) = c.N * c.q + c.N := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Exact closed-form formula for one-rational-point lines: `L12 = N * q - N * (N - 1) / 2`. -/
theorem L12_eq (c : SmoothCubicIncidence) :
    c.L12 = c.N * c.q - c.N * (c.N - 1) / 2 := by
  have h2 := two_mul_L12_eq c
  have hhalf := two_mul_div_two_mul_pred c.N
  omega

/-- Exact formula for inert (zero-rational-point) lines `L0`. -/
theorem L0_eq (c : SmoothCubicIncidence) :
    c.L0 = (c.q * c.q + c.q + 1) - (c.L3 + c.L21 + c.L111 + c.L12) := by
  have ht := c.hTotal
  omega

/-- Exact closed-form `6 * L0` identity over `Int` solely in terms of `(q, N, F)`. -/
theorem six_mul_L0_int (c : SmoothCubicIncidence) :
    (6 : Int) * (c.L0 : Int) =
      6 * ((c.q : Int) * (c.q : Int) + (c.q : Int) + 1) -
        6 * (c.N : Int) * (c.q : Int) +
        2 * (c.N : Int) * ((c.N : Int) - 3) -
        2 * (c.F : Int) := by
  have ht : ((c.L3 + c.L21 + c.L111 + c.L12 + c.L0 : Nat) : Int) =
      ((c.q * c.q + c.q + 1 : Nat) : Int) := congrArg Int.ofNat c.hTotal
  have hL3 : (c.L3 : Int) = (c.F : Int) := congrArg Int.ofNat c.hFlex
  have hL21 : (c.L21 : Int) + (c.F : Int) = (c.N : Int) := by
    have h1 : c.L21 + c.F = c.N := by
      have := c.hNonFlex; have := c.hF_le_N; omega
    exact_mod_cast h1
  have hL111 := six_mul_L111_int c
  have hL12 : (2 : Int) * (c.L12 : Int) + (c.N : Int) * ((c.N : Int) - 1) =
      2 * ((c.N : Int) * (c.q : Int)) := by
    have h2 := two_mul_L12_eq c
    cases hN : c.N with
    | zero =>
      rw [hN] at h2
      have hL12z : c.L12 = 0 := by omega
      simp [hL12z]
    | succ k =>
      have hsub : (Nat.succ k - 1 : Nat) = k := by omega
      rw [hN, hsub] at h2
      have hint : ((2 * c.L12 + Nat.succ k * k : Nat) : Int) =
          ((2 * (Nat.succ k * c.q) : Nat) : Int) := congrArg Int.ofNat h2
      push_cast at hint
      grind
  push_cast at ht
  grind

/-- Partition identity: the five closed-form counts sum identically to `q^2 + q + 1`. -/
theorem partition_sum (c : SmoothCubicIncidence) :
    c.L3 + c.L21 + c.L111 + c.L12 + c.L0 = c.q * c.q + c.q + 1 :=
  c.hTotal

/-- Prime-order specialization (`F = 1`, e.g., when `3 ∤ N` so infinity is the unique rational flex):
    `L3 = 1`, `L21 = N - 1`, `6 * L111 = (N - 1) * (N - 2)`, and `L12 = N * q - N * (N - 1) / 2`. -/
theorem prime_order_specialization (c : SmoothCubicIncidence) (hF1 : c.F = 1) :
    c.L3 = 1 ∧
      c.L21 = c.N - 1 ∧
      (6 : Int) * (c.L111 : Int) = ((c.N : Int) - 1) * ((c.N : Int) - 2) ∧
      c.L12 = c.N * c.q - c.N * (c.N - 1) / 2 := by
  refine ⟨?_, ?_, ?_, L12_eq c⟩
  · rw [c.hFlex, hF1]
  · rw [c.hNonFlex, hF1]
  · have h6 := six_mul_L111_int c
    rw [hF1] at h6
    grind

/-- Arithmetic divisibility check for the prime-order case:
    whenever `3 ∤ N` (`N % 3 ≠ 0`), `6 ∣ (N - 1) * (N - 2)` in `Int`. -/
theorem six_dvd_prime_order_secants (N : Int) (h3 : N % 3 ≠ 0) :
    (6 : Int) ∣ (N - 1) * (N - 2) := by
  have h2 : (2 : Int) ∣ (N - 1) * (N - 2) := by
    have hmod : N % 2 = 0 ∨ N % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · refine ⟨(N - 1) * (N / 2 - 1), ?_⟩
      have hN2 : 2 * (N / 2) = N := by omega
      grind
    · refine ⟨(N / 2) * (N - 2), ?_⟩
      have hN2 : 2 * (N / 2) = N - 1 := by omega
      grind
  have h3dvd : (3 : Int) ∣ (N - 1) * (N - 2) := by
    have hmod : N % 3 = 1 ∨ N % 3 = 2 := by omega
    rcases hmod with h1 | h2'
    · refine ⟨(N / 3) * (N - 2), ?_⟩
      have hN3 : 3 * (N / 3) = N - 1 := by omega
      grind
    · refine ⟨(N - 1) * (N / 3), ?_⟩
      have hN3 : 3 * (N / 3) = N - 2 := by omega
      grind
  rcases h2 with ⟨a, ha⟩
  rcases h3dvd with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  omega

/-- Concrete small-field witness: `q = 7`, `N = 5`, `F = 1`
    (realized by `E / F_7 : y^2 = x^3 + x + 1`, with `7^2 + 7 + 1 = 57` projective lines). -/
def witness_q7_N5_F1 : SmoothCubicIncidence where
  q := 7
  N := 5
  F := 1
  L3 := 1
  L21 := 4
  L111 := 2
  L12 := 25
  L0 := 25
  hF_le_N := by decide
  hTotal := by decide
  hFlex := by decide
  hNonFlex := by decide
  hPairs := by decide
  hIncidence := by decide

theorem witness_q7_N5_F1_census :
    witness_q7_N5_F1.L3 = 1 ∧
      witness_q7_N5_F1.L21 = 4 ∧
      witness_q7_N5_F1.L111 = 2 ∧
      witness_q7_N5_F1.L12 = 25 ∧
      witness_q7_N5_F1.L0 = 25 ∧
      witness_q7_N5_F1.L3 + witness_q7_N5_F1.L21 + witness_q7_N5_F1.L111 +
        witness_q7_N5_F1.L12 + witness_q7_N5_F1.L0 = 57 := by
  decide

end SmoothCubicIncidence
end CubicLineCensus
