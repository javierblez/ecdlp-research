import Mathlib.Tactic

/-!
# Interval ECDLP Reductions, Negation Equivalence, and Windowed Tiling Barriers

Machine-checked algebraic and combinatorial foundations for bounded-scalar (interval)
ECDLP reductions over general prime-field elliptic-curve prime-order subgroups:
1. `tame_wild_collision_mod` — exact modular recovery `n ≡ a + d_T - d_W [ZMOD r]`
   from a tame–wild Kangaroo collision in any additive commutative group `G`.
2. `tame_wild_collision_exact` — exact integer recovery `n = a + d_T - d_W` whenever
   both `n` and the recovered candidate lie in `[a, a + W)` with `W ≤ r`.
3. `negation_equivalence_recovery` — exact recovery under elliptic-curve point
   negation `X ~ -X` (handling both `+` and `-` collision branches).
4. `negation_bsgs_coverage` — deterministic coverage of every centered scalar
   `n' ∈ [-G*(2*B+1) - B, G*(2*B+1) + B]` by `x`-only baby steps `j ∈ [0, B]`
   and signed giant steps `i ∈ [-G, G]`.
5. `kangaroo_amgm_optimality` and `negation_bsgs_amgm_bound` — exact AM-GM
   work-vs-step-size lower bounds `2√W`, `√(2W)`, and `√W` over `ℚ`.
6. `windowed_tiling_barrier` and `windowed_tiling_barrier_negation` — exact
   black-box tiling barrier proving that covering a full range `r` with `K`
   windows of width `W` amplifies total work to `Ω(√(K·r)) ≥ Ω(√r)`, never `o(√r)`.
-/

namespace ECDLP.IntervalBarrier

/-- Exact modular recovery of a discrete logarithm from a tame–wild Kangaroo collision
in any additive commutative group `G` where `P` has order `r`. -/
theorem tame_wild_collision_mod {G : Type*} [AddCommGroup G]
    (P : G) (r : ℕ) (hord : ∀ k : ℤ, k • P = 0 ↔ (r : ℤ) ∣ k)
    (n a dT dW : ℤ)
    (hcoll : a • P + dT • P = n • P + dW • P) :
    n ≡ a + dT - dW [ZMOD (r : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hzero : (a + dT - dW - n) • P = 0 := by
    have h1 : (a + dT) • P = (n + dW) • P := by
      simpa [add_zsmul] using hcoll
    calc
      (a + dT - dW - n) • P = ((a + dT) - (n + dW)) • P := by
        congr 1; ring
      _ = (a + dT) • P - (n + dW) • P := by rw [sub_zsmul, sub_eq_add_neg]
      _ = 0 := sub_eq_zero.mpr h1
  exact (hord (a + dT - dW - n)).mp hzero

/-- If both the true scalar `n` and the Kangaroo estimate `a + dT - dW` lie inside an
interval `[a, a + W)` of width `W ≤ r`, the modular congruence upgrades to exact
integer equality. -/
theorem tame_wild_collision_exact {G : Type*} [AddCommGroup G]
    (P : G) (r : ℕ) (hord : ∀ k : ℤ, k • P = 0 ↔ (r : ℤ) ∣ k)
    (n a dT dW W : ℤ)
    (hcoll : a • P + dT • P = n • P + dW • P)
    (hWr : W ≤ (r : ℤ))
    (hn_lo : a ≤ n) (hn_hi : n < a + W)
    (he_lo : a ≤ a + dT - dW) (he_hi : a + dT - dW < a + W) :
    n = a + dT - dW := by
  have hmod : n ≡ a + dT - dW [ZMOD (r : ℤ)] :=
    tame_wild_collision_mod P r hord n a dT dW hcoll
  rw [Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨q, hq⟩
  have hdiff_lt : a + dT - dW - n < (r : ℤ) := by omega
  have hdiff_gt : -(r : ℤ) < a + dT - dW - n := by omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- Exact discrete-log recovery under elliptic-curve negation equivalence `X ~ -X`:
an `x`-coordinate collision between `a•P + dT•P` and `±(n•P + dW•P)` determines
`n mod r` up to two explicitly checkable candidates. -/
theorem negation_equivalence_recovery {G : Type*} [AddCommGroup G]
    (P : G) (r : ℕ) (hord : ∀ k : ℤ, k • P = 0 ↔ (r : ℤ) ∣ k)
    (n a dT dW : ℤ)
    (hcoll : a • P + dT • P = n • P + dW • P ∨
             a • P + dT • P = -(n • P + dW • P)) :
    n ≡ a + dT - dW [ZMOD (r : ℤ)] ∨ n ≡ -(a + dT + dW) [ZMOD (r : ℤ)] := by
  rcases hcoll with hpos | hneg
  · left
    exact tame_wild_collision_mod P r hord n a dT dW hpos
  · right
    rw [Int.modEq_iff_dvd]
    have hzero : (-(a + dT + dW) - n) • P = 0 := by
      have h1 : (a + dT) • P + (n + dW) • P = 0 := by
        have hsum : (a + dT) • P = -((n + dW) • P) := by
          simpa [add_zsmul] using hneg
        rw [hsum, neg_add_cancel]
      have h2 : (a + dT + dW + n) • P = 0 := by
        calc
          (a + dT + dW + n) • P = ((a + dT) + (n + dW)) • P := by congr 1; ring
          _ = (a + dT) • P + (n + dW) • P := by rw [add_zsmul]
          _ = 0 := h1
      calc
        (-(a + dT + dW) - n) • P = (-(a + dT + dW + n)) • P := by
          congr 1; ring
        _ = -((a + dT + dW + n) • P) := by rw [neg_zsmul]
        _ = 0 := by rw [h2, neg_zero]
    exact (hord (-(a + dT + dW) - n)).mp hzero

/-- Exact coverage of centered interval BSGS with negation equivalence (`x`-only
baby-step table `j ∈ [0, B]` covering `±j`, stride `S = 2B + 1`, giant steps
`i ∈ [-G, G]`): every integer `n'` in `[-(G*(2B+1)+B), G*(2B+1)+B]` admits
`i ∈ [-G, G]`, `j ∈ [0, B]`, and a sign `s ∈ {-1, +1}` with `n' = i*(2B+1) + s*j`. -/
theorem negation_bsgs_coverage (B G n' : ℤ)
    (hB : 0 ≤ B)
    (hlo : -(G * (2 * B + 1) + B) ≤ n')
    (hhi : n' ≤ G * (2 * B + 1) + B) :
    ∃ i j : ℤ, -G ≤ i ∧ i ≤ G ∧ 0 ≤ j ∧ j ≤ B ∧
      (n' = i * (2 * B + 1) + j ∨ n' = i * (2 * B + 1) - j) := by
  let S : ℤ := 2 * B + 1
  have hS : 0 < S := by omega
  let q : ℤ := (n' + B) / S
  let rem : ℤ := (n' + B) % S
  have hdiv : S * q + rem = n' + B := Int.mul_ediv_add_emod (n' + B) S
  have hrem_lo : 0 ≤ rem := Int.emod_nonneg (n' + B) (by omega)
  have hrem_hi : rem < S := Int.emod_lt_of_pos (n' + B) hS
  have hq_lo : -G ≤ q := by nlinarith
  have hq_hi : q ≤ G := by nlinarith
  let r_signed : ℤ := rem - B
  have hr_eq : n' = q * S + r_signed := by
    have : r_signed = rem - B := rfl
    linarith
  by_cases hr_nonneg : 0 ≤ r_signed
  · refine ⟨q, r_signed, hq_lo, hq_hi, hr_nonneg, by omega, Or.inl ?_⟩
    simpa [S] using hr_eq
  · refine ⟨q, -r_signed, hq_lo, hq_hi, by omega, by omega, Or.inr ?_⟩
    have : q * S - (-r_signed) = q * S + r_signed := by ring
    simpa [S, this] using hr_eq

/-- Exact AM-GM optimality of Pollard's 2-Kangaroo expected group-operation cost
`C(μ) = W / (2μ) + 2μ`: its square equals `4W + (W / (2μ) - 2μ)² ≥ 4W`, with
equality iff `4μ² = W`. -/
theorem kangaroo_amgm_optimality (W μ : ℚ) (hμ : μ ≠ 0) :
    (W / (2 * μ) + 2 * μ) ^ 2 = 4 * W + (W / (2 * μ) - 2 * μ) ^ 2 ∧
    4 * W ≤ (W / (2 * μ) + 2 * μ) ^ 2 ∧
    ((W / (2 * μ) + 2 * μ) ^ 2 = 4 * W ↔ 4 * μ ^ 2 = W) := by
  have h2μ : (2 * μ : ℚ) ≠ 0 := by positivity
  have hid : (W / (2 * μ) + 2 * μ) ^ 2 = 4 * W + (W / (2 * μ) - 2 * μ) ^ 2 := by
    field_simp [h2μ]
    ring
  refine ⟨hid, ?_, ?_⟩
  · nlinarith [sq_nonneg (W / (2 * μ) - 2 * μ)]
  · constructor
    · intro heq
      have hsq : (W / (2 * μ) - 2 * μ) ^ 2 = 0 := by linarith
      have hsub : W / (2 * μ) - 2 * μ = 0 := sq_eq_zero_iff.mp hsq
      have hdiv : W / (2 * μ) = 2 * μ := sub_eq_zero.mp hsub
      have hmul : W = 2 * μ * (2 * μ) := (div_eq_iff h2μ).mp hdiv
      linarith
    · intro h4
      have hsub : W / (2 * μ) - 2 * μ = 0 := by
        rw [sub_eq_zero, div_eq_iff h2μ]
        linarith
      rw [hid, hsub]
      ring

/-- Exact AM-GM lower bounds for negation-folded interval BSGS:
worst-case `B + W / (2B) ≥ √(2W)` and average-case `B + W / (4B) ≥ √W`,
improving over standard BSGS by an exact constant factor `√2` (not asymptotic). -/
theorem negation_bsgs_amgm_bound (W B : ℚ) (hB : B ≠ 0) :
    2 * W ≤ (B + W / (2 * B)) ^ 2 ∧ W ≤ (B + W / (4 * B)) ^ 2 := by
  have h2B : (2 * B : ℚ) ≠ 0 := by positivity
  have h4B : (4 * B : ℚ) ≠ 0 := by positivity
  have h1 : (B + W / (2 * B)) ^ 2 = 2 * W + (B - W / (2 * B)) ^ 2 := by
    field_simp [h2B]; ring
  have h2 : (B + W / (4 * B)) ^ 2 = W + (B - W / (4 * B)) ^ 2 := by
    field_simp [h4B]; ring
  exact ⟨by nlinarith [sq_nonneg (B - W / (2 * B))],
         by nlinarith [sq_nonneg (B - W / (4 * B))]⟩

/-- Exact black-box windowed full-range tiling barrier (standard `2√W` interval model):
if a full scalar range `r` is covered by `K ≥ 1` windows of width `W` (`r ≤ K * W`),
and solving each window requires at least `W ≤ tT * tW` cross-walk pairs (tame/wild
or baby/giant), then total work `T_tot = K * (tT + tW)` satisfies `4 * K * r ≤ T_tot²`
and hence `4 * r ≤ T_tot²`, proving tiling amplifies work by `√K` and never achieves
`o(√r)`. -/
theorem windowed_tiling_barrier (r K W tT tW : ℕ)
    (hK : 1 ≤ K) (hcov : r ≤ K * W) (hpair : W ≤ tT * tW) :
    4 * K * r ≤ (K * (tT + tW)) ^ 2 ∧ 4 * r ≤ (K * (tT + tW)) ^ 2 := by
  have h4W : 4 * W ≤ (tT + tW) ^ 2 := by
    have hsq : 4 * (tT * tW) ≤ (tT + tW) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((tT : ℤ) - (tW : ℤ))]
    omega
  have h1 : 4 * K * r ≤ (K * (tT + tW)) ^ 2 := by
    calc
      4 * K * r ≤ 4 * K * (K * W) := Nat.mul_le_mul_left (4 * K) hcov
      _ = K ^ 2 * (4 * W) := by ring
      _ ≤ K ^ 2 * (tT + tW) ^ 2 := Nat.mul_le_mul_left (K ^ 2) h4W
      _ = (K * (tT + tW)) ^ 2 := by ring
  have h2 : 4 * r ≤ 4 * K * r := by
    calc
      4 * r = 4 * 1 * r := by ring
      _ ≤ 4 * K * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4 hK)
  exact ⟨h1, le_trans h2 h1⟩

/-- Negation-equivalence (`X ~ -X`) variant of the windowed full-range tiling barrier:
even when each pair covers two signed offsets (`W ≤ 2 * (tT * tW)`), covering `r`
with `K` windows enforces `2 * K * r ≤ (K * (tT + tW))²`, yielding at most a constant
`√2` factor gain and still amplifying total work by `√K`. -/
theorem windowed_tiling_barrier_negation (r K W tT tW : ℕ)
    (hK : 1 ≤ K) (hcov : r ≤ K * W) (hpair : W ≤ 2 * (tT * tW)) :
    2 * K * r ≤ (K * (tT + tW)) ^ 2 ∧ 2 * r ≤ (K * (tT + tW)) ^ 2 := by
  have h2W : 2 * W ≤ (tT + tW) ^ 2 := by
    have hsq : 4 * (tT * tW) ≤ (tT + tW) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((tT : ℤ) - (tW : ℤ))]
    omega
  have h1 : 2 * K * r ≤ (K * (tT + tW)) ^ 2 := by
    calc
      2 * K * r ≤ 2 * K * (K * W) := Nat.mul_le_mul_left (2 * K) hcov
      _ = K ^ 2 * (2 * W) := by ring
      _ ≤ K ^ 2 * (tT + tW) ^ 2 := Nat.mul_le_mul_left (K ^ 2) h2W
      _ = (K * (tT + tW)) ^ 2 := by ring
  have h2 : 2 * r ≤ 2 * K * r := by
    calc
      2 * r = 2 * 1 * r := by ring
      _ ≤ 2 * K * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hK)
  exact ⟨h1, le_trans h2 h1⟩

end ECDLP.IntervalBarrier
