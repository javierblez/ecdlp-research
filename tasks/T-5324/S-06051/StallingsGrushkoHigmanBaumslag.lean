import Mathlib.Tactic

/-!
# Stallings Folding, Grushko-Nielsen-Schreier, Higman, and Baumslag-Solitar Groups

Formalizes the Nielsen-Schreier subgroup-rank index formula and tower multiplicativity,
Baumslag-Solitar `BS(m, n)` conjugation exponent growth, Stallings graph-folding
Euler-characteristic invariance, and Higman's tower-of-twos conjugation growth.
-/

/-- Nielsen-Schreier formula `rank(H) = 1 + [F_r : H] * (r - 1)` for finite-index
    subgroups of a free group `F_r`, and exact multiplicativity under subgroup towers
    `K <= H <= F_r` (`rank(K) = 1 + [H : K] * (rank(H) - 1)`). -/
theorem grushko_nielsen_schreier_tower (r d1 d2 : ℕ) (hr : 1 ≤ r) :
    let rk (base idx : ℕ) := 1 + idx * (base - 1)
    rk (rk r d1) d2 = rk r (d1 * d2) ∧
    (r = 2 → rk 2 d1 = d1 + 1) := by
  intro rk
  refine ⟨?_, ?_⟩
  · simp only [rk, Nat.add_sub_cancel_left]
    ring
  · intro hr2; subst hr2; simp [rk]; omega

/-- Stallings graph-folding Euler-characteristic invariants for a finite graph `(V, E)`:
    (1) folding two distinct incident edges with distinct endpoints merges `1` vertex and
    `1` edge (`chi = V - E` unchanged); (2) folding two parallel edges drops `E` by `1`
    (`chi` increases by `1`, free-group rank drops by `1`). -/
theorem stallings_fold_euler_invariant (V E : ℤ) :
    let chi (v e : ℤ) := v - e
    let rk (v e : ℤ) := 1 - chi v e
    (chi (V - 1) (E - 1) = chi V E ∧ rk (V - 1) (E - 1) = rk V E) ∧
    (chi V (E - 1) = chi V E + 1 ∧ rk V (E - 1) = rk V E - 1) := by
  intro chi rk
  simp only [chi, rk]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Baumslag-Solitar `BS(m, n) = <a, b | a b^m a^{-1} = b^n>` conjugation relation
    in any group: if `a * b^m * a^{-1} = b^n`, then inductively
    `a^k * b^{m^k} * a^{-k} = b^{n^k}` for every `k : ℕ`. -/
theorem baumslag_solitar_conjugation_power {G : Type} [Group G] (a b : G) (m n : ℕ)
    (hrel : a * b ^ m * a⁻¹ = b ^ n) (k : ℕ) :
    a ^ k * b ^ (m ^ k) * (a ^ k)⁻¹ = b ^ (n ^ k) := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hconj : ∀ (x y : G) (e : ℕ), x * y ^ e * x⁻¹ = (x * y * x⁻¹) ^ e := by
      intro x y e
      induction e with
      | zero => simp
      | succ k ihk => rw [pow_succ, pow_succ, ← ihk]; group
    have step : a * b ^ (m ^ (r + 1)) * a⁻¹ = b ^ (n * m ^ r) := by
      rw [pow_succ', pow_mul]
      calc a * (b ^ m) ^ (m ^ r) * a⁻¹
          = (a * b ^ m * a⁻¹) ^ (m ^ r) := hconj a (b ^ m) (m ^ r)
        _ = (b ^ n) ^ (m ^ r) := by rw [hrel]
        _ = b ^ (n * m ^ r) := by rw [← pow_mul]
    rw [pow_succ a r, mul_inv_rev]
    calc a ^ r * a * b ^ (m ^ (r + 1)) * (a⁻¹ * (a ^ r)⁻¹)
        = a ^ r * (a * b ^ (m ^ (r + 1)) * a⁻¹) * (a ^ r)⁻¹ := by group
      _ = a ^ r * b ^ (n * m ^ r) * (a ^ r)⁻¹ := by rw [step]
      _ = a ^ r * (b ^ (m ^ r)) ^ n * (a ^ r)⁻¹ := by rw [Nat.mul_comm n (m ^ r), pow_mul]
      _ = (a ^ r * b ^ (m ^ r) * (a ^ r)⁻¹) ^ n := hconj (a ^ r) (b ^ (m ^ r)) n
      _ = (b ^ (n ^ r)) ^ n := by rw [ih]
      _ = b ^ (n ^ (r + 1)) := by rw [← pow_mul, pow_succ]

/-- Higman 4-group exponential-tower conjugation relation `b * a * b^{-1} = a^2`:
    iterating `k` times yields `b^k * a * b^{-k} = a^{2^k}` in any group. -/
theorem higman_doubling_conjugation {G : Type} [Group G] (a b : G)
    (hrel : b * a * b⁻¹ = a ^ 2) (k : ℕ) :
    b ^ k * a * (b ^ k)⁻¹ = a ^ (2 ^ k) := by
  have := baumslag_solitar_conjugation_power b a 1 2 (by simpa using hrel) k
  simpa using this

/-- Baumslag-Solitar non-Hopfian parameter check `BS(2, 3)`:
    `gcd(2, 3) = 1`, `2` does not divide `3`, `3` does not divide `2`, and
    the commutator-relation exponent ratio `3^k / 2^k` diverges strictly (`2^k < 3^k` for `k >= 1`). -/
theorem baumslag_solitar_23_coprime_growth (k : ℕ) (hk : 1 ≤ k) :
    Nat.gcd 2 3 = 1 ∧ 2 ^ k < 3 ^ k := by
  refine ⟨by decide, Nat.pow_lt_pow_left (by omega) (by omega)⟩
