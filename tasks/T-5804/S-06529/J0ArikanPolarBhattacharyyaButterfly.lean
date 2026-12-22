import Mathlib.Tactic

/-!
# Arikan Polar Codes, Butterfly Network Coding, Bhattacharyya, and QAM/OFDM

Formalizes exact theorems in modern coding theory and communications:
Arikan's polar-channel Bhattacharyya recursion conservation and strict
polarization, Ahlswede-Cai-Li-Yeung butterfly network coding over `ZMod 2`,
the Bhattacharyya-Hellinger inequality, 16-QAM constellation energy, and
4-point OFDM carrier orthogonality.
-/

/-- Arikan polar-code Bhattacharyya transformation `(Z^-, Z^+) = (2*Z - Z^2, Z^2)`:
    satisfies exact sum conservation `Z^- + Z^+ = 2 * Z`, strict polarization
    `Z^+ < Z < Z^-` for every `Z ∈ (0, 1)`, and `Z^- ∈ (0, 1)` closure! -/
theorem arikan_polar_channel_polarization {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (Z : K) (h0 : 0 < Z) (h1 : Z < 1) :
    let Zm := 2 * Z - Z ^ 2
    let Zp := Z ^ 2
    Zm + Zp = 2 * Z ∧
    Zp < Z ∧ Z < Zm ∧ Zm < 1 := by
  intro Zm Zp
  exact ⟨by simp only [Zm, Zp]; ring,
    by simp only [Zp]; nlinarith,
    by simp only [Zm]; nlinarith,
    by simp only [Zm]; nlinarith [sq_nonneg (1 - Z)]⟩

/-- Butterfly network coding (Ahlswede-Cai-Li-Yeung) over `ZMod 2`:
    transmitting the single XOR packet `b = x + y` across the bottleneck edge
    enables BOTH destinations (one knowing `y`, the other knowing `x`) to
    recover BOTH bits `x` and `y` simultaneously! -/
theorem butterfly_network_coding_xor (x y : ZMod 2) :
    let b := x + y
    b + y = x ∧ b + x = y := by
  revert x y
  decide

/-- Bhattacharyya-Hellinger coefficient upper bound `BC(p, q)^2 ≤ 1`:
    for `p, q, p', q' ≥ 0` with `p + p' = 1`, `q + q' = 1`, and `s^2 = p*q`,
    `t^2 = p'*q'`, exact Lagrange identity gives `(s + t)^2 ≤ 1`! -/
theorem bhattacharyya_hellinger_bound {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (p q s t : K)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hs2 : s ^ 2 = p * q) (ht2 : t ^ 2 = (1 - p) * (1 - q)) :
    (s + t) ^ 2 ≤ 1 := by
  have hcs : (s + t) ^ 2 ≤ (p + (1 - p)) * (q + (1 - q)) := by
    have hprod : (2 * s * t) ^ 2 ≤ (p * (1 - q) + q * (1 - p)) ^ 2 := by
      have : (p * (1 - q) + q * (1 - p)) ^ 2 - (2 * s * t) ^ 2 =
          (p * (1 - q) - q * (1 - p)) ^ 2 := by
        rw [show (2 * s * t) ^ 2 = 4 * s ^ 2 * t ^ 2 by ring, hs2, ht2]
        ring
      nlinarith [sq_nonneg (p * (1 - q) - q * (1 - p))]
    have hnn1 : 0 ≤ p * (1 - q) + q * (1 - p) :=
      add_nonneg (mul_nonneg hp0 (by linarith)) (mul_nonneg hq0 (by linarith))
    have h2st : 2 * s * t ≤ p * (1 - q) + q * (1 - p) := by nlinarith
    nlinarith
  nlinarith

/-- Square 16-QAM constellation average symbol energy equals `10 = 2*(16 - 1)/3`,
    and BPSK antipodal energy `(+1, -1)` equals `1`. -/
theorem qam_bpsk_constellation_energy :
    let amp : Fin 4 → ℚ := ![-3, -1, 1, 3]
    (∑ i : Fin 4, ∑ j : Fin 4, (amp i ^ 2 + amp j ^ 2)) / 16 = 10 ∧
    (10 : ℚ) = 2 * (16 - 1) / 3 ∧
    ((1 : ℚ) ^ 2 + (-1 : ℚ) ^ 2) / 2 = 1 := by
  norm_num [Fin.sum_univ_four]

/-- 4-subcarrier discrete OFDM carrier orthogonality over `ℤ`. -/
theorem ofdm_4carrier_orthogonality :
    let c0 : Fin 4 → ℤ := ![1, 1, 1, 1]
    let c1 : Fin 4 → ℤ := ![1, -1, 1, -1]
    let c2 : Fin 4 → ℤ := ![1, 1, -1, -1]
    let c3 : Fin 4 → ℤ := ![1, -1, -1, 1]
    (∑ k : Fin 4, c0 k * c1 k = 0) ∧
    (∑ k : Fin 4, c0 k * c2 k = 0) ∧
    (∑ k : Fin 4, c1 k * c3 k = 0) ∧
    (∑ k : Fin 4, c2 k * c3 k = 0) := by
  decide
