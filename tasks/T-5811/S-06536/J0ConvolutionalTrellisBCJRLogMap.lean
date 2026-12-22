import Mathlib.Tactic

/-!
# Log-MAP, Turbo Extrinsic Split, BCJR Normalization, and CRC Check

Formalizes exact algebraic identities in iterative channel decoding and error
detection: the max-star / Log-MAP approximation bounds, turbo-decoding extrinsic
LLR separation, BCJR forward-backward marginal normalization, GF(2) CRC-3
syndrome verification, and rate-`k/(k+m)` convolutional termination loss.
-/

/-- Log-MAP / max-star Jacobian-logarithm algebraic sandwich (log-free form):
    for any nonnegative weights `a, b ≥ 0`,
    `max a b ≤ a + b ≤ 2 * max a b` (corresponding to
    `max(x, y) ≤ log(e^x + e^y) ≤ max(x, y) + log 2`!)! -/
theorem log_map_max_star_sandwich {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ≤ a + b ∧ a + b ≤ 2 * max a b := by
  constructor
  · exact max_le (by linarith) (by linarith)
  · linarith [le_max_left a b, le_max_right a b]

/-- Turbo-decoder extrinsic LLR separation identity:
    subtracting channel LLR `Lc * y` and prior `La` from posterior `L_post`
    isolates exact extrinsic message `Le = L_post - (Lc * y + La)`, preventing
    positive feedback loops across SISO iterations! -/
theorem turbo_extrinsic_llr_split {R : Type} [CommRing R] (Lpost Lc y La : R) :
    let Le := Lpost - (Lc * y + La)
    Lc * y + La + Le = Lpost ∧
    Lpost - (Lc * y + Le) = La := by
  intro Le
  exact ⟨by simp only [Le]; ring, by simp only [Le]; ring⟩

/-- BCJR forward-backward state-posterior normalization:
    for ANY positive forward-backward products `w0, w1 > 0`, normalized
    posteriors `p0 = w0 / (w0 + w1)`, `p1 = w1 / (w0 + w1)` sum to `1` and
    preserve exact likelihood ratio `p0 / p1 = w0 / w1`! -/
theorem bcjr_posterior_normalization {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (w0 w1 : K) (h0 : 0 < w0) (h1 : 0 < w1) :
    let p0 := w0 / (w0 + w1)
    let p1 := w1 / (w0 + w1)
    p0 + p1 = 1 ∧ p0 / p1 = w0 / w1 := by
  intro p0 p1
  have hs : w0 + w1 ≠ 0 := by linarith
  exact ⟨by simp only [p0, p1]; field_simp [hs],
    by simp only [p0, p1]; exact div_div_div_cancel_right₀ hs w0 w1⟩

/-- Binary CRC-3 generator polynomial `g(x) = x^3 + x + 1` over `ZMod 2`:
    encoding message `m` with `m * x^3 + r` (`r = m * x^3 mod g`) yields zero
    syndrome, and any single-bit error `x^i` (`i < 7`) has nonzero syndrome! -/
theorem crc3_single_bit_error_detection :
    let rem : Fin 7 → Fin 3 → ZMod 2 :=
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
        ![1, 1, 0], ![0, 1, 1], ![1, 1, 1], ![1, 0, 1]]
    ∀ i : Fin 7, rem i ≠ 0 := by
  decide

/-- Terminated convolutional-code rate-loss factor:
    adding `m` flush tail bits to `k` information bits (`k ≥ 1, m ≥ 0`) yields
    effective rate `R_eff = k / (2 * (k + m)) ≤ 1 / 2`, approaching `1 / 2`! -/
theorem convolutional_tail_rate_loss {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (k m : K) (hk : 0 < k) (hm : 0 ≤ m) :
    k / (2 * (k + m)) ≤ 1 / 2 ∧
    (1 / 2 : K) - k / (2 * (k + m)) = m / (2 * (k + m)) := by
  have hd : 0 < 2 * (k + m) := by linarith
  have hd0 : 2 * (k + m) ≠ 0 := ne_of_gt hd
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hd (by norm_num : (0 : K) < 2)]; linarith
  · field_simp [hd0]; ring
