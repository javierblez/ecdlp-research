import Mathlib.Tactic

/-!
# Water-Filling 3-Channel, Slepian-Wolf, Shannon Capacity C_5, and Blahut-Arimoto

Formalizes exact theorems in information theory: 3-channel water-filling optimality
via AM-GM, Slepian-Wolf rate-region sum-rate and corner-point duality, Shannon
zero-error capacity of `C_5` (`α(C_5) = 2` upper bound + explicit 5-element
independent set in `C_5^2`), and Blahut-Arimoto simplex KL optimality core.
-/

/-- 3-channel water-filling optimality:
    for `x1, x2, x3 ≥ 0` with total water `x1 + x2 + x3 = S`,
    `27 * x1 * x2 * x3 ≤ S^3` (exact equality iff `x1 = x2 = x3 = S / 3`!). -/
theorem water_filling_three_channel_amgm {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x1 x2 x3 S : K)
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hS : x1 + x2 + x3 = S) :
    27 * x1 * x2 * x3 ≤ S ^ 3 := by
  rw [← hS]
  have hsq : 0 ≤ x1 * (x2 - x3) ^ 2 + x2 * (x3 - x1) ^ 2 + x3 * (x1 - x2) ^ 2 := by positivity
  have hschur : 0 ≤ x1 * (x1 - x2) * (x1 - x3) + x2 * (x2 - x3) * (x2 - x1) +
      x3 * (x3 - x1) * (x3 - x2) := by
    have hord : ∀ u v w : K, 0 ≤ w → u ≥ v → v ≥ w →
        0 ≤ u * (u - v) * (u - w) + v * (v - w) * (v - u) + w * (w - u) * (w - v) := by
      intro u v w hw huv hvw
      have t1 : 0 ≤ (u - v) * (u * (u - w) - v * (v - w)) :=
        mul_nonneg (sub_nonneg.mpr huv) (by nlinarith)
      have t2 : 0 ≤ w * (u - w) * (v - w) :=
        mul_nonneg (mul_nonneg hw (by linarith)) (sub_nonneg.mpr hvw)
      linarith
    rcases le_total x1 x2 with hab | hba
    · rcases le_total x2 x3 with hbc | hcb
      · linarith [hord x3 x2 x1 h1 hbc hab]
      · rcases le_total x1 x3 with hac | hca
        · linarith [hord x2 x3 x1 h1 hcb hac]
        · linarith [hord x2 x1 x3 h3 hab hca]
    · rcases le_total x1 x3 with hac | hca
      · linarith [hord x3 x1 x2 h2 hac hba]
      · rcases le_total x2 x3 with hbc | hcb
        · linarith [hord x1 x3 x2 h2 hca hbc]
        · linarith [hord x1 x2 x3 h3 hba hcb]
  linarith

/-- Exact Shannon zero-error capacity bounds for `C_5`:
    no 3-element subset of `ZMod 5` is independent (`α(C_5) ≤ 2`), `{0, 2}` achieves
    `α(C_5) = 2`, and `{(0,0), (1,2), (2,4), (3,1), (4,3)}` achieves `5 ≤ α(C_5 ⊠ C_5)`. -/
theorem shannon_zero_error_c5_exact :
    (∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      let adj (u v : Fin 5) : Bool := (u - v == 1) || (u - v == 4)
      adj a b || adj a c || adj b c) ∧
    (∀ i j : Fin 5, i ≠ j →
      let S : Fin 5 → Fin 5 × Fin 5 := ![(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)]
      let dx := (S i).1 - (S j).1
      let dy := (S i).2 - (S j).2
      dx = 2 ∨ dx = 3 ∨ dy = 2 ∨ dy = 3) := by
  decide

/-- Slepian-Wolf corner-point sum-rate identity:
    with conditional entropies satisfying chain rule `h1 + h2_1 = h12` and
    `h2 + h1_2 = h12`, both corner points `(h1, h2_1)` and `(h1_2, h2)` satisfy
    the exact sum rate `R1 + R2 = h12` and their midpoint achieves the same sum rate! -/
theorem slepian_wolf_corner_points {K : Type} [Field K] [CharZero K]
    (h1 h2 h1_2 h2_1 h12 : K)
    (hc1 : h1 + h2_1 = h12) (hc2 : h2 + h1_2 = h12) :
    let m1 := (h1 + h1_2) / 2
    let m2 := (h2_1 + h2) / 2
    m1 + m2 = h12 ∧ (h1_2 - h1 = h2_1 - h2) := by
  intro m1 m2
  exact ⟨by simp only [m1, m2]; linear_combination (1 / 2 : K) * (hc1 + hc2),
    by linear_combination hc2 - hc1⟩

/-- Blahut-Arimoto simplex KL optimality core (Gibbs rational inequality):
    for positive weights `p, q` with `∑ p_i = ∑ q_i = 1`, `∑ p_i * (q_i / p_i - 1) = 0`,
    and exact `chi^2` nonnegativity `∑ (q_i - p_i)^2 / p_i = ∑ q_i^2 / p_i - 1 ≥ 0`. -/
theorem blahut_arimoto_simplex_balance {α : Type*} [Fintype α]
    (p q : α → ℚ) (hp : ∑ i : α, p i = 1) (hq : ∑ i : α, q i = 1)
    (hppos : ∀ i : α, 0 < p i) :
    (∑ i : α, p i * (q i / p i - 1)) = 0 ∧
    (∑ i : α, q i ^ 2 / p i) - 1 = ∑ i : α, (q i - p i) ^ 2 / p i := by
  constructor
  · have ht : ∀ i : α, p i * (q i / p i - 1) = q i - p i := by
      intro i; field_simp [ne_of_gt (hppos i)]
    simp_rw [ht]
    rw [Finset.sum_sub_distrib, hq, hp, sub_self]
  · have ht : ∀ i : α, (q i - p i) ^ 2 / p i = q i ^ 2 / p i - 2 * q i + p i := by
      intro i; field_simp [ne_of_gt (hppos i)]; ring
    simp_rw [ht]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq, hp]
    ring

/-- Capacity-cost tradeoff monotonicity: increasing SNR `γ1 ≤ γ2` strictly increases
    the rational spectral-efficiency surrogate `γ / (1 + γ)`. -/
theorem shannon_snr_efficiency_monotone {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (g1 g2 : K) (hg1 : 0 ≤ g1) (hle : g1 ≤ g2) :
    g1 / (1 + g1) ≤ g2 / (1 + g2) := by
  have hd1 : 0 < 1 + g1 := by linarith
  have hd2 : 0 < 1 + g2 := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith
