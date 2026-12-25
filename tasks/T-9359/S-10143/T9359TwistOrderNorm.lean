import Mathlib.Tactic

namespace ECDLP.R1068

/-- General commutative-ring version of quadratic-twist order conservation and trace-norm
identities for N = p + 1 - t and N' = p + 1 + t. -/
theorem twist_order_identities_ring {R : Type*} [CommRing R] (p t N N' : R)
    (hN : N = p + 1 - t) (hN' : N' = p + 1 + t) :
    N + N' = 2 * (p + 1) ∧
    N * N' = (p + 1) ^ 2 - t ^ 2 ∧
    N ^ 2 + N' ^ 2 = 2 * (p + 1) ^ 2 + 2 * t ^ 2 := by
  subst hN
  subst hN'
  exact ⟨by ring, by ring, by ring⟩

/-- Reduction contract ECDLP.R1068.H2: over ℤ, for N = p + 1 - t and N' = p + 1 + t,
1. N + N' = 2 * (p + 1);
2. N * N' = (p + 1)^2 - t^2;
3. N^2 + N'^2 = 2 * (p + 1)^2 + 2 * t^2. -/
theorem H2 (p t N N' : ℤ) (hN : N = p + 1 - t) (hN' : N' = p + 1 + t) :
    N + N' = 2 * (p + 1) ∧
    N * N' = (p + 1) ^ 2 - t ^ 2 ∧
    N ^ 2 + N' ^ 2 = 2 * (p + 1) ^ 2 + 2 * t ^ 2 :=
  twist_order_identities_ring p t N N' hN hN'

/-- Trace recovery from the twist order difference: N' - N = 2 t and (N' - N)^2 = 4 t^2. -/
theorem twist_trace_difference (p t N N' : ℤ) (hN : N = p + 1 - t) (hN' : N' = p + 1 + t) :
    N' - N = 2 * t ∧ (N' - N) ^ 2 = 4 * t ^ 2 := by
  subst hN
  subst hN'
  exact ⟨by ring, by ring⟩

/-- Quadratic extension group-order identity: N * N' = #E(F_{p^2}) = p^2 + 1 - (t^2 - 2p),
connecting the twist-order product directly to the Frobenius trace t₂ = t^2 - 2p over F_{p^2}. -/
theorem twist_prod_eq_ext2_order (p t N N' : ℤ) (hN : N = p + 1 - t) (hN' : N' = p + 1 + t) :
    N * N' = p ^ 2 + 1 - (t ^ 2 - 2 * p) := by
  subst hN
  subst hN'
  ring

/-- Exact equivalence between Hasse's bound t^2 ≤ 4p and the lower bound (p - 1)^2 ≤ N * N'. -/
theorem hasse_iff_prod_lower (p t N N' : ℤ) (hN : N = p + 1 - t) (hN' : N' = p + 1 + t) :
    t ^ 2 ≤ 4 * p ↔ (p - 1) ^ 2 ≤ N * N' := by
  subst hN
  subst hN'
  have hid : (p + 1 - t) * (p + 1 + t) - (p - 1) ^ 2 = 4 * p - t ^ 2 := by ring
  constructor <;> intro h <;> linarith

/-- Sharp Hasse bounds on the twist-order product N * N' and sum of squares N^2 + N'^2. -/
theorem twist_hasse_bounds (p t N N' : ℤ) (hN : N = p + 1 - t) (hN' : N' = p + 1 + t)
    (hhasse : t ^ 2 ≤ 4 * p) :
    (p - 1) ^ 2 ≤ N * N' ∧
    N * N' ≤ (p + 1) ^ 2 ∧
    2 * (p + 1) ^ 2 ≤ N ^ 2 + N' ^ 2 ∧
    N ^ 2 + N' ^ 2 ≤ 2 * (p ^ 2 + 6 * p + 1) := by
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  obtain ⟨_, hprod, hsq⟩ := H2 p t N N' hN hN'
  have hlo : (p - 1) ^ 2 ≤ N * N' := (hasse_iff_prod_lower p t N N' hN hN').mp hhasse
  refine ⟨hlo, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have hstep : 2 * (p + 1) ^ 2 + 2 * (4 * p) = 2 * (p ^ 2 + 6 * p + 1) := by ring
    linarith

/-- Supersingular self-order characterization: N = N' iff t = 0 (yielding N = N' = p + 1). -/
theorem twist_equal_orders_iff_trace_zero (p t N N' : ℤ)
    (hN : N = p + 1 - t) (hN' : N' = p + 1 + t) :
    N = N' ↔ t = 0 := by
  subst hN
  subst hN'
  omega

/-- Anomalous exclusion on quadratic twists: if E is anomalous (N = p, i.e., t = 1),
then its quadratic twist has order N' = p + 2 ≠ p and product N * N' = (p + 1)^2 - 1. -/
theorem anomalous_twist_order (p t N N' : ℤ) (hN : N = p + 1 - t) (hN' : N' = p + 1 + t)
    (hanom : N = p) :
    t = 1 ∧ N' = p + 2 ∧ N * N' = (p + 1) ^ 2 - 1 := by
  have ht : t = 1 := by omega
  have hN'val : N' = p + 2 := by omega
  refine ⟨ht, hN'val, ?_⟩
  rw [hanom, hN'val]
  ring

/-- Parity conservation: E(F_p) and its quadratic twist always have the same order parity
(2 ∣ N' - N and 2 ∣ N + N'). -/
theorem twist_parity_conserved (p t N N' : ℤ) (hN : N = p + 1 - t) (hN' : N' = p + 1 + t) :
    (2 : ℤ) ∣ (N' - N) ∧ (2 : ℤ) ∣ (N + N') := by
  refine ⟨⟨t, ?_⟩, ⟨p + 1, ?_⟩⟩
  · omega
  · omega

/-- Common-divisor constraint: any integer d dividing both N and N' divides both
2*(p + 1) and 2*t (preventing prime subgroup order collisions between E and E^d). -/
theorem twist_common_divisor_bounds (p t N N' d : ℤ)
    (hN : N = p + 1 - t) (hN' : N' = p + 1 + t)
    (hdN : d ∣ N) (hdN' : d ∣ N') :
    d ∣ 2 * (p + 1) ∧ d ∣ 2 * t := by
  obtain ⟨hsum, _, _⟩ := H2 p t N N' hN hN'
  obtain ⟨hdiff, _⟩ := twist_trace_difference p t N N' hN hN'
  refine ⟨?_, ?_⟩
  · rw [← hsum]
    exact dvd_add hdN hdN'
  · rw [← hdiff]
    exact dvd_sub hdN' hdN

end ECDLP.R1068
