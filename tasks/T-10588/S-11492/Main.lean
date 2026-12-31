import Mathlib
import Mathlib.Tactic

/-! ECDLP.R1111.H3: Full-entropy collapse of the meet-in-the-middle /
    randomized bit-splitting barriers for arbitrary uniform scalars.

    The arithmetic model is the one of ECDLP.R1111.H1/H2: for a scalar split
    across half-spaces of sizes `S1, S2` with deterministic MITM baby-step
    table `B`, giant-step count `G`, and `B * G >= S1 * S2`, total work
    `W_mitm = B + G` satisfies the AM-GM floor `W_mitm^2 >= 4 * S1 * S2`.
    For `k` randomized trials with per-trial work `T` and `W_split = k * T`,
    the per-trial floor `T^2 >= S1 * S2` yields
    `c * W_split^2 >= k^2 * (c * S1 * S2)`.

    When the split exhausts the scalar space, i.e. `S1 * S2 >= r` (or with
    signed-digit/NAF density `c >= 1`, `c * S1 * S2 >= r`), both mechanisms
    collapse to the generic square-root floor. -/

namespace ECDLP.R1111

/-- Deterministic full-entropy collapse: under `B * G >= S1 * S2` and
`S1 * S2 >= r`, the meet-in-the-middle work satisfies `(B + G)^2 >= 4 * r`. -/
theorem H3_deterministic (B G S1 S2 r : ℕ)
    (hsplit : B * G ≥ S1 * S2) (hfull : S1 * S2 ≥ r) :
    (B + G) * (B + G) ≥ 4 * r := by
  have hamgm : 4 * (B * G) ≤ (B + G) * (B + G) := by
    nlinarith [sq_nonneg (B - G : ℤ)]
  have hbg : 4 * (S1 * S2) ≤ 4 * (B * G) := Nat.mul_le_mul_left 4 hsplit
  have hfull4 : 4 * r ≤ 4 * (S1 * S2) := Nat.mul_le_mul_left 4 hfull
  exact le_trans hfull4 (le_trans hbg hamgm)

/-- Randomized `k`-trial splitting collapse: if each trial obeys
`T^2 >= S1 * S2`, the effective scalar-space density satisfies
`c * (S1 * S2) >= r` with `c >= 1`, and `k >= 1`, then with total work
`W_split = k * T` one has `c * W_split^2 >= k^2 * r >= r`. -/
theorem H3_randomized (c S1 S2 r k T : ℕ)
    (_hc : 1 ≤ c) (hk : 1 ≤ k)
    (hdensity : c * (S1 * S2) ≥ r) (htrial : T * T ≥ S1 * S2) :
    c * ((k * T) * (k * T)) ≥ k * k * r ∧ k * k * r ≥ r := by
  have hsquare : (k * T) * (k * T) = (k * k) * (T * T) := by ring
  have hkkS : (k * k) * (S1 * S2) ≤ (k * k) * (T * T) :=
    Nat.mul_le_mul_left (k * k) htrial
  have hkkr : k * k * r ≤ k * k * (c * (S1 * S2)) :=
    Nat.mul_le_mul_left (k * k) hdensity
  have hmul : c * ((k * k) * (T * T)) ≥ k * k * r := by
    calc k * k * r
        ≤ k * k * (c * (S1 * S2)) := hkkr
      _ = c * ((k * k) * (S1 * S2)) := by ring
      _ ≤ c * ((k * k) * (T * T)) := Nat.mul_le_mul_left c hkkS
  have hw : c * ((k * T) * (k * T)) ≥ k * k * r := by
    simpa [hsquare] using hmul
  have hk2 : 1 ≤ k * k := Nat.mul_le_mul hk hk
  have hkr : k * k * r ≥ r := by
    have h1 : 1 * r ≤ (k * k) * r := Nat.mul_le_mul_right r hk2
    simpa using h1
  exact ⟨hw, hkr⟩

/-- Full statement of `ECDLP.R1111.H3`: deterministic MITM collapse plus
randomized `k`-trial splitting conservation and collapse. -/
theorem H3 (B G S1 S2 r c k T : ℕ)
    (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hfull : S1 * S2 ≥ r)
    (hsplit : B * G ≥ S1 * S2)
    (hdensity : c * (S1 * S2) ≥ r)
    (htrial : T * T ≥ S1 * S2) :
    ((B + G) * (B + G) ≥ 4 * r) ∧
      (c * ((k * T) * (k * T)) ≥ k * k * r ∧ k * k * r ≥ r) := by
  refine ⟨H3_deterministic B G S1 S2 r hsplit hfull, ?_⟩
  exact H3_randomized c S1 S2 r k T hc hk hdensity htrial

/-- Main theorem alias for `ECDLP.R1111.H3`. -/
theorem main (B G S1 S2 r c k T : ℕ)
    (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hfull : S1 * S2 ≥ r)
    (hsplit : B * G ≥ S1 * S2)
    (hdensity : c * (S1 * S2) ≥ r)
    (htrial : T * T ≥ S1 * S2) :
    ((B + G) * (B + G) ≥ 4 * r) ∧
      (c * ((k * T) * (k * T)) ≥ k * k * r ∧ k * k * r ≥ r) :=
  H3 B G S1 S2 r c k T hc hk hfull hsplit hdensity htrial

end ECDLP.R1111

/-- Root-level compatibility alias for `ECDLP.R1111.H3`. -/
theorem ECDLP_R1111_H3 (B G S1 S2 r c k T : ℕ)
    (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hfull : S1 * S2 ≥ r)
    (hsplit : B * G ≥ S1 * S2)
    (hdensity : c * (S1 * S2) ≥ r)
    (htrial : T * T ≥ S1 * S2) :
    ((B + G) * (B + G) ≥ 4 * r) ∧
      (c * ((k * T) * (k * T)) ≥ k * k * r ∧ k * k * r ≥ r) :=
  ECDLP.R1111.H3 B G S1 S2 r c k T hc hk hfull hsplit hdensity htrial
