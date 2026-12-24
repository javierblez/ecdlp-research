import Mathlib.Tactic

/-!
# T-8124: ECVRF strict output uniqueness and `1/r` cheating-challenge bound

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R352` proving:
1. `ECDLP.R352.H2`: if two transcripts `(c1, s1)` and `(c2, s2)` for shared commitments
   `U = [u]B`, `V = [v]B` verify for `Y = [x]B`, `H = [h]B`, and `Γ' = [g]B`, then
   `r ∣ (c1 - c2) * (g - x * h)`, and whenever `Prime r` and `¬ (r ∣ (g - x * h))`,
   `r ∣ (c1 - c2)` (i.e. `c1 ≡ c2 [ZMOD r]`).
2. `ECDLP.R352.ecvrf_unique_cheating_challenge_zmod`: over `ZMod r` for prime `r`,
   whenever `g ≠ x * h` (forged `Γ' ≠ [x]H`), there exists a unique challenge
   `c* = (v - u * h) * (x * h - g)⁻¹` admitting a valid response `s`, certifying
   uniqueness soundness error `≤ 1 / r`.
3. `ECDLP.R352.ecvrf_honest_every_challenge`: conversely, for honest `g = x * h`
   and `v = u * h`, every challenge `c : ZMod r` admits a valid response `s = u + c * x`.
4. `ECDLP.R352.ecvrf_group_uniqueness_prime_order`: group-level lift of `H2` to any
   `AddCommGroup E` with prime-order generator `B`.
-/

namespace ECDLP.R352

/-- **T-8124 target theorem `ECDLP.R352.H2`**:
If two transcripts `(c1, s1)` and `(c2, s2)` for the same commitments `(u, v)` verify
for `Y = [x]B`, `H = [h]B`, and `Γ' = [g]B`, then:
1. `r ∣ (c1 - c2) * (g - x * h)`,
2. for prime `r` and any forged `Γ' ≠ [x]H` (`¬ r ∣ (g - x * h)`), `c1 ≡ c2 [ZMOD r]`. -/
theorem H2 (r u v x h g c1 s1 c2 s2 : ℤ)
    (hU1 : r ∣ (s1 - c1 * x - u))
    (hV1 : r ∣ (s1 * h - c1 * g - v))
    (hU2 : r ∣ (s2 - c2 * x - u))
    (hV2 : r ∣ (s2 * h - c2 * g - v)) :
    r ∣ ((c1 - c2) * (g - x * h)) ∧
    (Prime r → ¬ (r ∣ (g - x * h)) → c1 ≡ c2 [ZMOD r]) := by
  have hdvd : r ∣ ((c1 - c2) * (g - x * h)) := by
    rcases hU1 with ⟨qU1, hqU1⟩
    rcases hV1 with ⟨qV1, hqV1⟩
    rcases hU2 with ⟨qU2, hqU2⟩
    rcases hV2 with ⟨qV2, hqV2⟩
    refine ⟨h * (qU1 - qU2) - (qV1 - qV2), ?_⟩
    linear_combination h * (hqU1 - hqU2) - (hqV1 - hqV2)
  refine ⟨hdvd, ?_⟩
  intro hr_prime hforged
  have hrc : r ∣ (c1 - c2) := (hr_prime.dvd_or_dvd hdvd).resolve_right hforged
  exact (Int.modEq_iff_dvd.mpr (by simpa [dvd_neg] using hrc)).symm

/-- Exact existence and uniqueness of the cheating challenge `c* = (v - u * h) * (x * h - g)⁻¹`
in `ZMod r` (`r` prime) for any forged `Γ' ≠ [x]H` (`g ≠ x * h`), establishing exact
`1 / r` cheating probability under a uniform random challenge. -/
theorem ecvrf_unique_cheating_challenge_zmod (r : ℕ) [Fact (Nat.Prime r)]
    (u v x h g : ZMod r) (hforged : g ≠ x * h) :
    ∃! c : ZMod r, ∃ s : ZMod r, s - c * x = u ∧ s * h - c * g = v := by
  have hdiff : x * h - g ≠ 0 := sub_ne_zero.mpr hforged.symm
  let cStar : ZMod r := (v - u * h) * (x * h - g)⁻¹
  refine ⟨cStar, ?_, ?_⟩
  · refine ⟨u + cStar * x, by ring, ?_⟩
    have hmul : cStar * (x * h - g) = v - u * h := by
      dsimp only [cStar]
      rw [mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
    linear_combination hmul
  · rintro c ⟨s, hU, hV⟩
    have hs : s = u + c * x := eq_add_of_sub_eq hU
    have hlin : c * (x * h - g) = v - u * h := by
      rw [hs] at hV
      linear_combination hV
    have hmul : c * (x * h - g) * (x * h - g)⁻¹ = (v - u * h) * (x * h - g)⁻¹ :=
      congrArg (· * (x * h - g)⁻¹) hlin
    simpa [mul_assoc, mul_inv_cancel₀ hdiff, cStar] using hmul

/-- Honest-prover contrast: when `Γ = [x]H` (`g = x * h`) and `V = [u]H` (`v = u * h`),
every challenge `c : ZMod r` admits a valid response `s = u + c * x`. -/
theorem ecvrf_honest_every_challenge (r : ℕ) (u x h c : ZMod r) :
    let g : ZMod r := x * h
    let v : ZMod r := u * h
    let s : ZMod r := u + c * x
    s - c * x = u ∧ s * h - c * g = v := by
  dsimp only
  constructor <;> ring

/-- Prime-order `AddCommGroup` lift of `H2`: if `B` has prime order `r`
(`∀ m : ℤ, m • B = 0 ↔ r ∣ m`) and two transcripts `(c1, s1)`, `(c2, s2)` match the same
commitments `(u • B, v • B)` for `Γ' = g • B` with `Γ' ≠ x • (h • B)`, then
`c1 ≡ c2 [ZMOD r]`. -/
theorem ecvrf_group_uniqueness_prime_order {E : Type*} [AddCommGroup E]
    (B : E) (r u v x h g c1 s1 c2 s2 : ℤ)
    (hr_prime : Prime r)
    (hord : ∀ m : ℤ, m • B = 0 ↔ r ∣ m)
    (hforged : g • B ≠ x • (h • B))
    (hU1 : s1 • B - c1 • (x • B) = u • B)
    (hV1 : s1 • (h • B) - c1 • (g • B) = v • B)
    (hU2 : s2 • B - c2 • (x • B) = u • B)
    (hV2 : s2 • (h • B) - c2 • (g • B) = v • B) :
    c1 ≡ c2 [ZMOD r] := by
  have to_dvd : ∀ m : ℤ, m • B = 0 → r ∣ m := fun m hm => (hord m).mp hm
  have hU1' : r ∣ (s1 - c1 * x - u) := to_dvd _ (by
    have h0 : (s1 • B - c1 • (x • B)) - u • B = 0 := sub_eq_zero.mpr hU1
    calc (s1 - c1 * x - u) • B = (s1 • B - c1 • (x • B)) - u • B := by module
      _ = 0 := h0)
  have hV1' : r ∣ (s1 * h - c1 * g - v) := to_dvd _ (by
    have h0 : (s1 • (h • B) - c1 • (g • B)) - v • B = 0 := sub_eq_zero.mpr hV1
    calc (s1 * h - c1 * g - v) • B = (s1 • (h • B) - c1 • (g • B)) - v • B := by module
      _ = 0 := h0)
  have hU2' : r ∣ (s2 - c2 * x - u) := to_dvd _ (by
    have h0 : (s2 • B - c2 • (x • B)) - u • B = 0 := sub_eq_zero.mpr hU2
    calc (s2 - c2 * x - u) • B = (s2 • B - c2 • (x • B)) - u • B := by module
      _ = 0 := h0)
  have hV2' : r ∣ (s2 * h - c2 * g - v) := to_dvd _ (by
    have h0 : (s2 • (h • B) - c2 • (g • B)) - v • B = 0 := sub_eq_zero.mpr hV2
    calc (s2 * h - c2 * g - v) • B = (s2 • (h • B) - c2 • (g • B)) - v • B := by module
      _ = 0 := h0)
  have hnot_dvd : ¬ (r ∣ (g - x * h)) := by
    intro hd
    have hzero : (g - x * h) • B = 0 := (hord _).mpr hd
    have heq : g • B = x • (h • B) := by
      apply sub_eq_zero.mp
      calc g • B - x • (h • B) = (g - x * h) • B := by module
        _ = 0 := hzero
    exact hforged heq
  exact (H2 r u v x h g c1 s1 c2 s2 hU1' hV1' hU2' hV2').2 hr_prime hnot_dvd

end ECDLP.R352
