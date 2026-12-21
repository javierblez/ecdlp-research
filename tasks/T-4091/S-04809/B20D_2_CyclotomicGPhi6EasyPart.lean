import Mathlib.Algebra.Group.Hom.Defs

namespace B20D_2

/-- Cyclotomic subgroup predicate `G_{Φ_6}`: `v * π₂(π₂(v)) = π₂(v)` (i.e. `v^(p^4 - p^2 + 1) = 1`). -/
def InGPhi6 {M : Type*} [CommMonoid M] (π₂ : M →* M) (v : M) : Prop :=
  v * π₂ (π₂ v) = π₂ v

private lemma m4 {M : Type*} [CommMonoid M] (a b c d : M) :
    a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc, ← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc]

/-- Final Exponentiation Easy-Part Theorem in ANY `CommMonoid M` with `p^2`-Frobenius `π₂ : M →* M`:
    if `u` is unitary (`u * π₂(π₂(π₂ u)) = 1`, e.g. `u = f^(p^6 - 1)`), then `v = u * π₂ u`
    (`= f^((p^6 - 1)*(p^2 + 1))`) satisfies BOTH:
    1. `v * π₂(π₂(π₂ v)) = 1` (stays unitary, so `v⁻¹ = conj(v)`!), AND
    2. `v * π₂(π₂ v) = π₂ v` (lands EXACTLY in `G_{Φ_6(p^2)}` where Granger-Scott / Karabina squaring applies!). -/
theorem easy_part_lands_in_GPhi6 {M : Type*} [CommMonoid M] (π₂ : M →* M) (u : M)
    (hunit : u * π₂ (π₂ (π₂ u)) = 1) :
    let v := u * π₂ u
    (v * π₂ (π₂ (π₂ v)) = 1) ∧ InGPhi6 π₂ v := by
  dsimp only
  have hunit2 : π₂ u * π₂ (π₂ (π₂ (π₂ u))) = 1 := by
    calc π₂ u * π₂ (π₂ (π₂ (π₂ u)))
        = π₂ (u * π₂ (π₂ (π₂ u))) := (map_mul π₂ _ _).symm
      _ = π₂ 1 := by rw [hunit]
      _ = 1 := map_one π₂
  constructor
  · rw [map_mul, map_mul, map_mul]
    calc u * π₂ u * (π₂ (π₂ (π₂ u)) * π₂ (π₂ (π₂ (π₂ u))))
        = (u * π₂ (π₂ (π₂ u))) * (π₂ u * π₂ (π₂ (π₂ (π₂ u)))) := m4 _ _ _ _
      _ = 1 * 1 := by rw [hunit, hunit2]
      _ = 1 := one_mul 1
  · unfold InGPhi6
    rw [map_mul, map_mul]
    calc u * π₂ u * (π₂ (π₂ u) * π₂ (π₂ (π₂ u)))
        = u * π₂ u * (π₂ (π₂ (π₂ u)) * π₂ (π₂ u)) := by rw [mul_comm (π₂ (π₂ u)) (π₂ (π₂ (π₂ u)))]
      _ = (u * π₂ (π₂ (π₂ u))) * (π₂ u * π₂ (π₂ u)) := m4 _ _ _ _
      _ = 1 * (π₂ u * π₂ (π₂ u)) := by rw [hunit]
      _ = π₂ u * π₂ (π₂ u) := one_mul _

/-- Submonoid and Frobenius closure of `G_{Φ_6}` over ANY `CommMonoid M`:
    `1 ∈ G_{Φ_6}`, closed under `*`, powers `v^n`, and Frobenius `π₂`. -/
theorem gPhi6_closure_laws {M : Type*} [CommMonoid M] (π₂ : M →* M) :
    InGPhi6 π₂ 1 ∧
    (∀ v1 v2, InGPhi6 π₂ v1 → InGPhi6 π₂ v2 → InGPhi6 π₂ (v1 * v2)) ∧
    (∀ v, InGPhi6 π₂ v → InGPhi6 π₂ (π₂ v)) ∧
    (∀ (v : M) (n : ℕ), InGPhi6 π₂ v → InGPhi6 π₂ (v ^ n)) := by
  have h1 : InGPhi6 π₂ 1 := by unfold InGPhi6; simp
  have hmul : ∀ v1 v2, InGPhi6 π₂ v1 → InGPhi6 π₂ v2 → InGPhi6 π₂ (v1 * v2) := by
    intro v1 v2 hv1 hv2
    unfold InGPhi6 at hv1 hv2 ⊢
    rw [map_mul, map_mul]
    calc v1 * v2 * (π₂ (π₂ v1) * π₂ (π₂ v2))
        = (v1 * π₂ (π₂ v1)) * (v2 * π₂ (π₂ v2)) := m4 _ _ _ _
      _ = π₂ v1 * π₂ v2 := by rw [hv1, hv2]
  have hfrob : ∀ v, InGPhi6 π₂ v → InGPhi6 π₂ (π₂ v) := by
    intro v hv
    unfold InGPhi6 at hv ⊢
    calc π₂ v * π₂ (π₂ (π₂ v)) = π₂ (v * π₂ (π₂ v)) := (map_mul π₂ _ _).symm
      _ = π₂ (π₂ v) := by rw [hv]
  refine ⟨h1, hmul, hfrob, ?_⟩
  intro v n hv
  induction n with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ]; exact hmul (v ^ k) v ih hv

end B20D_2
