import Mathlib.Tactic.Ring

namespace B34D_2

/-- Vercauteren (IEEE Trans. Inf. Theory 2010) Universal `KSS18` (`k = 18, j = 0`) Optimal-Ate
    Loop Congruence (`u + 3*p - p^4 ≡ 0 mod r`), Cubic Frobenius Residue (`p^3 ≡ -(u^3 + 18) mod r`)
    & `Φ_18(p)` Cyclotomic Divisibility Theorem over `ℤ`. -/
theorem universal_kss18_vercauteren_optimal_ate (u r p : ℤ)
    (hr : 343 * r = u ^ 6 + 37 * u ^ 3 + 343)
    (hp : 21 * p = u ^ 8 + 5 * u ^ 7 + 7 * u ^ 6 + 37 * u ^ 5 + 188 * u ^ 4 +
        259 * u ^ 3 + 343 * u ^ 2 + 1763 * u + 2401) :
    let R := u ^ 6 + 37 * u ^ 3 + 343
    (21 * p - 3 * (u ^ 4 + 16 * u) = (u ^ 2 + 5 * u + 7) * R) ∧
    ((u ^ 4 + 16 * u) ^ 3 + 343 * (u ^ 3 + 18) = (u ^ 6 + 11 * u ^ 3 + 18) * R) ∧
    ((u ^ 3 + 18) ^ 2 + (u ^ 3 + 18) + 1 = R) ∧
    (R ∣ 21 ^ 3 * (p ^ 3 + (u ^ 3 + 18)) ∧ r ∣ 27 * (p ^ 3 + (u ^ 3 + 18))) ∧
    (R ∣ 21 ^ 4 * (u + 3 * p - p ^ 4) ∧ r ∣ 567 * (u + 3 * p - p ^ 4)) ∧
    (R ∣ 21 ^ 6 * (p ^ 6 - p ^ 3 + 1)) := by
  intro R
  set q1 := u ^ 2 + 5 * u + 7
  have h1 : 21 * p - 3 * (u ^ 4 + 16 * u) = q1 * R := by
    rw [hp]; dsimp only [q1, R]; ring
  have hp21 : 21 * p = 3 * (u ^ 4 + 16 * u) + q1 * R := by
    calc 21 * p = 3 * (u ^ 4 + 16 * u) + (21 * p - 3 * (u ^ 4 + 16 * u)) := by ring
      _ = 3 * (u ^ 4 + 16 * u) + q1 * R := by rw [h1]
  have hcube : (u ^ 4 + 16 * u) ^ 3 + 343 * (u ^ 3 + 18) = (u ^ 6 + 11 * u ^ 3 + 18) * R := by
    dsimp only [R]; ring
  have hphi : (u ^ 3 + 18) ^ 2 + (u ^ 3 + 18) + 1 = R := by
    dsimp only [R]; ring
  set q3 := 27 * (u ^ 6 + 11 * u ^ 3 + 18) + 27 * (u ^ 4 + 16 * u) ^ 2 * q1 +
      9 * (u ^ 4 + 16 * u) * q1 ^ 2 * R + q1 ^ 3 * R ^ 2
  have h21p3 : 21 ^ 3 * (p ^ 3 + (u ^ 3 + 18)) = R * q3 := by
    calc 21 ^ 3 * (p ^ 3 + (u ^ 3 + 18))
        = (21 * p) ^ 3 + 27 * (343 * (u ^ 3 + 18)) := by ring
      _ = (3 * (u ^ 4 + 16 * u) + q1 * R) ^ 3 + 27 * (343 * (u ^ 3 + 18)) := by rw [hp21]
      _ = 27 * ((u ^ 4 + 16 * u) ^ 3 + 343 * (u ^ 3 + 18)) +
            R * (27 * (u ^ 4 + 16 * u) ^ 2 * q1 + 9 * (u ^ 4 + 16 * u) * q1 ^ 2 * R + q1 ^ 3 * R ^ 2) := by ring
      _ = 27 * ((u ^ 6 + 11 * u ^ 3 + 18) * R) +
            R * (27 * (u ^ 4 + 16 * u) ^ 2 * q1 + 9 * (u ^ 4 + 16 * u) * q1 ^ 2 * R + q1 ^ 3 * R ^ 2) := by rw [hcube]
      _ = R * q3 := by dsimp only [q3]; ring
  have hp3_eq : (21 * p) ^ 3 = -(21 ^ 3 * (u ^ 3 + 18)) + R * q3 := by
    calc (21 * p) ^ 3 = 21 ^ 3 * (p ^ 3 + (u ^ 3 + 18)) - 21 ^ 3 * (u ^ 3 + 18) := by ring
      _ = R * q3 - 21 ^ 3 * (u ^ 3 + 18) := by rw [h21p3]
      _ = -(21 ^ 3 * (u ^ 3 + 18)) + R * q3 := by ring
  have hr_cancel : ∀ X : ℤ, R ∣ 343 * X → r ∣ X := by
    rintro X ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h343 : 343 * X = 343 * (r * k) := by
      calc 343 * X = R * k := hk
        _ = (343 * r) * k := by dsimp only [R]; rw [← hr]
        _ = 343 * (r * k) := by ring
    exact Int.eq_of_mul_eq_mul_left (by decide : (343 : ℤ) ≠ 0) h343
  have hdvd3 : R ∣ 21 ^ 3 * (p ^ 3 + (u ^ 3 + 18)) := ⟨q3, h21p3⟩
  have hdvd4 : R ∣ 21 ^ 4 * (u + 3 * p - p ^ 4) := by
    refine ⟨21 ^ 3 * 3 * u + 3 * 21 ^ 3 * q1 + 21 ^ 3 * (u ^ 3 + 18) * q1 - (21 * p) * q3, ?_⟩
    have hlin : 21 * u + 9 * (u ^ 4 + 16 * u) + 3 * (u ^ 3 + 18) * (u ^ 4 + 16 * u) = 3 * u * R := by
      dsimp only [R]; ring
    have hterm1 : 3 * 21 ^ 3 * (21 * p) = 3 * 21 ^ 3 * (3 * (u ^ 4 + 16 * u) + q1 * R) := by
      rw [hp21]
    have hterm2 : 21 ^ 3 * (u ^ 3 + 18) * (21 * p) =
        21 ^ 3 * (u ^ 3 + 18) * (3 * (u ^ 4 + 16 * u) + q1 * R) := by
      rw [hp21]
    calc 21 ^ 4 * (u + 3 * p - p ^ 4)
        = 21 ^ 4 * u + 3 * 21 ^ 3 * (21 * p) - (21 * p) * (21 * p) ^ 3 := by ring
      _ = 21 ^ 4 * u + 3 * 21 ^ 3 * (3 * (u ^ 4 + 16 * u) + q1 * R) -
            (21 * p) * (-(21 ^ 3 * (u ^ 3 + 18)) + R * q3) := by rw [hterm1, hp3_eq]
      _ = 21 ^ 4 * u + 9 * 21 ^ 3 * (u ^ 4 + 16 * u) + 3 * 21 ^ 3 * q1 * R +
            21 ^ 3 * (u ^ 3 + 18) * (21 * p) - (21 * p) * R * q3 := by ring
      _ = 21 ^ 4 * u + 9 * 21 ^ 3 * (u ^ 4 + 16 * u) + 3 * 21 ^ 3 * q1 * R +
            21 ^ 3 * (u ^ 3 + 18) * (3 * (u ^ 4 + 16 * u) + q1 * R) - (21 * p) * R * q3 := by
              rw [hterm2]
      _ = 21 ^ 3 * (21 * u + 9 * (u ^ 4 + 16 * u) + 3 * (u ^ 3 + 18) * (u ^ 4 + 16 * u)) +
            R * (3 * 21 ^ 3 * q1 + 21 ^ 3 * (u ^ 3 + 18) * q1 - (21 * p) * q3) := by ring
      _ = 21 ^ 3 * (3 * u * R) +
            R * (3 * 21 ^ 3 * q1 + 21 ^ 3 * (u ^ 3 + 18) * q1 - (21 * p) * q3) := by rw [hlin]
      _ = R * (21 ^ 3 * 3 * u + 3 * 21 ^ 3 * q1 + 21 ^ 3 * (u ^ 3 + 18) * q1 - (21 * p) * q3) := by ring
  have hdvd6 : R ∣ 21 ^ 6 * (p ^ 6 - p ^ 3 + 1) := by
    refine ⟨21 ^ 6 + q3 ^ 2 * R - 2 * 21 ^ 3 * (u ^ 3 + 18) * q3 - 21 ^ 3 * q3, ?_⟩
    calc 21 ^ 6 * (p ^ 6 - p ^ 3 + 1)
        = ((21 * p) ^ 3) ^ 2 - 21 ^ 3 * (21 * p) ^ 3 + 21 ^ 6 := by ring
      _ = (-(21 ^ 3 * (u ^ 3 + 18)) + R * q3) ^ 2 -
            21 ^ 3 * (-(21 ^ 3 * (u ^ 3 + 18)) + R * q3) + 21 ^ 6 := by rw [hp3_eq]
      _ = 21 ^ 6 * ((u ^ 3 + 18) ^ 2 + (u ^ 3 + 18) + 1) +
            R * (q3 ^ 2 * R - 2 * 21 ^ 3 * (u ^ 3 + 18) * q3 - 21 ^ 3 * q3) := by ring
      _ = 21 ^ 6 * R +
            R * (q3 ^ 2 * R - 2 * 21 ^ 3 * (u ^ 3 + 18) * q3 - 21 ^ 3 * q3) := by rw [hphi]
      _ = R * (21 ^ 6 + q3 ^ 2 * R - 2 * 21 ^ 3 * (u ^ 3 + 18) * q3 - 21 ^ 3 * q3) := by ring
  refine ⟨h1, hcube, hphi, ⟨hdvd3, hr_cancel _ (by convert hdvd3 using 1; ring)⟩,
          ⟨hdvd4, hr_cancel _ (by convert hdvd4 using 1; ring)⟩, hdvd6⟩

end B34D_2
