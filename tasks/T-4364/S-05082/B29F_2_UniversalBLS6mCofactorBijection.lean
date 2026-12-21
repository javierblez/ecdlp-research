import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B29F_2

private lemma pow_taylor_mod_sq (u : ℤ) (m : ℕ) :
    ∃ q : ℤ, u ^ m = 1 + (m : ℤ) * (u - 1) + (u - 1) ^ 2 * q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨u * q + (k : ℤ), ?_⟩
    rw [pow_succ', hq, Nat.cast_succ]; ring

/-- Universal `BLS-(6*m)` (`∀ m : ℕ`) `G_1` Cofactor-Clearing Projection, Trivial Subgroup
    Intersection `E[h] ∩ E[r] = {0}`, and Explicit Bijection on `G_1 = E[r]` over ANY `AddCommGroup G`. -/
theorem universal_bls6m_cofactor_clearing_bijection {G : Type*} [AddCommGroup G]
    (u : ℤ) (m : ℕ) :
    let h := (u - 1) ^ 2
    let r := u ^ (2 * m) - u ^ m + 1
    (∀ P : G, (h * r) • P = 0 → r • (h • P) = 0) ∧
    (∀ P : G, h • P = 0 → r • P = 0 → P = 0) ∧
    (∃ A : ℤ, ∀ P Q : G, r • P = 0 → r • Q = 0 →
      A • (h • P) = P ∧ h • (A • P) = P ∧ (h • P = h • Q → P = Q)) := by
  dsimp only
  set h := (u - 1) ^ 2
  set r := u ^ (2 * m) - u ^ m + 1
  have hbez : ∃ A B : ℤ, A * h + B * r = 1 := by
    rcases pow_taylor_mod_sq u m with ⟨q, hq⟩
    have h2m : u ^ (2 * m) = (u ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    set M : ℤ := (m : ℤ)
    refine ⟨M ^ 2 - (1 - M * (u - 1)) * (M ^ 2 + (1 + 2 * M * (u - 1)) * q + (u - 1) ^ 2 * q ^ 2),
            1 - M * (u - 1), ?_⟩
    dsimp only [h, r]; rw [h2m, hq]; ring
  rcases hbez with ⟨A, B, hAB⟩
  refine ⟨?_, ?_, ⟨A, ?_⟩⟩
  · intro P hhr
    rw [← mul_zsmul, mul_comm r h, hhr]
  · intro P hh hr
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (A * h + B * r) • P := by rw [hAB]
      _ = A • (h • P) + B • (r • P) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = A • 0 + B • 0 := by rw [hh, hr]
      _ = 0 := by rw [zsmul_zero, zsmul_zero, add_zero]
  · intro P Q hrP hrQ
    have hinvL : A • (h • P) = P := by
      calc A • (h • P) = (A * h) • P + (B * r) • P := by rw [mul_zsmul, mul_zsmul, hrP, zsmul_zero, add_zero]
        _ = (A * h + B * r) • P := (add_zsmul _ _ _).symm
        _ = (1 : ℤ) • P := by rw [hAB]
        _ = P := one_zsmul P
    have hinvR : h • (A • P) = P := by
      rw [← mul_zsmul, mul_comm h A, mul_zsmul]; exact hinvL
    have hinj : h • P = h • Q → P = Q := by
      intro heq
      have hinvQ : A • (h • Q) = Q := by
        calc A • (h • Q) = (A * h) • Q + (B * r) • Q := by rw [mul_zsmul, mul_zsmul, hrQ, zsmul_zero, add_zero]
          _ = (A * h + B * r) • Q := (add_zsmul _ _ _).symm
          _ = (1 : ℤ) • Q := by rw [hAB]
          _ = Q := one_zsmul Q
      calc P = A • (h • P) := hinvL.symm
        _ = A • (h • Q) := by rw [heq]
        _ = Q := hinvQ
    exact ⟨hinvL, hinvR, hinj⟩

end B29F_2
