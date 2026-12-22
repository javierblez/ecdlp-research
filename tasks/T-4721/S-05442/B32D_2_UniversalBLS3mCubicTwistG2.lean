import Mathlib.Tactic.Ring

namespace B32D_2

def frobLift (t y3 : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2, 0)
  | n + 1 =>
    let (T, Y) := frobLift t y3 n
    (3 * t * T - 3 * y3 * Y, y3 * T + 3 * t * Y)

/-- Unified Universal `BLS-(3*m)` (`∀ m : ℕ` — `BLS3, BLS9, BLS15, BLS21, BLS27, ...`) `F_{p^m}`
    Cubic-Twist `G_2` Subgroup Order Theorem over `ℤ`. -/
theorem universal_bls3m_cubic_twist_g2_order (m : ℕ) (u : ℤ) :
    let R := u ^ (2 * m) + u ^ m + 1
    let s0 := 2 * u ^ m + 1
    let t := u + 1
    let y3 := (u - 1) * s0
    let p12 := 3 * t ^ 2 + y3 ^ 2
    (∀ n : ℕ, (frobLift t y3 n).1 ^ 2 + 3 * (frobLift t y3 n).2 ^ 2 = 4 * (3 * p12) ^ n) ∧
    (∀ n : ℕ, R ∣ (frobLift t y3 n).1 + s0 * (frobLift t y3 n).2 - 2 * 6 ^ n) ∧
    (∀ n : ℕ, R ∣ (frobLift t y3 n).1 - s0 * (frobLift t y3 n).2 - 2 * (6 * u) ^ n) ∧
    (R ∣ 2 * p12 ^ m + 2 * 12 ^ m + 2 ^ m * ((frobLift t y3 m).1 + 3 * (frobLift t y3 m).2)) := by
  intro R s0 t y3 p12
  have hs0 : s0 ^ 2 + 3 = 4 * R := by
    have h2m : u ^ (2 * m) = u ^ m * u ^ m := by rw [two_mul, pow_add]
    dsimp only [s0, R]; rw [h2m]; ring
  have h1 : 3 * t + s0 * y3 = 6 + 4 * (u - 1) * R := by
    have : 3 * t + s0 * y3 = 3 * (u + 1) + (u - 1) * (s0 ^ 2 + 3) - 3 * (u - 1) := by
      dsimp only [t, y3]; ring
    rw [this, hs0]; ring
  have h2 : 3 * t - s0 * y3 = 6 * u - 4 * (u - 1) * R := by
    have : 3 * t - s0 * y3 = 3 * (u + 1) - (u - 1) * (s0 ^ 2 + 3) + 3 * (u - 1) := by
      dsimp only [t, y3]; ring
    rw [this, hs0]; ring
  have hp12 : p12 - 12 * u = 4 * (u - 1) ^ 2 * R := by
    have : p12 - 12 * u = 3 * (u + 1) ^ 2 + (u - 1) ^ 2 * (s0 ^ 2 + 3) - 3 * (u - 1) ^ 2 - 12 * u := by
      dsimp only [p12, t, y3]; ring
    rw [this, hs0]; ring
  have hnorm : ∀ n : ℕ, (frobLift t y3 n).1 ^ 2 + 3 * (frobLift t y3 n).2 ^ 2 = 4 * (3 * p12) ^ n := by
    intro n
    induction n with
    | zero => unfold frobLift; ring
    | succ k ih =>
      unfold frobLift; dsimp only
      calc (3 * t * (frobLift t y3 k).1 - 3 * y3 * (frobLift t y3 k).2) ^ 2 +
            3 * (y3 * (frobLift t y3 k).1 + 3 * t * (frobLift t y3 k).2) ^ 2
          = 3 * (3 * t ^ 2 + y3 ^ 2) *
              ((frobLift t y3 k).1 ^ 2 + 3 * (frobLift t y3 k).2 ^ 2) := by ring
        _ = 3 * p12 * (4 * (3 * p12) ^ k) := by rw [ih]
        _ = 4 * (3 * p12) ^ (k + 1) := by rw [pow_succ]; ring
  have hplus : ∀ n : ℕ, R ∣ (frobLift t y3 n).1 + s0 * (frobLift t y3 n).2 - 2 * 6 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨0, by unfold frobLift; ring⟩
    | succ k ih =>
      rcases ih with ⟨qk, hqk⟩
      set Tk := (frobLift t y3 k).1
      set Yk := (frobLift t y3 k).2
      refine ⟨6 * qk + 4 * (u - 1) * (Tk + s0 * Yk) - 4 * y3 * Yk, ?_⟩
      unfold frobLift; dsimp only
      have hstep : (3 * t * Tk - 3 * y3 * Yk) + s0 * (y3 * Tk + 3 * t * Yk) - 2 * 6 ^ (k + 1) =
          (Tk + s0 * Yk) * (3 * t + s0 * y3) - (s0 ^ 2 + 3) * (y3 * Yk) - 2 * 6 ^ (k + 1) := by ring
      rw [hstep, h1, hs0]
      have hT : Tk + s0 * Yk = 2 * 6 ^ k + R * qk := by
        calc Tk + s0 * Yk = (Tk + s0 * Yk - 2 * 6 ^ k) + 2 * 6 ^ k := by ring
          _ = R * qk + 2 * 6 ^ k := by rw [hqk]
          _ = 2 * 6 ^ k + R * qk := by ring
      calc (Tk + s0 * Yk) * (6 + 4 * (u - 1) * R) - 4 * R * (y3 * Yk) - 2 * 6 ^ (k + 1)
          = 6 * (Tk + s0 * Yk - 2 * 6 ^ k) + R * (4 * (u - 1) * (Tk + s0 * Yk) - 4 * y3 * Yk) := by
              rw [pow_succ]; ring
        _ = 6 * (R * qk) + R * (4 * (u - 1) * (Tk + s0 * Yk) - 4 * y3 * Yk) := by rw [hqk]
        _ = R * (6 * qk + 4 * (u - 1) * (Tk + s0 * Yk) - 4 * y3 * Yk) := by ring
  have hminus : ∀ n : ℕ, R ∣ (frobLift t y3 n).1 - s0 * (frobLift t y3 n).2 - 2 * (6 * u) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨0, by unfold frobLift; ring⟩
    | succ k ih =>
      rcases ih with ⟨qk, hqk⟩
      set Tk := (frobLift t y3 k).1
      set Yk := (frobLift t y3 k).2
      refine ⟨6 * u * qk - 4 * (u - 1) * (Tk - s0 * Yk) - 4 * y3 * Yk, ?_⟩
      unfold frobLift; dsimp only
      have hstep : (3 * t * Tk - 3 * y3 * Yk) - s0 * (y3 * Tk + 3 * t * Yk) - 2 * (6 * u) ^ (k + 1) =
          (Tk - s0 * Yk) * (3 * t - s0 * y3) - (s0 ^ 2 + 3) * (y3 * Yk) - 2 * (6 * u) ^ (k + 1) := by ring
      rw [hstep, h2, hs0]
      calc (Tk - s0 * Yk) * (6 * u - 4 * (u - 1) * R) - 4 * R * (y3 * Yk) - 2 * (6 * u) ^ (k + 1)
          = 6 * u * (Tk - s0 * Yk - 2 * (6 * u) ^ k) +
              R * (-4 * (u - 1) * (Tk - s0 * Yk) - 4 * y3 * Yk) := by rw [pow_succ]; ring
        _ = 6 * u * (R * qk) + R * (-4 * (u - 1) * (Tk - s0 * Yk) - 4 * y3 * Yk) := by rw [hqk]
        _ = R * (6 * u * qk - 4 * (u - 1) * (Tk - s0 * Yk) - 4 * y3 * Yk) := by ring
  refine ⟨hnorm, hplus, hminus, ?_⟩
  have hp_pow : ∀ n : ℕ, R ∣ p12 ^ n - (12 * u) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨0, by ring⟩
    | succ k ih =>
      rcases ih with ⟨qk, hqk⟩
      refine ⟨p12 * qk + (12 * u) ^ k * (4 * (u - 1) ^ 2), ?_⟩
      calc p12 ^ (k + 1) - (12 * u) ^ (k + 1)
          = p12 * (p12 ^ k - (12 * u) ^ k) + (12 * u) ^ k * (p12 - 12 * u) := by
              rw [pow_succ, pow_succ]; ring
        _ = p12 * (R * qk) + (12 * u) ^ k * (4 * (u - 1) ^ 2 * R) := by rw [hqk, hp12]
        _ = R * (p12 * qk + (12 * u) ^ k * (4 * (u - 1) ^ 2)) := by ring
  rcases hp_pow m with ⟨qp, hqp⟩
  rcases hplus m with ⟨q1, hq1⟩
  rcases hminus m with ⟨q2, hq2⟩
  set Tm := (frobLift t y3 m).1
  set Ym := (frobLift t y3 m).2
  have h6u : (6 * u) ^ m = 6 ^ m * u ^ m := mul_pow 6 u m
  have h12u : (12 * u) ^ m = 12 ^ m * u ^ m := mul_pow 12 u m
  have h12 : (12 : ℤ) ^ m = 2 ^ m * 6 ^ m := by
    have : (12 : ℤ) = 2 * 6 := by ring
    rw [this, mul_pow]
  -- Algebraic combination: (1 - u^m) * (Tm + s0*Ym) + ... Wait directly express 2*(Tm + 3*Ym)!
  -- Notice: (Tm + s0*Ym) + (Tm - s0*Ym) = 2*Tm, AND s0*((Tm + s0*Ym) - (Tm - s0*Ym)) = 2*s0^2*Ym = 8*R*Ym - 6*Ym!
  -- So 2*(Tm + 3*Ym) = 2*Tm + 6*Ym = ((Tm + s0*Ym) + (Tm - s0*Ym)) - s0*((Tm + s0*Ym) - (Tm - s0*Ym)) + 8*R*Ym
  --   = (1 - s0)*(Tm + s0*Ym) + (1 + s0)*(Tm - s0*Ym) + 8*R*Ym
  --   = (-2*u^m)*(Tm + s0*Ym) + (2*u^m + 2)*(Tm - s0*Ym) + 8*R*Ym !
  -- Divide by 2!! Tm + 3*Ym = (-u^m)*(Tm + s0*Ym) + (u^m + 1)*(Tm - s0*Ym) + 4*R*Ym !!
  have hcomb : Tm + 3 * Ym =
      (-u ^ m) * (Tm + s0 * Ym - 2 * 6 ^ m) +
      (u ^ m + 1) * (Tm - s0 * Ym - 2 * (6 * u) ^ m) +
      4 * R * Ym + 2 * 6 ^ m * R - 2 * 6 ^ m * (u ^ m + 1) := by
    have hRdef : R = u ^ (2 * m) + u ^ m + 1 := rfl
    have h2m : u ^ (2 * m) = u ^ m * u ^ m := by rw [two_mul, pow_add]
    rw [h6u]
    calc Tm + 3 * Ym
        = Tm + (4 * R - s0 ^ 2) * Ym := by
            have : (3 : ℤ) = 4 * R - s0 ^ 2 := by rw [← hs0]; ring
            rw [this]
      _ = (-u ^ m) * (Tm + s0 * Ym - 2 * 6 ^ m) +
          (u ^ m + 1) * (Tm - s0 * Ym - 2 * (6 ^ m * u ^ m)) +
          4 * R * Ym + 2 * 6 ^ m * (u ^ m * u ^ m + u ^ m + 1) - 2 * 6 ^ m * (u ^ m + 1) := by
            dsimp only [s0]; ring
      _ = (-u ^ m) * (Tm + s0 * Ym - 2 * 6 ^ m) +
          (u ^ m + 1) * (Tm - s0 * Ym - 2 * (6 ^ m * u ^ m)) +
          4 * R * Ym + 2 * 6 ^ m * R - 2 * 6 ^ m * (u ^ m + 1) := by rw [hRdef, h2m]
  refine ⟨2 * qp + 2 ^ m * ((-u ^ m) * q1 + (u ^ m + 1) * q2 + 4 * Ym + 2 * 6 ^ m), ?_⟩
  calc 2 * p12 ^ m + 2 * 12 ^ m + 2 ^ m * (Tm + 3 * Ym)
      = 2 * (p12 ^ m - (12 * u) ^ m) + 2 * (12 * u) ^ m + 2 * 12 ^ m + 2 ^ m * (Tm + 3 * Ym) := by ring
    _ = 2 * (R * qp) + 2 * (2 ^ m * 6 ^ m * u ^ m) + 2 * (2 ^ m * 6 ^ m) +
        2 ^ m * ((-u ^ m) * (R * q1) + (u ^ m + 1) * (R * q2) + 4 * R * Ym +
          2 * 6 ^ m * R - 2 * 6 ^ m * (u ^ m + 1)) := by
            rw [hqp, h12u, h12, hcomb, hq1, hq2]
    _ = R * (2 * qp + 2 ^ m * ((-u ^ m) * q1 + (u ^ m + 1) * q2 + 4 * Ym + 2 * 6 ^ m)) := by ring

end B32D_2
