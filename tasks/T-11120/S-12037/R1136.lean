import Mathlib.Tactic

namespace ECDLP
namespace R1136

/-!
# R1136 Step 2: Hybrid shift-interpolation conservation (`ECDLP.R1136.H2`)

Context/input class: general prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` with `p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`, and prime-order subgroup `<P>` of order `r`.

Partial-domain polynomial interpolator covers `s` points with degree-support
work bound `c_deg * W_interp >= s` (`c_deg >= 1`).  A hybrid shift-interpolation
solver covers `<P>` via `K` random shifts with `K * s >= r`, per-shift cost
`C_shift >= 1`, and total work `W_tot >= W_interp + K * C_shift`.

The integer AM-GM inequality `4 * A * B <= (A + B)^2` with
`A = W_interp` and `B = K * C_shift` balances interpolation work against
shift-search work.  Since `(c_deg * W_interp) * (K * C_shift) >= s * K * C_shift
>= r * C_shift >= r`, `H2` proves
`c_deg * W_tot^2 >= 4 * C_shift * r >= 4 * r`.
Thus at balanced work `W_interp = K * C_shift`, total work is at least
`2 * sqrt(C_shift * r / c_deg) = Omega(sqrt(r))`; balancing cannot beat
`Theta(sqrt(r))`.

Evidence status: proved algebraic conservation implication conditional on the
degree-support, coverage, cost, and total-work hypotheses above.
-/

/-- Integer AM-GM: `4 * a * b <= (a + b)^2` for naturals. -/
lemma four_mul_le_sq_add (a b : Nat) : 4 * a * b <= (a + b) ^ 2 := by
  rcases le_total a b with h | h
  · obtain ⟨d, hb⟩ := Nat.exists_eq_add_of_le h
    rw [hb]
    have hid : (a + (a + d)) ^ 2 = 4 * a * (a + d) + d ^ 2 := by ring
    rw [hid]
    exact Nat.le_add_right _ _
  · obtain ⟨d, ha⟩ := Nat.exists_eq_add_of_le h
    rw [ha]
    have hid : ((b + d) + b) ^ 2 = 4 * (b + d) * b + d ^ 2 := by ring
    rw [hid]
    exact Nat.le_add_right _ _

/-- `ECDLP.R1136.H2`: hybrid shift-interpolation work conservation under
`K * s >= r`, `c_deg * W_interp >= s`, and `W_tot >= W_interp + K * C_shift`. -/
theorem H2 (r s K c_deg W_interp C_shift W_tot : Nat)
    (h_cdeg : 1 <= c_deg)
    (h_deg : c_deg * W_interp >= s)
    (h_cover : K * s >= r)
    (h_C : 1 <= C_shift)
    (h_tot : W_tot >= W_interp + K * C_shift) :
    c_deg * W_tot ^ 2 >= 4 * C_shift * r ∧
      c_deg * W_tot ^ 2 >= 4 * r := by
  have _ := h_cdeg
  let A := W_interp
  let B := K * C_shift
  have hAM : 4 * A * B <= (A + B) ^ 2 :=
    four_mul_le_sq_add A B
  have hAM_c : c_deg * (4 * A * B) <= c_deg * (A + B) ^ 2 :=
    Nat.mul_le_mul_left c_deg hAM
  have hsq : (A + B) ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left h_tot 2
  have hsq_c : c_deg * (A + B) ^ 2 <= c_deg * W_tot ^ 2 :=
    Nat.mul_le_mul_left c_deg hsq
  -- Lower bound on the cross product: c_deg * W_interp * (K * C_shift).
  have h1 : c_deg * W_interp * K >= s * K :=
    Nat.mul_le_mul_right K h_deg
  have h2 : s * K >= r := by
    rw [mul_comm s K]
    exact h_cover
  have hprod : c_deg * W_interp * K * C_shift >= r * C_shift :=
    Nat.mul_le_mul_right C_shift (le_trans h2 h1)
  have hprod' : c_deg * (4 * A * B) = 4 * (c_deg * W_interp * K * C_shift) := by
    dsimp [A, B]
    ring
  have hfirst_base : 4 * C_shift * r <= c_deg * (4 * A * B) := by
    rw [hprod']
    have hmul := Nat.mul_le_mul_left 4 hprod
    have hcomm : 4 * (c_deg * W_interp * K * C_shift) >= 4 * (r * C_shift) := hmul
    rw [mul_comm r C_shift] at hcomm
    rw [mul_comm 4 (C_shift * r)] at hcomm
    -- goal shape 4 * C_shift * r <= 4 * (c_deg * ...)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcomm
  have hfirst : c_deg * W_tot ^ 2 >= 4 * C_shift * r :=
    le_trans hfirst_base (le_trans hAM_c hsq_c)
  have hC_le : C_shift * r >= r := by
    have := Nat.mul_le_mul_right r h_C
    simpa using this
  have h4C : 4 * C_shift * r >= 4 * r := by
    have := Nat.mul_le_mul_left 4 hC_le
    simpa [Nat.mul_assoc] using this
  have hsecond : c_deg * W_tot ^ 2 >= 4 * r := le_trans h4C hfirst
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1136.H2`. -/
theorem main (r s K c_deg W_interp C_shift W_tot : Nat)
    (h_cdeg : 1 <= c_deg)
    (h_deg : c_deg * W_interp >= s)
    (h_cover : K * s >= r)
    (h_C : 1 <= C_shift)
    (h_tot : W_tot >= W_interp + K * C_shift) :
    c_deg * W_tot ^ 2 >= 4 * C_shift * r ∧
      c_deg * W_tot ^ 2 >= 4 * r :=
  H2 r s K c_deg W_interp C_shift W_tot
    h_cdeg h_deg h_cover h_C h_tot

end R1136
end ECDLP
