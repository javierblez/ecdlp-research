import Mathlib.Tactic

namespace ECDLP
namespace R1134

/-! # R1134 Step 2: HNP lattice dimension and BKZ work conservation (`ECDLP.R1134.H2`)

General prime-field setting (exact model assumptions, evidence status:
proved algebraic/dimension/work-conservation implication; LLL/BKZ
root-Hermite-factor performance is a heuristic outside these inequalities):
* $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$, $4a^3+27b^2\not\equiv0\pmod p$)
  with prime-order subgroup and $B_r$-bit scalar $n=\log_P(Q)$.
* Hidden Number Problem (Boneh--Venkatesan / Nguyen--Shparlinski) with
  `s` leaked-MSB samples of `b_leak` bits each (`s * b_leak >= B_r`):
  the lattice dimension satisfies `d >= s + 1`.
* Sample cost `C_samp >= 1`, SVP/BKZ oracle cost `C_SVP >= 1`,
  lattice work `W_BKZ >= d * C_SVP`, and total work
  `W_HNP >= s * C_samp + W_BKZ`.

`H2` proves `b_leak * d >= B_r + b_leak` and
`b_leak * W_HNP >= B_r * (C_samp + C_SVP) + b_leak * C_SVP` without division.
Such HNP lattice recovery requires external MSB/biased-nonce leakage not
available in standard general ECDLP.
-/

/-- `ECDLP.R1134.H2`: HNP lattice dimension and BKZ work conservation. -/
theorem H2 (B_r b_leak s d C_samp C_SVP W_BKZ W_HNP : Nat)
    (h_leak : s * b_leak >= B_r)
    (h_dim : d >= s + 1)
    (_hCs : C_samp >= 1)
    (_hCv : C_SVP >= 1)
    (h_bkz : W_BKZ >= d * C_SVP)
    (h_tot : W_HNP >= s * C_samp + W_BKZ) :
    b_leak * d >= B_r + b_leak ∧
      b_leak * W_HNP >=
        B_r * (C_samp + C_SVP) + b_leak * C_SVP := by
  -- Dimension times leak width covers the full scalar bit length plus one width.
  have hdim : b_leak * (s + 1) <= b_leak * d :=
    Nat.mul_le_mul_left b_leak h_dim
  have hdim_eq : b_leak * (s + 1) = s * b_leak + b_leak := by ring
  have hfirst : b_leak * d >= B_r + b_leak := by
    rw [hdim_eq] at hdim
    exact le_trans (Nat.add_le_add_right h_leak b_leak) hdim
  -- Combine sample, lattice dimension, and BKZ work without division.
  have hW_lb : s * C_samp + d * C_SVP <= W_HNP := by
    have hstep : s * C_samp + d * C_SVP <= s * C_samp + W_BKZ :=
      Nat.add_le_add_left h_bkz (s * C_samp)
    exact le_trans hstep h_tot
  have h1 : B_r * C_samp <= s * b_leak * C_samp :=
    Nat.mul_le_mul_right C_samp h_leak
  have h1' : s * b_leak * C_samp = b_leak * (s * C_samp) := by ring
  have h2 : (B_r + b_leak) * C_SVP <= b_leak * d * C_SVP :=
    Nat.mul_le_mul_right C_SVP hfirst
  have h2' : b_leak * d * C_SVP = b_leak * (d * C_SVP) := by ring
  have hsum : B_r * (C_samp + C_SVP) + b_leak * C_SVP <=
      b_leak * (s * C_samp + d * C_SVP) := by
    have hcombine : B_r * (C_samp + C_SVP) + b_leak * C_SVP =
        B_r * C_samp + (B_r + b_leak) * C_SVP := by ring
    rw [hcombine]
    have hleft : B_r * C_samp <= b_leak * (s * C_samp) := by
      rw [← h1']; exact h1
    have hright : (B_r + b_leak) * C_SVP <= b_leak * (d * C_SVP) := by
      rw [← h2']; exact h2
    have hadd := Nat.add_le_add hleft hright
    have hdist : b_leak * (s * C_samp) + b_leak * (d * C_SVP) =
        b_leak * (s * C_samp + d * C_SVP) := by ring
    rwa [hdist] at hadd
  have hmul : b_leak * (s * C_samp + d * C_SVP) <= b_leak * W_HNP :=
    Nat.mul_le_mul_left b_leak hW_lb
  exact ⟨hfirst, le_trans hsum hmul⟩

/-- `main` alias for `H2`. -/
theorem main (B_r b_leak s d C_samp C_SVP W_BKZ W_HNP : Nat)
    (h_leak : s * b_leak >= B_r)
    (h_dim : d >= s + 1)
    (hCs : C_samp >= 1)
    (hCv : C_SVP >= 1)
    (h_bkz : W_BKZ >= d * C_SVP)
    (h_tot : W_HNP >= s * C_samp + W_BKZ) :
    b_leak * d >= B_r + b_leak ∧
      b_leak * W_HNP >=
        B_r * (C_samp + C_SVP) + b_leak * C_SVP :=
  H2 B_r b_leak s d C_samp C_SVP W_BKZ W_HNP
    h_leak h_dim hCs hCv h_bkz h_tot

end R1134
end ECDLP
