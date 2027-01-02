import Mathlib.Tactic

namespace ECDLP
namespace R1032

/-! # R1032 Step 3: $G_6$-quotient shared-table contention conservation (`ECDLP.R1032.H3`)

Family and model parameters (evidence status: conditional algebraic
work-conservation theorem, proved in the Lean 4 kernel):
* $E_b/\mathbb{F}_p : y^2=x^3+b$ ($a=0$, $b\in\mathbb{F}_p^*$) over
  pseudo-Mersenne $p=2^k-c \equiv 1\pmod3$, prime order
  $r=\#E_b(\mathbb{F}_p)>3$, cofactor $h=1$, $\phi(x,y)=(\beta x,y)$ with
  $\beta^2+\beta+1\equiv0\pmod p$, and $G_6=\langle-1,\phi\rangle$.
* $G_6$-quotient collision lower bound `r - 1 <= 6 * c * W_step ^ 2`.
* Co-$Z$ step multiplication cost `M_coz >= 5` (5M+2S) and multiplication
  work `W_mul >= M_coz * W_step`.
* Shared-table contention/synchronization factor `sigma >= 1` with
  `W_sync >= sigma * W_mul`.

`H3` proves
  `(sigma * M_coz) ^ 2 * (r - 1) <= 6 * c * W_sync ^ 2` and
  `r - 1 <= 6 * c * W_sync ^ 2`.
-/

/-- Co-$Z$ field-multiplication conservation (H2 helper). -/
theorem H2 (r c W_step M_coz W_mul : Nat)
    (h_base : r - 1 <= 6 * c * W_step ^ 2)
    (hM : M_coz >= 5)
    (h_mul : W_mul >= M_coz * W_step) :
    M_coz ^ 2 * (r - 1) <= 6 * c * W_mul ^ 2 ∧
      25 * (r - 1) <= 6 * c * W_mul ^ 2 := by
  have h5sq : 5 ^ 2 <= M_coz ^ 2 := Nat.pow_le_pow_left hM 2
  have h25 : 25 <= M_coz ^ 2 := by simpa using h5sq
  have hprod_sq : (M_coz * W_step) ^ 2 <= W_mul ^ 2 :=
    Nat.pow_le_pow_left h_mul 2
  have hstep_mul : 6 * c * (M_coz * W_step) ^ 2 <= 6 * c * W_mul ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hprod_sq
  have hmul : M_coz ^ 2 * (r - 1) <= M_coz ^ 2 * (6 * c * W_step ^ 2) :=
    Nat.mul_le_mul_left (M_coz ^ 2) h_base
  have hterm : M_coz ^ 2 * (6 * c * W_step ^ 2) <= 6 * c * W_mul ^ 2 := by
    have hEq : M_coz ^ 2 * (6 * c * W_step ^ 2) =
        6 * c * (M_coz * W_step) ^ 2 := by ring
    rw [hEq]
    exact hstep_mul
  have hfirst : M_coz ^ 2 * (r - 1) <= 6 * c * W_mul ^ 2 :=
    le_trans hmul hterm
  have h25mul : 25 * (r - 1) <= M_coz ^ 2 * (r - 1) :=
    Nat.mul_le_mul_right (r - 1) h25
  exact ⟨hfirst, le_trans h25mul hfirst⟩

/-- `ECDLP.R1032.H3`: $G_6$-quotient shared-table contention / synchronization
conservation. -/
theorem H3 (r c W_step M_coz W_mul sigma W_sync : Nat)
    (h_base : r - 1 <= 6 * c * W_step ^ 2)
    (hM : M_coz >= 5)
    (h_mul : W_mul >= M_coz * W_step)
    (h_sigma : sigma >= 1)
    (h_sync : W_sync >= sigma * W_mul) :
    (sigma * M_coz) ^ 2 * (r - 1) <= 6 * c * W_sync ^ 2 ∧
      r - 1 <= 6 * c * W_sync ^ 2 := by
  rcases H2 r c W_step M_coz W_mul h_base hM h_mul with ⟨h2a, h2b⟩
  -- Squared synchronization transfer.
  have hsig_sq : (sigma * W_mul) ^ 2 <= W_sync ^ 2 :=
    Nat.pow_le_pow_left h_sync 2
  have hsig_mul : 6 * c * (sigma * W_mul) ^ 2 <= 6 * c * W_sync ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hsig_sq
  have hA : (sigma * M_coz) ^ 2 * (r - 1) <=
      sigma ^ 2 * (6 * c * W_mul ^ 2) := by
    have hEq1 : (sigma * M_coz) ^ 2 * (r - 1) =
        sigma ^ 2 * (M_coz ^ 2 * (r - 1)) := by ring
    rw [hEq1]
    exact Nat.mul_le_mul_left (sigma ^ 2) h2a
  have hB : sigma ^ 2 * (6 * c * W_mul ^ 2) <=
      6 * c * (sigma * W_mul) ^ 2 := by
    have hEq2 : sigma ^ 2 * (6 * c * W_mul ^ 2) =
        6 * c * (sigma * W_mul) ^ 2 := by ring
    rw [hEq2]
  have hfirst : (sigma * M_coz) ^ 2 * (r - 1) <= 6 * c * W_sync ^ 2 :=
    le_trans hA (le_trans hB hsig_mul)
  -- Second conclusion: sigma >= 1 gives W_mul <= sigma*W_mul <= W_sync.
  have hWm_le_sig : W_mul * 1 <= W_mul * sigma :=
    Nat.mul_le_mul_left W_mul (by simpa using h_sigma)
  have hWm_le_sig' : W_mul <= sigma * W_mul := by
    calc
      W_mul = W_mul * 1 := by ring
      _ <= W_mul * sigma := hWm_le_sig
      _ = sigma * W_mul := by ring
  have hWm_le_sync : W_mul <= W_sync := le_trans hWm_le_sig' h_sync
  have hWm_sq : W_mul ^ 2 <= W_sync ^ 2 :=
    Nat.pow_le_pow_left hWm_le_sync 2
  have h25_sync : 25 * (r - 1) <= 6 * c * W_sync ^ 2 :=
    le_trans h2b (Nat.mul_le_mul_left (6 * c) hWm_sq)
  have h1_le_25 : r - 1 <= 25 * (r - 1) := by
    have hEq : 25 * (r - 1) = (r - 1) + 24 * (r - 1) := by ring
    rw [hEq]
    exact Nat.le_add_right _ _
  exact ⟨hfirst, le_trans h1_le_25 h25_sync⟩

/-- `main` alias for `H3`, closing the R1032 work-conservation chain. -/
theorem main (r c W_step M_coz W_mul sigma W_sync : Nat)
    (h_base : r - 1 <= 6 * c * W_step ^ 2)
    (hM : M_coz >= 5)
    (h_mul : W_mul >= M_coz * W_step)
    (h_sigma : sigma >= 1)
    (h_sync : W_sync >= sigma * W_mul) :
    (sigma * M_coz) ^ 2 * (r - 1) <= 6 * c * W_sync ^ 2 ∧
      r - 1 <= 6 * c * W_sync ^ 2 :=
  H3 r c W_step M_coz W_mul sigma W_sync h_base hM h_mul h_sigma h_sync

end R1032
end ECDLP
