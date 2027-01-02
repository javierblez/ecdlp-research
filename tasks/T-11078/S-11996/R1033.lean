import Mathlib.Tactic

namespace ECDLP
namespace R1033

/-! # R1033 Step 2: $G_6$-quotient 2D GLV-split MITM conservation (`ECDLP.R1033.H2`)

Family and model parameters (evidence status: conditional algebraic
work-conservation theorem proved in the Lean 4 kernel):
* Prime-order $j=0$ CM curve $E_b/\mathbb{F}_p : y^2=x^3+b$ over pseudo-Mersenne
  $p=2^k-c\equiv1\pmod3$, prime order $r>3$, and
  $\phi(P)=[\lambda]P$ with $\lambda^2+\lambda+1\equiv0\pmod r$,
  $G_6=\langle-1,\phi\rangle$.
* A 2D GLV-split MITM solver decomposes uniform scalars
  $n\equiv k_1+k_2\lambda\pmod r$ into a 2D box of dimensions
  $L_1\times L_2$ covering the $G_6$-quotient orbit space:
  `6 * c * L1 * L2 >= r - 1` with `c >= 1`.
* Baby-step work `W1 >= L1`, giant-step work `W2 >= L2`, table memory
  `M >= L1`, and total work `W_2d >= W1 + W2`.

`H2` proves `6*c*W_2d^2 >= 4*(r-1)` and `6*c*M*W2 >= r-1`, showing that
2D GLV scalar splitting preserves the $\Omega(\sqrt{r/6})$ lower bound and
the memory-time tradeoff $M W_2=\Omega(r/6)$.
-/

/-- Natural-number AM-GM: `4*L1*L2 <= (L1+L2)^2`. -/
lemma four_mul_le_sq_add (L1 L2 : Nat) : 4 * L1 * L2 <= (L1 + L2) ^ 2 := by
  rcases le_total L1 L2 with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * L1 * (L1 + d) + d ^ 2 = (L1 + (L1 + d)) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * (L2 + d) * L2 + d ^ 2 = ((L2 + d) + L2) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _

/-- `ECDLP.R1033.H2`: $G_6$-quotient 2D GLV-split MITM conservation. -/
theorem H2 (r c L1 L2 W1 W2 M W_2d : Nat)
    (_hc : c >= 1)
    (hcover : 6 * c * L1 * L2 >= r - 1)
    (hW1 : W1 >= L1)
    (hW2 : W2 >= L2)
    (hM : M >= L1)
    (hW : W_2d >= W1 + W2) :
    6 * c * W_2d ^ 2 >= 4 * (r - 1) ∧
      6 * c * M * W2 >= r - 1 := by
  have hsum : L1 + L2 <= W1 + W2 := Nat.add_le_add hW1 hW2
  have hsumW : L1 + L2 <= W_2d := le_trans hsum hW
  have hamgm : 4 * L1 * L2 <= (L1 + L2) ^ 2 :=
    four_mul_le_sq_add L1 L2
  have hsq : (L1 + L2) ^ 2 <= W_2d ^ 2 :=
    Nat.pow_le_pow_left hsumW 2
  have hfirst : 6 * c * W_2d ^ 2 >= 4 * (r - 1) := by
    have h4cover : 4 * (r - 1) <= 4 * (6 * c * L1 * L2) :=
      Nat.mul_le_mul_left 4 hcover
    have h4eq : 4 * (6 * c * L1 * L2) =
        6 * c * (4 * L1 * L2) := by ring
    have hAM : 6 * c * (4 * L1 * L2) <=
        6 * c * (L1 + L2) ^ 2 :=
      Nat.mul_le_mul_left (6 * c) hamgm
    have hW' : 6 * c * (L1 + L2) ^ 2 <= 6 * c * W_2d ^ 2 :=
      Nat.mul_le_mul_left (6 * c) hsq
    calc
      4 * (r - 1) <= 4 * (6 * c * L1 * L2) := h4cover
      _ = 6 * c * (4 * L1 * L2) := h4eq
      _ <= 6 * c * (L1 + L2) ^ 2 := hAM
      _ <= 6 * c * W_2d ^ 2 := hW'
  have hsecond : 6 * c * M * W2 >= r - 1 := by
    have hMW : L1 * L2 <= M * W2 := Nat.mul_le_mul hM hW2
    have h6MW : 6 * c * (L1 * L2) <= 6 * c * (M * W2) :=
      Nat.mul_le_mul_left (6 * c) hMW
    have hcover' : r - 1 <= 6 * c * (L1 * L2) := by
      have hEq : 6 * c * (L1 * L2) = 6 * c * L1 * L2 := by ring
      rwa [hEq]
    have hEq2 : 6 * c * (M * W2) = 6 * c * M * W2 := by ring
    calc
      r - 1 <= 6 * c * (L1 * L2) := hcover'
      _ <= 6 * c * (M * W2) := h6MW
      _ = 6 * c * M * W2 := hEq2
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `H2`. -/
theorem main (r c L1 L2 W1 W2 M W_2d : Nat)
    (hc : c >= 1)
    (hcover : 6 * c * L1 * L2 >= r - 1)
    (hW1 : W1 >= L1)
    (hW2 : W2 >= L2)
    (hM : M >= L1)
    (hW : W_2d >= W1 + W2) :
    6 * c * W_2d ^ 2 >= 4 * (r - 1) ∧
      6 * c * M * W2 >= r - 1 :=
  H2 r c L1 L2 W1 W2 M W_2d hc hcover hW1 hW2 hM hW

end R1033
end ECDLP
