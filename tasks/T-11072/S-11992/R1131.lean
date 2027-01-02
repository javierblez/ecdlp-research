import Mathlib.Tactic

namespace ECDLP
namespace R1131

/-! # R1131 Step 3: Uniform-scalar density collapse (`ECDLP.R1131.H3`)

General prime-field setting (exact family assumptions, evidence status:
proved algebraic work-conservation implications):
* $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$, $4a^3+27b^2\not\equiv0\pmod p$)
  with prime-order subgroup $\langle P\rangle$ of order $r$.
* Sparse-scalar MITM (Coppersmith--Shamir / Stinson / Galbraith--Ruprai)
  covers a sparse scalar class of size $S$ with two half-tables $L,R$:
  $LR\ge S$, $W_1\ge L$, $W_2\ge R$, table memory $M\ge L$, and
  $W_{\mathrm{mitm}}\ge W_1+W_2$ (H1).
* With negation quotient $q\le2$, split-failure overhead $\alpha\ge1$,
  $qLR\ge S$, and $W_{\mathrm{gr}}\ge\alpha(L+R)$ (H2).
* Uniform-scalar coverage: sparse class contains at least a $1/c$ fraction
  of all scalars in $\mathbb{Z}/r\mathbb{Z}$, i.e. $c\ge1$ and $cS\ge r$.

`H3` proves $cW_{\mathrm{gr}}^2\ge2\alpha^2r$ and $cW_{\mathrm{gr}}^2\ge r$,
collapsing at full coverage $c=1$ to $W_{\mathrm{gr}}^2\ge2r\ge r$.
-/

/-- Natural-number AM-GM: `4*L*R <= (L+R)^2`. -/
lemma four_mul_le_sq_add (L R : Nat) : 4 * L * R <= (L + R) ^ 2 := by
  rcases le_total L R with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * L * (L + d) + d ^ 2 = (L + (L + d)) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * (R + d) * R + d ^ 2 = ((R + d) + R) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _

/-- `ECDLP.R1131.H1`: sparse-scalar split MITM work and memory-time
conservation. -/
theorem H1 (S L R W1 W2 M W_mitm : Nat)
    (hS : L * R >= S)
    (hW1 : W1 >= L)
    (hW2 : W2 >= R)
    (hM : M >= L)
    (hW : W_mitm >= W1 + W2) :
    W_mitm ^ 2 >= 4 * S ∧ M * W2 >= S := by
  have hamgm : 4 * W1 * W2 <= (W1 + W2) ^ 2 :=
    four_mul_le_sq_add W1 W2
  have hLR : 4 * L * R <= 4 * W1 * W2 := by
    have h1 : L <= W1 := hW1
    have h2 : R <= W2 := hW2
    have hLRle : L * R <= W1 * W2 := Nat.mul_le_mul h1 h2
    have h4 : 4 * (L * R) <= 4 * (W1 * W2) :=
      Nat.mul_le_mul_left 4 hLRle
    simpa [Nat.mul_assoc] using h4
  have h4S : 4 * S <= 4 * L * R := by
    have h := Nat.mul_le_mul_left 4 hS
    simpa [Nat.mul_assoc] using h
  have hsq0 : 4 * S <= (W1 + W2) ^ 2 :=
    le_trans h4S (le_trans hLR hamgm)
  have hWsq : (W1 + W2) ^ 2 <= W_mitm ^ 2 :=
    Nat.pow_le_pow_left hW 2
  have hfirst : W_mitm ^ 2 >= 4 * S := le_trans hsq0 hWsq
  have hsecond : M * W2 >= S := by
    have hM2 : L * R <= M * W2 := Nat.mul_le_mul hM hW2
    exact le_trans hS hM2
  exact ⟨hfirst, hsecond⟩

/-- `ECDLP.R1131.H2`: Galbraith--Ruprai equivalence and split-overhead
work conservation. -/
theorem H2 (q alpha L R S W_gr : Nat)
    (hq : q <= 2)
    (_halpha : alpha >= 1)
    (hS : q * L * R >= S)
    (hW : W_gr >= alpha * (L + R)) :
    q * W_gr ^ 2 >= 4 * alpha ^ 2 * S ∧
      W_gr ^ 2 >= 2 * alpha ^ 2 * S := by
  have hamgm : 4 * L * R <= (L + R) ^ 2 :=
    four_mul_le_sq_add L R
  have hW2 : (alpha * (L + R)) ^ 2 <= W_gr ^ 2 :=
    Nat.pow_le_pow_left hW 2
  have hW2' : alpha ^ 2 * (L + R) ^ 2 <= W_gr ^ 2 := by
    have hEq : (alpha * (L + R)) ^ 2 = alpha ^ 2 * (L + R) ^ 2 := by ring
    rwa [hEq] at hW2
  have hfirst : q * W_gr ^ 2 >= 4 * alpha ^ 2 * S := by
    have hSalpha : 4 * alpha ^ 2 * S <= 4 * alpha ^ 2 * (q * L * R) :=
      Nat.mul_le_mul_left (4 * alpha ^ 2) hS
    have hAMle : alpha ^ 2 * (4 * L * R) <= alpha ^ 2 * (L + R) ^ 2 :=
      Nat.mul_le_mul_left (alpha ^ 2) hamgm
    have hAMle2 : q * (alpha ^ 2 * (4 * L * R)) <=
        q * (alpha ^ 2 * (L + R) ^ 2) :=
      Nat.mul_le_mul_left q hAMle
    have hqWle : q * (alpha ^ 2 * (L + R) ^ 2) <= q * W_gr ^ 2 :=
      Nat.mul_le_mul_left q hW2'
    have hAM : 4 * alpha ^ 2 * (q * L * R) =
        q * (alpha ^ 2 * (4 * L * R)) := by ring
    calc
      4 * alpha ^ 2 * S <= 4 * alpha ^ 2 * (q * L * R) := hSalpha
      _ = q * (alpha ^ 2 * (4 * L * R)) := hAM
      _ <= q * (alpha ^ 2 * (L + R) ^ 2) := hAMle2
      _ <= q * W_gr ^ 2 := hqWle
  have hsecond : W_gr ^ 2 >= 2 * alpha ^ 2 * S := by
    have hS' : S <= q * (L * R) := by simpa [Nat.mul_assoc] using hS
    have hq' : q * (L * R) <= 2 * (L * R) :=
      Nat.mul_le_mul_right (L * R) hq
    have hS2 : S <= 2 * (L * R) := le_trans hS' hq'
    have h2S : 2 * S <= 4 * L * R := by
      have h := Nat.mul_le_mul_left 2 hS2
      calc
        2 * S <= 2 * (2 * (L * R)) := h
        _ = 4 * L * R := by ring
    have h2Ssq : 2 * S <= (L + R) ^ 2 := le_trans h2S hamgm
    have hmul : alpha ^ 2 * (2 * S) <= alpha ^ 2 * (L + R) ^ 2 :=
      Nat.mul_le_mul_left (alpha ^ 2) h2Ssq
    have hEq : alpha ^ 2 * (2 * S) = 2 * alpha ^ 2 * S := by ring
    rw [hEq] at hmul
    exact le_trans hmul hW2'
  exact ⟨hfirst, hsecond⟩

/-- `ECDLP.R1131.H3`: uniform-scalar density collapse for sparse MITM. -/
theorem H3 (c q alpha L R S W_gr r : Nat)
    (_hc : c >= 1)
    (hcover : c * S >= r)
    (hq : q <= 2)
    (halpha : alpha >= 1)
    (hS : q * L * R >= S)
    (hW : W_gr >= alpha * (L + R)) :
    c * W_gr ^ 2 >= 2 * alpha ^ 2 * r ∧ c * W_gr ^ 2 >= r := by
  have h2 := H2 q alpha L R S W_gr hq halpha hS hW
  have hWsq : 2 * alpha ^ 2 * S <= W_gr ^ 2 := h2.2
  have hfirst : 2 * alpha ^ 2 * r <= c * W_gr ^ 2 := by
    calc
      2 * alpha ^ 2 * r <= 2 * alpha ^ 2 * (c * S) :=
        Nat.mul_le_mul_left (2 * alpha ^ 2) hcover
      _ = c * (2 * alpha ^ 2 * S) := by ring
      _ <= c * W_gr ^ 2 := Nat.mul_le_mul_left c hWsq
  have halpha_sq : 1 <= alpha ^ 2 := by
    have h := Nat.pow_le_pow_left halpha 2
    simpa using h
  have h2alpha : 2 <= 2 * alpha ^ 2 := by
    have h := Nat.mul_le_mul_left 2 halpha_sq
    simpa using h
  have hr_le_2ar : r <= 2 * alpha ^ 2 * r := by
    have h := Nat.mul_le_mul_right r h2alpha
    have h2r : 2 * r = r + r := by ring
    calc
      r <= 2 * r := by omega
      _ = 2 * r := rfl
      _ <= 2 * alpha ^ 2 * r := by
        simpa [Nat.mul_assoc, h2r] using h
  exact ⟨hfirst, le_trans hr_le_2ar hfirst⟩

/-- `main` wrapper closing R1131 with `H3`. -/
theorem main (c q alpha L R S W_gr r : Nat)
    (hc : c >= 1)
    (hcover : c * S >= r)
    (hq : q <= 2)
    (halpha : alpha >= 1)
    (hS : q * L * R >= S)
    (hW : W_gr >= alpha * (L + R)) :
    c * W_gr ^ 2 >= 2 * alpha ^ 2 * r ∧ c * W_gr ^ 2 >= r :=
  H3 c q alpha L R S W_gr r hc hcover hq halpha hS hW

end R1131
end ECDLP
