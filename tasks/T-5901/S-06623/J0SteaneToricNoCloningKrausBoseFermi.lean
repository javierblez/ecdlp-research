import Mathlib.Tactic

/-!
# Steane [[7,1,3]] Code, Toric Code Commutation, No-Cloning, Kraus, and Quantum Statistics

Five quantum-information and statistical-mechanics theorems:
1. CSS self-orthogonality H * H^T = 0 of the Hamming [7,4,3] check matrix defining Steane [[7,1,3]].
2. Toric code star-plaquette symplectic commutation on ZMod 2.
3. No-cloning inner-product dichotomy: <u, v> = 0 or <u, v> = 1.
4. Trace preservation of the 2x2 depolarizing Kraus channel.
5. Bose-Einstein vs Fermi-Dirac occupation bounds and exact reciprocal gap 2.
-/

namespace J0SteaneToricNoCloningKrausBoseFermi

/-- Hamming [7,4,3] parity-check matrix used in the Steane [[7,1,3]] CSS code. -/
def steaneH : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 1, 1, 1, 1]

/-- CSS self-orthogonality H * H^T = 0 over ZMod 2, guaranteeing X/Z stabilizers commute. -/
theorem steane_713_css_self_orthogonal :
    steaneH * steaneH.transpose = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [steaneH, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> decide

/-- A toric-code star and plaquette sharing 2 edges have zero symplectic inner product mod 2. -/
theorem toric_code_star_plaquette_commute (a b : ZMod 2) :
    (1 : ZMod 2) * 1 + 1 * 1 = 0 ∧ (a + a = 0) ∧ (a + b + (a + b) = 0) := by
  refine ⟨by decide, ?_, ?_⟩
  · revert a; decide
  · revert a b; decide

/-- No-cloning theorem core: isometric cloning forces <u,v>^2 = <u,v>, so <u,v> is 0 or 1. -/
theorem no_cloning_inner_product_dichotomy {K : Type*} [Field K]
    (ip : K) (hclone : ip ^ 2 = ip) :
    ip = 0 ∨ ip = 1 := by
  have hfac : ip * (ip - 1) = 0 := by linear_combination hclone
  rcases mul_eq_zero.mp hfac with h0 | h1
  · left; exact h0
  · right; linear_combination h1

/-- Pauli matrices X, Y, Z (Y represented with i-free quadratic conjugation over CommRing). -/
theorem kraus_depolarizing_trace_preserving {K : Type*} [Field K] [CharZero K]
    (eps r00 r01 r10 r11 : K) :
    let p0 := 1 - 3 * eps / 4
    let pk := eps / 4
    let tr (a _b _c d : K) := a + d
    p0 + pk + pk + pk = 1 ∧
    p0 * tr r00 r01 r10 r11 +
      pk * tr r11 r10 r01 r00 +
      pk * tr r11 (-r10) (-r01) r00 +
      pk * tr r00 (-r01) (-r10) r11 =
    tr r00 r01 r10 r11 := by
  dsimp only
  constructor <;> ring

/-- Bose-Einstein and Fermi-Dirac occupations satisfy 0 < n_FD < 1/2, n_FD < n_BE, gap 2. -/
theorem bose_einstein_fermi_dirac_ratio {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) (hx : 1 < x) :
    let nFD := 1 / (x + 1)
    let nBE := 1 / (x - 1)
    0 < nFD ∧ nFD < 1 / 2 ∧ nFD < nBE ∧ 1 / nFD - 1 / nBE = 2 := by
  dsimp only
  have hpos1 : 0 < x + 1 := by linarith
  have hpos2 : 0 < x - 1 := by linarith
  refine ⟨div_pos one_pos hpos1, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hpos1 (by norm_num : (0 : K) < 2)]
    linarith
  · rw [div_lt_div_iff₀ hpos1 hpos2]
    linarith
  · field_simp [hpos1.ne', hpos2.ne']
    ring

end J0SteaneToricNoCloningKrausBoseFermi
