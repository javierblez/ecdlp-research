import Mathlib.Tactic

/-!
# R1041 Step 2: `G_6`-quotient Okamoto forking-rewinding work conservation
(`ECDLP.R1041.H2`)

Target family: prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` (`p = 2^k - c ≡ 1 mod 3`, `b ∈ F_p^*`,
prime order `r = #E_b(F_p) > 3`, cofactor `h = 1`, order-3 endomorphism
`φ(x,y) = (βx,y)`, `G_6 = ⟨-1, φ⟩`).

An Okamoto impersonation prover has per-run work `W_ok`, is rewound with
amplification factor `K`, and pays witness-collision extraction overhead
`C_ext`, yielding a `G_6`-quotient ECDLP solver of total work `W_dl` with
`W_dl ≤ 2 K W_ok + C_ext`.  Under the `G_6`-quotient floor
`r - 1 ≤ 6 c W_dl^2`, `H2` proves

* `r - 1 ≤ 6 c (2 K W_ok + C_ext)^2`;
* whenever `C_ext ≤ 2 K W_ok`, `r - 1 ≤ 96 c K^2 W_ok^2`.

The floor is an explicit hypothesis; the proof is algebraic/monotone
accounting and makes no unconditional ECDLP lower-bound or security claim.
Calibration: at `c = 1`, the collapsed bound gives
`W_ok ≥ √((r-1)/(96 K^2)) = (1/(4K))·√((r-1)/6)`, matching the
`√6`-improved order-6 Pollard-rho baseline `Θ(√((r-1)/6))` up to the
overhead factor `4K`.

Evidence status: **proved** algebraic work conservation (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1041

/-- `ECDLP.R1041.H2`: `G_6`-quotient Okamoto forking-rewinding work
conservation. -/
theorem H2 (r c K W_ok C_ext W_dl : Nat)
    (hFloor : r - 1 ≤ 6 * c * W_dl ^ 2)
    (hWork : W_dl ≤ 2 * K * W_ok + C_ext)
    (hCext : C_ext ≤ 2 * K * W_ok) :
    r - 1 ≤ 6 * c * (2 * K * W_ok + C_ext) ^ 2 ∧
      r - 1 ≤ 96 * c * K ^ 2 * W_ok ^ 2 := by
  have hGeneral : r - 1 ≤ 6 * c * (2 * K * W_ok + C_ext) ^ 2 := by
    have hSq : W_dl ^ 2 ≤ (2 * K * W_ok + C_ext) ^ 2 :=
      Nat.pow_le_pow_left hWork 2
    have hMul : 6 * c * W_dl ^ 2 ≤
        6 * c * (2 * K * W_ok + C_ext) ^ 2 :=
      Nat.mul_le_mul_left (6 * c) hSq
    exact le_trans hFloor hMul
  refine ⟨hGeneral, ?_⟩
  have hSum : 2 * K * W_ok + C_ext ≤
      2 * K * W_ok + 2 * K * W_ok :=
    Nat.add_le_add_left hCext (2 * K * W_ok)
  have hSumEq : 2 * K * W_ok + 2 * K * W_ok = 4 * K * W_ok := by ring
  have hSumLe : 2 * K * W_ok + C_ext ≤ 4 * K * W_ok := by
    rwa [hSumEq] at hSum
  have hWorkLe : W_dl ≤ 4 * K * W_ok := le_trans hWork hSumLe
  have hSq2 : W_dl ^ 2 ≤ (4 * K * W_ok) ^ 2 :=
    Nat.pow_le_pow_left hWorkLe 2
  have hMul2 : 6 * c * W_dl ^ 2 ≤ 6 * c * (4 * K * W_ok) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hSq2
  have hEq : 6 * c * (4 * K * W_ok) ^ 2 =
      96 * c * K ^ 2 * W_ok ^ 2 := by ring
  have hFinal : r - 1 ≤ 6 * c * (4 * K * W_ok) ^ 2 :=
    le_trans hFloor hMul2
  rwa [hEq] at hFinal

/-- Alias `main` for `ECDLP.R1041.H2`. -/
theorem main (r c K W_ok C_ext W_dl : Nat)
    (hFloor : r - 1 ≤ 6 * c * W_dl ^ 2)
    (hWork : W_dl ≤ 2 * K * W_ok + C_ext)
    (hCext : C_ext ≤ 2 * K * W_ok) :
    r - 1 ≤ 6 * c * (2 * K * W_ok + C_ext) ^ 2 ∧
      r - 1 ≤ 96 * c * K ^ 2 * W_ok ^ 2 :=
  H2 r c K W_ok C_ext W_dl hFloor hWork hCext

end R1041
end ECDLP
