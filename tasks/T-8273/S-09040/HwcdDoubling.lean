import Mathlib.Tactic

/-!
# T-8273 companion: HWCD dedicated a = -1 doubling (`dbl-2008-hwcd`) preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R362`
proving `ECDLP.R362.H2`: for extended twisted Edwards coordinates
`(X1:Y1:Z1:T1)` satisfying `X1*Y1 = T1*Z1` and
`Y1^2 - X1^2 = Z1^2 + d*T1^2`, the HWCD dedicated `a = -1` doubling formulas
`E = 2*X1*Y1`, `G = Y1^2 - X1^2`, `F = G - 2*Z1^2`,
`H = -(X1^2 + Y1^2)`, `X3 = E*F`, `Y3 = G*H`, `T3 = E*H`, `Z3 = F*G`
preserve both `X3*Y3 = T3*Z3` and `Y3^2 - X3^2 = Z3^2 + d*T3^2`.
-/

namespace ECDLP.R362

/-- **T-8273 target theorem `ECDLP.R362.H2`**: HWCD `a = -1` doubling preserves
the extended coordinate `T`-relation and the twisted Edwards curve equation. -/
theorem H2 {R : Type*} [CommRing R] (d X1 Y1 Z1 T1 : R)
    (hXY : X1 * Y1 = T1 * Z1)
    (hE : Y1 ^ 2 - X1 ^ 2 = Z1 ^ 2 + d * T1 ^ 2) :
    let E : R := 2 * X1 * Y1
    let G : R := Y1 ^ 2 - X1 ^ 2
    let F : R := G - 2 * Z1 ^ 2
    let H : R := -(X1 ^ 2 + Y1 ^ 2)
    let X3 : R := E * F
    let Y3 : R := G * H
    let T3 : R := E * H
    let Z3 : R := F * G
    X3 * Y3 = T3 * Z3 ∧
    Y3 ^ 2 - X3 ^ 2 = Z3 ^ 2 + d * T3 ^ 2 := by
  intro E G F H X3 Y3 T3 Z3
  constructor
  · dsimp only [X3, Y3, T3, Z3]
    ring
  · dsimp only [E, G, F, H, X3, Y3, T3, Z3]
    linear_combination
      -4 * d * (X1 ^ 2 + Y1 ^ 2) ^ 2 * (X1 * Y1 + T1 * Z1) * hXY +
      4 * (X1 ^ 2 + Y1 ^ 2) ^ 2 * Z1 ^ 2 * hE

/-- The HWCD `T`-relation `X3*Y3 = T3*Z3` holds identically, with no curve
hypothesis. -/
theorem hwcd_doubling_T_relation {R : Type*} [CommRing R] (X1 Y1 Z1 : R) :
    let E : R := 2 * X1 * Y1
    let G : R := Y1 ^ 2 - X1 ^ 2
    let F : R := G - 2 * Z1 ^ 2
    let H : R := -(X1 ^ 2 + Y1 ^ 2)
    (E * F) * (G * H) = (E * H) * (F * G) := by
  intro E G F H
  ring

end ECDLP.R362
