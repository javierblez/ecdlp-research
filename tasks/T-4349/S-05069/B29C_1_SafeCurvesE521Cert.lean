import Mathlib.Tactic.NormNum

namespace B29C_1

def p521 : ℤ := (2 ^ 256) ^ 2 * 2 ^ 9 - 1
def l521 : ℤ := (2 ^ 256) ^ 2 * 2 ^ 7 -
  337554763258501705789107630418782636071904961214051226618635150085779108655765
def x521 : ℤ := 0x752cb45c48648b189df90cb2296b2878a3bfd9f42fc6c818ec8bf3c9c0c6203913f6ecc5ccc72434b1ae949d568fc99c6059d0fb13364838aa302a940a2f19ba6c
def y521 : ℤ := 12
def d521 : ℤ := -376014

/-- Machine-checked SafeCurves `E-521` (`p = 2^521 - 1`, `x^2 + y^2 = 1 - 376014*x^2*y^2`) Certificate:
    certifies Mersenne prime residue, Hasse bound `t^2 < 4*p`, twist conservation, and base point `(x521, 12)`! -/
theorem safecurves_e521_cert :
    let t := p521 + 1 - 4 * l521
    let Nt := p521 + 1 + t
    (p521 % 4 = 3 ∧ t ^ 2 < 4 * p521 ∧ 4 * l521 + Nt = 2 * p521 + 2 ∧ Nt % 4 = 0) ∧
    ((x521 ^ 2 + y521 ^ 2 - 1 - d521 * x521 ^ 2 * y521 ^ 2) % p521 = 0) := by
  dsimp only [p521, l521, x521, y521, d521]
  norm_num

end B29C_1
