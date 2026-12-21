import Mathlib.Tactic.NormNum

namespace B17F_1

def pSecp : ℤ := 2 ^ 256 - 2 ^ 32 - 977
def A_iso : ℤ := 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
def B_iso : ℤ := 1771
def x0_iso : ℤ := 0x89291c84de3e11f1041da6957255eed5fc964a4df050df221d6ad4ce6ab9c5a5

/-- Machine-checked IETF RFC 9380 Section 8.7 `secp256k1` hash-to-curve 3-isogeny certificate:
    1. Auxiliary SWU curve `E' : y^2 = x^3 + A'*x + 1771` is non-singular (`4*A'^3 + 27*B'^2 ≠ 0 mod p`).
    2. `x0` is an exact 3-torsion kernel root (`ψ_3(A', B', x0) = 3*x0^4 + 6*A'*x0^2 + 12*B'*x0 - A'^2 ≡ 0 mod p`).
    3. Vélu 3-isogeny codomain has `a_cod = A' - 5*t ≡ 0 (mod p)` and `b_cod = B' - 7*w ≡ 7 * 3^6 (mod p)`,
       mapping directly onto `secp256k1` (`y^2 = x^3 + 7`) via `(x, y) ↦ (x / 3^2, y / 3^3)`. -/
theorem rfc9380_secp256k1_3isogeny_cert :
    let t := 2 * (3 * x0_iso ^ 2 + A_iso)
    let u := 4 * (x0_iso ^ 3 + A_iso * x0_iso + B_iso)
    let w := u + x0_iso * t
    (4 * A_iso ^ 3 + 27 * B_iso ^ 2) % pSecp ≠ 0 ∧
    (3 * x0_iso ^ 4 + 6 * A_iso * x0_iso ^ 2 + 12 * B_iso * x0_iso - A_iso ^ 2) % pSecp = 0 ∧
    (A_iso - 5 * t) % pSecp = 0 ∧
    (B_iso - 7 * w - 7 * 3 ^ 6) % pSecp = 0 := by
  dsimp only
  unfold pSecp A_iso B_iso x0_iso
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end B17F_1
