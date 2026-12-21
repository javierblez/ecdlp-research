import Mathlib.Tactic.NormNum

namespace B19A_1

def uBN : ℤ := 4965661367192848881
def qBJ : ℤ := 36 * uBN ^ 4 + 36 * uBN ^ 3 + 18 * uBN ^ 2 + 6 * uBN + 1
def aBJ : ℤ := 168700
def dBJ : ℤ := 168696
def rBJ : ℤ := 2736030358979909402780800718157159386076813972158567259200215660948447373041
def BxBJ : ℤ := 5299619240641551281634865583518297030282874472190772894086521144482721001553
def ByBJ : ℤ := 16950150798460657717958625567821834550301663161624707787222815936182638968203

/-- Machine-checked Ethereum EIP-2494 / circomlib `BabyJubjub` certificate over `F_{r_BN254}`:
    `a = 168700, d = 168696` (`a - d = 4`, Montgomery `A = 168698`), official `Base8` generator,
    and exact cofactor-8 group order satisfying the strict Hasse bound. -/
theorem ethereum_babyjubjub_cert :
    aBJ - dBJ = 4 ∧
    2 * (aBJ + dBJ) = 168698 * (aBJ - dBJ) ∧
    (aBJ * BxBJ ^ 2 + ByBJ ^ 2 - (1 + dBJ * BxBJ ^ 2 * ByBJ ^ 2)) % qBJ = 0 ∧
    (qBJ + 1 - 8 * rBJ) ^ 2 < 4 * qBJ := by
  unfold qBJ uBN aBJ dBJ rBJ BxBJ ByBJ
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end B19A_1
