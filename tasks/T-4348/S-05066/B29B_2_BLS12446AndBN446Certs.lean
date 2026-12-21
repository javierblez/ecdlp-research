import Mathlib.Tactic.NormNum

namespace B29B_2

def uB446 : ℤ := -(2 ^ 74) - 2 ^ 73 - 2 ^ 63 - 2 ^ 57 - 2 ^ 50 - 2 ^ 17 - 1
def rB446 : ℤ := uB446 ^ 4 - uB446 ^ 2 + 1
def pB446 : ℤ := ((uB446 - 1) ^ 2 * rB446) / 3 + uB446
def tB446 : ℤ := uB446 + 1
def yB446 : ℤ := ((uB446 - 1) * (2 * uB446 ^ 2 - 1)) / 3
def betaB446 : ℤ := 0x1e6cdd3293325b95df27348d6a9bd508d8eb96b7327f669160a10788d59e7086535eebd51bc0dcb32c009400320004

def uN446 : ℤ := 2 ^ 110 + 2 ^ 36 + 1
def pN446 : ℤ := 36 * uN446 ^ 4 + 36 * uN446 ^ 3 + 24 * uN446 ^ 2 + 6 * uN446 + 1
def rN446 : ℤ := 36 * uN446 ^ 4 + 36 * uN446 ^ 3 + 18 * uN446 ^ 2 + 6 * uN446 + 1
def tN446 : ℤ := 6 * uN446 ^ 2 + 1
def yN446 : ℤ := 6 * uN446 ^ 2 + 4 * uN446 + 1
def betaN446 : ℤ := 0x2400000000000000002400000002880000000d80000001e600000013800000007980000008c40000003de0000001140000000cf000000038

/-- Machine-checked 446-bit `BLS12-446` & `BN446` (`k = 12, j = 0`) Dual Certificate:
    certifies Cornacchia norms, `G_1` and `F_{p^2}` `G_2` orders, and exact CM cube roots `β`! -/
theorem bls12_446_and_bn446_certs :
    let t2B := tB446 ^ 2 - 2 * pB446
    let y2B := tB446 * yB446
    let ordG2B := pB446 ^ 2 + 1 - (t2B - 3 * y2B) / 2
    let t2N := tN446 ^ 2 - 2 * pN446
    let y2N := tN446 * yN446
    let ordG2N := pN446 ^ 2 + 1 - (t2N + 3 * y2N) / 2
    (pB446 % 12 = 7 ∧ 4 * pB446 = tB446 ^ 2 + 3 * yB446 ^ 2 ∧
     (pB446 + 1 - tB446) % rB446 = 0 ∧ ordG2B % rB446 = 0 ∧
     (betaB446 ^ 2 + betaB446 + 1) % pB446 = 0) ∧
    (pN446 % 12 = 7 ∧ 4 * pN446 = tN446 ^ 2 + 3 * yN446 ^ 2 ∧
     pN446 + 1 - tN446 = rN446 ∧ ordG2N = rN446 * (2 * pN446 - rN446) ∧
     (betaN446 ^ 2 + betaN446 + 1) % pN446 = 0) := by
  dsimp only [uB446, rB446, pB446, tB446, yB446, betaB446,
              uN446, pN446, rN446, tN446, yN446, betaN446]
  norm_num

end B29B_2
