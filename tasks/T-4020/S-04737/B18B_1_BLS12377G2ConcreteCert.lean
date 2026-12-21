import Mathlib.Tactic.NormNum

namespace B18B_1

def u377 : ℤ := 0x8508c00000000001
def r377 : ℤ := u377 ^ 4 - u377 ^ 2 + 1
def p377 : ℤ := ((u377 - 1) ^ 2 * r377) / 3 + u377
def t377 : ℤ := u377 + 1
def y377 : ℤ := ((u377 - 1) * (2 * u377 ^ 2 - 1)) / 3

-- F_{p^2} = F_p[u]/(u^2 + 5), D-type sextic twist E_2 : Y^2 = X^3 + 1/u = X^3 + (0, -1/5 mod p)
def b2_1 : ℤ := 0x10222f6db0fd6f343bd03737460c589dc7b4f91cd5fd889129207b63c6bf8000dd39e5c1ccccccd1c9ed9999999999a
def X0 : ℤ := 0x6f72205595a839df693176b247c2fa251f7e02a29061e50540dc9e1c2bf1957bf1bab2288c257c2cb36b58f2418bc9
def X1 : ℤ := 0x138c24b2b4e17888beed0a9802aac837cdea39890effe00072f754ecb0152dd6cb524f281298966dbaeca23d3e462b8
def Y0 : ℤ := 0x16235fdea6c3faf2a83d3730f6ab2c033ef6c2739002946f7dc48e4688bca1af1c9b417d58220817e0dc644b5e7d916
def Y1 : ℤ := 0x707ac6cc7d192827fc54eb83267f3bed8511bd3c74f63a1ea75eabb66476769c8786f2af2a75166f33142379b4963c

/-- Machine-checked Zexe/Aleo `BLS12-377` `G_2` certificate over `F_{p^2} = F_p[u]/(u^2 + 5)`:
    1. `5 * b2_1 + 1 ≡ 0 (mod p)` (so `b2 = 1/u` in `F_{p^2}`),
    2. Prime-order `G_2` generator `(X0 + X1*u, Y0 + Y1*u)` lies on `Y^2 = X^3 + 1/u` (both real and `u` parts mod `p`),
    3. Exact sextic-twist `G_2` order `#E_2(F_{p^2}) = p^2 + 1 - (t_2 - 3*y_2)/2` is divisible by `r_377`. -/
theorem bls12_377_g2_concrete_cert :
    (5 * b2_1 + 1) % p377 = 0 ∧
    ((Y0 ^ 2 - 5 * Y1 ^ 2) - (X0 ^ 3 - 15 * X0 * X1 ^ 2)) % p377 = 0 ∧
    ((2 * Y0 * Y1) - (3 * X0 ^ 2 * X1 - 5 * X1 ^ 3 + b2_1)) % p377 = 0 ∧
    (p377 ^ 2 + 1 - ((t377 ^ 2 - 2 * p377) - 3 * (t377 * y377)) / 2) % r377 = 0 := by
  unfold p377 r377 t377 y377 u377 b2_1 X0 X1 Y0 Y1
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end B18B_1
