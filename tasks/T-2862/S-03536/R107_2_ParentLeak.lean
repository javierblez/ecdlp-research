import Mathlib

namespace T0104_R107_2

/-- BIP-32 non-hardened parent-key leakage identity over any `CommRing R`:
leaking any non-hardened child private key `d_child` together with the parent chaincode
(which deterministically yields `tweak = I_L`) recovers the parent private key `d_par = d_child - tweak`. -/
theorem bip32_nonhardened_parent_leak {R : Type*} [CommRing R] (d_par d_child tweak : R)
    (h : d_child = d_par + tweak) :
    d_par = d_child - tweak := by
  linear_combination -h

/-- Sibling-key escalation: recovering `d_par` from child 1 immediately exposes every sibling
child private key `d_sib = d_child - tweak1 + tweak2`. -/
theorem bip32_sibling_key_escalation {R : Type*} [CommRing R]
    (d_par d_child1 d_child2 tweak1 tweak2 : R)
    (h1 : d_child1 = d_par + tweak1) (h2 : d_child2 = d_par + tweak2) :
    d_child2 = d_child1 - tweak1 + tweak2 := by
  linear_combination h2 - h1

end T0104_R107_2
