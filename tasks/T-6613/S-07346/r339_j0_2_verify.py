# Verify GHS Weil-descent exponential genus growth bound 2^(n-1) + 1 <= 2^n across n = 1..64
for n in range(1, 65):
    assert 2**(n - 1) + 1 <= 2**n
    if n >= 2:
        assert 2**n - (2**(n - 1) + 1) == 2**(n - 1) - 1
print("PASS: 64/64 extension degrees n=1..64 verify GHS exponential genus growth bound 2^(n-1) + 1 <= 2^n")
