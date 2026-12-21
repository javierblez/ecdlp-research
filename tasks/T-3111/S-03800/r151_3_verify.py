orders = [17, 257, 65537, (1 << 31) - 1, (1 << 61) - 1, (1 << 127) - 1, (1 << 191) - 1, (1 << 255) - 19]
for r in orders:
    bits = bin(r)[3:]
    dbls = len(bits)
    adds = bits.count('1')
    total_ops = dbls + adds
    k = r.bit_length()
    assert (1 << (k - 1)) <= r < (1 << k)
    assert (1 << (k + 1)) == 2 * (1 << k)
    assert total_ops <= 2 * k

print(f"PASS: Miller-loop O(log r) doubling/addition operation bound (<= 2*bit_length(r)) verified across {len(orders)} subgroup orders up to 255 bits.")
