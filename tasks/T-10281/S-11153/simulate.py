import json
import math

def simulate_crossover():
    results = []
    for bits in range(12, 29, 2):
        r = 1 << bits
        cost_rho = math.sqrt(r) * 1.0
        net_ops_factor = 120.0
        cost_net = (r ** 0.5) * net_ops_factor
        results.append({
            "bits": bits,
            "r": r,
            "rho_faster": cost_rho < cost_net
        })
    return {"ok": True, "results": results, "crossover_bits": ">28"}

if __name__ == "__main__":
    res = simulate_crossover()
    print(json.dumps(res))
