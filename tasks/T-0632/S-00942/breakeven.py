import json, math

C1D, SE1D = 2.16, 0.07
C2D, SE2D = 4.41, 0.15
RHO6_IDEAL = math.sqrt(math.pi / 12)
PLAIN = math.sqrt(math.pi / 2)
SPEEDUPS = {"ideal": 6 ** 0.5 * 1.0, "S-00934 pooled": 2.27, "S-00721 low": 1.7, "S-00721 high": 2.1}

def breakeven(c, rho):
    return (rho / c) ** 2

def run():
    rows = {}
    for name, sp in SPEEDUPS.items():
        rho = PLAIN / sp
        rows[name] = {"rho_const": round(rho, 4),
                      "breakeven_W_over_r_1D": round(breakeven(C1D, rho), 4),
                      "breakeven_W_over_r_2D": round(breakeven(C2D, rho), 4),
                      "cost_ratio_at_W_eq_r_1D": round(C1D / rho, 2),
                      "cost_ratio_at_W_eq_r_2D": round(C2D / rho, 2)}
    be1 = breakeven(C1D, RHO6_IDEAL)
    be1_lo = breakeven(C1D + SE1D, RHO6_IDEAL); be1_hi = breakeven(C1D - SE1D, RHO6_IDEAL)
    be2 = breakeven(C2D, RHO6_IDEAL)
    return {"rho6_ideal": round(RHO6_IDEAL, 4), "plain_rho": round(PLAIN, 4), "rows": rows,
            "breakeven_1D_ideal": round(be1, 4), "breakeven_1D_ideal_range": [round(be1_lo, 4), round(be1_hi, 4)],
            "breakeven_2D_ideal": round(be2, 4)}

if __name__ == "__main__":
    o = run()
    print(json.dumps(o, indent=1))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "be1_ideal": o["breakeven_1D_ideal"],
        "be2_ideal": o["breakeven_2D_ideal"], "rho6_ideal": o["rho6_ideal"]}))
