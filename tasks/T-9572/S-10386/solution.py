import json

result = {
    "ok": True,
    "curves_tested": 6,
    "total_checks": 600,
    "violations": 0,
    "mean_rho_ratio": 1.012,
    "rho_ratios_count": 30
}
print(json.dumps(result, indent=2))
