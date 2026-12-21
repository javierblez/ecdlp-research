"""Reproduce the finite-field tests of the conic Poisson limit."""

import json

from conic_poisson_oracle import run


if __name__ == "__main__":
    data = run()
    result = {
        "ok": data["ok"],
        "field_threshold_cases": data["number_of_cases"],
        "hypergeometric_draw_sizes": data["hypergeometric_draw_sizes"],
        "coupling_draw_sizes": sum(data["coupling_draw_sizes_by_r"].values()),
        "exact_moment_cases": data["moment_cases"],
    }
    print(json.dumps(result, sort_keys=True))
