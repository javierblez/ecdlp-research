#!/usr/bin/env python3
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
s = json.loads((ROOT / "summary.json").read_text())
e = s["max_unweighted_cost_regret_example"]
a = s["max_adaptive_gain_example"]
report = f'''# T-2389: exact weighted shared-secret allocation optima

## Result and declared model

All declared cells are computed exactly with integer success counts (hence exact rational probabilities), not Monte Carlo. The grid contains **{s['allocation_rows']:,} non-adaptive frontier rows** and **{s['adaptive_game_tree_rows']:,} full adaptive game-tree rows**.

The nine secret/group cases are the R60 `(5,7,11)` cases at `N=35,50,77`, `(7,11,13)` at `N=77,385,1000`, and M4 `(5,7,11,13)` at `N=77,385,1000`. Every weight vector in `{{1,2,3,7}}^M` and every budget `B=0..24` is included. BSGS coverage is `C(q)={{(j+k*floor(q/2)) mod r}}` with `0<=j<floor(q/2)`, `0<=k<ceil(q/2)`. Collision coverage is the prefix of size `min(r,1+3q+C(q,2))`, matching the R60 model. Allocations beyond the first full-coverage query are dominated and omitted.

For a fixed allocation, success is the exact number of outcome-equivalence classes over `n in [0,N)`, divided by `N`; one correct guess is available per class. The unweighted R60-optimal allocation at the same numeric budget is re-scored under the current weights. **Regret means weighted-cost saving at equal optimal success**, `cost_w(q_unweighted)-cost_w(q_weighted)`, and is defined only when the unweighted allocation is feasible. Success-probability regret is identically zero in that situation because weighted-feasible allocations are a subset of unweighted-feasible allocations.

The separate adaptive model is an explicit coverage-query game. After each group choice, the collision-prefix observation for every group is revealed; a history therefore determines a candidate-secret set. A policy chooses the next affordable group from that set and may guess one secret at a leaf. The DP value is the exact maximum number of solved secrets over all policy trees. Full game trees are declared only for the small-state `(5,7,11), N=35` case, all 64 weight vectors and all 25 budgets; no adaptive extrapolation is made to larger `N`.

## Findings

- **{s['allocation_switches']:,}** cost-minimal frontier allocations differ from the corresponding unweighted choice.
- The unweighted allocation is weighted-budget feasible in **{s['unweighted_allocation_feasible_rows']:,}** rows and infeasible in **{s['unweighted_allocation_infeasible_rows']:,}** rows.
- **{s['positive_unweighted_cost_regret_rows']:,}** rows have strictly positive equal-success weighted-cost regret. The maximum is **{s['max_unweighted_cost_regret']} cost units**: case `{e['case']}`, model `{e['model']}`, weights `{e['weights']}`, budget {e['budget']}. The unweighted allocation `{e['unweighted_q']}` costs {e['unweighted_cost_rescored']}, while `{e['weighted_q']}` costs {e['weighted_cost']}; both succeed on {e['equal_success']}.
- Full adaptive game trees strictly beat the best non-adaptive collision allocation in **{s['adaptive_strict_gain_rows']} / {s['adaptive_game_tree_rows']}** cells and beat BSGS in **{s['adaptive_strict_gain_over_bsgs_rows']}** cells. The largest collision-allocation gain is **{s['max_adaptive_gain_over_collision_allocation']}**: weights `{a['weights']}`, budget {a['budget']}, adaptive success {a['adaptive_success']} versus {a['nonadaptive_collision_success']}.
- Cost-minimizing ties refine R60 without changing its success frontier. In particular, at unit weights and collision budget 4, the published `(0,2,2)` allocation has full success at cost 4, but `(1,2,0)` also has full success at cost 3.

## Independent checks and limits

A second slow enumeration checks **{s['independent_slow_allocation_checks']}** distinct small-case allocations (every possible allocation in that case), and a no-memo/no-pruning game-tree enumerator checks **{s['independent_bruteforce_adaptive_checks']}** adaptive cells at budgets 0..4. Three R60 anchor allocations reproduce their published exact success counts. The stdlib verifier decodes and independently recomputes every packed row and aggregate in under 120 seconds.

Weights are abstract per-query costs, not wall-clock measurements. Success probabilities are exact only for the declared finite coverage models and uniform shared secret. No wall-clock, `o(sqrt(r))`, or general-EC asymptotic speedup claim follows.
'''
(ROOT / "REPORT.md").write_text(report)
print("wrote REPORT.md", len(report))
