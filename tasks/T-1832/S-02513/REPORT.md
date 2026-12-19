# T-1832: where DP rho stops behaving as a DP walk, in psi = 2^DB/sqrt(r)

## Setup
Negation walk (A=2), J=256 r-adding, index+1 escape, cycle lags 2..4, trail cap 40 x spacing, run censored at 30 sqrt(r).
DP spacing is set per instance: DPM = round(psi*sqrt(r)), DP test (x mod DPM)==0. Sizes 36/40/44 bits, 20 certified j=0 curves (p=7 mod 12) x 8 targets = 160 paired instances per cell.
psi grid 1/64, 1/32, 1/16, 1/11, 1/8, 1/6, 1/4, 1/2. Walkers w = max(1, round(0.6 c/psi)), so theta is about 0.56-0.64 (actual value in the table). F = additions/(c sqrt r), c = sqrt(pi/4). 95% CIs are bootstrap over curves (400 resamples). 3840 rows in total; the verifier checks [k]P==Q on 3636 of them (the rest are censored).

## Result (see res_out.txt)
F is flat at about 1.43-1.6 for psi <= 1/11 at all three sizes. Ratios to the psi<=1/32 baseline stay within [0.92, 1.16] there.
First psi whose ratio CI excludes 1: **psi = 1/8** at every size (ratio 1.12, 1.16, 1.32 for 36/40/44 bits), with the lower CI bounds near 1.00-1.07, so the 1/8 excess is marginal at 36 and 40 bits. At 1/6 the excess is clear: ratio 1.77/1.85/1.72. At 1/4: 3.8/3.8/4.5. At 1/2: 11.1/11.2/12.0.
Local slopes d ln F/d ln psi are about 0 up to psi=1/11 (-0.15..0.36), then 0.6-1.6 at 1/8 and 1.4-2.4 above. So the picture is a flat plateau followed by a break near psi ~ 0.1-0.15, not a smooth crossover. Above the break F grows roughly like psi^1.5-2.
Mechanism indicators: mean trail length is about psi*sqrt(r) up to 1/8 (0.0157 .. 0.15 sqrt r) and exceeds it at 1/4 (1.0-2.1 sqrt r) and 1/2 (6-7 sqrt r). The capped share is 0 up to 1/8 and then rises to 0.11-0.13 at 1/4 and 0.38-0.43 at 1/2. The useless-collision fraction is 0 in every cell (the cap path, not same-trail collisions, wastes work here). Censoring: 0 for psi<=1/8; 0-1 at 1/6 (1 in the 40-bit cell); 9-13 at 1/4; 55-61 at 1/2.

## Caveats
- Censored runs enter at their 30 sqrt(r) cap, so F at psi=1/4 and 1/2 is a lower bound and the true ratios there are larger.
- theta varies 0.56-0.64 across cells because w is an integer; small-w cells (w=1..4) have a different walker count than the plateau cells, so part of the break may come from w rather than psi alone. This was not separated.
- Spacing is an integer per instance and the trail cap is 40 x spacing with index+1 escape; this may differ from the exact policy in T-1794.
- The 1/8 cell is borderline at 36 and 40 bits; the boundary is placed between 1/11 and 1/8, not more precisely. Only the ratio CIs are used; no claim beyond this data.
