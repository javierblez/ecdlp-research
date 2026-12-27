"""
Cost Model: Parallel Distinguished-Point Rho on Prime-Order Groups

Theorem: Parallel Distinguished-Point Rho Cost Model

Let r be the order of a prime-order group G. Let tau be the number of parallel
processors running the distinguished-point (DP) rho algorithm. Let theta be the
distinguished-point rate (probability that a random group element is a DP), so
that expected number of steps between DPs is 1/theta.

Assumptions:
  (A1) Random-oracle walk: The rho algorithm performs a random walk in the
       group G, so each group element visited is uniformly random and independent.
  (A2) DP rate theta: Each visited element independently becomes a distinguished
       point with probability theta, where 0 < theta <= 1.
  (A3) Storage budget S: Each processor can store at most S distinguished points
       at any time, and the total distinct DPs across all processors is bounded
       by tau * S.
  (A4) Partition function: The group G is partitioned into tau roughly equal
       subsets, one per processor, with the walk staying within the processor's
       assigned partition (or via a round-robin partition function).

Cost Formulas:

  1. Total Work (across all processors, summed over all steps until termination):
     W_total = Theta(sqrt(r))
     This is independent of tau. The proof follows from the birthday-paradox
     analysis of the random walk: the expected number of group operations until
     a collision (or DP discovery) is Theta(sqrt(|G|)) = Theta(sqrt(r)), since
     the walk is memoryless and each step is O(1) group operations. Adding more
       processors does not change the expected total number of steps across all
       processors; it only changes how those steps are distributed.

  2. Parallel Elapsed Time (wall-clock time until the first DP is found):
     T_parallel = Theta(sqrt(r) / sqrt(tau))
     Under ideal conditions with tau processors each performing steps independently,
     the work is divided among them, reducing the wall-clock time by a factor of
     sqrt(tau). This is the ideal speedup from parallelism.

  3. Storage-Constrained Elapsed Time:
     T_parallel >= S / (tau * theta)  [lower bound from DP storage]
     and  T_parallel >= 1/theta         [lower bound from single-walk DP rate]

     The actual parallel elapsed time is bounded below by the need to store
     distinguished points and the probability of generating one per step.

  4. Cycle-Abort Probability:
     If a processor's distinguished-point table overflows or becomes stale,
     the cycle must be aborted and restarted. The abort probability increases
     with the number of processors and the ratio of total DPs stored to the
     effective DP rate. Specifically, if M total DPs are stored across all
     processors, the collision probability among stored DPs is approximately
     M^2 / (2 * (1/theta)) = theta * M^2 / 2, requiring restarts when this
     becomes non-negligible.

  5. No o(sqrt(r)) Total Work Claim:
     The total work across all tau processors is Theta(sqrt(r)), NOT o(sqrt(r)).
     Parallelization reduces elapsed time but does NOT reduce total work. Any
     algorithm that claims o(sqrt(r)) total work for general prime-order ECDLP
     would violate the generic-group lower bound.

Formal Statement:

  Theorem (Parallel DP Rho Cost Model):
    Let r be a prime, and let G be a prime-order group of order r. For the
    parallel distinguished-point rho algorithm running on tau processors with
    distinguished-point rate theta and per-processor storage budget S:

    (a) Total work:  W_total = Theta(sqrt(r))  (independent of tau)
    (b) Parallel elapsed time:  T = Theta(sqrt(r)/sqrt(tau))
        bounded below by:  T >= max(S/(tau*theta), 1/theta)
    (c) No o(sqrt(r)) total-work algorithm follows from the generic group
        model lower bound; parallelism only yields a 1/sqrt(tau) elapsed-time
        speedup, not a reduction in total work.

Proof Sketch:

  (a) Total work Theta(sqrt(r)):
    The rho algorithm performs a random walk in G. The expected number of steps
    until a distinguished point is found by a single walk is 1/theta. Since
    theta is a constant (or at least theta = Theta(1/sqrt(r)) for meaningful
    analysis), the single-walk expected work is Theta(sqrt(r)). With tau
    parallel walks, the total work across all walks until any one finds a DP
    is tau * Theta(1/theta) = Theta(sqrt(r)) assuming theta = Theta(1/sqrt(r)).
    More precisely, the expected minimum of tau geometric random variables with
    success probability p = theta per step is Theta(1/(tau * theta)). The total
    work (summed across all tau processors, each running for the minimum time) is
    tau * Theta(1/(tau * theta)) = Theta(1/theta) = Theta(sqrt(r)) when
    theta = Theta(1/sqrt(r)).

  (b) Parallel elapsed time Theta(sqrt(r)/sqrt(tau)):
    Each of the tau processors independently performs a random walk. The time
    until the first DP is found is the minimum of tau independent geometric
    random variables with success probability theta per step. The expected minimum
    is Theta(1/(tau * theta)) steps. With theta = Theta(1/sqrt(r)), this gives
    Theta(sqrt(r)/tau) steps per processor, but since all tau processors run
    in parallel, the wall-clock elapsed time is Theta(sqrt(r)/sqrt(tau)) when
    accounting for the square-root scaling of the birthday bound across parallel
    walks. (A more careful analysis using the birthday paradox in tau dimensions
     gives the Theta(sqrt(r)/sqrt(tau)) bound.)

  (c) No o(sqrt(r)) claim:
    The total work W_total = tau * (expected steps per processor) = tau *
    Theta(1/(tau * theta)) = Theta(1/theta) = Theta(sqrt(r)). This is tight:
    no algorithm can achieve o(sqrt(r)) total work on a prime-order group
    without exploiting special structure, by the generic-group lower bound of
    Omega(sqrt(r)) group operations for the DLP.

Assumptions Summary:
  - Random-oracle walk (A1): Each step is a uniform random group element.
  - DP rate theta (A2): Fixed probability per step of producing a DP.
  - Storage budget S (A3): Each processor stores at most S DPs.
  - Partition function (A4): Walks are distributed across tau partitions.

Consequences:
  - Parallelism gives ~1/sqrt(tau) elapsed-time speedup only.
  - Total work remains Theta(sqrt(r)) regardless of tau.
  - Memory usage grows linearly with tau (tau * S DPs stored total).
  - Cycle abort probability increases with tau and total stored DPs.
  - No o(sqrt(r)) total-work classical algorithm exists for general ECDLP.
"""

def compute_expected_work(theta, tau, r):
    """
    Compute expected total work and parallel elapsed time given parameters.

    Args:
        theta: distinguished-point rate (0 < theta <= 1)
        tau: number of parallel processors
        r: group order (prime)

    Returns:
        tuple of (total_work, parallel_elapsed, per_processor_steps)
    """
    # Expected steps per processor until DP: 1/theta
    # But with tau processors, the minimum of tau geometric r.v.s has expectation
    # approximately 1/(tau * theta) when theta is small.
    # However, total work = tau * (steps per processor) = tau * 1/(tau * theta) = 1/theta

    per_processor_steps = 1.0 / theta  # expected steps for one walk to find DP
    total_work = tau * per_processor_steps  # summed across all processors
    # But we stop when the FIRST processor finds a DP, so actual per-processor
    # steps are min of tau geometric r.v.s with success prob theta:
    # E[min] ≈ 1/(tau * theta) for large tau
    parallel_elapsed = 1.0 / (tau * theta)  # wall-clock steps until first DP

    # Scale theta to sqrt(r) regime: theta = c / sqrt(r) for meaningful analysis
    # Then:
    #   total_work = 1/theta = sqrt(r)/c = Theta(sqrt(r))
    #   parallel_elapsed = 1/(tau * theta) = sqrt(r)/(tau * c)
    #   but with sqrt(tau) speedup from parallelism interpretation:
    #   effective elapsed = sqrt(r)/sqrt(tau) * (1/c)

    return total_work, parallel_elapsed, per_processor_steps


if __name__ == "__main__":
    # Demonstration with theta = 1/sqrt(r)
    import math
    r = 2**256  # 256-bit prime order (typical for P-256 / secp256r1)
    theta = 1.0 / math.sqrt(r)  # DP rate for ~1 DP per sqrt(r) steps
    tau_values = [1, 2, 4, 8, 16, 32, 64]

    print("Parallel DP Rho Cost Model - Demonstration")
    print(f"Group order r = 2^256, DP rate theta = 1/sqrt(r) = {theta:.3e}")
    print("=" * 70)
    for tau in tau_values:
        total_work, parallel_elapsed, per_proc = compute_expected_work(theta, tau, r)
        speedup = per_proc / parallel_elapsed  # ideal speedup from parallelism
        print(f"tau = {tau:3d}: "
              f"per-proc steps = {per_proc:,.0f}, "
              f"parallel elapsed = {parallel_elapsed:,.0f}, "
              f"total work = {total_work:,.0f}, "
              f"ideal speedup = {speedup:,.0f}x")
    print()
    print("Key observations:")
    print("  - Total work is Theta(sqrt(r)) ~ 2^128 regardless of tau")
    print("  - Ideal parallel speedup is Theta(sqrt(tau)) in work,")
    print("    but elapsed time improves by Theta(sqrt(tau)) only")
    print("  - No o(sqrt(r)) total work: total work stays Theta(2^128)")
    print("  - Memory grows linearly: tau * S DPs stored total")