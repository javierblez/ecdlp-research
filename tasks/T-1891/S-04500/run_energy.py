#!/usr/bin/env python3
"""T-1891 measurement driver (unprivileged except for two helper scripts run through sudo).

For every cell (bit size k, backend, plain/fold) and repetition:
  1. an idle window on the pinned CPU's die: read RAPL, sleep, read RAPL  -> idle power;
  2. the run window: read RAPL, run the binary, read RAPL              -> energy of the run.
Every line of the output JSONL keeps the raw readings, the binary's own timing line, and the
busy fraction of the pinned CPU and its SMT sibling during the run. Usage:
  run_energy.py <mode: unlocked|locked> <reps> <steps_per_walker> <cpu> <out.jsonl>
"""
import hashlib
import json
import subprocess
import sys
import time

HERE = "/tmp/opencode/ecdlp/t1891"
ROOT_READ = HERE + "/root/rapl_read.sh"
KS = (32, 44, 52)
BACKENDS = ("pm", "montgomery", "barrett")
SEED = 18911891


def rapl():
    out = subprocess.run(["sudo", "-n", ROOT_READ], capture_output=True, text=True, check=True).stdout.split()
    v = list(map(int, out))
    return {"t": v[0], "core": v[1:5], "pkg": v[5:9]}


def cpu_busy(cpu, a, b):
    """Busy fraction of one CPU between two /proc/stat snapshots (dict cpu -> (total, idle))."""
    tot = b[cpu][0] - a[cpu][0]
    idl = b[cpu][1] - a[cpu][1]
    return 1.0 - idl / tot if tot else 0.0


def stat_snap():
    out = {}
    for line in open("/proc/stat"):
        if line.startswith("cpu") and line[3].isdigit():
            f = line.split()
            out[int(f[0][3:])] = (sum(int(v) for v in f[1:]), int(f[4]) + int(f[5]))
    return out


def die_of_cpu(cpu):
    return {0: 0, 1: 0, 2: 0, 3: 0, 16: 0, 17: 0, 18: 0, 19: 0,
            4: 1, 5: 1, 6: 1, 7: 1, 20: 1, 21: 1, 22: 1, 23: 1,
            8: 2, 9: 2, 10: 2, 11: 2, 24: 2, 25: 2, 26: 2, 27: 2,
            12: 3, 13: 3, 14: 3, 15: 3, 28: 3, 29: 3, 30: 3, 31: 3}[cpu]


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def main():
    mode, reps, steps, cpu, out_path = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    sibling = cpu + 16 if cpu < 16 else cpu - 16
    die = die_of_cpu(cpu)
    cells = [(k, be, fold) for fold in (0, 1) for k in KS for be in BACKENDS]
    bin_sha = {f"{be}_k{k}": sha(f"{HERE}/bin/bench_{be}_k{k}") for k in KS for be in BACKENDS}
    head = {"type": "header", "mode": mode, "reps": reps, "steps_per_walker": steps, "cpu": cpu, "sibling": sibling,
            "die": die, "seed": SEED, "loadavg": open("/proc/loadavg").read().strip(),
            "freq_khz": open(f"/sys/devices/system/cpu/cpu{cpu}/cpufreq/scaling_cur_freq").read().strip(),
            "boost": open("/sys/devices/system/cpu/cpufreq/boost").read().strip(),
            "bin_sha256": bin_sha, "params_sha256": sha(HERE + "/params.json"), "source_sha256": sha(HERE + "/bench_g6.c")}
    with open(out_path, "a") as out:
        out.write(json.dumps(head) + "\n")
        for rep in range(reps):
            for k, be, fold in cells:
                # idle window
                i0 = rapl()
                time.sleep(1.0)
                i1 = rapl()
                idle_dt = (i1["t"] - i0["t"]) / 1e9
                idle_w = (i1["core"][die] - i0["core"][die]) / 1e6 / idle_dt
                # run window
                r0 = rapl()
                s0 = stat_snap()
                run = subprocess.run(["./bin/bench_%s_k%d" % (be, k), str(steps), "1", str(cpu), str(fold), str(SEED + rep)],
                                     cwd=HERE, capture_output=True, text=True, check=True)
                s1 = stat_snap()
                r1 = rapl()
                res = json.loads(run.stdout.strip().splitlines()[-1])
                dt = (r1["t"] - r0["t"]) / 1e9
                e_core = r1["core"][die] - r0["core"][die]
                rec = {"type": "cell", "mode": mode, "rep": rep, "k": k, "backend": be, "fold": fold,
                       "steps": res["steps"], "ns": res["ns"], "ns_per_step": res["ns_per_step"],
                       "on_curve": res["on_curve"], "freq_khz_start": res["freq_khz_start"],
                       "freq_khz_end": res["freq_khz_end"],
                       "idle_window_s": idle_dt, "idle_core_w": idle_w,
                       "run_window_s": dt, "core_energy_uj": e_core,
                       "pkg_energy_uj": r1["pkg"][die] - r0["pkg"][die],
                       "core_energy_all_dies_uj": [r1["core"][d] - r0["core"][d] for d in range(4)],
                       "cpu_busy": cpu_busy(cpu, s0, s1), "sibling_busy": cpu_busy(sibling, s0, s1),
                       "loadavg": open("/proc/loadavg").read().strip().split()[0]}
                out.write(json.dumps(rec) + "\n")
                out.flush()
                print("%-8s rep%d k=%d %-10s fold=%d  ns/step %7.2f  idle %.2f W  E %.3f J  sib_busy %.2f" % (
                    mode, rep, k, be, fold, res["ns_per_step"], idle_w, e_core / 1e6, rec["sibling_busy"]), flush=True)


if __name__ == "__main__":
    main()
