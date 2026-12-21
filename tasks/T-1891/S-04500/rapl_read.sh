#!/bin/sh
# Print one line: wall-clock ns, then energy_uj of the four "core" domains and the four dies.
# Read-only: this script only reads /sys/class/powercap. It is run through sudo for that purpose.
t=$(date +%s%N)
printf '%s' "$t"
for d in 0 1 2 3; do printf ' %s' "$(cat /sys/class/powercap/intel-rapl:$d:0/energy_uj)"; done
for d in 0 1 2 3; do printf ' %s' "$(cat /sys/class/powercap/intel-rapl:$d/energy_uj)"; done
printf '\n'
