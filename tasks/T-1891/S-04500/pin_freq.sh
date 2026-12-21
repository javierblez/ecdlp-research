#!/bin/sh
# Usage: pin_freq.sh lock | restore
# lock:   pin every CPU policy to its P0 frequency (2400000 kHz) with boost disabled.
# restore: write back the values saved by lock in /tmp/opencode/ecdlp/t1891/root/freq_state.
set -e
STATE=/tmp/opencode/ecdlp/t1891/root/freq_state
SYS=/sys/devices/system/cpu
case "$1" in
  lock)
    : > "$STATE"
    for f in $SYS/cpufreq/policy*/scaling_min_freq $SYS/cpufreq/policy*/scaling_max_freq; do echo "$f $(cat $f)" >> "$STATE"; done
    echo "$SYS/cpufreq/boost $(cat $SYS/cpufreq/boost)" >> "$STATE"
    for f in $SYS/cpufreq/policy*/scaling_max_freq; do echo 2400000 > "$f"; done
    for f in $SYS/cpufreq/policy*/scaling_min_freq; do echo 2400000 > "$f"; done
    echo 0 > $SYS/cpufreq/boost
    ;;
  restore)
    while read -r f v; do echo "$v" > "$f"; done < "$STATE"
    ;;
  *) echo "usage: $0 lock|restore" >&2; exit 2 ;;
esac
