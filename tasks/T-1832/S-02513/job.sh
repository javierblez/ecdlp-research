#!/bin/zsh
# usage: job.sh BITS K PSI W FIRST LAST ; negation walk (var 2, A=2), J=256, index+1 escape, lags 2-4, DP density psi = (DP spacing)/sqrt(r) per instance, trail cap 40*spacing, censor 30 sqrt(r)
cd "$(dirname "$0")"
PSI=$3 UNITAG=0 LWIN=4 CAPX=30 ./rho80 instances$1.txt $5 $6 2 256 2 $4 out/b$1_k$2_w$4_$5.txt
