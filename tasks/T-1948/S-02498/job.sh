#!/bin/zsh
# usage: job.sh W DB FIRST LAST ; 40 bits, order-6 class walk (var 1), J=256, class-functional escape (index+1, ESC=2), lags 2-4, cap 30 sqrt(r)
cd "$(dirname "$0")"
UNITAG=0 DBO=$2 LWIN=4 CAPX=30 ./rho80 instances40.txt $3 $4 1 256 2 $1 out/w$1_d$2_$3.txt
