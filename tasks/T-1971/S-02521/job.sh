#!/bin/zsh
# usage: job.sh FIRST LAST  (44 bits, G6 class walk var 1, J=256, class-functional index+1 escape ESC=2, DB=10, lag window 12, W=64, cap 30 sqrt(r))
cd "$(dirname "$0")"
DBO=10 LWIN=12 CAPX=30 ./rho60 instances44.txt $1 $2 1 256 2 64 out/c44_$1.txt
