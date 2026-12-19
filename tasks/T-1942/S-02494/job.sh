#!/bin/zsh
# usage: job.sh CURVE S0 S1 DB -> res/r_DB_CURVE_S0.txt ; J=256, m in {1,2,4,8,16,32}, escape 0=random different 1=index+1
cd "$(dirname "$0")"
./rho90 curves.txt $1 $2 $3 $4 res/r_$4_$1_$2.txt 1942
