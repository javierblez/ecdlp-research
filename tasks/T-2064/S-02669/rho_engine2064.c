/* Plain distinguished-point rho over y^2 = x^3 + a x + b, prime order r, p < 2^40.
 *
 * Written from scratch for T-2064. No automorphism is used: the curves carry
 * j = -32768, so Aut(E) = {+-1} only and the walk never folds.
 *
 * Per solve it reports parallel rounds, total additions, DP table entries,
 * cap restarts, useless collisions, degenerate events and the recovered scalar.
 *
 * Build: cc -O2 -o rho2064 rho2064.c
 * Run:   rho2064 p a b r Px Py J DB w capmult reps seed
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

#define JMAX   1024
#define WMAX   256
#define TBITS  16
#define TSIZE  (1u << TBITS)

static u64 P_, A_, B_, R_;

static inline u64 mulp(u64 x, u64 y){ return (u64)(((u128)x * y) % P_); }
static inline u64 addp(u64 x, u64 y){ u64 s = x + y; return s >= P_ ? s - P_ : s; }
static inline u64 subp(u64 x, u64 y){ return x >= y ? x - y : x + P_ - y; }
static inline u64 addr(u64 x, u64 y){ u64 s = x + y; return s >= R_ ? s - R_ : s; }
static inline u64 subr(u64 x, u64 y){ return x >= y ? x - y : x + R_ - y; }
static inline u64 mulr(u64 x, u64 y){ return (u64)(((u128)x * y) % R_); }

static u64 powm(u64 b, u64 e, u64 m){
    u64 r = 1; b %= m;
    while(e){ if(e & 1) r = (u64)(((u128)r * b) % m); b = (u64)(((u128)b * b) % m); e >>= 1; }
    return r;
}
static inline u64 invp(u64 a){ return powm(a, P_ - 2, P_); }
static inline u64 invr(u64 a){ return powm(a, R_ - 2, R_); }

static inline u64 sm64(u64 x){
    x += 0x9e3779b97f4a7c15ULL;
    u64 z = x;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int ec_add(u64 x1, u64 y1, u64 x2, u64 y2, u64 *xo, u64 *yo){
    if(x1 == x2) return 0;
    u64 l = mulp(subp(y2, y1), invp(subp(x2, x1)));
    u64 x3 = subp(subp(mulp(l, l), x1), x2);
    *yo = subp(mulp(l, subp(x1, x3)), y1);
    *xo = x3; return 1;
}
static int ec_dbl(u64 x1, u64 y1, u64 *xo, u64 *yo){
    if(y1 == 0) return 0;
    u64 l = mulp(addp(mulp(mulp(x1,x1),3), A_), invp(addp(y1,y1)));
    u64 x3 = subp(mulp(l,l), addp(x1,x1));
    *yo = subp(mulp(l, subp(x1,x3)), y1);
    *xo = x3; return 1;
}
static void ec_mul(u64 k, u64 xi, u64 yi, u64 *xo, u64 *yo, int *inf){
    u64 rx=0, ry=0; int rinf = 1;
    u64 qx = xi, qy = yi; int qinf = 0;
    while(k){
        if(k & 1){
            if(rinf){ rx = qx; ry = qy; rinf = qinf; }
            else if(!qinf){
                if(rx == qx){
                    if((rx == qx) && ((ry + qy) % P_ == 0)) rinf = 1;
                    else { u64 nx, ny; if(!ec_dbl(rx, ry, &nx, &ny)) rinf = 1; else { rx = nx; ry = ny; } }
                } else { u64 nx, ny; ec_add(rx, ry, qx, qy, &nx, &ny); rx = nx; ry = ny; }
            }
        }
        if(!qinf){ u64 nx, ny; if(!ec_dbl(qx, qy, &nx, &ny)) qinf = 1; else { qx = nx; qy = ny; } }
        k >>= 1;
    }
    *xo = rx; *yo = ry; *inf = rinf;
}

static u64 tkey[TSIZE], tyy[TSIZE], tal[TSIZE], tbe[TSIZE];
static uint8_t tused[TSIZE];

static inline u64 hx(u64 x){ return sm64(x ^ 0xd1b54a32d192ed03ULL); }

/* jump table */
static u64 jx[JMAX], jy[JMAX], jm[JMAX], jn[JMAX];

/* walkers */
static u64 wx[WMAX], wy[WMAX], wa[WMAX], wb[WMAX];
static u64 wtl[WMAX];
static u64 den[WMAX], pre[WMAX+1], invs[WMAX];
static int widx[WMAX];

int main(int argc, char **argv){
    if(argc < 13){ fprintf(stderr, "usage: rho2064 p a b r Px Py J DB w capmult reps seed\n"); return 2; }
    P_ = strtoull(argv[1],0,10); A_ = strtoull(argv[2],0,10); B_ = strtoull(argv[3],0,10);
    R_ = strtoull(argv[4],0,10);
    u64 Px = strtoull(argv[5],0,10), Py = strtoull(argv[6],0,10);
    int J = atoi(argv[7]), DB = atoi(argv[8]), W = atoi(argv[9]);
    double capmult = atof(argv[10]);
    int reps = atoi(argv[11]);
    u64 seed0 = strtoull(argv[12],0,10);
    if(J > JMAX || W > WMAX){ fprintf(stderr, "J or W too large\n"); return 2; }

    u64 dpmask = (DB >= 64) ? ~0ULL : ((1ULL << DB) - 1);
    u64 cap = (u64)(capmult * (double)(1ULL << DB));
    if(cap < 2) cap = 2;

    for(int rep = 0; rep < reps; rep++){
        u64 sd = sm64(seed0 ^ (0x9e37ULL * (u64)(rep + 1)));
        /* target */
        u64 ktrue = 1 + sm64(sd ^ 0xabcd1234ULL) % (R_ - 1);
        u64 Qx, Qy; int qinf;
        ec_mul(ktrue, Px, Py, &Qx, &Qy, &qinf);
        if(qinf){ printf("0 0 0 0 0 0 0 0 1\n"); continue; }

        /* jump table: M_i = m_i P + n_i Q */
        for(int i = 0; i < J; i++){
            u64 s1 = sm64(sd ^ (0x51ULL + 7919ULL*(u64)i));
            u64 s2 = sm64(sd ^ (0x77ULL + 104729ULL*(u64)i));
            u64 m = 1 + s1 % (R_ - 1), n = 1 + s2 % (R_ - 1);
            u64 ax, ay, bx2, by2; int i1, i2;
            ec_mul(m, Px, Py, &ax, &ay, &i1);
            ec_mul(n, Qx, Qy, &bx2, &by2, &i2);
            u64 cx, cy;
            if(i1){ cx = bx2; cy = by2; }
            else if(i2){ cx = ax; cy = ay; }
            else if(ax == bx2){ if(!ec_dbl(ax, ay, &cx, &cy)){ cx = ax; cy = ay; } }
            else ec_add(ax, ay, bx2, by2, &cx, &cy);
            jx[i] = cx; jy[i] = cy; jm[i] = m; jn[i] = n;
        }

        memset(tused, 0, sizeof(tused));
        u64 entries = 0, adds = 0, rounds = 0, caprst = 0, useless = 0, degen = 0;
        u64 kout = 0; int solved = 0;

        for(int i = 0; i < W; i++){
            u64 s1 = sm64(sd ^ (0x1111ULL + 31ULL*(u64)i));
            u64 s2 = sm64(sd ^ (0x2222ULL + 37ULL*(u64)i));
            wa[i] = 1 + s1 % (R_ - 1); wb[i] = 1 + s2 % (R_ - 1);
            u64 ax, ay, bx2, by2; int i1, i2;
            ec_mul(wa[i], Px, Py, &ax, &ay, &i1);
            ec_mul(wb[i], Qx, Qy, &bx2, &by2, &i2);
            if(i1){ wx[i] = bx2; wy[i] = by2; }
            else if(i2){ wx[i] = ax; wy[i] = ay; }
            else if(ax == bx2){ if(!ec_dbl(ax, ay, &wx[i], &wy[i])){ wx[i] = ax; wy[i] = ay; } }
            else ec_add(ax, ay, bx2, by2, &wx[i], &wy[i]);
            wtl[i] = 0;
        }

        /* absolute safety bound: 400 * sqrt(r) additions */
        u64 addcap;
        { double x = (double)R_, t = x; for(int it = 0; it < 100; it++) t = 0.5*(t + x/t); addcap = (u64)(400.0 * t); }

        while(!solved && adds < addcap){
            rounds++;
            for(int i = 0; i < W; i++){
                int jj = (int)(hx(wx[i]) % (u64)J);
                widx[i] = jj;
                if(wx[i] == jx[jj]){ den[i] = 0; }
                else den[i] = subp(jx[jj], wx[i]);
            }
            /* batch inverse of the nonzero denominators */
            pre[0] = 1; int cnt = 0;
            for(int i = 0; i < W; i++){ if(den[i]){ pre[cnt+1] = mulp(pre[cnt], den[i]); cnt++; } }
            if(cnt){
                u64 acc = invp(pre[cnt]);
                int c2 = cnt;
                for(int i = W-1; i >= 0; i--){
                    if(!den[i]) continue;
                    c2--;
                    invs[i] = mulp(acc, pre[c2]);
                    acc = mulp(acc, den[i]);
                }
            }
            for(int i = 0; i < W; i++){
                adds++;
                int jj = widx[i];
                if(!den[i]){ /* degenerate: restart this walker */
                    degen++;
                    u64 s1 = sm64(wx[i] ^ wy[i] ^ (0x5151ULL + adds));
                    u64 s2 = sm64(wa[i] ^ wb[i] ^ (0x6262ULL + adds));
                    wa[i] = 1 + s1 % (R_ - 1); wb[i] = 1 + s2 % (R_ - 1);
                    u64 ax, ay, bx2, by2; int i1, i2;
                    ec_mul(wa[i], Px, Py, &ax, &ay, &i1);
                    ec_mul(wb[i], Qx, Qy, &bx2, &by2, &i2);
                    if(i1){ wx[i] = bx2; wy[i] = by2; }
                    else if(i2){ wx[i] = ax; wy[i] = ay; }
                    else if(ax == bx2){ wx[i] = ax; wy[i] = ay; }
                    else ec_add(ax, ay, bx2, by2, &wx[i], &wy[i]);
                    wtl[i] = 0;
                    continue;
                }
                u64 l = mulp(subp(jy[jj], wy[i]), invs[i]);
                u64 x3 = subp(subp(mulp(l,l), wx[i]), jx[jj]);
                u64 y3 = subp(mulp(l, subp(wx[i], x3)), wy[i]);
                wx[i] = x3; wy[i] = y3;
                wa[i] = addr(wa[i], jm[jj]); wb[i] = addr(wb[i], jn[jj]);
                wtl[i]++;

                if((x3 & dpmask) == 0){
                    u64 h = hx(x3) & (TSIZE - 1);
                    while(tused[h] && tkey[h] != x3) h = (h + 1) & (TSIZE - 1);
                    if(tused[h]){
                        /* the table is keyed on x, so a hit is either the same point or its
                         * negation; the stored y tells which, and each case has its own relation */
                        u64 num, den2;
                        if(tyy[h] == y3){ num = subr(wa[i], tal[h]); den2 = subr(tbe[h], wb[i]); }
                        else            { num = subr(0, addr(tal[h], wa[i])); den2 = addr(tbe[h], wb[i]); }
                        if(den2 == 0 || num == 0) useless++;
                        else { kout = mulr(num, invr(den2)); solved = 1; }
                    } else {
                        tused[h] = 1; tkey[h] = x3; tyy[h] = y3;
                        tal[h] = wa[i]; tbe[h] = wb[i]; entries++;
                    }
                    wtl[i] = 0;
                } else if(wtl[i] >= cap){
                    caprst++;
                    u64 s1 = sm64(wx[i] ^ (0x7171ULL + adds));
                    u64 s2 = sm64(wy[i] ^ (0x8282ULL + adds));
                    wa[i] = 1 + s1 % (R_ - 1); wb[i] = 1 + s2 % (R_ - 1);
                    u64 ax, ay, bx2, by2; int i1, i2;
                    ec_mul(wa[i], Px, Py, &ax, &ay, &i1);
                    ec_mul(wb[i], Qx, Qy, &bx2, &by2, &i2);
                    if(i1){ wx[i] = bx2; wy[i] = by2; }
                    else if(i2){ wx[i] = ax; wy[i] = ay; }
                    else if(ax == bx2){ wx[i] = ax; wy[i] = ay; }
                    else ec_add(ax, ay, bx2, by2, &wx[i], &wy[i]);
                    wtl[i] = 0;
                }
                if(solved) break;
            }
            if(entries > (TSIZE >> 1)) break;
        }
        int ok = solved && (kout == ktrue);
        printf("%d %llu %llu %llu %llu %llu %llu %llu %d\n",
               ok, (unsigned long long)kout, (unsigned long long)rounds,
               (unsigned long long)adds, (unsigned long long)entries,
               (unsigned long long)caprst, (unsigned long long)useless,
               (unsigned long long)degen, solved);
        fflush(stdout);
    }
    return 0;
}
