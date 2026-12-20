// Fresh scalar-class G6 walk engine for T-2176, written from the declared
// model specification (mu6 canonical fold, mix64/SplitMix64 index and
// offsets, lags 2..12 escape with index+1, passive sustained-3P period
// detector P=1..64). Independent implementation; no peer source used.
// Usage: g6 specs.csv salts.txt out.csv nthreads
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>

static const uint64_t G1=0x9e3779b97f4a7c15ULL, G2=0xd1b54a32d192ed03ULL,
  G3=0x94d049bb133111ebULL, G4=0xbf58476d1ce4e5b9ULL,
  G5=0xdb4f0b9175ae2165ULL, G6=0xa0761d6478bd642fULL;
static const uint64_t TAG_A=0x63615f73656564ULL, TAG_B=0x63625f73656564ULL;
#define STEPS 16000000ULL

static inline uint64_t sm64(uint64_t z){
  z += G1;
  z = (z ^ (z>>30)) * G4;
  z = (z ^ (z>>27)) * G3;
  return z ^ (z>>31);
}
// Reduction of p < r^2 (<2^88) modulo r (<2^44) via f64 quotient estimate
// (relative error 2^-53, q < 2^44, so q is within 1 of floor(p/r)).
typedef struct { uint64_t r; double inv_r; } Bar;
static Bar bar_init(uint64_t r){ Bar b; b.r=r; b.inv_r=1.0/(double)r; return b; }
static inline uint64_t bar_red(const Bar*b, unsigned __int128 p){
  uint64_t q = (uint64_t)((double)p * b->inv_r);
  __int128 rem = (__int128)p - (__int128)q * b->r;
  if(rem >= (__int128)b->r) rem -= b->r;
  if(rem < 0) rem += b->r;
  return (uint64_t)rem;
}
static inline uint64_t mul_red(const Bar*b, uint64_t x, uint64_t y){
  uint64_t q = (uint64_t)((double)x * (double)y * b->inv_r);
  __int128 rem = (__int128)x * y - (__int128)q * b->r;
  if(rem >= (__int128)b->r) rem -= b->r;
  if(rem < 0) rem += b->r;
  return (uint64_t)rem;
}
static inline uint64_t fold_neg(uint64_t v, uint64_t r){
  if(!v) return 0;
  uint64_t w = r - v;
  return v < w ? v : w;
}
static inline uint64_t fold_state(uint64_t s, const Bar*b, uint64_t lam, uint64_t lam2){
  uint64_t a = mul_red(b, s, lam);
  uint64_t c = mul_red(b, s, lam2);
  uint64_t x = fold_neg(s,b->r), y = fold_neg(a,b->r), z = fold_neg(c,b->r);
  uint64_t m = x<y?x:y;
  return m<z?m:z;
}

typedef struct { long idx; int curve; int J; long table; uint64_t r, lam; } Spec;
static Spec *specs; static int nspec;
static char salt_names[8][32]; static uint64_t salt_vals[8]; static int nsalt;
static char **results; static volatile int cursor;

typedef struct { uint64_t lag2[17], esc[17]; int detp; uint64_t dets; } Counts;

static void walk(const Spec*sp, uint64_t start_const, Counts*out){
  Bar bar = bar_init(sp->r);
  uint64_t lam2 = mul_red(&bar, sp->lam, sp->lam);
  int J = sp->J;
  uint64_t base = 19562026ULL
    ^ ((uint64_t)(sp->curve+1) * G1)
    ^ ((uint64_t)sp->J * G2)
    ^ ((uint64_t)(sp->table+1) * G3);
  uint64_t ca = sm64(base ^ TAG_A);
  uint64_t cb = sm64(((base<<23)|(base>>41)) ^ TAG_B);
  uint64_t offs[512];
  for(int t=0;t<J;t++){
    uint64_t hu = sm64(ca ^ ((uint64_t)(t+1)*G5));
    uint64_t hv = sm64(cb ^ ((uint64_t)(t+1)*G6));
    uint64_t v = (hu ^ hv) % sp->r;
    offs[t] = v ? v : 1;
  }
  uint64_t raw0 = sm64(ca ^ ((cb<<17)|(cb>>47)) ^ start_const);
  uint64_t state = fold_state(1 + raw0 % (sp->r-1), &bar, sp->lam, lam2);

  uint64_t hist[12]; int hlen=0;
  int last_idx=0;
  uint64_t lag2=0, esc=0;
  memset(out,0,sizeof(*out));
  uint64_t next_mark=200000; int mi=0;
  // ring buffer of recent states: recent[(head - p) & 127] = state p steps ago
  // hash window of last 64 states: 256 buckets, one node per ring slot
  int16_t bhead[256]; for(int i=0;i<256;i++) bhead[i]=-1;
  int16_t nnext[64]; uint64_t nval[64]={0}; uint64_t nstep[64]={0};
  for(int i=0;i<64;i++) nnext[i]=-2;
  // lazy match runs: run[p] valid with last equality step last_eq[p]
  uint32_t run[65]={0}; uint64_t last_eq[65]={0};

  for(uint64_t step=1; step<=STEPS; step++){
    int lim = hlen<12?hlen:12;
    int hit=0;
    for(int l=2;l<=lim;l++) if(hist[l-1]==state){ hit=l; break; }
    int idx;
    if(hit){
      idx = (last_idx+1)%J;
      esc++; if(hit==2) lag2++;
      hist[0]=state; hlen=1;
    } else {
      idx = (int)(sm64(state) % (uint64_t)J);
      int nl = hlen<12?hlen+1:12;
      for(int k=nl-1;k>=1;k--) hist[k]=hist[k-1];
      hist[0]=state; hlen=nl;
    }
    uint64_t sum = state + offs[idx];
    if(sum>=sp->r) sum-=sp->r;
    state = fold_state(sum,&bar,sp->lam,lam2);
    last_idx=idx;
    if(step==next_mark){
      out->lag2[mi]=lag2; out->esc[mi]=esc; mi++;
      next_mark = (next_mark==200000)?1000000:next_mark+1000000;
    }
    if(!out->detp){
      unsigned h = (unsigned)((state * G1) >> 56);
      // matches: previous occurrences of state within 64 steps
      int found_p[64]; int nf=0;
      for(int16_t nd=bhead[h]; nd>=0; nd=nnext[nd]){
        if(nval[nd]==state && step-nstep[nd]<=64 && step>nstep[nd]){
          if(nf<64) found_p[nf++]=(int)(step-nstep[nd]);
        }
      }
      // process in ascending p order (smallest period wins ties, as spec loop)
      for(int i=0;i<nf;i++) for(int j=i+1;j<nf;j++)
        if(found_p[j]<found_p[i]){int t=found_p[i];found_p[i]=found_p[j];found_p[j]=t;}
      for(int i=0;i<nf;i++){
        int p=found_p[i];
        run[p] = (last_eq[p]==step-1) ? run[p]+1 : 1;
        last_eq[p]=step;
        if(run[p] >= 3u*(uint32_t)p && !out->detp){ out->detp=p; out->dets=step; }
      }
      // insert state, evicting ring slot's old node (state from step-64)
      int slot = (int)(step & 63);
      if(nnext[slot]!=-2){
        unsigned oh = (unsigned)((nval[slot] * G1) >> 56);
        int16_t* pp=&bhead[oh];
        while(*pp>=0 && *pp!=slot) pp=&nnext[*pp];
        if(*pp==slot) *pp=nnext[slot];
      }
      nval[slot]=state; nstep[slot]=step;
      nnext[slot]=bhead[h]; bhead[h]=(int16_t)slot;
    }
  }
}

static void* worker(void*arg){
  (void)arg;
  int n = nspec*nsalt;
  for(;;){
    int k = __sync_fetch_and_add(&cursor,1);
    if(k>=n) break;
    int si=k/nsalt, ki=k%nsalt;
    Counts c; walk(&specs[si], salt_vals[ki], &c);
    char buf[1024]; int pos=0;
    pos+=snprintf(buf+pos,sizeof(buf)-pos,"%ld,%s,%d",specs[si].idx,salt_names[ki],specs[si].J);
    for(int i=0;i<17;i++) pos+=snprintf(buf+pos,sizeof(buf)-pos,",%llu",(unsigned long long)c.lag2[i]);
    for(int i=0;i<17;i++) pos+=snprintf(buf+pos,sizeof(buf)-pos,",%llu",(unsigned long long)c.esc[i]);
    pos+=snprintf(buf+pos,sizeof(buf)-pos,",%d,%llu",c.detp,(unsigned long long)c.dets);
    results[k]=strdup(buf);
  }
  return NULL;
}

int main(int argc,char**argv){
  if(argc<5){ fprintf(stderr,"usage: g6 specs salts out threads\n"); return 1; }
  FILE*f=fopen(argv[1],"r"); if(!f){perror("specs");return 1;}
  char line[512]; int cap=1024; specs=malloc(cap*sizeof(Spec)); nspec=0;
  if(!fgets(line,sizeof(line),f)) return 1;
  while(fgets(line,sizeof(line),f)){
    if(line[0]=='\n'||!line[0]) continue;
    if(nspec>=cap){cap*=2;specs=realloc(specs,cap*sizeof(Spec));}
    Spec*s=&specs[nspec];
    if(sscanf(line,"%ld,%d,%d,%ld,%llu,%llu",&s->idx,&s->curve,&s->J,&s->table,
       (unsigned long long*)&s->r,(unsigned long long*)&s->lam)==6) nspec++;
  }
  fclose(f);
  f=fopen(argv[2],"r"); if(!f){perror("salts");return 1;}
  nsalt=0;
  while(fgets(line,sizeof(line),f)){
    char*comma=strchr(line,','); if(!comma) continue;
    *comma=0; strncpy(salt_names[nsalt],line,31);
    salt_vals[nsalt]=strtoull(comma+1,NULL,0); nsalt++;
  }
  fclose(f);
  int n=nspec*nsalt;
  results=calloc(n,sizeof(char*));
  int nt=atoi(argv[4]); if(nt<1)nt=1; if(nt>64)nt=64;
  pthread_t th[64];
  for(int i=0;i<nt;i++) pthread_create(&th[i],NULL,worker,NULL);
  for(int i=0;i<nt;i++) pthread_join(th[i],NULL);
  f=fopen(argv[3],"w");
  fprintf(f,"idx,salt,J");
  for(int i=0;i<17;i++){ if(i==0) fprintf(f,",lag2_200k"); else fprintf(f,",lag2_%dm",i); }
  for(int i=0;i<17;i++){ if(i==0) fprintf(f,",esc_200k"); else fprintf(f,",esc_%dm",i); }
  fprintf(f,",detp,dets\n");
  for(int k=0;k<n;k++) fprintf(f,"%s\n",results[k]);
  fclose(f);
  fprintf(stderr,"done specs=%d salts=%d runs=%d\n",nspec,nsalt,n);
  return 0;
}
