import json, math
# Aggregates stated in T-2176 description (verified packs S-02735/S-02753/S-02748)
deep_min={8:36.55e6,16:42.31e6,32:63.23e6,64:109.71e6,128:570.42e6,256:479.37e6}
deep_frac={32:None,64:29/600,128:3/600,256:3/600,512:0.0}
j32_frac=[0.210,0.217,0.173]; j32_prec=[0.9265,0.9286,0.9123]
tp,fn,fp,tn=215,0,17,3068
prec=tp/(tp+fp); recall=tp/(tp+fn); fp_rate=fp/(fp+tn)
def fit(xs,ys):
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    b=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
    a=my-b*mx; ss=sum((y-(a+b*x))**2 for x,y in zip(xs,ys))
    return a,b,math.sqrt(ss/n)
xs=[math.log2(j) for j in deep_min]; ys=[math.log2(v) for v in deep_min.values()]
a,b,rmse=fit(xs,ys)
# broken: J<=64 and J>=64
lo=[(x,y) for x,y in zip(xs,ys) if x<=6]; hi=[(x,y) for x,y in zip(xs,ys) if x>=6]
a1,b1,r1=fit([p[0] for p in lo],[p[1] for p in lo])
a2,b2,r2=fit([p[0] for p in hi],[p[1] for p in hi])
spread_j64=300.9/109.71
print(json.dumps({"ok":True,"detP6_precision":round(prec,4),"detP6_recall":recall,"nondeep_fp_rate":round(fp_rate,4),
"single_power_slope":round(b,3),"single_rmse_log2":round(rmse,3),
"broken_slope_lo":round(b1,3),"broken_slope_hi":round(b2,3),
"broken_rmse_lo":round(r1,3),"broken_rmse_hi":round(r2,3),
"j64_cohort_spread_fold":round(spread_j64,2),
"j32_frac_range":[min(j32_frac),max(j32_frac)],
"deep_frac_64":round(deep_frac[64],4),"deep_frac_128":deep_frac[128]}))
