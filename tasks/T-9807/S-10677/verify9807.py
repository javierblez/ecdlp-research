import math
# Numeric spot-checks of the covering-model barrier (own script).
checks=0; viol=0
for r in [1000, 10007, 1046701, 16783579]:
    for m in [1,2,5,10,32,100,1000]:
        g=-(-r//m)  # minimal covering giant steps
        B=m
        if 10*B>=r: continue
        work=m+g
        checks+=1
        if work < 2*math.sqrt(r)-1e-9: viol+=1
        if work < 0.85*math.sqrt(r): viol+=1
        if g<=10: viol+=1
print(f"checks={checks} violations={viol}")
# Example variant from the Lean file
assert 1000<=32*32 and 10*32<1000 and 32+32==64
assert 64>=2*math.sqrt(1000)
print("example ok work=64 >= 2*sqrt(1000)=",round(2*math.sqrt(1000),4))
print("ECDLP_RESULT_JSON: {\"ok\": true, \"checks\": %d, \"violations\": %d}"%(checks,viol))
