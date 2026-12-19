import json,gzip,base64
raw=json.load(open("raw.json"))
cur={}
import os
for b in (24,32,40,48):
    cur[b]=[{k:c[k] for k in ("p","b","r","P")} for c in json.load(open(f"curves{b}.json"))[:8]]
cols=["b","curve","w","inst","n","m_ok","m_exact","m_adds","m_pre","m_tab","m_enum","m_peak","m_tried","m_splits","m_itrue","m_true","m_before","m_full","r_ok","r_walk","r_ops","r_restarts","r_dps","r_db","r_aborts","r_J"]
rows=sorted([[x[c] for c in cols] for x in raw])
d={"cols":cols,"curves":{str(b):cur[b] for b in cur},"rows":rows}
s=base64.b64encode(gzip.compress(json.dumps(d,separators=(",",":")).encode(),9)).decode()
open("data.b64","w").write(s);print(len(rows),len(s))
