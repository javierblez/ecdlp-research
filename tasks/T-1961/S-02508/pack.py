import json,gzip,base64
raw=json.load(open("raw_g6.json"))
cols=["b","curve","w","inst","n","m_ok","m_exact","m_adds","m_peak","m_tried","m_full","m_true","m_pre","n_tot","n_ok","g_walk","g_ops","g_ok","g_dps","g_aborts","g_restarts"]
cur={str(b):[{k:c[k] for k in("p","b","r","P")} for c in json.load(open(f"curves{b}.json"))[:8]] for b in (40,48)}
rows=sorted([[x[c] for c in cols] for x in raw])
s=base64.b64encode(gzip.compress(json.dumps({"cols":cols,"curves":cur,"rows":rows},separators=(",",":")).encode(),9)).decode()
open("data.b64","w").write(s);print(len(rows),len(s))
