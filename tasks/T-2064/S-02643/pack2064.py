import csv, json, lzma, base64, os
HERE='ecdlp_work/T-2064'
cfg=json.load(open(HERE+'/configs2064.json'))['cells']
rows=list(csv.DictReader(open(HERE+'/rows2064.tsv'),delimiter='\t'))
print('rows',len(rows),'solved',sum(int(r['solved']) for r in rows),'ok',sum(int(r['ok']) for r in rows))
for f in ['k','adds','rounds','entries','dps','useless','capped','degen']:
 v=[int(r[f]) for r in rows]; print(f,min(v),max(v))
rows.sort(key=lambda r:(int(r['cell']),int(r['curve']),int(r['rep'])))
buf=bytearray()
for r in rows:
 degen=int(r['degen']); assert degen in (0,1)
 flags=(1 if int(r['solved']) else 0)|(2 if int(r['ok']) else 0)|(4 if degen else 0)
 k=int(r['k']); adds=int(r['adds']); ent=int(r['entries']); cap=int(r['capped'])
 assert k < (1<<40) and adds < (1<<24) and ent < 65536 and cap < 65536 and int(r['useless'])==0
 buf += bytes((int(r['bits']), int(r['cell']), int(r['curve']), int(r['rep']), flags))
 buf += k.to_bytes(5,'little') + adds.to_bytes(3,'little') + ent.to_bytes(2,'little') + cap.to_bytes(2,'little')
raw=bytes(buf); assert len(raw)==len(rows)*17
comp=lzma.compress(raw,preset=9); b85=base64.b85encode(comp)
open(HERE+'/rows2064.lzma.b85','wb').write(b85)
print('raw',len(raw),'lzma',len(comp),'b85',len(b85))
