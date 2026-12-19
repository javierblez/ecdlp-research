import csv, lzma, base64, os
HERE='ecdlp_work/T-2052'
rows=list(csv.DictReader(open(os.path.join(HERE,'rows2052.tsv')),delimiter='\t'))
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
open(os.path.join(HERE,'rows2052.lzma.b85'),'wb').write(b85)
print('rows',len(rows),'raw',len(raw),'lzma',len(comp),'b85',len(b85))
