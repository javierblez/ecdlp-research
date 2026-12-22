import base64,json,lzma,os,subprocess,sys,tempfile
H=os.path.dirname(os.path.abspath(__file__))
F=json.loads(lzma.decompress(base64.b85decode(open(os.path.join(H,'bundle_t7338.b85'),'rb').read())).decode())
if '--extract' in sys.argv:
 i=sys.argv.index('--extract'); out=sys.argv[i+1] if len(sys.argv)>i+1 else os.getcwd()
 os.makedirs(out,exist_ok=True)
 for n,t in F.items(): open(os.path.join(out,n),'w',encoding='utf-8',newline='\n').write(t)
 print('extracted',len(F),'files to',out); sys.exit(0)
with tempfile.TemporaryDirectory() as d:
 for n,t in F.items(): open(os.path.join(d,n),'w',encoding='utf-8',newline='\n').write(t)
 sys.exit(subprocess.run([sys.executable,os.path.join(d,'verify_t7338.py')],cwd=d).returncode)
