import os,sys,json,lzma,base64
_d=os.path.dirname(os.path.abspath(__file__))
_s=open(os.path.join(_d,'t2117_bundle.txt'),encoding='ascii').read()
_j=json.loads(lzma.decompress(base64.b85decode(_s)))
_g={'__name__':'__main__','__file__':os.path.abspath(__file__),'ROWS':(None if '--produce' in sys.argv else _j['r']),'__builtins__':__builtins__}
exec(compile(_j['c'],'t2117_core.py','exec'),_g)
