import os,sys
sys.argv=['verify_t2149.py','--produce']
p=os.path.join(os.path.dirname(os.path.abspath(__file__)),'verify_t2149.py')
exec(compile(open(p,encoding='ascii').read(),p,'exec'),{'__name__':'__main__','__file__':p})
