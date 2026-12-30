from pathlib import Path
w=Path(__file__).resolve().parents[1]
file=w/'ref-upper-degree/replay.py'
exec(compile(file.read_text().split('for h in (F(29,4),F(0)):')[0],str(file),'exec'),globals())
def res(v):
 P=prep(v)
 return Counter({(c,y.replace(str(c),'',1)):t-P[y.replace(str(c),'',1)]for (c,y),t in v.items()if c>=0 and t>P[y.replace(str(c),'',1)]})
U=[('01234'.replace(str(i),'')) for i in A]
if __name__=='__main__':
 for l in range(153,187):
    v=base(2,2)[l]
    print(l, 'skip',[(y,str(x)) for (c,y),x in v.items()if c<0 and x], 'res',[(c,y,str(x))for (c,y),x in sorted(res(v).items())])
