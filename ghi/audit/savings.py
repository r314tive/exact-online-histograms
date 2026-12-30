"""Check two embedded distributions. All arithmetic behind the viewer is rational."""
import json,runpy,hashlib
from pathlib import Path
from fractions import Fraction
def table(root):
    source=runpy.run_path(str(root/'papers/series.py'))
    rows,R=source['dist']()
    m=5**15
    a=5*20**14
    assert R==Fraction(81,128)
    result=[[0,m,str(a)]]
    for k,u,p,r in rows:
        assert (u*m).denominator==(p*a).denominator==1 and p/u==r
        result.append([k,int(u*m),str(int(p*a))])
    assert len(result)==8035 and result[-1][0]==30482
    assert all(t[0]<s[0] and t[1]>s[1] and int(t[2])>int(s[2]) for t,s in zip(result,result[1:]))
    with_next=result[1:]+[[30483,0,'0']]
    csv=''.join(f'{t[0]},{t[1]-s[1]}\n' for t,s in zip(result,with_next))
    assert csv.encode()==(root/'tails/words.csv').read_bytes()
    return json.dumps(result,separators=(',',':'))

def verify():
    root=Path(__file__).resolve().parent.parent
    data=(root/'savings.html').read_bytes()
    assert hashlib.sha256(data).hexdigest()=='21a9c51b945d86788677d52ea02d16a9d9b5386f474e2704967c288523306920'
    start=b'<script id="data" type="application/json">'
    assert data.count(start)==1
    assert data.split(start,1)[1].split(b'</script>',1)[0]==table(root).encode()
    assert b'href="papers/occupancy-paths.pdf"' in data
    print('PASS 8035 exact thresholds including zero, both input laws')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    verify()
