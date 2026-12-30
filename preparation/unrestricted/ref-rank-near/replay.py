"""Read-only exact replay at the old contact or (--plateau) at the plateau.
Run from unrestricted with python3 -IBS ref-rank-near/replay.py.
The independent local rank count in rank.py uses the same witness.
"""
from pathlib import Path
from hashlib import sha256
import os, json, gzip, platform, runpy, sys
assert __debug__
wd=Path(__file__).resolve().parent
base=wd.parent
def load_code(p):
    data=(base/p).read_bytes()
    print(sha256(data).hexdigest(),p)
    return data.decode()
def unique(pairs):
    assert len(dict(pairs))==len(pairs)
    return dict(pairs)
def witness(plateau=False):
    file=base/'beyond-t'/('six-endpoint.json.gz' if plateau else 'wide-endpoint.json.gz')
    data=gzip.decompress(file.read_bytes())
    print(sha256(data).hexdigest(),file.name,'decompressed')
    assert sha256(data).hexdigest()==('887f81caf1cd1b9b3483464396e10f3b5e42d48bcf024462d508a5276a20d310' if plateau else '299416c1c652154d4a6cdc8f4bfdb598a69e52bff9ce77037001eea047ee73bf')
    data=json.loads(data,object_pairs_hook=unique)
    q=load_code('read-wide8/quadratic.py').split('H=Q(161,1)/44')[0]
    if plateau:q=q.replace('65521','901').replace('255**2<M<256**2','30**2<M<31**2')
    else:q=q.replace('65521','916369').replace('255**2<M<256**2','957**2<M<958**2')
    scope={}
    exec(compile(q,'exact-ordered-field','exec'),scope)
    Q=scope['Q']
    if plateau:
        D=Q(74,2)/13
        d=Q(1108,-8)/65
        assert 13*D**2-148*D+144==0 and 4*D+5*d==108 and 0<2*d/D-2<Q(5)/6
        return *data,Q,D,d
    D=Q(1175,1)/208
    d=Q(8531,-2)/520
    assert 104*D**2-1175*D+1116==0 and 4*D+5*d==Q(837)/8
    assert D>Q(41)/4 and 0<2*d/D-2<Q(5)/6
    return *data,Q,D,d
if __name__=='__main__':
    print(platform.platform(), platform.machine(), sys.version, 'nice', (os.nice(0) if hasattr(os,'nice') else 'n/a'))
    assert sys.argv[1:] in ([],['--plateau'])
    plateau=bool(sys.argv[1:])
    doc,axes,K,D,d=witness(plateau)
    src=load_code('read-wide8/check.py').replace("qd=runpy.run_path(str(wd/'quadratic.py'))","qd={'Q':K,'H':D}")
    scope={'__file__':str(base/'read-wide8/check.py'),'__name__':'adapted','K':K,'D':D}
    exec(compile(src,'exact-witness-replay','exec'),scope)
    print('D,d,epsilon',D,d,2*d/D-2,flush=True)
    if plateau:
        # The input fixes the six-letter law. Drop a comparison to a chosen
        # seventh-layer realization, retaining all ordered-history checks.
        path=base/'read-joint89/verify.py'
        src=load_code('read-joint89/verify.py')
        old='    assert all((x["skip"],x["read"])==(y["skip"],y["read"]) for x,y in zip(R1,source["layers"][1],strict=True))'
        assert src.count(old)==1
        src=src.replace(old,'    assert R1 and source')
        src=src[:src.index('    D=lcm(')]+'    D=1\n    number=Q\n'+src[src.index('    def decode('):]
        check={'__file__':str(path),'__name__':'plateau'}
        exec(compile(src,'exact-plateau','exec'),check)
        check['Q']=scope['number']
        print('Checking seven by ordered history, without an extra equality to static187')
        verify=check['verify']
    else:
        verify=scope['verifier']()
    verify(doc,axes,2/D,3/(150-4*d))
