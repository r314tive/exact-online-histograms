"""Rebuild the cubic example in isolation, report dependencies, test local changes."""
from pathlib import Path
import tempfile,hashlib,os,subprocess,re,sys

if not __debug__:raise SystemExit('run Python with assertions enabled')
base=Path(__file__).resolve().parent

mods={
  "Contours": "segConst segId OnSeg.add OnSeg.neg OnSeg.sub OnSeg.mul interiorZero",
  "Roots": "segG crest crestRange strictG rightControl rightLookup rightArc",
  "Directions": "segH normalized meetsFirst Meets.rotate meetsAll",
  "Vertices": "vertexCount distinctVertices gRoots atVertex vertexIff",
  "Kernel": "mixCubic cubicKernel",
  "ThreeRows": "nullOne nullTwoPivot nullTwo nullThreePivot nullThree",
  "Four": "threeHaveExtra zeroCubic pad fourWork boxBound",
  "Rescale": "changeCubic",
  "Simplex": "upDown downUp recover specialIff boxInside inside pullback simplexUpper simplexLower simplexSixteen",
  "Interior": "generalLower interiorBound insideExtra",
  "Monomials": "Cubic.add smallNat smallTriples singleCubic",
  "Fibers": "fiberRoots quarticCompression quarticGenuine",
  "Ordinary": "finiteCubic degreeToCubic Expressible.add Expressible.mul expressConst expressX expressY expressZ cubicToDegree agrees",
  "Minimum": "unpack sizesIff mvMinimum minimumRealEquations",
  "Individual": "Multi.add Multi.mul multiConst multiX multiY multiZ multiShiftX multiShiftY multiShiftZ multiGX multiGY multiJ threeIndividual"
}

changes=[
    ["interiorZero","f t = 0","f t = 1"],
    ["crest","3*r*r = 1","3*r*r = 3"],
    ["crestRange","G x ≤ -G r","G x < -G r"],
    ["strictG","(l : -1 < x)","(l : -1 ≤ x)"],
    ["rightControl","≤ |G y-G z|","< |G y-G z|"],
    ["rightLookup","(hu : |u| ≤ 1)","(hu : |u| ≤ 2)"],
    ["rightArc","Y 0 = 1","Y 0 = -1"],
    ["normalized","Meets 1 u v w","Meets 0 u v w"],
    ["meetsFirst","(ha : a ≠ 0)","(ha : a ≠ 1)"],
    ["meetsAll","∧ d = 0))","∧ d = 1))"],
    ["vertexCount","length = 16","length = 15"],
    ["distinctVertices",": vertices.Nodup",": ¬vertices.Nodup"],
    ["vertexIff","∧ H x y z = 0","∧ H x y z = 1"],
    ["cubicKernel","f = Mix a b c d","f = Mix a b c 0"],
    ["mixCubic","0,d,2*d","0,d,3*d"],
    ["nullOne","a*x + b*y = 0","a*x + b*y = 1"],
    ["nullTwo","a*x+b*y+c*z = 0","a*x+b*y+c*z = 1"],
    ["nullThree","i*x+j*y+k*z+l*t = 0","i*x+j*y+k*z+l*t = 1"],
    ["threeHaveExtra","∧ h x y z = 0","∧ h x y z = 1"],
    ["pad","length < 4","length < 5"],
    ["boxBound","InBox x y z → Ω x y z","Node x y z → Ω x y z"],
    ["changeCubic","X+2*XX*v","X+XX*v"],
    ["upDown","up (down x) = x","up (down x) = x+1"],
    ["simplexUpper","Special 4","Special 3"],
    ["simplexLower",": 4 ≤ n",": 5 ≤ n"],
    ["simplexSixteen","length = 16","length = 17"],
    ["insideExtra","∧ ¬Special x y z","∧ ¬Interior x y z"],
    ["smallTriples","i+j+k ≤ 3","i+j+k ≤ 4"],
    ["singleCubic","i+j+k ≤ 3","i+j+k ≤ 4"],
    ["fiberRoots","G z = 0 := by","G z = 1 := by"],
    ["quarticCompression","∧ J x y z = 0","∧ J x y z = 1"],
    ["quarticGenuine","¬Cubic J","Cubic J"],
    ["degreeToCubic","P.totalDegree ≤ 3","P.totalDegree ≤ 4"],
    ["cubicToDegree","Expressible 3 f","Expressible 2 f"],
    ["agrees","totalDegree ≤ 3","totalDegree ≤ 2"],
    ["mvMinimum","IsLeast (Sizes Ω) 4","IsLeast (Sizes Ω) 3"],
    ["minimumRealEquations","IsLeast (Sizes Interior) 4","IsLeast (Sizes Interior) 5"],
    ["multiShiftX","up x","up (x+1)"],
    ["multiJ","Multi 4 2 2 3","Multi 3 2 2 3"],
    ["threeIndividual","R.totalDegree = 4","R.totalDegree = 3"]
]
flags=['--exitOnPanic','-j1','-t0','-s65536','-DElab.async=false','-DwarningAsError=true']
def reports(t,want):
    found=set()
    for line in t.splitlines():
        p=re.fullmatch(r"'CubicGrid\.([^']+)' depends on axioms: \[([^]]+)\]",line)
        q=re.fullmatch(r"'CubicGrid\.([^']+)' does not depend on any axioms",line)
        if p:
            assert set(p[2].split(', ')) <= {'propext','Quot.sound','Classical.choice'},line
        if p or q:
            name=(p or q)[1]
            assert name not in found,line
            found.add(name)
    assert found==set(want),(found-set(want),set(want)-found)
    print('PASS checked dependency lists',len(found))

def verify(root,core,positive):
    v=subprocess.check_output(['lean','--version'],text=True).strip()
    print(v)
    assert 'version 4.19.0,' in v
    libs=[str(Path(s).resolve()) for s in os.environ['LEAN_PATH'].split(os.pathsep) if s]
    os.environ['LEAN_PATH']=os.pathsep.join([str(root)]+libs)
    def run(*cmd):
        return subprocess.run(['lean',*flags,*cmd],cwd=root,text=True,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    owner={}
    sources={}
    for m,rows in mods.items():
        if core and m in ('Ordinary','Minimum','Individual'):continue
        src=(base/(m+'.lean')).read_bytes()
        s=src.decode()
        assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|partial|sorryAx)\b',s)
        assert re.findall(r'^theorem ([\w.]+)',s,re.M)==rows.split()
        assert not re.search(r'\bset_option\s+(warningAsError|debug|pp\.all)\b',s)
        for n in rows.split():
            assert n not in owner
            owner[n]=m
        sources[m]=s
        print('source',m,len(src),hashlib.sha256(src).hexdigest())
        (root/(m+'.lean')).write_bytes(src)
        r=run('-o',m+'.olean',m+'.lean')
        if r.stdout:print(r.stdout.rstrip())
        assert not r.returncode and (root/(m+'.olean')).is_file(),m
    out='\n'.join('import '+m for m in sources)+'\n\n'
    out+='\n'.join('#print axioms CubicGrid.'+n for n in owner)+'\n'
    (root/'Dependencies.lean').write_text(out)
    r=run('Dependencies.lean')
    print(r.stdout.rstrip())
    assert not r.returncode
    reports(r.stdout,owner)
    count=0
    failed=[]
    for n,old,new in changes:
        if positive:break
        if core and n not in owner:continue
        m=owner[n]
        s=sources[m]
        a=s.index('theorem '+n+' ')
        b=s.find('\n\n',a)
        if b<0:b=len(s)
        assert s[a:b].count(old)==1 and old!=new
        cut=s.index(old,a,b)
        assert old.count('\n')==new.count('\n')==0
        changed=s[:cut]+new+s[cut+len(old):]
        assert changed!=s and len(changed.splitlines())==len(s.splitlines())
        trial=changed[:b+len(new)-len(old)]+'\n\nend CubicGrid\n'
        (root/'Changed.lean').write_text(trial)
        r=run('Changed.lean')
        matches=re.findall(r'^Changed\.lean:(\d+):(\d+): error: (.*)$',r.stdout,re.M)
        if (r.returncode<=0 or not matches) or re.search(r'unknown (identifier|module)|unknown namespace|unexpected token|invalid syntax|timeout|stack overflow|maximum recursion|warning:|panicked|failed to import',r.stdout,re.I):
            failed.append(n)
            print('Invalid control',n,r.returncode,r.stdout[:340])
            continue
        assert s.count('\n',0,a)+1 <= int(matches[0][0]) <= s.count('\n',0,b)+1,(n,matches[0])
        count+=1
        print('PASS rejected',m,n,repr(old),'=>',repr(new),'at',*matches[0])
    assert not failed,failed
    print('PASS verified',len(sources),'modules',len(owner),'theorems',count,'single changes rejected')
if __name__=='__main__':
    args=set(sys.argv[1:])
    if args-{'--core','--positive'}:raise SystemExit('verify.py [--core] [--positive]')
    with tempfile.TemporaryDirectory(prefix='cubic-example-') as td:
        verify(Path(td),'--core' in args,'--positive' in args)
