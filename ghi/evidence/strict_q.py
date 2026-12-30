"""Read-only log coverage check for the D15 standalone checker. Verify its exit code separately.

Local example in this directory
python3 -IBS strict_q.py --concrete kit-orbit1.log
This reads a log and optional reference JSON files. It does not import the kit, execute Lean or
authenticate the log. It models the current ordered batch plan. A changed plan requires review.
"""
import argparse
from collections import Counter
import hashlib,json,re,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.resolve()))
from shape import build

# Partial atoms, concrete contexts, representative contexts, concrete edges, certificate modules.
ROWS={
    '50000':(24288,10692,765,12210,165),
    '22100':(298753,102186,27776,117180,2094),
    '21110':(298753,102186,19364,117180,1832),
    '11111':(298753,102186,1285,117180,2036),
    '31100':(293538,98532,26724,98910,2043),
    '32000':(293538,98532,18601,98910,1789),
    '41000':(87108,33012,6611,33810,567),
}
AX={'propext','Quot.sound','Classical.choice'}
FINALS=['CF6753.Sparse.Horizon.'+n for n in ('simultaneous15','allFifteen','delta15')]
MUTS=['CF6753.Sparse.T50000_10.Mutations.'+n for n in ('scale','wrongHistogram','target','composition','code')]
DEFS=['CF6753.'+n for n in ('Minimax.achieved','Minimax.worst','Policy.excess','Policy.exactThrough','boxLaw','target','Sparse.Horizon.Attained')]
LAYER=['CF6753.Sparse.T50000_10.layer']
BIAS=['CF6753.PrivateCoin.'+n for n in ('spread15','strict15','all_biases','region15','projection15','hidden15','both15','exact_both','full_class','traces15','joint15','exact_triple','spectrum15','open_top15','open_bottom15')]
TS=r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d[+-]\d{4}'
def need(ok,*detail):
    if not ok: raise ValueError(detail)
def graph(c):
    p,_,x,_,amount=ROWS[c]
    result,_=build(c,{'P':p,'representatives':x})
    need(len(result)==amount,'unexpected model size',c)
    return result
def closure(g,names):
    seen=set(names)
    for n in reversed(g):
        if n in seen:seen.update(g[n])
    return len(seen)
def file(c,n):
    return f'kernel/T{c}_10/{n}.lean'+('.gz' if n.startswith('Part') else '')
def plan(cases):
    for c in cases:
        g=graph(c)
        siblings={}
        for name,deps in g.items():
            siblings.setdefault(tuple(deps),[]).append(name)
        done=set()
        for deps,names in siblings.items():
            need(set(deps)<=done,'non-topological model',c)
            done.update(names)
            names.sort(key=lambda s:not s.startswith('Action'))
            # Compared to the first Params, later Params import Tagged and BatchGroups.
            count=closure(g,deps)+(0 if c=='50000' else 2)
            facts=[f'CF6753.Sparse.T{c}_10.win'] if names==['Result'] else []
            yield [file(c,n) for n in names], count, facts, facts
        if c=='50000':
            yield ['tests/Mutations15.lean'],closure(g,['Group']),MUTS,[]
            yield ['LayerIn.lean'],165+13,LAYER,LAYER
    if len(cases)>1:
        # The final closure also adds proofs.Attainment and CF6753.Protocol. No mutations.
        yield ['proofs/Through15.lean'],10526+4,FINALS,FINALS
        yield ['FinalAudit.lean'],10526+5,FINALS,FINALS
        yield ['Bias15.lean'],10526+5+42,BIAS,BIAS
def refs(kit,cases):
    def unique(pairs):
        need(len(dict(pairs))==len(pairs),'duplicate JSON key')
        return dict(pairs)
    total=0
    for c in cases:
        key=f'T{c}_10'
        g=graph(c)
        src=json.loads((kit/'reference'/f'source{c}.json').read_text(),object_pairs_hook=unique)
        need(src.keys()==g.keys() and all(re.fullmatch(r'[0-9a-f]{64}',s) for s in src.values()),'reference roster',c)
        raw=kit/'kernel'/key/'modules.json'
        if raw.exists():
            need(json.loads(raw.read_text())==[[n,v] for n,v in g.items()],'serialized dependency graph',c)
        end=[f'import kernel.{key}.{n}' for n in ('hPAll','hXAll')]
        end+=['namespace CF6753.Sparse.'+key, 'noncomputable section',
              'set_option maxHeartbeats 32000000','set_option maxRecDepth 16384',
              f'theorem win : Horizon.Has (Numeric.vec {" ".join(c)}) 10 := Auto.Coded.done tab w edgeCode _ _ h0 coverhP coverhX',
              '#print axioms win','end','end CF6753.Sparse.'+key]
        need(hashlib.sha256(('\n'.join(end)+'\n').encode()).hexdigest()==src['Result'],'unexpected Result source',c)
        total+=len(src)
    return total
def audit(log,smoke=False,concrete=False,kit=None,legacy=False):
    need(not legacy or smoke,'legacy mode only for old smoke receipts')
    cases=list(ROWS)[:1 if smoke else 7]
    nmods=165 if smoke else 10526
    terminal='PASS smoke only' if smoke else 'PASS all seven and final endpoints'
    last=terminal+f' certificate modules {nmods}'
    need(re.fullmatch(TS+' '+last,log.strip().splitlines()[-1]),'missing exact last line',last)
    need(len(re.findall('certificate modules [0-9]+$',log,re.M))==1,'multiple terminal lines')
    bad=re.search(r'^RELOAD |Traceback |uncaught exception|error:|failed:|PANIC|sorryAx|ofReduceBool|ofReduceNat',log,re.M)
    need(not bad,'failure or stale receipt',bad and bad.group(0))
    need('Lean (version 4.19.0,' in log,'Lean version')
    need(len(re.findall(r'^PASS \d+ input files$',log,re.M))==1,'no unique input check')
    required=['tests/Packing.lean','tests/Partial.lean','tests/Symmetry.lean','tests/Words.lean']
    need(re.findall('^'+TS+r' SUPPORT PASS (\d{5})$',log,re.M)==cases,'support census')
    required+=['PASS orbit format controls','PASS V3 to JSON to V3 and canonical digest','PASS local theorem audit 151','PASS transport round trip and negative controls']
    if not legacy:
        required+=['PASS residual format controls','PASS kernel rejected the false interval at index 8','tests/Groups.lean']
        need("'CF6753.Sparse.Tests.through16' depends on axioms:" in log,'group test')
    for s in required:need(log.splitlines().count(s)==1,'missing or duplicate prerequisite',s)
    expected=[(c,str(ROWS[c][-1])) for c in cases]
    for phase in ('SOURCE MATCH','CASE PASS'):
        rows=re.findall('^'+TS+' '+phase+r' (\d{5}) (\d+)$',log,re.M)
        need(rows==expected,phase,rows)
    if kit:
        need(refs(kit,cases)==nmods,'reference count')
    if concrete:
        rows=re.findall(r'^PASS export/(\d{5})\.txt\.gz at depth 10 P=(\d+) X=(\d+) reps=(\d+) edges=(\d+) peakRSS=\d+$',log,re.M)
        need(rows==[(c,*map(str,ROWS[c][:4])) for c in cases],'concrete counts or order',rows)
        need(log.count('Expanded construction 42628815 indices, 26 bits')==1,'expanded state count')
    for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log):
        need(set(map(str.strip,group.split(',')))<=AX,'unexpected axiom',group)
    groups=list(plan(cases))
    starts=list(re.finditer('^'+TS+r' start (\S+) (\d+)$',log,re.M))
    need(len(starts)==len(groups)==(17 if smoke else 102),'start count',len(starts))
    checks=0
    reports=0
    anchor=None
    for i,(paths,relative,facts,theorems) in enumerate(groups):
        start=starts[i]
        need(start.groups()==(paths[0],str(len(paths))),'unexpected batch start',i,start.groups(),paths[0])
        section=log[start.end():starts[i+1].start() if i+1<len(starts) else len(log)]
        marker=re.findall(r'^BATCH (\d+) imports=(\d+)$',section,re.M)
        need(len(marker)==1 and int(marker[0][0])==len(paths),'batch end',i,marker)
        imports=int(marker[0][1])
        if anchor is None:anchor=imports
        need(anchor>=47 and imports==anchor+relative,'import closure',i,paths[0],imports,anchor+relative)
        body,tail=section.split('\nBATCH ',1)
        entries=re.findall(r'^CHECKED (\S+) constants=(\d+) time=(\d+)$',body,re.M)
        need(Counter(n for n,_,_ in entries)==Counter(paths),'module roster',i)
        for n,k,_ in entries:
            need(int(k)>0 or n=='FinalAudit.lean','empty module',n)
        checks+=len(entries)
        items=re.findall(r"^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]$",body,re.M)
        need(Counter(n for n,_ in items)==Counter(facts),'axiom reports',paths[0],[n for n,_ in items])
        for n,a in items:
            names=[v.strip() for v in a.split(',')]
            need(set(names)<=AX and len(names)==len(set(names)) and (n in MUTS or set(names)==AX),'axiom list',n,names)
        actual=re.findall(r'^THEOREM (\S+) verified dependencies$',body,re.M)
        need(Counter(actual)==Counter(theorems),'registered theorem checks',paths[0],actual)
        reports+=len(actual)
        if paths==['FinalAudit.lean']:
            for n in DEFS:need('def '+n+' :' in body,'definition report',n)
    for token,count in [('CHECKED',checks),('BATCH',len(groups)),('THEOREM',reports)]:
        need(len(re.findall('^'+token+r'\b',log,re.M))==count,'unattributed marker',token)
    need(checks==nmods+(2 if smoke else 5) and reports==(2 if smoke else 14+len(BIAS)),'totals')
    return dict(cases=len(cases),certificate_modules=nmods,checked=checks,batches=len(groups),
                registered_reports=reports,base_imports=anchor,concrete_counts_checked=concrete)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('log',type=Path,nargs='?')
    parser.add_argument('--references-only',action='store_true')
    parser.add_argument('--smoke',action='store_true')
    parser.add_argument('--concrete',action='store_true')
    parser.add_argument('--legacy-smoke',action='store_true')
    parser.add_argument('--kit',type=Path)
    args=parser.parse_args()
    if args.references_only:
        need(args.kit and not args.log and not args.legacy_smoke and not args.concrete,'use --references-only --kit DIR [--smoke]')
        count=refs(args.kit,list(ROWS)[:1 if args.smoke else 7])
        print('REFERENCE ROSTER ONLY. No generated proof checked.',count,'modules')
        return
    need(args.log,'expected LOG or --references-only')
    raw=args.log.read_bytes()
    result=audit(raw.decode(),args.smoke,args.concrete,args.kit,args.legacy_smoke)
    print('LOG COVERAGE ONLY. Verify original exit status separately.')
    print('sha256',hashlib.sha256(raw).hexdigest())
    print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()
