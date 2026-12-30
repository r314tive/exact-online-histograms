from pathlib import Path
src=(Path(__file__).resolve().parents[1]/'double188/incidence.py').read_text()
src=src[:src.index('for z in range(7):')]
src=src.replace('for y in range(1+bool(C[r])):', 'for y in [0]:').replace('if not y and any((i,r)not in miss for i in T):return \'y\'', 'if not C[r] and any((i,r)not in miss and edge(i,r)not in A for i in T):return "r"')
exec(src)
for z in range(7):
    n=0
    count=Counter()
    for A,C,y in shapes(z):
        n+=1
        for ext in combinations_with_replacement(options,z):
            possible={(i,j)for s in ext for i in s for j in I-s}
            required=set()
            for extra in subsets(possible-required):
                miss=required|extra
                result=test(A,C,y,ext,miss)
                if result=='survives':count[(len(A),len([e for e in A if e<=T]),C[0],tuple(sorted(C[1:])))] +=1
    print('z',z,'shapes',n,'profiles',sum(count.values()),dict(count))
