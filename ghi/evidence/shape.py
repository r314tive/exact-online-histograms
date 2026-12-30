"""Expected D15 certificate granularity, independent of generators and their manifests."""
def parts(prefix,limit,l,r):
    if r-l<=limit:return [prefix+str(l)]
    return parts(prefix,limit,l,(l+r)//2)+parts(prefix,limit,(l+r)//2,r)
def build(c,statistics):
    P, X = statistics['P'],statistics['representatives']
    graph={'Params':[]}
    rows=parts('Partr',4096,0,P)+parts('Partn',2048,0,X)
    for p in rows:graph[p]=['Params']
    graph['Data']=rows
    chunks={}
    def intervals(label,maxidx,stride,source,predicate):
        items=[]
        for l in range(0,maxidx,stride):
            n=label+str(l)
            graph[n]=[source]
            chunks[n]=(l,min(l+stride,maxidx),predicate)
            items.append(n)
        graph[label+'All']=items
    intervals('hP',P,1024,'Data','tab.tab.goodP')
    links=[]
    for j in range(4):
        if c[j]!=c[j+1]:continue
        n=f'Action{j}'
        graph[n]=['Data']
        intervals(f'Swap{j}_',P,768,n,f'good{j}')
        links.append(f'Swap{j}_All')
    graph['Group']=links
    intervals('hX',X,32,'Group','(Auto.Coded.rep tab w edgeCode)')
    graph['Result']=['hPAll','hXAll']
    return graph,chunks
