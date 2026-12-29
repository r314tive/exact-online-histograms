"""Generate a balanced proof of interval coverage. The numeric checks are all by kernel reduction."""
print('''import Bounds.Probes
namespace CF6753.Space.Five
open Sparse Numeric
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
''')
def join(l,r):
    name=f'check{l}to{r}'
    if r-l<=4:result='Batch.leaf _ (by decide +kernel)'
    else:
        mid=(l+r)//2
        a,b=join(l,mid),join(mid,r)
        result=f'Batch.join _ {a} {b}'
    print(f'private theorem {name} : Batch.Block family.good {l} {r} := {result}')
    return name
root=join(0,756)
print('''
theorem states14 {S : Type} [Fintype S] (p : Policy Numeric.A Ans S)
    (e : p.exactThrough (boxLaw 5 5) 14) : 756 ≤ Fintype.card S :=
  family.lower '''+root+''' p e

theorem states15 {S : Type} [Fintype S] (p : Policy Numeric.A Ans S)
    (e : p.exactThrough (boxLaw 5 5) 15) : 756 ≤ Fintype.card S :=
  states14 p (fun w h => e w (lt_trans h (by decide : 14 < 15)))

#print axioms states14
#print axioms states15
end CF6753.Space.Five''')
