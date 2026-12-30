"""Small independent determinant check by Laplace expansion modulo 13."""
if not __debug__: raise SystemExit('enable assertions')
from functools import lru_cache
for power,expected in [(9,5)]:
    n=pow(10,power,13)
    rows=([36*n,-24*n,80,-39,-270],[48*n,-36*n,135,-60,-320])
    M=[]
    for k in range(5):
        for x in rows:
            v=x[-k:]+x[:-k]
            M.append([v[j]*v[(j+d)%5]%13 for d in (0,1) for j in range(5)])
    @lru_cache(None)
    def det(cols):
        if not cols: return 1
        row=M[10-len(cols)]
        return sum((-1)**i*row[j]*det(cols[:i]+cols[i+1:]) for i,j in enumerate(cols))%13
    answer=det(tuple(range(10)))
    assert answer==expected
    print('power',power,'n mod 13',n,'first two rows',M[:2],'det mod 13',answer)
