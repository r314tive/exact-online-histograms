from itertools import product

def bits(k):return tuple((k>>i)&1 for i in range(4,-1,-1))
def H(x):
 a,b,c,d,e=x
 return -a*b+2*a*d+b*c+b*e-c*d-c*e-d*e
def L(x):
 a,b,c,d,e=x
 return 3-2*(a+c+d)
if __name__=="__main__":
 for j in range(5):
  print(j+1)
  for k in range(32):
   k1=k+2**(4-j)
   if bits(k)[j]: continue
   h0=H(bits(k)); h1=H(bits(k1))
   if h0*h1<0:print(k,k1,h0,h1,sum(bits(k)),sum(bits(k1)))
 print("negative",[(k,H(bits(k)),L(bits(k)),sum(bits(k))) for k in range(32) if H(bits(k))<0])
 print("positive",[(k,H(bits(k)),L(bits(k)),sum(bits(k))) for k in range(32) if H(bits(k))>0])
