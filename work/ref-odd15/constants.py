"""Exact scalar checks for LOWER.md. Only integers and fractions are used."""
from fractions import Fraction as F
from math import comb, factorial, prod

def ck(*tests):
    if not all(tests):
        raise ArithmeticError(tests)
def p(x):
    return abs(F(prod(F(x)-j for j in range(D)),factorial(D-1)))
def exp_up(x):
    # The nth term of exp x is x^n/n!, tail bounded by a geometric series.
    n=10
    ck(0<=x<1)
    return sum(x**j/factorial(j) for j in range(n))+x**n/factorial(n)/(1-x/(n+1))
def Q(s):
    return F(str(s))
for D in (9,11,13):
    K=D//2
    H=sum(F(1,k) for k in range(1,D))
    U=D*(D+1)
    C=comb(2*K,K)
    mu={9:F(536,10**6),11:F(121,10**6),13:F(1,3*D*C)}[D]
    central=p(K+F(1,2))/(1-F(1,4*D*D))
    ck(central < D*mu, 2*H*D*D*mu < F(1,4), D**2*mu<F(1,20),
       2*D*D*mu < F(9,100), D*mu < F(1,200))
    print("D",D,"H",H,"M* upper",central,"mu",mu)
    if D==13:
        T=F(7,3)*U
        ck(mu*T<F(12,1000),6*H*mu*T<F(22,100),mu*T<min(p(Q(".7")),p(Q("1.3"))),
           p(F(D)+F(3,2))>T,p(F(D)+F(1,3))<T/12,
           36/exp_up(10*H*mu*T)-6>18,
           F(282,100)+(6*F(282,100)-1)/18<4)
        print("D>=13 base PASS")
        continue
    ck(35*mu < min(p(Q(".7")),p(Q("1.3")),Q(".02")), 140*H*mu<F(1,4),
       16/exp_up(6*H*mu*35)-4>7, Q("2.32")*(1+F(4,7))<4,
       Q("1.02")*(1-Q("1.02")*H*D*mu)>1, Q("1.02")**2<Q("1.05"))
    if D==11:
        ck(p(Q("11.4"))<34,p(Q("12.5"))>F(7,3)*U,p(Q("12.7"))>F(19,5)*U,
           min(p(Q(".7")),p(Q("1.3")))>Q(".015"),
           1+Q("1.05")*H*D*mu<Q("1.005"),
           Q("2.815")*exp_up(Q(".015")*H)<Q("2.95"), Q("2.95")*Q("1.005")<209*Q(".015"),
           F(7,3)*U/85>Q("2.95"),F(19,5)*U/85>Q("4.7"),
           Q(".075")*H<F(1,4),
           9/exp_up(4*H*Q(".025"))-3>Q("3.6"),
           (3*Q("2.7")-1)/Q("3.6")<2,
           Q("1.05")*exp_up(2*H*Q(".025"))<F(3,2),
           Q(".025")/mu>200,Q("4.7")+3*D/F(200)<209*Q(".025"))
        print("D=11 PASS")
    if D==9:
        ck(p(Q("9.4"))<Q("25.2"),p(Q("10.6"))>250,
           56/exp_up(F(81,1600))>53,
           Q("2.92")*exp_up(Q(".020")*H)<Q("3.09"),
           Q("3.09")+2*mu*250< F(250,63),
           1+Q("1.05")*H*D*mu<Q("1.02"),
           3*54*Q(".020") > Q("1.02")*(Q("3.09")+2*Q(".020")),
           p(Q(".30"))>Q(".12"),p(Q(".68"))<Q(".06"),p(Q(".07"))<Q(".06"),
           p(Q("11.01"))>500,p(Q("11.45"))<1000,p(Q("10.5"))>200,
           Q(".06")/mu>111, 4/exp_up(2*H*Q(".06"))-2>Q(".88"),
           Q("1.05")*exp_up(2*H*Q(".06"))<F(3,2),
           1/Q(".88")<Q("1.14"), 2*H*(500*mu)**2<Q(".4"),
           2*Q("1.05")*H*500*D*mu**2<Q(".008"),
           Q("3.01")+Q("3.57")/Q(".88")+Q(".4")<F(500,63),
           Q("3.01")+Q("3.57")/Q(".88")*(1+F(27,222))+Q(".408")<8,
           Q("2.62")+Q("2.79")/Q(".88")*(1+F(27,222))+Q(".408")<7)
        for x in (0,1):
            bound=Q(".06")*(69+54*x)
            E=Q("2.79")*(Q(".5")+Q(".64")*x)
            ck(Q("2.62")+(1+F(27,400))*E < bound,Q("2.11")+(1+F(27,222))*E<bound)
        print("D=9 PASS")
