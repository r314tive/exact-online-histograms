"""Vector figures for the two local research notes. ReportLab 4.4.10.
Run in a fresh copy of the papers folder. The sibling frontier directory
provides the four mask allocations. No network access or external fonts.
"""
from pathlib import Path
import math,sys,json
from fractions import Fraction as Q
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor,Color
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import series
FONT=Path(reportlab.__file__).parent/'fonts'
for f,n in [('Vera','regular'),('VeraBd','bold')]:
    pdfmetrics.registerFont(TTFont(n,str(FONT/(f+'.ttf'))))
INK='#112D42'
MUTED='#425D70'
GRID='#CFDAE0'
TEAL='#007065'
OCHRE='#A24214'
PAPER='#FFFFFF'
SEA='#D6EDE7'
SKY='#E9F0F6'
W=430
def start(name,h):
    global c
    c=Canvas(str(ROOT/(name+'.pdf')),pagesize=(W,h),invariant=True,pageCompression=1,
             initialFontName='regular',initialFontSize=8)
    c.setTitle(name)
    c.setAuthor('')
    c.setLineJoin(1)
    c.setLineCap(1)
def color(v):
    return HexColor(v) if isinstance(v,str) else v
def text(x,y,s,size=9,col=INK,font='regular',anchor='left'):
    s=str(s)
    c.setFillColor(color(col))
    c.setFont(font,size)
    w=pdfmetrics.stringWidth(s,font,size)
    left=x-{'left':0,'right':w,'center':w/2}[anchor]
    assert left>=0 and left+w<W+0.01,(s,x,w)
    c.drawString(left,y,s)
def path(ps,col=INK,width=1,dash=()):
    c.setStrokeColor(color(col))
    c.setLineWidth(width)
    c.setDash(list(dash))
    p=c.beginPath()
    p.moveTo(*ps[0])
    for xy in ps[1:]:p.lineTo(*xy)
    c.drawPath(p)
    c.setDash([])
def line(x,y,x1,y1,*args):path([(x,y),(x1,y1)],*args)
def dot(x,y,col=TEAL,r=2.2,filled=1):
    c.setFillColor(color(col if filled else PAPER))
    c.setStrokeColor(color(col));c.setLineWidth(.9)
    c.circle(x,y,r,stroke=1,fill=1)
def rect(x,y,w,h,fill):
    c.setFillColor(color(fill))
    c.rect(x,y,w,h,fill=1,stroke=0)
def finish():
    c.showPage()
    c.save()
def center(x,y,s,*args):text(x,y,s,*args,anchor='center')
def right(x,y,s,*args):text(x,y,s,*args,anchor='right')
def window(x0,y0,x1,y1,xmax,ymax,ticks,yticks,fmt='g'):
    def x(a):return x0+(x1-x0)*float(a)/xmax
    def y(a):return y0+(y1-y0)*float(a)/ymax
    for v in yticks:
        right(x0-6,y(v)-2.5,format(v,fmt) if v else '0',8.4,MUTED)
        line(x0,y(v),x1,y(v),GRID,.55)
    for v in ticks:
        center(x(v),y0-13,f'{v:g}',8.4,MUTED)
        line(x(v),y0,x(v),y0-2.5,MUTED,.65)
    line(x0,y0,x1,y0,MUTED,.75)
    return x,y

def orders():
    start('reading-order',206)
    words=('ABCDE'*3,'AAABBBCCCDDDEEE')
    x=lambda i:40+21*i
    y=lambda v:46+205*float(v)
    text(3,194,'Input order',10,INK,'bold')
    text(3,142,'Saving through each step',9,INK,'bold')
    for s in (0,.1,.2,.3,.4):
        right(28,y(s)-3,f'{s:g}',8.2,MUTED)
        line(35,y(s),x(15)+8,y(s),GRID,.55)
    for i in range(1,16):
        center(x(i),31,str(i),8.1,MUTED)
    center((x(1)+x(15))/2,11,'Position of the arriving letter',8.9,MUTED)
    for j,(w,col,label) in enumerate(zip(words,(TEAL,OCHRE),('Cycle','Blocks'))):
        yy=174-17*j
        text(3,yy+1,label,8.7,col,'bold')
        vals=[]
        v=Q(0)
        counts=[0]*5
        for i,k in enumerate(w):
            tint=SEA if j==0 else '#F7E5D8'
            rect(x(i+1)-9.8,yy-3,19.6,14,tint)
            center(x(i+1),yy+1,k,8.6,col,'bold')
            if i>=5:v+=Q(math.prod(sorted(counts)[:-1]),math.comb(i+1,5))
            vals.append(v)
            counts[ord(k)-65]+=1
        assert v==(Q(15241,36036) if not j else Q(9,286))
        points=[(x(i+1),y(z)) for i,z in enumerate(vals)]
        path(points,col,1.35,(3.4,2.2) if j else ())
        for a,b in points:dot(a,b,col,1.7,1-j)
        text(x(15)+15,y(v)-3,format(float(v),'.4f'),9.6,col,'bold')
    right(424,194,'Five letters, each appearing three times',8.7,MUTED)
    finish()

def tails():
    data,r=series.dist()
    start('tail-comparison',198)
    high=float(data[-1][0])/series.S
    def stairs(x,y,k,col,w,dash=()):
        ps=[]
        previous=None
        for tick,*v in data:
            u=x(tick/series.S);s=y(v[k-1])
            if previous is not None:ps.append((previous,s))
            ps.append((u,s))
            previous=u
        path(ps,col,w,dash)
    for i,offset in enumerate((0,219)):
        text(offset+3,185,'A   Probability of saving at least t' if not i else 'B   Ratio of the probabilities',9.2,INK,'bold')
        x,y=window(offset+26,37,offset+203,154,high,.84,[0,.1,.2,.3,.4],[0,.2,.4,.6,.8])
        if i==0:
            stairs(x,y,1,TEAL,1.35)
            stairs(x,y,2,OCHRE,1.1,(2.75,2))
            dot(x(data[0][0]/series.S),y(data[0][1]),TEAL,1.7)
            dot(x(data[0][0]/series.S),y(data[0][2]),OCHRE,1.7)
            line(26,169,40,169,TEAL,1.45)
            text(45,166,'Uniform',8.4,TEAL)
            line(103,169,117,169,OCHRE,1.15,(2.75,2))
            text(122,166,'Biased',8.4,OCHRE)
        else:
            line(x(0),y(data[0][3]),x(high),y(data[0][3]),MUTED,.85,(1.2,2))
            line(x(0),y(r),x(high),y(r),OCHRE,1,(4,2))
            stairs(x,y,3,TEAL,.85)
            text(offset+14,166,'Biased / uniform',8.4,TEAL)
            line(offset+107,169,offset+120,169,OCHRE,1.1,(4,2))
            text(offset+124,166,'Mean factor',8.4,OCHRE)
            right(offset+197,y(data[0][3])-10,'Coverage ratio',8.2,MUTED)
            for tick in (7208,18036,30482):
                w=next(u for u in data if u[0]==tick)
                dot(x(tick/series.S),y(w[3]),TEAL,2.05)
        center(offset+111,7,'Threshold t in expected reads',8.6,MUTED)
    finish()

def gap():
    start('single-prefix',193)
    B=7237/50050
    x,y=window(39,44,414,163,.21,.285,[0,.05,.1,.15,.2],[0,.05,.1,.15,.2,.25])
    text(4,180,'Scaled mean excess',10,INK,'bold')
    right(421,180,'Five letters, five draws, fifteen steps',8.8,MUTED)
    center(227,10,'Worst excess on a fixed word',9.1,MUTED)
    line(x(0),y(0),x(.21),y(.21),MUTED,.95,(3,2.1))
    rect(x(.065),y(0)+.7,x(B)-x(.065),3.1,'#C9DED9')
    path([(x(0),y(0)),(x(B),y(B)),(x(.21),y(.42-B))],OCHRE,1.42)
    line(x(0),y(0),x(.065),y(.065),TEAL,3.8)
    dot(x(.065),y(.065),TEAL,2.8)
    dot(x(B),y(B),OCHRE,2.3,0)
    line(x(.065),y(.065)+4,x(.065),y(.16),TEAL,.75)
    text(49,y(.177),'Equality proved',9.1,TEAL,'bold')
    text(49,y(.177)-12,'through 0.065',8.8,TEAL)
    line(x(B),y(B)+4,x(B),y(.192),OCHRE,.75)
    right(x(B)+4,y(.225),'Bound changes slope',9,OCHRE,'bold')
    right(x(B)+4,y(.225)-12,'at 7237 / 50050',8.8,OCHRE)
    center((x(.065)+x(B))/2,52,'Endpoint unknown',8.3,MUTED)
    right(410,y(.14)-4,'Unit slope',8.2,MUTED)
    finish()

def masks():
    start('allocation',155)
    data=json.loads((ROOT.parent/'frontier/schedule.json').read_text())
    text(4,141,'Position of a hidden letter',10,INK,'bold')
    right(426,141,'Share of the exchanged mass (%)',8.7,MUTED)
    text(4,116,'Step',8.6,MUTED,'bold')
    x=lambda j:59+42*j
    for j in range(9):center(x(j),116,str(j+6),8.5,MUTED,'bold')
    for i in range(4):
        p=data['plan'][3-i]
        y=91-i*25
        center(17,y+2,str(12+i),9.2,INK,'bold')
        for j in range(9):
            count=sum(v for k,v in p.items() if str(j) in k)
            f=count/data['d']
            if 6+j>=12+i:
                assert count==0
                center(x(j),y+3,'-',9,MUTED)
                continue
            q=min(1,f*1.12)
            tone=Color(.962-.935*q,.978-.6*q,.973-.648*q)
            rect(x(j)-20.2,y-6,40.4,23.5,tone)
            center(x(j),y+2,f'{100*f:.1f}',8.4,INK if q<.55 else PAPER,'bold' if q>.4 else 'regular')
    finish()

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    print('ReportLab',reportlab.Version)
    orders()
    tails()
    gap()
    masks()
