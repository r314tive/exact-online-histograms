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

def scope():
    start('scope-diagram',146)
    cells=[(x,y) for x in range(16) for y in range(8)]
    fibre=[(x,y) for x,y in cells if x+3*y==6]
    assert set(fibre)=={(6,0),(3,1),(0,2)}
    for j,title in enumerate(['All sums','One sum','One point']):
        startx=144*j+5
        center(startx+65,131,title,10,INK,'bold')
        def pt(x,y):return startx+8+7.6*x,52+8*y
        for x,y in cells:
            dot(*pt(x,y),MUTED if j==0 else GRID,1.34)
        line(*pt(0,2),*pt(6,0),TEAL,1.2)
        for x,y in fibre:dot(*pt(x,y),TEAL,2.7)
        if j==2:dot(*pt(3,1),OCHRE,3.8)
        center(startx+65,115,['128 labelled pairs','x + 3y = 6','(x, y) = (3, 1)'][j],8.3,MUTED)
        center(startx+65,31,['Retain all 3 bits of y','Retain 2 low bits of y','Retain the parity of y'][j],8.4)
        center(startx+65,12,['4 bits erased','5 bits erased','6 bits erased'][j],9,TEAL,'bold')
    for col in (143,287):line(col,8,col,138,GRID,.7)
    finish()

def high():
    # Direct convolution by a product of 66 short uniform polynomials.
    v=[1]
    for width in [64]*64+[32]*2:
        u=[0]*(len(v)+width-1)
        for j,cnt in enumerate(v):
            for i in range(width):u[j+i]+=cnt
        v=u
    assert len(v)==4095 and sum(v)==1<<394 and v==v[::-1]
    assert min(v[2015:2080])>1<<385 and max(v)<=1<<386
    start('high-coefficients',172)
    for x0,x1,m,lo,hi,title,ticks,labels in [
        (31,231,450,0,2,'Central part of the distribution',[0,0.5,1,1.5,2],[-400,-200,0,200,400]),
        (284,419,40,1.31,1.39,'Window of 65 sums',[1.31,1.33,1.35,1.37,1.39],[-32,0,32])]:
        def x(i):return x0+(i+m)*(x1-x0)/(2*m)
        def y(r):return 37+100*(r-lo)/(hi-lo)
        center((x0+x1)/2,155,title,9,INK,'bold')
        rect(x(-32),37,x(32)-x(-32),100,SEA)
        for r in ticks:
            line(x0,y(r),x1,y(r),GRID,.6)
            right(x0-5,y(r)-2.5,format(r,'g'),7.8,MUTED)
        for i in labels:
            line(x(i),37,x(i),34,MUTED,.6)
            center(x(i),22,str(i).replace('-','−'),7.7,MUTED)
        if not lo:line(x0,y(1),x1,y(1),OCHRE,.9,(4,2))
        path([(x(i),y(v[i+2047]/2**385)) for i in range(-m,m+1)],TEAL,1.45)
        for i in (-32,32):dot(x(i),y(v[i+2047]/2**385),TEAL,2.4)
        center((x0+x1)/2,6,'Offset from 2,047',8.4,INK)
    finish()

if __name__=='__main__':
    scope()
    high()
