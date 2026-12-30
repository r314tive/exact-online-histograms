"""Two deterministic vector figures for the private technical appendix."""
from pathlib import Path
import math,sys
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
D=Path(__file__).resolve().parent
for face,name in [('Vera','regular'),('VeraBd','bold')]:
    pdfmetrics.registerFont(TTFont(name,str(Path(reportlab.__file__).parent/'fonts'/(face+'.ttf'))))
INK='#112D42'
MUTED='#465D71'
GRID='#CEDAE0'
TEAL='#006C61'
OCHRE='#9E4014'
SEA='#D6EDE7'
SKY='#E7EFF5'
W=430


def start(name,h):
    global c
    path=D/(name+'.pdf')
    if path.exists():raise FileExistsError(path)
    c=Canvas(str(path),pagesize=(W,h),invariant=True,pageCompression=1,
             initialFontName='regular',initialFontSize=8)
    c.setTitle(name)
    c.setAuthor('')
    c.setLineJoin(1)
    c.setLineCap(1)


def text(x,y,s,size=9,col=INK,font='regular',anchor='left'):
    w=pdfmetrics.stringWidth(s,font,size)
    left=x-{'left':0,'right':w,'center':w/2}[anchor]
    assert left>=0 and left+w<W+0.01,(s,x,w)
    c.setFillColor(HexColor(col))
    c.setFont(font,size)
    c.drawString(left,y,s)


def center(x,y,*args):text(x,y,*args,anchor='center')
def right(x,y,*args):text(x,y,*args,anchor='right')
def path(ps,col,width):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(width)
    p=c.beginPath()
    p.moveTo(*ps[0])
    for xy in ps[1:]:p.lineTo(*xy)
    c.drawPath(p)


def edge(x0,x1,y,h,col):
    # Arrow from the later dot to the earlier dot.
    a,b=x1-3,x0+3
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(1.45)
    p=c.beginPath()
    p.moveTo(a,y)
    p.curveTo(a-8,y+h,b+8,y+h,b,y)
    c.drawPath(p)
    path([(b-1,y+5),(b,y),(b+4,y+3)],col,1.45)


def drawings():
    start('two-spellings',112)
    path([(215,5),(215,106)],GRID,.65)
    for x,title,code in [(107,'Nearest target','0   1   1'),(323,'Earlier target','0   1   2')]:
        center(x,101,title,10,INK,'bold')
        path([(x-73,48),(x+73,48)],GRID,1)
        for i in range(3):
            y=x+(i-1)*63
            c.setFillColor(HexColor(SEA if i==0 else SKY))
            c.setStrokeColor(HexColor(INK))
            c.setLineWidth(.9)
            c.circle(y,48,9,stroke=1,fill=1)
            center(y,45,str(i),8.6,INK,'bold')
        edge(x-63,x,59,23,TEAL)
        if x==107:edge(x,x+63,59,23,TEAL)
        else:edge(x-63,x+63,59,44,OCHRE)
        for i,s in enumerate(code.split()):
            center(x+(i-1)*63,22,s,10,TEAL if i<2 or x==107 else OCHRE,'bold')
        center(x,5,'Distance at each position',8,MUTED)
    c.showPage()
    c.save()


def summaries():
    start('choice-bits',94)
    rows=[('Labels',30907898,INK),('Labels, shortest input',17643450,TEAL),
          ('Labels, nearest input',0,TEAL)]
    for j,(label,amount,color) in enumerate(rows):
        y=66-24*j
        text(0,y-3,label,8.85,INK)
        left=144
        c.setFillColor(HexColor(SKY))
        c.rect(left,y-5,205,10,stroke=0,fill=1)
        c.setFillColor(HexColor(color))
        if amount:c.rect(left,y-5,205*amount/rows[0][1],10,stroke=0,fill=1)
        else:path([(left,y-5),(left,y+5)],TEAL,1.5)
        right(430,y-3,f'{amount:,}',9,color,'bold')
    text(0,84,'KNOWN TO THE DECODER',8.4,MUTED,'bold')
    right(430,84,'ONE FIXED-LENGTH INDEX  /  BITS',8.4,MUTED,'bold')
    c.showPage()
    c.save()


if __name__=='__main__':
    drawings()
    summaries()
