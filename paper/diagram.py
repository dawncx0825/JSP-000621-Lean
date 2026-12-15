from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as col
c=Canvas('centre.pdf',pagesize=(462,114),invariant=1)
c.setTitle("The centre deletion in F")
c.setAuthor("Xiru An")
def txt(x,y,t,size=10,f='Helvetica',colour='#1a3649'):
 c.setFillColor(col(colour)); c.setFont(f,size);c.drawCentredString(x,y,t)
def line(a,b,color,width):
 c.setStrokeColor(col(color));c.setLineWidth(width);c.setLineCap(1);c.line(*a,*b)
for mid in [105,357]:
 for y in [29,84]:
  line((mid-55,y),(mid+55,y),'#167974',3.8)
 if mid==105:
  for i in [-1,0,1]:
   line((mid+i*55,84),(mid-i*55,29),'#b9562b',2.0)
  c.setFillColor(col('#1A3649'));c.circle(mid,56.5,7,fill=1,stroke=0);txt(mid,53.2,'h',11,'Times-Italic','#FFFFFF')
 for y,r in [(84,[0,2,4]),(29,[5,3,1])]:
  for i,n in enumerate(r):
   x=mid+(i-1)*55
   c.setFillColor(col('#19354b'));c.circle(x,y,4,fill=1,stroke=0)
   txt(x,y+(8 if y==84 else -15),str(n),11,'Times-Roman')
txt(105,104,'F   /   three spokes and two rows',9,'Helvetica-Bold')
txt(357,104,'F  minus  h   /   two components',9,'Helvetica-Bold')
for a,b in [((204,57),(258,57)),((253,61),(258,57)),((253,53),(258,57))]:line(a,b,'#61798A',1.1)
txt(231,65,'delete h',10,'Times-Italic')
c.showPage();c.save()
