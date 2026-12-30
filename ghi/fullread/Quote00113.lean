import ForcedHead

namespace Draws.Cylinder.S00113
open Five
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def r : Rules := fun i =>
  (if i = 134713546244127343440523893029155504350 then (249/1114,0) else
   if i < 134713546244127343440523893029155504350 then (if i = 22452257707354557240090884208892182750 then (-1979/2228,-5/400456) else
   if i < 22452257707354557240090884208892182750 then (if i = 22452257707354557240087329610408789300 then (-1861/4456,-15/800912) else
   if i < 22452257707354557240087329610408789300 then (if i = 22452257707354557240087230871562306950 then (-8207/2228,11/171624) else
   if i < 22452257707354557240087230871562306950 then (if i = 22452257707354557240087216766014169350 then (1,-11/85812) else
   if i < 22452257707354557240087216766014169350 then (if i = 22452257707354557240087216766012536600 then (-1346/557,13/150171) else
   if i < 22452257707354557240087216766012536600 then (if i = 22452257707354557240087216766012498800 then (933/1114,-29/600684) else
   if i < 22452257707354557240087216766012498800 then (-4,-4) else (-4,-4)) else (if i = 22452257707354557240087216766012769700 then (-325/557,0) else
   if i < 22452257707354557240087216766012769700 then (-4,-4) else (-4,-4))) else (if i = 22452257707354557240087230871562035000 then (1401/2228,-23/1201368) else
   if i < 22452257707354557240087230871562035000 then (if i = 22452257707354557240087230871562029600 then (-435/4456,29/600684) else
   if i < 22452257707354557240087230871562029600 then (-4,-4) else (-4,-4)) else (if i = 22452257707354557240087230871562073700 then (1,-13/300342) else
   if i < 22452257707354557240087230871562073700 then (-4,-4) else (-4,-4)))) else (if i = 22452257707354557240087315504859252200 then (293/557,-5/1201368) else
   if i < 22452257707354557240087315504859252200 then (if i = 22452257707354557240087244977111572100 then (1,25/400456) else
   if i < 22452257707354557240087244977111572100 then (if i = 22452257707354557240087244977111565800 then (-2595/2228,-5/200228) else
   if i < 22452257707354557240087244977111565800 then (-4,-4) else (-4,-4)) else (if i = 22452257707354557240087244977111610950 then (1,-25/400456) else
   if i < 22452257707354557240087244977111610950 then (-4,-4) else (-4,-4))) else (if i = 22452257707354557240087315504859297350 then (1523/2228,25/600684) else
   if i < 22452257707354557240087315504859297350 then (if i = 22452257707354557240087315504859258500 then (-3271/2228,0) else
   if i < 22452257707354557240087315504859258500 then (-4,-4) else (-4,-4)) else (if i = 22452257707354557240087329610408788400 then (4421/4456,5/200228) else
   if i < 22452257707354557240087329610408788400 then (-4,-4) else (-4,-4))))) else (if i = 22452257707354557240087837410192131350 then (1,15/800912) else
   if i < 22452257707354557240087837410192131350 then (if i = 22452257707354557240087823304642593200 then (-11197/4456,-5/300342) else
   if i < 22452257707354557240087823304642593200 then (if i = 22452257707354557240087414243706011900 then (1,0) else
   if i < 22452257707354557240087414243706011900 then (if i = 22452257707354557240087329610408795750 then (-799/4456,0) else
   if i < 22452257707354557240087329610408795750 then (-4,-4) else (-4,-4)) else (if i = 22452257707354557240087414243706012950 then (-1563/1114,0) else
   if i < 22452257707354557240087414243706012950 then (-4,-4) else (-4,-4))) else (if i = 22452257707354557240087823304642600550 then (721/4456,-25/600684) else
   if i < 22452257707354557240087823304642600550 then (if i = 22452257707354557240087823304642594100 then (1,55/2402736) else
   if i < 22452257707354557240087823304642594100 then (-4,-4) else (-4,-4)) else (if i = 22452257707354557240087837410192130300 then (-237/557,-5/800912) else
   if i < 22452257707354557240087837410192130300 then (-4,-4) else (-4,-4)))) else (if i = 22452257707354557240090870103342645500 then (1,0) else
   if i < 22452257707354557240090870103342645500 then (if i = 22452257707354557240087922043489353950 then (201/2228,0) else
   if i < 22452257707354557240087922043489353950 then (if i = 22452257707354557240087922043489353800 then (-640/557,0) else
   if i < 22452257707354557240087922043489353800 then (-4,-4) else (-4,-4)) else (if i = 22452257707354557240088429843272695850 then (1,0) else
   if i < 22452257707354557240088429843272695850 then (-4,-4) else (-4,-4))) else (if i = 22452257707354557240090884208892182600 then (1,5/400456) else
   if i < 22452257707354557240090884208892182600 then (if i = 22452257707354557240090870103342646550 then (1,0) else
   if i < 22452257707354557240090870103342646550 then (-4,-4) else (-4,-4)) else (-4,-4))))) else (if i = 134713546244127343440523286490525408900 then (-1293/1114,0) else
   if i < 134713546244127343440523286490525408900 then (if i = 22452257707354557240218849754294386700 then (-4,0) else
   if i < 22452257707354557240218849754294386700 then (if i = 22452257707354557240109150895542960350 then (-4705/2228,5/400456) else
   if i < 22452257707354557240109150895542960350 then (if i = 22452257707354557240091476641972748300 then (-367/1114,0) else
   if i < 22452257707354557240091476641972748300 then (if i = 22452257707354557240090968842189406250 then (-249/1114,0) else
   if i < 22452257707354557240090968842189406250 then (-4,-4) else (-4,-4)) else (if i = 22452257707354557240109150895542960200 then (-1979/2228,-5/400456) else
   if i < 22452257707354557240109150895542960200 then (-4,-4) else (-4,-4))) else (if i = 22452257707354557240109249634389721100 then (1,0) else
   if i < 22452257707354557240109249634389721100 then (if i = 22452257707354557240109165001092497450 then (1,0) else
   if i < 22452257707354557240109165001092497450 then (-4,-4) else (-4,-4)) else (if i = 22452257707354557240218835648744849450 then (1,0) else
   if i < 22452257707354557240218835648744849450 then (-4,-4) else (-4,-4)))) else (if i = 134713546244127343440523272384975910500 then (1,0) else
   if i < 134713546244127343440523272384975910500 then (if i = 134713546244127343440523272384975866400 then (-3297/2228,0) else
   if i < 134713546244127343440523272384975866400 then (if i = 22452257707354557240876944167956185100 then (1,0) else
   if i < 22452257707354557240876944167956185100 then (-4,-4) else (-4,-4)) else (if i = 134713546244127343440523272384975871800 then (179/557,0) else
   if i < 134713546244127343440523272384975871800 then (-4,-4) else (-4,-4))) else (if i = 134713546244127343440523286490525402600 then (479/4456,0) else
   if i < 134713546244127343440523286490525402600 then (if i = 134713546244127343440523272384976143750 then (1,0) else
   if i < 134713546244127343440523272384976143750 then (-4,-4) else (-4,-4)) else (-4,-4)))) else (if i = 134713546244127343440523385229372162300 then (-640/557,0) else
   if i < 134713546244127343440523385229372162300 then (if i = 134713546244127343440523300596074946150 then (-3657/2228,0) else
   if i < 134713546244127343440523300596074946150 then (if i = 134713546244127343440523300596074938800 then (769/2228,0) else
   if i < 134713546244127343440523300596074938800 then (if i = 134713546244127343440523286490525447750 then (1,0) else
   if i < 134713546244127343440523286490525447750 then (-4,-4) else (-4,-4)) else (if i = 134713546244127343440523300596074939700 then (1,0) else
   if i < 134713546244127343440523300596074939700 then (-4,-4) else (-4,-4))) else (if i = 134713546244127343440523371123822626100 then (1603/4456,0) else
   if i < 134713546244127343440523371123822626100 then (if i = 134713546244127343440523371123822625200 then (261/557,0) else
   if i < 134713546244127343440523371123822625200 then (-4,-4) else (-4,-4)) else (if i = 134713546244127343440523371123822632550 then (1787/2228,0) else
   if i < 134713546244127343440523371123822632550 then (-4,-4) else (-4,-4)))) else (if i = 134713546244127343440523878923605967100 then (4181/4456,0) else
   if i < 134713546244127343440523878923605967100 then (if i = 134713546244127343440523469862669385800 then (166/557,0) else
   if i < 134713546244127343440523469862669385800 then (if i = 134713546244127343440523385229372163350 then (1,0) else
   if i < 134713546244127343440523385229372163350 then (-4,-4) else (-4,-4)) else (if i = 134713546244127343440523469862669385950 then (124/557,0) else
   if i < 134713546244127343440523469862669385950 then (-4,-4) else (-4,-4))) else (if i = 134713546244127343440523893029155504200 then (1,0) else
   if i < 134713546244127343440523893029155504200 then (if i = 134713546244127343440523878923605968150 then (-14089/4456,0) else
   if i < 134713546244127343440523878923605968150 then (-4,-4) else (-4,-4)) else (-4,-4)))))) else (if i = 4849687664788584363858837608381437575600 then (95/557,0) else
   if i < 4849687664788584363858837608381437575600 then (if i = 808281277464764060643139620204305653350 then (1,0) else
   if i < 808281277464764060643139620204305653350 then (if i = 134713546244127343440545220620055871500 then (1,0) else
   if i < 134713546244127343440545220620055871500 then (if i = 134713546244127343440526925722306019550 then (1,0) else
   if i < 134713546244127343440526925722306019550 then (if i = 134713546244127343440524485462236069900 then (-747/557,0) else
   if i < 134713546244127343440524485462236069900 then (if i = 134713546244127343440523977662452727850 then (629/2228,0) else
   if i < 134713546244127343440523977662452727850 then (-4,-4) else (-4,-4)) else (if i = 134713546244127343440526925722306019400 then (-4705/2228,0) else
   if i < 134713546244127343440526925722306019400 then (-4,-4) else (-4,-4))) else (if i = 134713546244127343440527024461152780300 then (-249/1114,0) else
   if i < 134713546244127343440527024461152780300 then (if i = 134713546244127343440526939827855556650 then (-1979/2228,0) else
   if i < 134713546244127343440526939827855556650 then (-4,-4) else (-4,-4)) else (if i = 134713546244127343440545206514506334250 then (1,0) else
   if i < 134713546244127343440545206514506334250 then (-4,-4) else (-4,-4)))) else (if i = 808281277464764060643139606098756154950 then (-4,0) else
   if i < 808281277464764060643139606098756154950 then (if i = 808281277464764060643139606098756109800 then (1051/1114,0) else
   if i < 808281277464764060643139606098756109800 then (if i = 134713546244127343440654891267708223500 then (1,0) else
   if i < 134713546244127343440654891267708223500 then (-4,-4) else (-4,-4)) else (if i = 808281277464764060643139606098756116100 then (1,0) else
   if i < 808281277464764060643139606098756116100 then (-4,-4) else (-4,-4))) else (if i = 808281277464764060643139620204305646900 then (-683/2228,0) else
   if i < 808281277464764060643139620204305646900 then (if i = 808281277464764060643139620204305646000 then (-573/557,0) else
   if i < 808281277464764060643139620204305646000 then (-4,-4) else (-4,-4)) else (-4,-4)))) else (if i = 808281277464764060643140212637386211400 then (-426/557,0) else
   if i < 808281277464764060643140212637386211400 then (if i = 808281277464764060643139704837602870550 then (1,0) else
   if i < 808281277464764060643139704837602870550 then (if i = 808281277464764060643139634309855184150 then (-3027/2228,0) else
   if i < 808281277464764060643139634309855184150 then (if i = 808281277464764060643139634309855183100 then (2123/2228,0) else
   if i < 808281277464764060643139634309855183100 then (-4,-4) else (-4,-4)) else (if i = 808281277464764060643139704837602869500 then (-344/557,0) else
   if i < 808281277464764060643139704837602869500 then (-4,-4) else (-4,-4))) else (if i = 808281277464764060643139718943152406750 then (-331/1114,0) else
   if i < 808281277464764060643139718943152406750 then (if i = 808281277464764060643139718943152406600 then (1,0) else
   if i < 808281277464764060643139718943152406600 then (-4,-4) else (-4,-4)) else (if i = 808281277464764060643139803576449630250 then (-1209/1114,0) else
   if i < 808281277464764060643139803576449630250 then (-4,-4) else (-4,-4)))) else (if i = 808281277464764060643143259436086263850 then (1,0) else
   if i < 808281277464764060643143259436086263850 then (if i = 808281277464764060643140226742935748650 then (-344/557,0) else
   if i < 808281277464764060643140226742935748650 then (if i = 808281277464764060643140212637386211550 then (1,0) else
   if i < 808281277464764060643140212637386211550 then (-4,-4) else (-4,-4)) else (if i = 808281277464764060643140311376232972300 then (1,0) else
   if i < 808281277464764060643140311376232972300 then (-4,-4) else (-4,-4))) else (if i = 808281277464764060643161540228286578700 then (-4,0) else
   if i < 808281277464764060643161540228286578700 then (if i = 808281277464764060643143273541635801100 then (1,0) else
   if i < 808281277464764060643143273541635801100 then (-4,-4) else (-4,-4)) else (-4,-4))))) else (if i = 29098125988731506183153025622077526377750 then (1,0) else
   if i < 29098125988731506183153025622077526377750 then (if i = 4849687664788584363858837707120284336350 then (-1209/1114,0) else
   if i < 4849687664788584363858837707120284336350 then (if i = 4849687664788584363858837622486987113750 then (-373/1114,0) else
   if i < 4849687664788584363858837622486987113750 then (if i = 4849687664788584363858837608381437582950 then (1,0) else
   if i < 4849687664788584363858837608381437582950 then (if i = 4849687664788584363858837608381437576500 then (-741/557,0) else
   if i < 4849687664788584363858837608381437576500 then (-4,-4) else (-4,-4)) else (if i = 4849687664788584363858837622486987112700 then (1,0) else
   if i < 4849687664788584363858837622486987112700 then (-4,-4) else (-4,-4))) else (if i = 4849687664788584363858837636592536649950 then (1,0) else
   if i < 4849687664788584363858837636592536649950 then (if i = 4849687664788584363858837636592536649800 then (-4351/1114,0) else
   if i < 4849687664788584363858837636592536649800 then (-4,-4) else (-4,-4)) else (if i = 4849687664788584363858837707120284336200 then (1,0) else
   if i < 4849687664788584363858837707120284336200 then (-4,-4) else (-4,-4)))) else (if i = 4849687664788584363858838229025617215500 then (-426/557,0) else
   if i < 4849687664788584363858838229025617215500 then (if i = 4849687664788584363858837805859131097100 then (95/557,0) else
   if i < 4849687664788584363858837805859131097100 then (if i = 4849687664788584363858837721225833873450 then (1,0) else
   if i < 4849687664788584363858837721225833873450 then (-4,-4) else (-4,-4)) else (if i = 4849687664788584363858838214920067678250 then (-344/557,0) else
   if i < 4849687664788584363858838214920067678250 then (-4,-4) else (-4,-4))) else (if i = 29098125988731506183153025622077526376700 then (-468/557,0) else
   if i < 29098125988731506183153025622077526376700 then (if i = 4849687664788584363858841261718767730700 then (1,0) else
   if i < 4849687664788584363858841261718767730700 then (-4,-4) else (-4,-4)) else (-4,-4)))) else (if i = 174588755932389037098918153704254059184350 then (1,0) else
   if i < 174588755932389037098918153704254059184350 then (if i = 29098125988731506183153025720816373137450 then (-331/1114,0) else
   if i < 29098125988731506183153025720816373137450 then (if i = 29098125988731506183153025636183075913950 then (-323/557,0) else
   if i < 29098125988731506183153025636183075913950 then (if i = 29098125988731506183153025636183075913800 then (1009/1114,0) else
   if i < 29098125988731506183153025636183075913800 then (-4,-4) else (-4,-4)) else (if i = 29098125988731506183153025650288625451050 then (1009/1114,0) else
   if i < 29098125988731506183153025650288625451050 then (-4,-4) else (-4,-4))) else (if i = 29098125988731506183153026228616156479500 then (1,0) else
   if i < 29098125988731506183153026228616156479500 then (if i = 29098125988731506183153025734921922674700 then (-783/557,0) else
   if i < 29098125988731506183153025734921922674700 then (-4,-4) else (-4,-4)) else (if i = 174588755932389037098918153704254059184200 then (-73/557,0) else
   if i < 174588755932389037098918153704254059184200 then (-4,-4) else (-4,-4)))) else (if i = 1047532535594334222593508922197313256030250 then (1,0) else
   if i < 1047532535594334222593508922197313256030250 then (if i = 174588755932389037098918153732465158258700 then (1,0) else
   if i < 174588755932389037098918153732465158258700 then (if i = 174588755932389037098918153718359608721450 then (-1041/1114,0) else
   if i < 174588755932389037098918153718359608721450 then (-4,-4) else (-4,-4)) else (if i = 174588755932389037098918153802992905945100 then (1,0) else
   if i < 174588755932389037098918153802992905945100 then (-4,-4) else (-4,-4))) else (if i = 6285195213566005335561053533155668437106700 then (-968/557,0) else
   if i < 6285195213566005335561053533155668437106700 then (if i = 1047532535594334222593508922211418805567500 then (-73/557,0) else
   if i < 1047532535594334222593508922211418805567500 then (-4,-4) else (-4,-4)) else (-4,-4)))))))

private def p : X := ![0,0,1,1,3]

private theorem s0 : Sheet r p 0 ![0,0,1,1,12] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s1 : Sheet r p 0 ![0,0,1,2,11] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s2 : Sheet r p 0 ![0,0,1,3,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s3 : Sheet r p 0 ![0,0,1,4,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s4 : Sheet r p 0 ![0,0,1,5,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s5 : Sheet r p 0 ![0,0,1,6,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s6 : Sheet r p 0 ![0,0,1,7,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s7 : Sheet r p 0 ![0,0,1,8,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s8 : Sheet r p 0 ![0,0,1,9,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s9 : Sheet r p 0 ![0,0,1,10,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s10 : Sheet r p 0 ![0,0,2,2,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s11 : Sheet r p 0 ![0,0,2,3,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s12 : Sheet r p 0 ![0,0,2,4,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s13 : Sheet r p 0 ![0,0,2,5,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s14 : Sheet r p 0 ![0,0,2,6,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s15 : Sheet r p 0 ![0,0,2,7,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s16 : Sheet r p 0 ![0,0,2,8,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s17 : Sheet r p 0 ![0,0,2,9,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s18 : Sheet r p 0 ![0,0,3,3,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s19 : Sheet r p 0 ![0,0,3,4,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s20 : Sheet r p 0 ![0,0,3,5,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s21 : Sheet r p 0 ![0,0,3,6,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s22 : Sheet r p 0 ![0,0,3,7,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s23 : Sheet r p 0 ![0,0,3,8,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s24 : Sheet r p 0 ![0,0,4,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s25 : Sheet r p 0 ![0,0,4,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s26 : Sheet r p 0 ![0,0,4,6,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s27 : Sheet r p 0 ![0,0,4,7,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s28 : Sheet r p 0 ![0,0,5,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s29 : Sheet r p 0 ![0,0,5,6,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s30 : Sheet r p 0 ![0,1,1,1,11] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s31 : Sheet r p 0 ![0,1,1,2,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s32 : Sheet r p 0 ![0,1,1,3,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s33 : Sheet r p 0 ![0,1,1,4,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s34 : Sheet r p 0 ![0,1,1,5,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s35 : Sheet r p 0 ![0,1,1,6,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s36 : Sheet r p 0 ![0,1,1,7,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s37 : Sheet r p 0 ![0,1,1,8,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s38 : Sheet r p 0 ![0,1,1,9,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s39 : Sheet r p 0 ![0,1,2,2,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s40 : Sheet r p 0 ![0,1,2,3,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s41 : Sheet r p 0 ![0,1,2,4,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s42 : Sheet r p 0 ![0,1,2,5,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s43 : Sheet r p 0 ![0,1,2,6,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s44 : Sheet r p 0 ![0,1,2,7,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s45 : Sheet r p 0 ![0,1,2,8,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s46 : Sheet r p 0 ![0,1,3,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s47 : Sheet r p 0 ![0,1,3,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s48 : Sheet r p 0 ![0,1,3,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s49 : Sheet r p 0 ![0,1,3,6,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s50 : Sheet r p 0 ![0,1,3,7,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s51 : Sheet r p 0 ![0,1,4,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s52 : Sheet r p 0 ![0,1,4,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s53 : Sheet r p 0 ![0,1,4,6,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s54 : Sheet r p 0 ![0,1,5,5,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s55 : Sheet r p 0 ![0,2,1,1,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s56 : Sheet r p 0 ![0,2,1,2,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s57 : Sheet r p 0 ![0,2,1,3,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s58 : Sheet r p 0 ![0,2,1,4,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s59 : Sheet r p 0 ![0,2,1,5,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s60 : Sheet r p 0 ![0,2,1,6,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s61 : Sheet r p 0 ![0,2,1,7,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s62 : Sheet r p 0 ![0,2,1,8,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s63 : Sheet r p 0 ![0,2,2,2,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s64 : Sheet r p 0 ![0,2,2,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s65 : Sheet r p 0 ![0,2,2,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s66 : Sheet r p 0 ![0,2,2,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s67 : Sheet r p 0 ![0,2,2,6,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s68 : Sheet r p 0 ![0,2,2,7,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s69 : Sheet r p 0 ![0,2,3,3,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s70 : Sheet r p 0 ![0,2,3,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s71 : Sheet r p 0 ![0,2,3,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s72 : Sheet r p 0 ![0,2,3,6,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s73 : Sheet r p 0 ![0,2,4,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s74 : Sheet r p 0 ![0,2,4,5,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s75 : Sheet r p 0 ![0,3,1,1,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s76 : Sheet r p 0 ![0,3,1,2,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s77 : Sheet r p 0 ![0,3,1,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s78 : Sheet r p 0 ![0,3,1,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s79 : Sheet r p 0 ![0,3,1,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s80 : Sheet r p 0 ![0,3,1,6,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s81 : Sheet r p 0 ![0,3,1,7,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s82 : Sheet r p 0 ![0,3,2,2,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s83 : Sheet r p 0 ![0,3,2,3,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s84 : Sheet r p 0 ![0,3,2,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s85 : Sheet r p 0 ![0,3,2,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s86 : Sheet r p 0 ![0,3,2,6,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s87 : Sheet r p 0 ![0,3,3,3,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s88 : Sheet r p 0 ![0,3,3,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s89 : Sheet r p 0 ![0,3,3,5,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s90 : Sheet r p 0 ![0,3,4,4,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s91 : Sheet r p 0 ![0,4,1,1,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s92 : Sheet r p 0 ![0,4,1,2,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s93 : Sheet r p 0 ![0,4,1,3,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s94 : Sheet r p 0 ![0,4,1,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s95 : Sheet r p 0 ![0,4,1,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s96 : Sheet r p 0 ![0,4,1,6,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s97 : Sheet r p 0 ![0,4,2,2,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s98 : Sheet r p 0 ![0,4,2,3,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s99 : Sheet r p 0 ![0,4,2,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s100 : Sheet r p 0 ![0,4,2,5,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s101 : Sheet r p 0 ![0,4,3,3,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s102 : Sheet r p 0 ![0,4,3,4,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s103 : Sheet r p 0 ![0,5,1,1,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s104 : Sheet r p 0 ![0,5,1,2,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s105 : Sheet r p 0 ![0,5,1,3,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s106 : Sheet r p 0 ![0,5,1,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s107 : Sheet r p 0 ![0,5,1,5,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s108 : Sheet r p 0 ![0,5,2,2,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s109 : Sheet r p 0 ![0,5,2,3,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s110 : Sheet r p 0 ![0,5,2,4,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s111 : Sheet r p 0 ![0,5,3,3,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s112 : Sheet r p 0 ![0,6,1,1,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s113 : Sheet r p 0 ![0,6,1,2,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s114 : Sheet r p 0 ![0,6,1,3,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s115 : Sheet r p 0 ![0,6,1,4,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s116 : Sheet r p 0 ![0,6,2,2,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s117 : Sheet r p 0 ![0,6,2,3,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s118 : Sheet r p 0 ![0,7,1,1,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s119 : Sheet r p 0 ![0,7,1,2,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s120 : Sheet r p 0 ![0,7,1,3,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s121 : Sheet r p 0 ![0,7,2,2,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s122 : Sheet r p 0 ![0,8,1,1,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s123 : Sheet r p 0 ![0,8,1,2,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s124 : Sheet r p 0 ![0,9,1,1,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s125 : Sheet r p 0 ![1,1,1,1,10] (-968/152061) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s126 : Sheet r p 0 ![1,1,1,2,9] (-1460/1672671) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s127 : Sheet r p 0 ![1,1,1,3,8] (9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s128 : Sheet r p 0 ![1,1,1,4,7] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s129 : Sheet r p 0 ![1,1,1,5,6] (5/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s130 : Sheet r p 0 ![1,1,1,6,5] (-20/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s131 : Sheet r p 0 ![1,1,1,7,4] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s132 : Sheet r p 0 ![1,1,1,8,3] (9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s133 : Sheet r p 0 ![1,1,2,2,8] (12/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s134 : Sheet r p 0 ![1,1,2,3,7] (-12528/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s135 : Sheet r p 0 ![1,1,2,4,6] (-1136/79651) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s136 : Sheet r p 0 ![1,1,2,5,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s137 : Sheet r p 0 ![1,1,2,6,4] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s138 : Sheet r p 0 ![1,1,2,7,3] (-64/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s139 : Sheet r p 0 ![1,1,3,3,6] (285/79651) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s140 : Sheet r p 0 ![1,1,3,4,5] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s141 : Sheet r p 0 ![1,1,3,5,4] (-2988/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s142 : Sheet r p 0 ![1,1,3,6,3] (3/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s143 : Sheet r p 0 ![1,1,4,4,4] (-19920/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s144 : Sheet r p 0 ![1,1,4,5,3] (-4404/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s145 : Sheet r p 0 ![1,2,1,1,9] (20/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s146 : Sheet r p 0 ![1,2,1,2,8] (-6246/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s147 : Sheet r p 0 ![1,2,1,3,7] (-2648/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s148 : Sheet r p 0 ![1,2,1,4,6] (-2752/238953) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s149 : Sheet r p 0 ![1,2,1,5,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s150 : Sheet r p 0 ![1,2,1,6,4] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s151 : Sheet r p 0 ![1,2,1,7,3] (16/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s152 : Sheet r p 0 ![1,2,2,2,7] (32288/1672671) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s153 : Sheet r p 0 ![1,2,2,3,6] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s154 : Sheet r p 0 ![1,2,2,4,5] (-11008/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s155 : Sheet r p 0 ![1,2,2,5,4] (-15832/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s156 : Sheet r p 0 ![1,2,2,6,3] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s157 : Sheet r p 0 ![1,2,3,3,5] (-1674/42889) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s158 : Sheet r p 0 ![1,2,3,4,4] (6290/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s159 : Sheet r p 0 ![1,2,3,5,3] (-4482/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s160 : Sheet r p 0 ![1,2,4,4,3] (40/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s161 : Sheet r p 0 ![1,3,1,1,8] (9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s162 : Sheet r p 0 ![1,3,1,2,7] (-5168/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s163 : Sheet r p 0 ![1,3,1,3,6] (-279/12254) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s164 : Sheet r p 0 ![1,3,1,4,5] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s165 : Sheet r p 0 ![1,3,1,5,4] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s166 : Sheet r p 0 ![1,3,1,6,3] (-14115/318604) (15/57265208) (5/400456) :=
  close_leaf (by decide +kernel)

private theorem s167 : Sheet r p 0 ![1,3,2,2,6] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s168 : Sheet r p 0 ![1,3,2,3,5] (-5958/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s169 : Sheet r p 0 ![1,3,2,4,4] (4980/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s170 : Sheet r p 0 ![1,3,2,5,3] (-17811/557557) (-45/100214114) (0) :=
  close_leaf (by decide +kernel)

private theorem s171 : Sheet r p 0 ![1,3,3,3,4] (5580/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s172 : Sheet r p 0 ![1,3,3,4,3] (9045/2230228) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s173 : Sheet r p 0 ![1,4,1,1,7] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s174 : Sheet r p 0 ![1,4,1,2,6] (-1492/238953) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s175 : Sheet r p 0 ![1,4,1,3,5] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s176 : Sheet r p 0 ![1,4,1,4,4] (-140890/1672671) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s177 : Sheet r p 0 ![1,4,1,5,3] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s178 : Sheet r p 0 ![1,4,2,2,5] (-24216/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s179 : Sheet r p 0 ![1,4,2,3,4] (40/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s180 : Sheet r p 0 ![1,4,2,4,3] (40/1001) (75/100214114) (15/800912) :=
  close_leaf (by decide +kernel)

private theorem s181 : Sheet r p 0 ![1,4,3,3,3] (-70335/1115114) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s182 : Sheet r p 0 ![1,5,1,1,6] (5/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s183 : Sheet r p 0 ![1,5,1,2,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s184 : Sheet r p 0 ![1,5,1,3,4] (10722/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s185 : Sheet r p 0 ![1,5,1,4,3] (309/79651) (-50/50107057) (0) :=
  close_leaf (by decide +kernel)

private theorem s186 : Sheet r p 0 ![1,5,2,2,4] (-29256/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s187 : Sheet r p 0 ![1,5,2,3,3] (-7191/1115114) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s188 : Sheet r p 0 ![1,6,1,1,5] (-20/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s189 : Sheet r p 0 ![1,6,1,2,4] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s190 : Sheet r p 0 ![1,6,1,3,3] (4569/318604) (25/28632604) (25/600684) :=
  close_leaf (by decide +kernel)

private theorem s191 : Sheet r p 0 ![1,6,2,2,3] (4/143) (-25/14316302) (0) :=
  close_leaf (by decide +kernel)

private theorem s192 : Sheet r p 0 ![1,7,1,1,4] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s193 : Sheet r p 0 ![1,7,1,2,3] (-32828/557557) (2/1952223) (11/171624) :=
  close_leaf (by decide +kernel)

private theorem s194 : Sheet r p 0 ![1,8,1,1,3] (9/1001) (-3/2602964) (0) :=
  close_leaf (by decide +kernel)

private theorem s195 : Sheet r p 0 ![2,2,1,1,8] (-876/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s196 : Sheet r p 0 ![2,2,1,2,7] (32288/1672671) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s197 : Sheet r p 0 ![2,2,1,3,6] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s198 : Sheet r p 0 ![2,2,1,4,5] (-13632/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s199 : Sheet r p 0 ![2,2,1,5,4] (-37640/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s200 : Sheet r p 0 ![2,2,1,6,3] (-1979/79651) (-5/14316302) (0) :=
  close_leaf (by decide +kernel)

private theorem s201 : Sheet r p 0 ![2,2,2,2,6] (-34808/238953) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s202 : Sheet r p 0 ![2,2,2,3,5] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s203 : Sheet r p 0 ![2,2,2,4,4] (160/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s204 : Sheet r p 0 ![2,2,2,5,3] (48/1001) (30/50107057) (5/400456) :=
  close_leaf (by decide +kernel)

private theorem s205 : Sheet r p 0 ![2,2,3,3,4] (9960/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s206 : Sheet r p 0 ![2,2,3,4,3] (-38400/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s207 : Sheet r p 0 ![2,3,1,1,7] (-576/42889) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s208 : Sheet r p 0 ![2,3,1,2,6] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s209 : Sheet r p 0 ![2,3,1,3,5] (-12384/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s210 : Sheet r p 0 ![2,3,1,4,4] (20905/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s211 : Sheet r p 0 ![2,3,1,5,3] (36/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s212 : Sheet r p 0 ![2,3,2,2,5] (2316/50687) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s213 : Sheet r p 0 ![2,3,2,3,4] (-38400/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s214 : Sheet r p 0 ![2,3,2,4,3] (-14220/557557) (-75/200428228) (0) :=
  close_leaf (by decide +kernel)

private theorem s215 : Sheet r p 0 ![2,3,3,3,3] (72/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s216 : Sheet r p 0 ![2,4,1,1,6] (-152/6127) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s217 : Sheet r p 0 ![2,4,1,2,5] (-5464/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s218 : Sheet r p 0 ![2,4,1,3,4] (1145/79651) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s219 : Sheet r p 0 ![2,4,1,4,3] (40/1001) (25/27331122) (55/2402736) :=
  close_leaf (by decide +kernel)

private theorem s220 : Sheet r p 0 ![2,4,2,2,4] (160/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s221 : Sheet r p 0 ![2,4,2,3,3] (-27915/1115114) (-225/200428228) (0) :=
  close_leaf (by decide +kernel)

private theorem s222 : Sheet r p 0 ![2,5,1,1,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s223 : Sheet r p 0 ![2,5,1,2,4] (-20688/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s224 : Sheet r p 0 ![2,5,1,3,3] (-29439/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s225 : Sheet r p 0 ![2,5,2,2,3] (48/1001) (150/50107057) (25/400456) :=
  close_leaf (by decide +kernel)

private theorem s226 : Sheet r p 0 ![2,6,1,1,4] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s227 : Sheet r p 0 ![2,6,1,2,3] (4/143) (-2/1651881) (0) :=
  close_leaf (by decide +kernel)

private theorem s228 : Sheet r p 0 ![2,7,1,1,3] (-400/42889) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s229 : Sheet r p 0 ![3,3,1,1,6] (285/79651) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s230 : Sheet r p 0 ![3,3,1,2,5] (-20628/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s231 : Sheet r p 0 ![3,3,1,3,4] (11745/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s232 : Sheet r p 0 ![3,3,1,4,3] (-503865/4460456) (-75/100214114) (0) :=
  close_leaf (by decide +kernel)

private theorem s233 : Sheet r p 0 ![3,3,2,2,4] (11535/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s234 : Sheet r p 0 ![3,3,2,3,3] (39789/557557) (90/50107057) (5/200228) :=
  close_leaf (by decide +kernel)

private theorem s235 : Sheet r p 0 ![3,4,1,1,5] (12612/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s236 : Sheet r p 0 ![3,4,1,2,4] (2395/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s237 : Sheet r p 0 ![3,4,1,3,3] (13185/557557) (-75/400856456) (0) :=
  close_leaf (by decide +kernel)

private theorem s238 : Sheet r p 0 ![3,4,2,2,3] (-38925/557557) (-75/50107057) (0) :=
  close_leaf (by decide +kernel)

private theorem s239 : Sheet r p 0 ![3,5,1,1,4] (4296/557557) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s240 : Sheet r p 0 ![3,5,1,2,3] (12609/557557) (-69/100214114) (0) :=
  close_leaf (by decide +kernel)

private theorem s241 : Sheet r p 0 ![3,6,1,1,3] (-4038/79651) (1/550627) (13/150171) :=
  close_leaf (by decide +kernel)

private theorem s242 : Sheet r p 0 ![4,4,1,1,4] (-3140/79651) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s243 : Sheet r p 0 ![4,4,1,2,3] (-2175/557557) (290/150321171) (29/600684) :=
  close_leaf (by decide +kernel)

private theorem s244 : Sheet r p 0 ![4,5,1,1,3] (11196/557557) (-58/50107057) (0) :=
  close_leaf (by decide +kernel)

private theorem s245 : Sheet r p 1 ![0,0,1,1,11] (0) (0) (0) :=
  close
    (child 1 s30 (by decide +kernel) (by decide +kernel))
    (child 1 s30 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 4 s0 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s246 : Sheet r p 1 ![0,0,1,2,10] (0) (0) (0) :=
  close
    (child 1 s31 (by decide +kernel) (by decide +kernel))
    (child 1 s31 (by decide +kernel) (by decide +kernel))
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 3 s2 (by decide +kernel) (by decide +kernel))
    (child 4 s1 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s247 : Sheet r p 1 ![0,0,1,3,9] (0) (0) (0) :=
  close
    (child 1 s32 (by decide +kernel) (by decide +kernel))
    (child 1 s32 (by decide +kernel) (by decide +kernel))
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 3 s3 (by decide +kernel) (by decide +kernel))
    (child 4 s2 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s248 : Sheet r p 1 ![0,0,1,4,8] (0) (0) (0) :=
  close
    (child 1 s33 (by decide +kernel) (by decide +kernel))
    (child 1 s33 (by decide +kernel) (by decide +kernel))
    (child 2 s12 (by decide +kernel) (by decide +kernel))
    (child 3 s4 (by decide +kernel) (by decide +kernel))
    (child 4 s3 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s249 : Sheet r p 1 ![0,0,1,5,7] (0) (0) (0) :=
  close
    (child 1 s34 (by decide +kernel) (by decide +kernel))
    (child 1 s34 (by decide +kernel) (by decide +kernel))
    (child 2 s13 (by decide +kernel) (by decide +kernel))
    (child 3 s5 (by decide +kernel) (by decide +kernel))
    (child 4 s4 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s250 : Sheet r p 1 ![0,0,1,6,6] (0) (0) (0) :=
  close
    (child 1 s35 (by decide +kernel) (by decide +kernel))
    (child 1 s35 (by decide +kernel) (by decide +kernel))
    (child 2 s14 (by decide +kernel) (by decide +kernel))
    (child 3 s6 (by decide +kernel) (by decide +kernel))
    (child 4 s5 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s251 : Sheet r p 1 ![0,0,1,7,5] (0) (0) (0) :=
  close
    (child 1 s36 (by decide +kernel) (by decide +kernel))
    (child 1 s36 (by decide +kernel) (by decide +kernel))
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 3 s7 (by decide +kernel) (by decide +kernel))
    (child 4 s6 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s252 : Sheet r p 1 ![0,0,1,8,4] (0) (0) (0) :=
  close
    (child 1 s37 (by decide +kernel) (by decide +kernel))
    (child 1 s37 (by decide +kernel) (by decide +kernel))
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 3 s8 (by decide +kernel) (by decide +kernel))
    (child 4 s7 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s253 : Sheet r p 1 ![0,0,1,9,3] (0) (0) (0) :=
  close
    (child 1 s38 (by decide +kernel) (by decide +kernel))
    (child 1 s38 (by decide +kernel) (by decide +kernel))
    (child 2 s17 (by decide +kernel) (by decide +kernel))
    (child 3 s9 (by decide +kernel) (by decide +kernel))
    (child 4 s8 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s254 : Sheet r p 1 ![0,0,2,2,9] (0) (0) (0) :=
  close
    (child 1 s39 (by decide +kernel) (by decide +kernel))
    (child 1 s39 (by decide +kernel) (by decide +kernel))
    (child 3 s11 (by decide +kernel) (by decide +kernel))
    (child 3 s11 (by decide +kernel) (by decide +kernel))
    (child 4 s10 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s255 : Sheet r p 1 ![0,0,2,3,8] (0) (0) (0) :=
  close
    (child 1 s40 (by decide +kernel) (by decide +kernel))
    (child 1 s40 (by decide +kernel) (by decide +kernel))
    (child 2 s18 (by decide +kernel) (by decide +kernel))
    (child 3 s12 (by decide +kernel) (by decide +kernel))
    (child 4 s11 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s256 : Sheet r p 1 ![0,0,2,4,7] (0) (0) (0) :=
  close
    (child 1 s41 (by decide +kernel) (by decide +kernel))
    (child 1 s41 (by decide +kernel) (by decide +kernel))
    (child 2 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s13 (by decide +kernel) (by decide +kernel))
    (child 4 s12 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s257 : Sheet r p 1 ![0,0,2,5,6] (0) (0) (0) :=
  close
    (child 1 s42 (by decide +kernel) (by decide +kernel))
    (child 1 s42 (by decide +kernel) (by decide +kernel))
    (child 2 s20 (by decide +kernel) (by decide +kernel))
    (child 3 s14 (by decide +kernel) (by decide +kernel))
    (child 4 s13 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s258 : Sheet r p 1 ![0,0,2,6,5] (0) (0) (0) :=
  close
    (child 1 s43 (by decide +kernel) (by decide +kernel))
    (child 1 s43 (by decide +kernel) (by decide +kernel))
    (child 2 s21 (by decide +kernel) (by decide +kernel))
    (child 3 s15 (by decide +kernel) (by decide +kernel))
    (child 4 s14 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s259 : Sheet r p 1 ![0,0,2,7,4] (0) (0) (0) :=
  close
    (child 1 s44 (by decide +kernel) (by decide +kernel))
    (child 1 s44 (by decide +kernel) (by decide +kernel))
    (child 2 s22 (by decide +kernel) (by decide +kernel))
    (child 3 s16 (by decide +kernel) (by decide +kernel))
    (child 4 s15 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s260 : Sheet r p 1 ![0,0,2,8,3] (0) (0) (0) :=
  close
    (child 1 s45 (by decide +kernel) (by decide +kernel))
    (child 1 s45 (by decide +kernel) (by decide +kernel))
    (child 2 s23 (by decide +kernel) (by decide +kernel))
    (child 3 s17 (by decide +kernel) (by decide +kernel))
    (child 4 s16 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s261 : Sheet r p 1 ![0,0,3,3,7] (0) (0) (0) :=
  close
    (child 1 s46 (by decide +kernel) (by decide +kernel))
    (child 1 s46 (by decide +kernel) (by decide +kernel))
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 4 s18 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s262 : Sheet r p 1 ![0,0,3,4,6] (0) (0) (0) :=
  close
    (child 1 s47 (by decide +kernel) (by decide +kernel))
    (child 1 s47 (by decide +kernel) (by decide +kernel))
    (child 2 s24 (by decide +kernel) (by decide +kernel))
    (child 3 s20 (by decide +kernel) (by decide +kernel))
    (child 4 s19 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s263 : Sheet r p 1 ![0,0,3,5,5] (0) (0) (0) :=
  close
    (child 1 s48 (by decide +kernel) (by decide +kernel))
    (child 1 s48 (by decide +kernel) (by decide +kernel))
    (child 2 s25 (by decide +kernel) (by decide +kernel))
    (child 3 s21 (by decide +kernel) (by decide +kernel))
    (child 4 s20 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s264 : Sheet r p 1 ![0,0,3,6,4] (0) (0) (0) :=
  close
    (child 1 s49 (by decide +kernel) (by decide +kernel))
    (child 1 s49 (by decide +kernel) (by decide +kernel))
    (child 2 s26 (by decide +kernel) (by decide +kernel))
    (child 3 s22 (by decide +kernel) (by decide +kernel))
    (child 4 s21 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s265 : Sheet r p 1 ![0,0,3,7,3] (0) (0) (0) :=
  close
    (child 1 s50 (by decide +kernel) (by decide +kernel))
    (child 1 s50 (by decide +kernel) (by decide +kernel))
    (child 2 s27 (by decide +kernel) (by decide +kernel))
    (child 3 s23 (by decide +kernel) (by decide +kernel))
    (child 4 s22 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s266 : Sheet r p 1 ![0,0,4,4,5] (0) (0) (0) :=
  close
    (child 1 s51 (by decide +kernel) (by decide +kernel))
    (child 1 s51 (by decide +kernel) (by decide +kernel))
    (child 3 s25 (by decide +kernel) (by decide +kernel))
    (child 3 s25 (by decide +kernel) (by decide +kernel))
    (child 4 s24 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s267 : Sheet r p 1 ![0,0,4,5,4] (0) (0) (0) :=
  close
    (child 1 s52 (by decide +kernel) (by decide +kernel))
    (child 1 s52 (by decide +kernel) (by decide +kernel))
    (child 2 s28 (by decide +kernel) (by decide +kernel))
    (child 3 s26 (by decide +kernel) (by decide +kernel))
    (child 4 s25 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s268 : Sheet r p 1 ![0,0,4,6,3] (0) (0) (0) :=
  close
    (child 1 s53 (by decide +kernel) (by decide +kernel))
    (child 1 s53 (by decide +kernel) (by decide +kernel))
    (child 2 s29 (by decide +kernel) (by decide +kernel))
    (child 3 s27 (by decide +kernel) (by decide +kernel))
    (child 4 s26 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s269 : Sheet r p 1 ![0,0,5,5,3] (0) (0) (0) :=
  close
    (child 1 s54 (by decide +kernel) (by decide +kernel))
    (child 1 s54 (by decide +kernel) (by decide +kernel))
    (child 3 s29 (by decide +kernel) (by decide +kernel))
    (child 3 s29 (by decide +kernel) (by decide +kernel))
    (child 4 s28 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s270 : Sheet r p 1 ![0,1,1,1,10] (-968/760305) (0) (0) :=
  close
    (child 0 s125 (by decide +kernel) (by decide +kernel))
    (child 1 s55 (by decide +kernel) (by decide +kernel))
    (child 3 s31 (by decide +kernel) (by decide +kernel))
    (child 3 s31 (by decide +kernel) (by decide +kernel))
    (child 4 s30 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s271 : Sheet r p 1 ![0,1,1,2,9] (-292/1672671) (0) (0) :=
  close
    (child 0 s126 (by decide +kernel) (by decide +kernel))
    (child 1 s56 (by decide +kernel) (by decide +kernel))
    (child 2 s39 (by decide +kernel) (by decide +kernel))
    (child 3 s32 (by decide +kernel) (by decide +kernel))
    (child 4 s31 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s272 : Sheet r p 1 ![0,1,1,3,8] (9/5005) (0) (0) :=
  close
    (child 0 s127 (by decide +kernel) (by decide +kernel))
    (child 1 s57 (by decide +kernel) (by decide +kernel))
    (child 2 s40 (by decide +kernel) (by decide +kernel))
    (child 3 s33 (by decide +kernel) (by decide +kernel))
    (child 4 s32 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s273 : Sheet r p 1 ![0,1,1,4,7] (32/15015) (0) (0) :=
  close
    (child 0 s128 (by decide +kernel) (by decide +kernel))
    (child 1 s58 (by decide +kernel) (by decide +kernel))
    (child 2 s41 (by decide +kernel) (by decide +kernel))
    (child 3 s34 (by decide +kernel) (by decide +kernel))
    (child 4 s33 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s274 : Sheet r p 1 ![0,1,1,5,6] (1/429) (0) (0) :=
  close
    (child 0 s129 (by decide +kernel) (by decide +kernel))
    (child 1 s59 (by decide +kernel) (by decide +kernel))
    (child 2 s42 (by decide +kernel) (by decide +kernel))
    (child 3 s35 (by decide +kernel) (by decide +kernel))
    (child 4 s34 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s275 : Sheet r p 1 ![0,1,1,6,5] (-4/429) (0) (0) :=
  close
    (child 0 s130 (by decide +kernel) (by decide +kernel))
    (child 1 s60 (by decide +kernel) (by decide +kernel))
    (child 2 s43 (by decide +kernel) (by decide +kernel))
    (child 3 s36 (by decide +kernel) (by decide +kernel))
    (child 4 s35 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s276 : Sheet r p 1 ![0,1,1,7,4] (32/15015) (0) (0) :=
  close
    (child 0 s131 (by decide +kernel) (by decide +kernel))
    (child 1 s61 (by decide +kernel) (by decide +kernel))
    (child 2 s44 (by decide +kernel) (by decide +kernel))
    (child 3 s37 (by decide +kernel) (by decide +kernel))
    (child 4 s36 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s277 : Sheet r p 1 ![0,1,1,8,3] (9/5005) (0) (0) :=
  close
    (child 0 s132 (by decide +kernel) (by decide +kernel))
    (child 1 s62 (by decide +kernel) (by decide +kernel))
    (child 2 s45 (by decide +kernel) (by decide +kernel))
    (child 3 s38 (by decide +kernel) (by decide +kernel))
    (child 4 s37 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s278 : Sheet r p 1 ![0,1,2,2,8] (12/5005) (0) (0) :=
  close
    (child 0 s133 (by decide +kernel) (by decide +kernel))
    (child 1 s63 (by decide +kernel) (by decide +kernel))
    (child 3 s40 (by decide +kernel) (by decide +kernel))
    (child 3 s40 (by decide +kernel) (by decide +kernel))
    (child 4 s39 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s279 : Sheet r p 1 ![0,1,2,3,7] (-12528/2787785) (0) (0) :=
  close
    (child 0 s134 (by decide +kernel) (by decide +kernel))
    (child 1 s64 (by decide +kernel) (by decide +kernel))
    (child 2 s46 (by decide +kernel) (by decide +kernel))
    (child 3 s41 (by decide +kernel) (by decide +kernel))
    (child 4 s40 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s280 : Sheet r p 1 ![0,1,2,4,6] (-1136/398255) (0) (0) :=
  close
    (child 0 s135 (by decide +kernel) (by decide +kernel))
    (child 1 s65 (by decide +kernel) (by decide +kernel))
    (child 2 s47 (by decide +kernel) (by decide +kernel))
    (child 3 s42 (by decide +kernel) (by decide +kernel))
    (child 4 s41 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s281 : Sheet r p 1 ![0,1,2,5,5] (4/1001) (0) (0) :=
  close
    (child 0 s136 (by decide +kernel) (by decide +kernel))
    (child 1 s66 (by decide +kernel) (by decide +kernel))
    (child 2 s48 (by decide +kernel) (by decide +kernel))
    (child 3 s43 (by decide +kernel) (by decide +kernel))
    (child 4 s42 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s282 : Sheet r p 1 ![0,1,2,6,4] (8/2145) (0) (0) :=
  close
    (child 0 s137 (by decide +kernel) (by decide +kernel))
    (child 1 s67 (by decide +kernel) (by decide +kernel))
    (child 2 s49 (by decide +kernel) (by decide +kernel))
    (child 3 s44 (by decide +kernel) (by decide +kernel))
    (child 4 s43 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s283 : Sheet r p 1 ![0,1,2,7,3] (-64/5005) (0) (0) :=
  close
    (child 0 s138 (by decide +kernel) (by decide +kernel))
    (child 1 s68 (by decide +kernel) (by decide +kernel))
    (child 2 s50 (by decide +kernel) (by decide +kernel))
    (child 3 s45 (by decide +kernel) (by decide +kernel))
    (child 4 s44 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s284 : Sheet r p 1 ![0,1,3,3,6] (57/79651) (0) (0) :=
  close
    (child 0 s139 (by decide +kernel) (by decide +kernel))
    (child 1 s69 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 4 s46 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s285 : Sheet r p 1 ![0,1,3,4,5] (24/5005) (0) (0) :=
  close
    (child 0 s140 (by decide +kernel) (by decide +kernel))
    (child 1 s70 (by decide +kernel) (by decide +kernel))
    (child 2 s51 (by decide +kernel) (by decide +kernel))
    (child 3 s48 (by decide +kernel) (by decide +kernel))
    (child 4 s47 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s286 : Sheet r p 1 ![0,1,3,5,4] (-2988/2787785) (0) (0) :=
  close
    (child 0 s141 (by decide +kernel) (by decide +kernel))
    (child 1 s71 (by decide +kernel) (by decide +kernel))
    (child 2 s52 (by decide +kernel) (by decide +kernel))
    (child 3 s49 (by decide +kernel) (by decide +kernel))
    (child 4 s48 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s287 : Sheet r p 1 ![0,1,3,6,3] (3/715) (0) (0) :=
  close
    (child 0 s142 (by decide +kernel) (by decide +kernel))
    (child 1 s72 (by decide +kernel) (by decide +kernel))
    (child 2 s53 (by decide +kernel) (by decide +kernel))
    (child 3 s50 (by decide +kernel) (by decide +kernel))
    (child 4 s49 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s288 : Sheet r p 1 ![0,1,4,4,4] (-3984/557557) (0) (0) :=
  close
    (child 0 s143 (by decide +kernel) (by decide +kernel))
    (child 1 s73 (by decide +kernel) (by decide +kernel))
    (child 3 s52 (by decide +kernel) (by decide +kernel))
    (child 3 s52 (by decide +kernel) (by decide +kernel))
    (child 4 s51 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s289 : Sheet r p 1 ![0,1,4,5,3] (-4404/2787785) (0) (0) :=
  close
    (child 0 s144 (by decide +kernel) (by decide +kernel))
    (child 1 s74 (by decide +kernel) (by decide +kernel))
    (child 2 s54 (by decide +kernel) (by decide +kernel))
    (child 3 s53 (by decide +kernel) (by decide +kernel))
    (child 4 s52 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s290 : Sheet r p 1 ![0,2,1,1,9] (4/3003) (0) (0) :=
  close
    (child 0 s145 (by decide +kernel) (by decide +kernel))
    (child 1 s75 (by decide +kernel) (by decide +kernel))
    (child 3 s56 (by decide +kernel) (by decide +kernel))
    (child 3 s56 (by decide +kernel) (by decide +kernel))
    (child 4 s55 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s291 : Sheet r p 1 ![0,2,1,2,8] (-6246/2787785) (0) (0) :=
  close
    (child 0 s146 (by decide +kernel) (by decide +kernel))
    (child 1 s76 (by decide +kernel) (by decide +kernel))
    (child 2 s63 (by decide +kernel) (by decide +kernel))
    (child 3 s57 (by decide +kernel) (by decide +kernel))
    (child 4 s56 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s292 : Sheet r p 1 ![0,2,1,3,7] (-2648/2787785) (0) (0) :=
  close
    (child 0 s147 (by decide +kernel) (by decide +kernel))
    (child 1 s77 (by decide +kernel) (by decide +kernel))
    (child 2 s64 (by decide +kernel) (by decide +kernel))
    (child 3 s58 (by decide +kernel) (by decide +kernel))
    (child 4 s57 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s293 : Sheet r p 1 ![0,2,1,4,6] (-2752/1194765) (0) (0) :=
  close
    (child 0 s148 (by decide +kernel) (by decide +kernel))
    (child 1 s78 (by decide +kernel) (by decide +kernel))
    (child 2 s65 (by decide +kernel) (by decide +kernel))
    (child 3 s59 (by decide +kernel) (by decide +kernel))
    (child 4 s58 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s294 : Sheet r p 1 ![0,2,1,5,5] (4/1001) (0) (0) :=
  close
    (child 0 s149 (by decide +kernel) (by decide +kernel))
    (child 1 s79 (by decide +kernel) (by decide +kernel))
    (child 2 s66 (by decide +kernel) (by decide +kernel))
    (child 3 s60 (by decide +kernel) (by decide +kernel))
    (child 4 s59 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s295 : Sheet r p 1 ![0,2,1,6,4] (8/2145) (0) (0) :=
  close
    (child 0 s150 (by decide +kernel) (by decide +kernel))
    (child 1 s80 (by decide +kernel) (by decide +kernel))
    (child 2 s67 (by decide +kernel) (by decide +kernel))
    (child 3 s61 (by decide +kernel) (by decide +kernel))
    (child 4 s60 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s296 : Sheet r p 1 ![0,2,1,7,3] (16/5005) (0) (0) :=
  close
    (child 0 s151 (by decide +kernel) (by decide +kernel))
    (child 1 s81 (by decide +kernel) (by decide +kernel))
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 3 s62 (by decide +kernel) (by decide +kernel))
    (child 4 s61 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s297 : Sheet r p 1 ![0,2,2,2,7] (32288/8363355) (0) (0) :=
  close
    (child 0 s152 (by decide +kernel) (by decide +kernel))
    (child 1 s82 (by decide +kernel) (by decide +kernel))
    (child 3 s64 (by decide +kernel) (by decide +kernel))
    (child 3 s64 (by decide +kernel) (by decide +kernel))
    (child 4 s63 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s298 : Sheet r p 1 ![0,2,2,3,6] (4/715) (0) (0) :=
  close
    (child 0 s153 (by decide +kernel) (by decide +kernel))
    (child 1 s83 (by decide +kernel) (by decide +kernel))
    (child 2 s69 (by decide +kernel) (by decide +kernel))
    (child 3 s65 (by decide +kernel) (by decide +kernel))
    (child 4 s64 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s299 : Sheet r p 1 ![0,2,2,4,5] (-11008/2787785) (0) (0) :=
  close
    (child 0 s154 (by decide +kernel) (by decide +kernel))
    (child 1 s84 (by decide +kernel) (by decide +kernel))
    (child 2 s70 (by decide +kernel) (by decide +kernel))
    (child 3 s66 (by decide +kernel) (by decide +kernel))
    (child 4 s65 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s300 : Sheet r p 1 ![0,2,2,5,4] (-15832/2787785) (0) (0) :=
  close
    (child 0 s155 (by decide +kernel) (by decide +kernel))
    (child 1 s85 (by decide +kernel) (by decide +kernel))
    (child 2 s71 (by decide +kernel) (by decide +kernel))
    (child 3 s67 (by decide +kernel) (by decide +kernel))
    (child 4 s66 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s301 : Sheet r p 1 ![0,2,2,6,3] (4/715) (0) (0) :=
  close
    (child 0 s156 (by decide +kernel) (by decide +kernel))
    (child 1 s86 (by decide +kernel) (by decide +kernel))
    (child 2 s72 (by decide +kernel) (by decide +kernel))
    (child 3 s68 (by decide +kernel) (by decide +kernel))
    (child 4 s67 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s302 : Sheet r p 1 ![0,2,3,3,5] (-1674/214445) (0) (0) :=
  close
    (child 0 s157 (by decide +kernel) (by decide +kernel))
    (child 1 s87 (by decide +kernel) (by decide +kernel))
    (child 3 s70 (by decide +kernel) (by decide +kernel))
    (child 3 s70 (by decide +kernel) (by decide +kernel))
    (child 4 s69 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s303 : Sheet r p 1 ![0,2,3,4,4] (1258/557557) (0) (0) :=
  close
    (child 0 s158 (by decide +kernel) (by decide +kernel))
    (child 1 s88 (by decide +kernel) (by decide +kernel))
    (child 2 s73 (by decide +kernel) (by decide +kernel))
    (child 3 s71 (by decide +kernel) (by decide +kernel))
    (child 4 s70 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s304 : Sheet r p 1 ![0,2,3,5,3] (-4482/2787785) (0) (0) :=
  close
    (child 0 s159 (by decide +kernel) (by decide +kernel))
    (child 1 s89 (by decide +kernel) (by decide +kernel))
    (child 2 s74 (by decide +kernel) (by decide +kernel))
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 4 s71 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s305 : Sheet r p 1 ![0,2,4,4,3] (8/1001) (0) (0) :=
  close
    (child 0 s160 (by decide +kernel) (by decide +kernel))
    (child 1 s90 (by decide +kernel) (by decide +kernel))
    (child 3 s74 (by decide +kernel) (by decide +kernel))
    (child 3 s74 (by decide +kernel) (by decide +kernel))
    (child 4 s73 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s306 : Sheet r p 1 ![0,3,1,1,8] (9/5005) (0) (0) :=
  close
    (child 0 s161 (by decide +kernel) (by decide +kernel))
    (child 1 s91 (by decide +kernel) (by decide +kernel))
    (child 3 s76 (by decide +kernel) (by decide +kernel))
    (child 3 s76 (by decide +kernel) (by decide +kernel))
    (child 4 s75 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s307 : Sheet r p 1 ![0,3,1,2,7] (-5168/2787785) (0) (0) :=
  close
    (child 0 s162 (by decide +kernel) (by decide +kernel))
    (child 1 s92 (by decide +kernel) (by decide +kernel))
    (child 2 s82 (by decide +kernel) (by decide +kernel))
    (child 3 s77 (by decide +kernel) (by decide +kernel))
    (child 4 s76 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s308 : Sheet r p 1 ![0,3,1,3,6] (-279/61270) (0) (0) :=
  close
    (child 0 s163 (by decide +kernel) (by decide +kernel))
    (child 1 s93 (by decide +kernel) (by decide +kernel))
    (child 2 s83 (by decide +kernel) (by decide +kernel))
    (child 3 s78 (by decide +kernel) (by decide +kernel))
    (child 4 s77 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s309 : Sheet r p 1 ![0,3,1,4,5] (24/5005) (0) (0) :=
  close
    (child 0 s164 (by decide +kernel) (by decide +kernel))
    (child 1 s94 (by decide +kernel) (by decide +kernel))
    (child 2 s84 (by decide +kernel) (by decide +kernel))
    (child 3 s79 (by decide +kernel) (by decide +kernel))
    (child 4 s78 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s310 : Sheet r p 1 ![0,3,1,5,4] (24/5005) (0) (0) :=
  close
    (child 0 s165 (by decide +kernel) (by decide +kernel))
    (child 1 s95 (by decide +kernel) (by decide +kernel))
    (child 2 s85 (by decide +kernel) (by decide +kernel))
    (child 3 s80 (by decide +kernel) (by decide +kernel))
    (child 4 s79 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s311 : Sheet r p 1 ![0,3,1,6,3] (-2823/318604) (3/57265208) (1/400456) :=
  close
    (child 0 s166 (by decide +kernel) (by decide +kernel))
    (child 1 s96 (by decide +kernel) (by decide +kernel))
    (child 2 s86 (by decide +kernel) (by decide +kernel))
    (child 3 s81 (by decide +kernel) (by decide +kernel))
    (child 4 s80 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s312 : Sheet r p 1 ![0,3,2,2,6] (4/715) (0) (0) :=
  close
    (child 0 s167 (by decide +kernel) (by decide +kernel))
    (child 1 s97 (by decide +kernel) (by decide +kernel))
    (child 3 s83 (by decide +kernel) (by decide +kernel))
    (child 3 s83 (by decide +kernel) (by decide +kernel))
    (child 4 s82 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s313 : Sheet r p 1 ![0,3,2,3,5] (-5958/2787785) (0) (0) :=
  close
    (child 0 s168 (by decide +kernel) (by decide +kernel))
    (child 1 s98 (by decide +kernel) (by decide +kernel))
    (child 2 s87 (by decide +kernel) (by decide +kernel))
    (child 3 s84 (by decide +kernel) (by decide +kernel))
    (child 4 s83 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s314 : Sheet r p 1 ![0,3,2,4,4] (996/557557) (0) (0) :=
  close
    (child 0 s169 (by decide +kernel) (by decide +kernel))
    (child 1 s99 (by decide +kernel) (by decide +kernel))
    (child 2 s88 (by decide +kernel) (by decide +kernel))
    (child 3 s85 (by decide +kernel) (by decide +kernel))
    (child 4 s84 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s315 : Sheet r p 1 ![0,3,2,5,3] (-17811/2787785) (-9/100214114) (0) :=
  close
    (child 0 s170 (by decide +kernel) (by decide +kernel))
    (child 1 s100 (by decide +kernel) (by decide +kernel))
    (child 2 s89 (by decide +kernel) (by decide +kernel))
    (child 3 s86 (by decide +kernel) (by decide +kernel))
    (child 4 s85 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s316 : Sheet r p 1 ![0,3,3,3,4] (1116/557557) (0) (0) :=
  close
    (child 0 s171 (by decide +kernel) (by decide +kernel))
    (child 1 s101 (by decide +kernel) (by decide +kernel))
    (child 3 s88 (by decide +kernel) (by decide +kernel))
    (child 3 s88 (by decide +kernel) (by decide +kernel))
    (child 4 s87 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s317 : Sheet r p 1 ![0,3,3,4,3] (1809/2230228) (0) (0) :=
  close
    (child 0 s172 (by decide +kernel) (by decide +kernel))
    (child 1 s102 (by decide +kernel) (by decide +kernel))
    (child 2 s90 (by decide +kernel) (by decide +kernel))
    (child 3 s89 (by decide +kernel) (by decide +kernel))
    (child 4 s88 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s318 : Sheet r p 1 ![0,4,1,1,7] (32/15015) (0) (0) :=
  close
    (child 0 s173 (by decide +kernel) (by decide +kernel))
    (child 1 s103 (by decide +kernel) (by decide +kernel))
    (child 3 s92 (by decide +kernel) (by decide +kernel))
    (child 3 s92 (by decide +kernel) (by decide +kernel))
    (child 4 s91 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s319 : Sheet r p 1 ![0,4,1,2,6] (-1492/1194765) (0) (0) :=
  close
    (child 0 s174 (by decide +kernel) (by decide +kernel))
    (child 1 s104 (by decide +kernel) (by decide +kernel))
    (child 2 s97 (by decide +kernel) (by decide +kernel))
    (child 3 s93 (by decide +kernel) (by decide +kernel))
    (child 4 s92 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s320 : Sheet r p 1 ![0,4,1,3,5] (24/5005) (0) (0) :=
  close
    (child 0 s175 (by decide +kernel) (by decide +kernel))
    (child 1 s105 (by decide +kernel) (by decide +kernel))
    (child 2 s98 (by decide +kernel) (by decide +kernel))
    (child 3 s94 (by decide +kernel) (by decide +kernel))
    (child 4 s93 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s321 : Sheet r p 1 ![0,4,1,4,4] (-28178/1672671) (0) (0) :=
  close
    (child 0 s176 (by decide +kernel) (by decide +kernel))
    (child 1 s106 (by decide +kernel) (by decide +kernel))
    (child 2 s99 (by decide +kernel) (by decide +kernel))
    (child 3 s95 (by decide +kernel) (by decide +kernel))
    (child 4 s94 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s322 : Sheet r p 1 ![0,4,1,5,3] (24/5005) (0) (0) :=
  close
    (child 0 s177 (by decide +kernel) (by decide +kernel))
    (child 1 s107 (by decide +kernel) (by decide +kernel))
    (child 2 s100 (by decide +kernel) (by decide +kernel))
    (child 3 s96 (by decide +kernel) (by decide +kernel))
    (child 4 s95 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s323 : Sheet r p 1 ![0,4,2,2,5] (-24216/2787785) (0) (0) :=
  close
    (child 0 s178 (by decide +kernel) (by decide +kernel))
    (child 1 s108 (by decide +kernel) (by decide +kernel))
    (child 3 s98 (by decide +kernel) (by decide +kernel))
    (child 3 s98 (by decide +kernel) (by decide +kernel))
    (child 4 s97 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s324 : Sheet r p 1 ![0,4,2,3,4] (8/1001) (0) (0) :=
  close
    (child 0 s179 (by decide +kernel) (by decide +kernel))
    (child 1 s109 (by decide +kernel) (by decide +kernel))
    (child 2 s101 (by decide +kernel) (by decide +kernel))
    (child 3 s99 (by decide +kernel) (by decide +kernel))
    (child 4 s98 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s325 : Sheet r p 1 ![0,4,2,4,3] (8/1001) (15/100214114) (3/800912) :=
  close
    (child 0 s180 (by decide +kernel) (by decide +kernel))
    (child 1 s110 (by decide +kernel) (by decide +kernel))
    (child 2 s102 (by decide +kernel) (by decide +kernel))
    (child 3 s100 (by decide +kernel) (by decide +kernel))
    (child 4 s99 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s326 : Sheet r p 1 ![0,4,3,3,3] (-14067/1115114) (0) (0) :=
  close
    (child 0 s181 (by decide +kernel) (by decide +kernel))
    (child 1 s111 (by decide +kernel) (by decide +kernel))
    (child 3 s102 (by decide +kernel) (by decide +kernel))
    (child 3 s102 (by decide +kernel) (by decide +kernel))
    (child 4 s101 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s327 : Sheet r p 1 ![0,5,1,1,6] (1/429) (0) (0) :=
  close
    (child 0 s182 (by decide +kernel) (by decide +kernel))
    (child 1 s112 (by decide +kernel) (by decide +kernel))
    (child 3 s104 (by decide +kernel) (by decide +kernel))
    (child 3 s104 (by decide +kernel) (by decide +kernel))
    (child 4 s103 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s328 : Sheet r p 1 ![0,5,1,2,5] (4/1001) (0) (0) :=
  close
    (child 0 s183 (by decide +kernel) (by decide +kernel))
    (child 1 s113 (by decide +kernel) (by decide +kernel))
    (child 2 s108 (by decide +kernel) (by decide +kernel))
    (child 3 s105 (by decide +kernel) (by decide +kernel))
    (child 4 s104 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s329 : Sheet r p 1 ![0,5,1,3,4] (10722/2787785) (0) (0) :=
  close
    (child 0 s184 (by decide +kernel) (by decide +kernel))
    (child 1 s114 (by decide +kernel) (by decide +kernel))
    (child 2 s109 (by decide +kernel) (by decide +kernel))
    (child 3 s106 (by decide +kernel) (by decide +kernel))
    (child 4 s105 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s330 : Sheet r p 1 ![0,5,1,4,3] (309/398255) (-10/50107057) (0) :=
  close
    (child 0 s185 (by decide +kernel) (by decide +kernel))
    (child 1 s115 (by decide +kernel) (by decide +kernel))
    (child 2 s110 (by decide +kernel) (by decide +kernel))
    (child 3 s107 (by decide +kernel) (by decide +kernel))
    (child 4 s106 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s331 : Sheet r p 1 ![0,5,2,2,4] (-29256/2787785) (0) (0) :=
  close
    (child 0 s186 (by decide +kernel) (by decide +kernel))
    (child 1 s116 (by decide +kernel) (by decide +kernel))
    (child 3 s109 (by decide +kernel) (by decide +kernel))
    (child 3 s109 (by decide +kernel) (by decide +kernel))
    (child 4 s108 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s332 : Sheet r p 1 ![0,5,2,3,3] (-7191/5575570) (0) (0) :=
  close
    (child 0 s187 (by decide +kernel) (by decide +kernel))
    (child 1 s117 (by decide +kernel) (by decide +kernel))
    (child 2 s111 (by decide +kernel) (by decide +kernel))
    (child 3 s110 (by decide +kernel) (by decide +kernel))
    (child 4 s109 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s333 : Sheet r p 1 ![0,6,1,1,5] (-4/429) (0) (0) :=
  close
    (child 0 s188 (by decide +kernel) (by decide +kernel))
    (child 1 s118 (by decide +kernel) (by decide +kernel))
    (child 3 s113 (by decide +kernel) (by decide +kernel))
    (child 3 s113 (by decide +kernel) (by decide +kernel))
    (child 4 s112 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s334 : Sheet r p 1 ![0,6,1,2,4] (8/2145) (0) (0) :=
  close
    (child 0 s189 (by decide +kernel) (by decide +kernel))
    (child 1 s119 (by decide +kernel) (by decide +kernel))
    (child 2 s116 (by decide +kernel) (by decide +kernel))
    (child 3 s114 (by decide +kernel) (by decide +kernel))
    (child 4 s113 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s335 : Sheet r p 1 ![0,6,1,3,3] (4569/1593020) (5/28632604) (5/600684) :=
  close
    (child 0 s190 (by decide +kernel) (by decide +kernel))
    (child 1 s120 (by decide +kernel) (by decide +kernel))
    (child 2 s117 (by decide +kernel) (by decide +kernel))
    (child 3 s115 (by decide +kernel) (by decide +kernel))
    (child 4 s114 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s336 : Sheet r p 1 ![0,6,2,2,3] (4/715) (-5/14316302) (0) :=
  close
    (child 0 s191 (by decide +kernel) (by decide +kernel))
    (child 1 s121 (by decide +kernel) (by decide +kernel))
    (child 3 s117 (by decide +kernel) (by decide +kernel))
    (child 3 s117 (by decide +kernel) (by decide +kernel))
    (child 4 s116 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s337 : Sheet r p 1 ![0,7,1,1,4] (32/15015) (0) (0) :=
  close
    (child 0 s192 (by decide +kernel) (by decide +kernel))
    (child 1 s122 (by decide +kernel) (by decide +kernel))
    (child 3 s119 (by decide +kernel) (by decide +kernel))
    (child 3 s119 (by decide +kernel) (by decide +kernel))
    (child 4 s118 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s338 : Sheet r p 1 ![0,7,1,2,3] (-32828/2787785) (2/9761115) (11/858120) :=
  close
    (child 0 s193 (by decide +kernel) (by decide +kernel))
    (child 1 s123 (by decide +kernel) (by decide +kernel))
    (child 2 s121 (by decide +kernel) (by decide +kernel))
    (child 3 s120 (by decide +kernel) (by decide +kernel))
    (child 4 s119 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s339 : Sheet r p 1 ![0,8,1,1,3] (9/5005) (-3/13014820) (0) :=
  close
    (child 0 s194 (by decide +kernel) (by decide +kernel))
    (child 1 s124 (by decide +kernel) (by decide +kernel))
    (child 3 s123 (by decide +kernel) (by decide +kernel))
    (child 3 s123 (by decide +kernel) (by decide +kernel))
    (child 4 s122 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s340 : Sheet r p 1 ![1,1,1,1,9] (264/253435) (0) (0) :=
  close
    (child 1 s145 (by decide +kernel) (by decide +kernel))
    (child 1 s145 (by decide +kernel) (by decide +kernel))
    (child 3 s126 (by decide +kernel) (by decide +kernel))
    (child 3 s126 (by decide +kernel) (by decide +kernel))
    (child 4 s125 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s341 : Sheet r p 1 ![1,1,1,2,8] (-769/1672671) (0) (0) :=
  close
    (child 1 s146 (by decide +kernel) (by decide +kernel))
    (child 1 s146 (by decide +kernel) (by decide +kernel))
    (child 2 s133 (by decide +kernel) (by decide +kernel))
    (child 3 s127 (by decide +kernel) (by decide +kernel))
    (child 4 s126 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s342 : Sheet r p 1 ![1,1,1,3,7] (-37/15015) (0) (0) :=
  close
    (child 1 s147 (by decide +kernel) (by decide +kernel))
    (child 1 s147 (by decide +kernel) (by decide +kernel))
    (child 2 s134 (by decide +kernel) (by decide +kernel))
    (child 3 s128 (by decide +kernel) (by decide +kernel))
    (child 4 s127 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s343 : Sheet r p 1 ![1,1,1,4,6] (-3/1001) (0) (0) :=
  close
    (child 1 s148 (by decide +kernel) (by decide +kernel))
    (child 1 s148 (by decide +kernel) (by decide +kernel))
    (child 2 s135 (by decide +kernel) (by decide +kernel))
    (child 3 s129 (by decide +kernel) (by decide +kernel))
    (child 4 s128 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s344 : Sheet r p 1 ![1,1,1,5,5] (5/1001) (0) (0) :=
  close
    (child 1 s149 (by decide +kernel) (by decide +kernel))
    (child 1 s149 (by decide +kernel) (by decide +kernel))
    (child 2 s136 (by decide +kernel) (by decide +kernel))
    (child 3 s130 (by decide +kernel) (by decide +kernel))
    (child 4 s129 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s345 : Sheet r p 1 ![1,1,1,6,4] (4/1001) (0) (0) :=
  close
    (child 1 s150 (by decide +kernel) (by decide +kernel))
    (child 1 s150 (by decide +kernel) (by decide +kernel))
    (child 2 s137 (by decide +kernel) (by decide +kernel))
    (child 3 s131 (by decide +kernel) (by decide +kernel))
    (child 4 s130 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s346 : Sheet r p 1 ![1,1,1,7,3] (-37/15015) (0) (0) :=
  close
    (child 1 s151 (by decide +kernel) (by decide +kernel))
    (child 1 s151 (by decide +kernel) (by decide +kernel))
    (child 2 s138 (by decide +kernel) (by decide +kernel))
    (child 3 s132 (by decide +kernel) (by decide +kernel))
    (child 4 s131 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s347 : Sheet r p 1 ![1,1,2,2,7] (172/152061) (0) (0) :=
  close
    (child 1 s152 (by decide +kernel) (by decide +kernel))
    (child 1 s152 (by decide +kernel) (by decide +kernel))
    (child 3 s134 (by decide +kernel) (by decide +kernel))
    (child 3 s134 (by decide +kernel) (by decide +kernel))
    (child 4 s133 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s348 : Sheet r p 1 ![1,1,2,3,6] (12707/2787785) (0) (0) :=
  close
    (child 1 s153 (by decide +kernel) (by decide +kernel))
    (child 1 s153 (by decide +kernel) (by decide +kernel))
    (child 2 s139 (by decide +kernel) (by decide +kernel))
    (child 3 s135 (by decide +kernel) (by decide +kernel))
    (child 4 s134 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s349 : Sheet r p 1 ![1,1,2,4,5] (-12/6127) (0) (0) :=
  close
    (child 1 s154 (by decide +kernel) (by decide +kernel))
    (child 1 s154 (by decide +kernel) (by decide +kernel))
    (child 2 s140 (by decide +kernel) (by decide +kernel))
    (child 3 s136 (by decide +kernel) (by decide +kernel))
    (child 4 s135 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s350 : Sheet r p 1 ![1,1,2,5,4] (-39344/8363355) (0) (0) :=
  close
    (child 1 s155 (by decide +kernel) (by decide +kernel))
    (child 1 s155 (by decide +kernel) (by decide +kernel))
    (child 2 s141 (by decide +kernel) (by decide +kernel))
    (child 3 s137 (by decide +kernel) (by decide +kernel))
    (child 4 s136 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s351 : Sheet r p 1 ![1,1,2,6,3] (19/3003) (0) (0) :=
  close
    (child 1 s156 (by decide +kernel) (by decide +kernel))
    (child 1 s156 (by decide +kernel) (by decide +kernel))
    (child 2 s142 (by decide +kernel) (by decide +kernel))
    (child 3 s138 (by decide +kernel) (by decide +kernel))
    (child 4 s137 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s352 : Sheet r p 1 ![1,1,3,3,5] (-14793/2787785) (0) (0) :=
  close
    (child 1 s157 (by decide +kernel) (by decide +kernel))
    (child 1 s157 (by decide +kernel) (by decide +kernel))
    (child 3 s140 (by decide +kernel) (by decide +kernel))
    (child 3 s140 (by decide +kernel) (by decide +kernel))
    (child 4 s139 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s353 : Sheet r p 1 ![1,1,3,4,4] (608/557557) (0) (0) :=
  close
    (child 1 s158 (by decide +kernel) (by decide +kernel))
    (child 1 s158 (by decide +kernel) (by decide +kernel))
    (child 2 s143 (by decide +kernel) (by decide +kernel))
    (child 3 s141 (by decide +kernel) (by decide +kernel))
    (child 4 s140 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s354 : Sheet r p 1 ![1,1,3,5,3] (-4659/2787785) (0) (0) :=
  close
    (child 1 s159 (by decide +kernel) (by decide +kernel))
    (child 1 s159 (by decide +kernel) (by decide +kernel))
    (child 2 s144 (by decide +kernel) (by decide +kernel))
    (child 3 s142 (by decide +kernel) (by decide +kernel))
    (child 4 s141 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s355 : Sheet r p 1 ![1,1,4,4,3] (15832/2787785) (0) (0) :=
  close
    (child 1 s160 (by decide +kernel) (by decide +kernel))
    (child 1 s160 (by decide +kernel) (by decide +kernel))
    (child 3 s144 (by decide +kernel) (by decide +kernel))
    (child 3 s144 (by decide +kernel) (by decide +kernel))
    (child 4 s143 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s356 : Sheet r p 1 ![1,2,1,1,8] (-5/3003) (0) (0) :=
  close
    (child 0 s195 (by decide +kernel) (by decide +kernel))
    (child 1 s161 (by decide +kernel) (by decide +kernel))
    (child 3 s146 (by decide +kernel) (by decide +kernel))
    (child 3 s146 (by decide +kernel) (by decide +kernel))
    (child 4 s145 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s357 : Sheet r p 1 ![1,2,1,2,7] (4478/1672671) (0) (0) :=
  close
    (child 0 s196 (by decide +kernel) (by decide +kernel))
    (child 1 s162 (by decide +kernel) (by decide +kernel))
    (child 2 s152 (by decide +kernel) (by decide +kernel))
    (child 3 s147 (by decide +kernel) (by decide +kernel))
    (child 4 s146 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s358 : Sheet r p 1 ![1,2,1,3,6] (56569/16726710) (0) (0) :=
  close
    (child 0 s197 (by decide +kernel) (by decide +kernel))
    (child 1 s163 (by decide +kernel) (by decide +kernel))
    (child 2 s153 (by decide +kernel) (by decide +kernel))
    (child 3 s148 (by decide +kernel) (by decide +kernel))
    (child 4 s147 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s359 : Sheet r p 1 ![1,2,1,4,5] (-3932/1672671) (0) (0) :=
  close
    (child 0 s198 (by decide +kernel) (by decide +kernel))
    (child 1 s164 (by decide +kernel) (by decide +kernel))
    (child 2 s154 (by decide +kernel) (by decide +kernel))
    (child 3 s149 (by decide +kernel) (by decide +kernel))
    (child 4 s148 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s360 : Sheet r p 1 ![1,2,1,5,4] (-20/3003) (0) (0) :=
  close
    (child 0 s199 (by decide +kernel) (by decide +kernel))
    (child 1 s165 (by decide +kernel) (by decide +kernel))
    (child 2 s155 (by decide +kernel) (by decide +kernel))
    (child 3 s150 (by decide +kernel) (by decide +kernel))
    (child 4 s149 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s361 : Sheet r p 1 ![1,2,1,6,3] (-43787/33453420) (-1/57265208) (1/400456) :=
  close
    (child 0 s200 (by decide +kernel) (by decide +kernel))
    (child 1 s166 (by decide +kernel) (by decide +kernel))
    (child 2 s156 (by decide +kernel) (by decide +kernel))
    (child 3 s151 (by decide +kernel) (by decide +kernel))
    (child 4 s150 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s362 : Sheet r p 1 ![1,2,2,2,6] (-23668/2787785) (0) (0) :=
  close
    (child 0 s201 (by decide +kernel) (by decide +kernel))
    (child 1 s167 (by decide +kernel) (by decide +kernel))
    (child 3 s153 (by decide +kernel) (by decide +kernel))
    (child 3 s153 (by decide +kernel) (by decide +kernel))
    (child 4 s152 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s363 : Sheet r p 1 ![1,2,2,3,5] (3604/2787785) (0) (0) :=
  close
    (child 0 s202 (by decide +kernel) (by decide +kernel))
    (child 1 s168 (by decide +kernel) (by decide +kernel))
    (child 2 s157 (by decide +kernel) (by decide +kernel))
    (child 3 s154 (by decide +kernel) (by decide +kernel))
    (child 4 s153 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s364 : Sheet r p 1 ![1,2,2,4,4] (8482/1672671) (0) (0) :=
  close
    (child 0 s203 (by decide +kernel) (by decide +kernel))
    (child 1 s169 (by decide +kernel) (by decide +kernel))
    (child 2 s158 (by decide +kernel) (by decide +kernel))
    (child 3 s155 (by decide +kernel) (by decide +kernel))
    (child 4 s154 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s365 : Sheet r p 1 ![1,2,2,5,3] (601/398255) (3/100214114) (1/400456) :=
  close
    (child 0 s204 (by decide +kernel) (by decide +kernel))
    (child 1 s170 (by decide +kernel) (by decide +kernel))
    (child 2 s159 (by decide +kernel) (by decide +kernel))
    (child 3 s156 (by decide +kernel) (by decide +kernel))
    (child 4 s155 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s366 : Sheet r p 1 ![1,2,3,3,4] (578/253435) (0) (0) :=
  close
    (child 0 s205 (by decide +kernel) (by decide +kernel))
    (child 1 s171 (by decide +kernel) (by decide +kernel))
    (child 3 s158 (by decide +kernel) (by decide +kernel))
    (child 3 s158 (by decide +kernel) (by decide +kernel))
    (child 4 s157 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s367 : Sheet r p 1 ![1,2,3,4,3] (-48203/11151140) (0) (0) :=
  close
    (child 0 s206 (by decide +kernel) (by decide +kernel))
    (child 1 s172 (by decide +kernel) (by decide +kernel))
    (child 2 s160 (by decide +kernel) (by decide +kernel))
    (child 3 s159 (by decide +kernel) (by decide +kernel))
    (child 4 s158 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s368 : Sheet r p 1 ![1,3,1,1,7] (-37/15015) (0) (0) :=
  close
    (child 0 s207 (by decide +kernel) (by decide +kernel))
    (child 1 s173 (by decide +kernel) (by decide +kernel))
    (child 3 s162 (by decide +kernel) (by decide +kernel))
    (child 3 s162 (by decide +kernel) (by decide +kernel))
    (child 4 s161 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s369 : Sheet r p 1 ![1,3,1,2,6] (59089/16726710) (0) (0) :=
  close
    (child 0 s208 (by decide +kernel) (by decide +kernel))
    (child 1 s174 (by decide +kernel) (by decide +kernel))
    (child 2 s167 (by decide +kernel) (by decide +kernel))
    (child 3 s163 (by decide +kernel) (by decide +kernel))
    (child 4 s162 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s370 : Sheet r p 1 ![1,3,1,3,5] (-8601/5575570) (0) (0) :=
  close
    (child 0 s209 (by decide +kernel) (by decide +kernel))
    (child 1 s175 (by decide +kernel) (by decide +kernel))
    (child 2 s168 (by decide +kernel) (by decide +kernel))
    (child 3 s164 (by decide +kernel) (by decide +kernel))
    (child 4 s163 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s371 : Sheet r p 1 ![1,3,1,4,4] (1543/760305) (0) (0) :=
  close
    (child 0 s210 (by decide +kernel) (by decide +kernel))
    (child 1 s176 (by decide +kernel) (by decide +kernel))
    (child 2 s169 (by decide +kernel) (by decide +kernel))
    (child 3 s165 (by decide +kernel) (by decide +kernel))
    (child 4 s164 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s372 : Sheet r p 1 ![1,3,1,5,3] (17103/11151140) (-15/400856456) (1/400456) :=
  close
    (child 0 s211 (by decide +kernel) (by decide +kernel))
    (child 1 s177 (by decide +kernel) (by decide +kernel))
    (child 2 s170 (by decide +kernel) (by decide +kernel))
    (child 3 s166 (by decide +kernel) (by decide +kernel))
    (child 4 s165 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s373 : Sheet r p 1 ![1,3,2,2,5] (76/42889) (0) (0) :=
  close
    (child 0 s212 (by decide +kernel) (by decide +kernel))
    (child 1 s178 (by decide +kernel) (by decide +kernel))
    (child 3 s168 (by decide +kernel) (by decide +kernel))
    (child 3 s168 (by decide +kernel) (by decide +kernel))
    (child 4 s167 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s374 : Sheet r p 1 ![1,3,2,3,4] (-886/214445) (0) (0) :=
  close
    (child 0 s213 (by decide +kernel) (by decide +kernel))
    (child 1 s179 (by decide +kernel) (by decide +kernel))
    (child 2 s171 (by decide +kernel) (by decide +kernel))
    (child 3 s169 (by decide +kernel) (by decide +kernel))
    (child 4 s168 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s375 : Sheet r p 1 ![1,3,2,4,3] (-10039/11151140) (-3/200428228) (3/800912) :=
  close
    (child 0 s214 (by decide +kernel) (by decide +kernel))
    (child 1 s180 (by decide +kernel) (by decide +kernel))
    (child 2 s172 (by decide +kernel) (by decide +kernel))
    (child 3 s170 (by decide +kernel) (by decide +kernel))
    (child 4 s169 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s376 : Sheet r p 1 ![1,3,3,3,3] (27/5005) (0) (0) :=
  close
    (child 0 s215 (by decide +kernel) (by decide +kernel))
    (child 1 s181 (by decide +kernel) (by decide +kernel))
    (child 3 s172 (by decide +kernel) (by decide +kernel))
    (child 3 s172 (by decide +kernel) (by decide +kernel))
    (child 4 s171 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s377 : Sheet r p 1 ![1,4,1,1,6] (-3/1001) (0) (0) :=
  close
    (child 0 s216 (by decide +kernel) (by decide +kernel))
    (child 1 s182 (by decide +kernel) (by decide +kernel))
    (child 3 s174 (by decide +kernel) (by decide +kernel))
    (child 3 s174 (by decide +kernel) (by decide +kernel))
    (child 4 s173 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s378 : Sheet r p 1 ![1,4,1,2,5] (-472/152061) (0) (0) :=
  close
    (child 0 s217 (by decide +kernel) (by decide +kernel))
    (child 1 s183 (by decide +kernel) (by decide +kernel))
    (child 2 s178 (by decide +kernel) (by decide +kernel))
    (child 3 s175 (by decide +kernel) (by decide +kernel))
    (child 4 s174 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s379 : Sheet r p 1 ![1,4,1,3,4] (4453/1672671) (0) (0) :=
  close
    (child 0 s218 (by decide +kernel) (by decide +kernel))
    (child 1 s184 (by decide +kernel) (by decide +kernel))
    (child 2 s179 (by decide +kernel) (by decide +kernel))
    (child 3 s176 (by decide +kernel) (by decide +kernel))
    (child 4 s175 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s380 : Sheet r p 1 ![1,4,1,4,3] (39383/8363355) (20/150321171) (5/600684) :=
  close
    (child 0 s219 (by decide +kernel) (by decide +kernel))
    (child 1 s185 (by decide +kernel) (by decide +kernel))
    (child 2 s180 (by decide +kernel) (by decide +kernel))
    (child 3 s177 (by decide +kernel) (by decide +kernel))
    (child 4 s176 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s381 : Sheet r p 1 ![1,4,2,2,4] (16/2145) (0) (0) :=
  close
    (child 0 s220 (by decide +kernel) (by decide +kernel))
    (child 1 s186 (by decide +kernel) (by decide +kernel))
    (child 3 s179 (by decide +kernel) (by decide +kernel))
    (child 3 s179 (by decide +kernel) (by decide +kernel))
    (child 4 s178 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s382 : Sheet r p 1 ![1,4,2,3,3] (-16321/5575570) (-15/200428228) (3/800912) :=
  close
    (child 0 s221 (by decide +kernel) (by decide +kernel))
    (child 1 s187 (by decide +kernel) (by decide +kernel))
    (child 2 s181 (by decide +kernel) (by decide +kernel))
    (child 3 s180 (by decide +kernel) (by decide +kernel))
    (child 4 s179 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s383 : Sheet r p 1 ![1,5,1,1,5] (5/1001) (0) (0) :=
  close
    (child 0 s222 (by decide +kernel) (by decide +kernel))
    (child 1 s188 (by decide +kernel) (by decide +kernel))
    (child 3 s183 (by decide +kernel) (by decide +kernel))
    (child 3 s183 (by decide +kernel) (by decide +kernel))
    (child 4 s182 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s384 : Sheet r p 1 ![1,5,1,2,4] (-53054/8363355) (0) (0) :=
  close
    (child 0 s223 (by decide +kernel) (by decide +kernel))
    (child 1 s189 (by decide +kernel) (by decide +kernel))
    (child 2 s186 (by decide +kernel) (by decide +kernel))
    (child 3 s184 (by decide +kernel) (by decide +kernel))
    (child 4 s183 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s385 : Sheet r p 1 ![1,5,1,3,3] (-1389/318604) (-5/200428228) (5/600684) :=
  close
    (child 0 s224 (by decide +kernel) (by decide +kernel))
    (child 1 s190 (by decide +kernel) (by decide +kernel))
    (child 2 s187 (by decide +kernel) (by decide +kernel))
    (child 3 s185 (by decide +kernel) (by decide +kernel))
    (child 4 s184 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s386 : Sheet r p 1 ![1,5,2,2,3] (107/50687) (25/100214114) (5/400456) :=
  close
    (child 0 s225 (by decide +kernel) (by decide +kernel))
    (child 1 s191 (by decide +kernel) (by decide +kernel))
    (child 3 s187 (by decide +kernel) (by decide +kernel))
    (child 3 s187 (by decide +kernel) (by decide +kernel))
    (child 4 s186 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s387 : Sheet r p 1 ![1,6,1,1,4] (4/1001) (0) (0) :=
  close
    (child 0 s226 (by decide +kernel) (by decide +kernel))
    (child 1 s192 (by decide +kernel) (by decide +kernel))
    (child 3 s189 (by decide +kernel) (by decide +kernel))
    (child 3 s189 (by decide +kernel) (by decide +kernel))
    (child 4 s188 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s388 : Sheet r p 1 ![1,6,1,2,3] (40217/6690684) (-1/4719660) (127/6006840) :=
  close
    (child 0 s227 (by decide +kernel) (by decide +kernel))
    (child 1 s193 (by decide +kernel) (by decide +kernel))
    (child 2 s191 (by decide +kernel) (by decide +kernel))
    (child 3 s190 (by decide +kernel) (by decide +kernel))
    (child 4 s189 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s389 : Sheet r p 1 ![1,7,1,1,3] (-35941/1672671) (1/5577780) (11/429060) :=
  close
    (child 0 s228 (by decide +kernel) (by decide +kernel))
    (child 1 s194 (by decide +kernel) (by decide +kernel))
    (child 3 s193 (by decide +kernel) (by decide +kernel))
    (child 3 s193 (by decide +kernel) (by decide +kernel))
    (child 4 s192 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s390 : Sheet r p 1 ![2,2,1,1,7] (3404/1672671) (0) (0) :=
  close
    (child 1 s207 (by decide +kernel) (by decide +kernel))
    (child 1 s207 (by decide +kernel) (by decide +kernel))
    (child 3 s196 (by decide +kernel) (by decide +kernel))
    (child 3 s196 (by decide +kernel) (by decide +kernel))
    (child 4 s195 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s391 : Sheet r p 1 ![2,2,1,2,6] (-23668/2787785) (0) (0) :=
  close
    (child 1 s208 (by decide +kernel) (by decide +kernel))
    (child 1 s208 (by decide +kernel) (by decide +kernel))
    (child 2 s201 (by decide +kernel) (by decide +kernel))
    (child 3 s197 (by decide +kernel) (by decide +kernel))
    (child 4 s196 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s392 : Sheet r p 1 ![2,2,1,3,5] (3932/2787785) (0) (0) :=
  close
    (child 1 s209 (by decide +kernel) (by decide +kernel))
    (child 1 s209 (by decide +kernel) (by decide +kernel))
    (child 2 s202 (by decide +kernel) (by decide +kernel))
    (child 3 s198 (by decide +kernel) (by decide +kernel))
    (child 4 s197 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s393 : Sheet r p 1 ![2,2,1,4,4] (60734/8363355) (0) (0) :=
  close
    (child 1 s210 (by decide +kernel) (by decide +kernel))
    (child 1 s210 (by decide +kernel) (by decide +kernel))
    (child 2 s203 (by decide +kernel) (by decide +kernel))
    (child 3 s199 (by decide +kernel) (by decide +kernel))
    (child 4 s198 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s394 : Sheet r p 1 ![2,2,1,5,3] (15347/2787785) (5/100214114) (1/400456) :=
  close
    (child 1 s211 (by decide +kernel) (by decide +kernel))
    (child 1 s211 (by decide +kernel) (by decide +kernel))
    (child 2 s204 (by decide +kernel) (by decide +kernel))
    (child 3 s200 (by decide +kernel) (by decide +kernel))
    (child 4 s199 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s395 : Sheet r p 1 ![2,2,2,2,5] (69616/8363355) (0) (0) :=
  close
    (child 1 s212 (by decide +kernel) (by decide +kernel))
    (child 1 s212 (by decide +kernel) (by decide +kernel))
    (child 3 s202 (by decide +kernel) (by decide +kernel))
    (child 3 s202 (by decide +kernel) (by decide +kernel))
    (child 4 s201 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s396 : Sheet r p 1 ![2,2,2,3,4] (-8/2145) (0) (0) :=
  close
    (child 1 s213 (by decide +kernel) (by decide +kernel))
    (child 1 s213 (by decide +kernel) (by decide +kernel))
    (child 2 s205 (by decide +kernel) (by decide +kernel))
    (child 3 s203 (by decide +kernel) (by decide +kernel))
    (child 4 s202 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s397 : Sheet r p 1 ![2,2,2,4,3] (-8/2145) (-3/100214114) (1/400456) :=
  close
    (child 1 s214 (by decide +kernel) (by decide +kernel))
    (child 1 s214 (by decide +kernel) (by decide +kernel))
    (child 2 s206 (by decide +kernel) (by decide +kernel))
    (child 3 s204 (by decide +kernel) (by decide +kernel))
    (child 4 s203 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s398 : Sheet r p 1 ![2,2,3,3,3] (24/5005) (0) (0) :=
  close
    (child 1 s215 (by decide +kernel) (by decide +kernel))
    (child 1 s215 (by decide +kernel) (by decide +kernel))
    (child 3 s206 (by decide +kernel) (by decide +kernel))
    (child 3 s206 (by decide +kernel) (by decide +kernel))
    (child 4 s205 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s399 : Sheet r p 1 ![2,3,1,1,6] (11867/2787785) (0) (0) :=
  close
    (child 0 s229 (by decide +kernel) (by decide +kernel))
    (child 1 s216 (by decide +kernel) (by decide +kernel))
    (child 3 s208 (by decide +kernel) (by decide +kernel))
    (child 3 s208 (by decide +kernel) (by decide +kernel))
    (child 4 s207 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s400 : Sheet r p 1 ![2,3,1,2,5] (236/253435) (0) (0) :=
  close
    (child 0 s230 (by decide +kernel) (by decide +kernel))
    (child 1 s217 (by decide +kernel) (by decide +kernel))
    (child 2 s212 (by decide +kernel) (by decide +kernel))
    (child 3 s209 (by decide +kernel) (by decide +kernel))
    (child 4 s208 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s401 : Sheet r p 1 ![2,3,1,3,4] (-10119/2787785) (0) (0) :=
  close
    (child 0 s231 (by decide +kernel) (by decide +kernel))
    (child 1 s218 (by decide +kernel) (by decide +kernel))
    (child 2 s213 (by decide +kernel) (by decide +kernel))
    (child 3 s210 (by decide +kernel) (by decide +kernel))
    (child 4 s209 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s402 : Sheet r p 1 ![2,3,1,4,3] (-111729/22302280) (-25/601284684) (11/2402736) :=
  close
    (child 0 s232 (by decide +kernel) (by decide +kernel))
    (child 1 s219 (by decide +kernel) (by decide +kernel))
    (child 2 s214 (by decide +kernel) (by decide +kernel))
    (child 3 s211 (by decide +kernel) (by decide +kernel))
    (child 4 s210 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s403 : Sheet r p 1 ![2,3,2,2,4] (-4321/1194765) (0) (0) :=
  close
    (child 0 s233 (by decide +kernel) (by decide +kernel))
    (child 1 s220 (by decide +kernel) (by decide +kernel))
    (child 3 s213 (by decide +kernel) (by decide +kernel))
    (child 3 s213 (by decide +kernel) (by decide +kernel))
    (child 4 s212 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s404 : Sheet r p 1 ![2,3,2,3,3] (2421/506870) (3/50107057) (1/200228) :=
  close
    (child 0 s234 (by decide +kernel) (by decide +kernel))
    (child 1 s221 (by decide +kernel) (by decide +kernel))
    (child 2 s215 (by decide +kernel) (by decide +kernel))
    (child 3 s214 (by decide +kernel) (by decide +kernel))
    (child 4 s213 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s405 : Sheet r p 1 ![2,4,1,1,5] (-144/398255) (0) (0) :=
  close
    (child 0 s235 (by decide +kernel) (by decide +kernel))
    (child 1 s222 (by decide +kernel) (by decide +kernel))
    (child 3 s217 (by decide +kernel) (by decide +kernel))
    (child 3 s217 (by decide +kernel) (by decide +kernel))
    (child 4 s216 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s406 : Sheet r p 1 ![2,4,1,2,4] (41894/8363355) (0) (0) :=
  close
    (child 0 s236 (by decide +kernel) (by decide +kernel))
    (child 1 s223 (by decide +kernel) (by decide +kernel))
    (child 2 s220 (by decide +kernel) (by decide +kernel))
    (child 3 s218 (by decide +kernel) (by decide +kernel))
    (child 4 s217 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s407 : Sheet r p 1 ![2,4,1,3,3] (167/5575570) (-95/1202569368) (11/2402736) :=
  close
    (child 0 s237 (by decide +kernel) (by decide +kernel))
    (child 1 s224 (by decide +kernel) (by decide +kernel))
    (child 2 s221 (by decide +kernel) (by decide +kernel))
    (child 3 s219 (by decide +kernel) (by decide +kernel))
    (child 4 s218 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s408 : Sheet r p 1 ![2,4,2,2,3] (-8/2145) (-15/100214114) (5/400456) :=
  close
    (child 0 s238 (by decide +kernel) (by decide +kernel))
    (child 1 s225 (by decide +kernel) (by decide +kernel))
    (child 3 s221 (by decide +kernel) (by decide +kernel))
    (child 3 s221 (by decide +kernel) (by decide +kernel))
    (child 4 s220 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s409 : Sheet r p 1 ![2,5,1,1,4] (-46628/8363355) (0) (0) :=
  close
    (child 0 s239 (by decide +kernel) (by decide +kernel))
    (child 1 s226 (by decide +kernel) (by decide +kernel))
    (child 3 s223 (by decide +kernel) (by decide +kernel))
    (child 3 s223 (by decide +kernel) (by decide +kernel))
    (child 4 s222 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s410 : Sheet r p 1 ![2,5,1,2,3] (4814/2787785) (47/214744530) (5/400456) :=
  close
    (child 0 s240 (by decide +kernel) (by decide +kernel))
    (child 1 s227 (by decide +kernel) (by decide +kernel))
    (child 2 s225 (by decide +kernel) (by decide +kernel))
    (child 3 s224 (by decide +kernel) (by decide +kernel))
    (child 4 s223 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s411 : Sheet r p 1 ![2,6,1,1,3] (4874/1672671) (-1/8259405) (13/750855) :=
  close
    (child 0 s241 (by decide +kernel) (by decide +kernel))
    (child 1 s228 (by decide +kernel) (by decide +kernel))
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 4 s226 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s412 : Sheet r p 1 ![3,3,1,1,5] (-14037/2787785) (0) (0) :=
  close
    (child 1 s235 (by decide +kernel) (by decide +kernel))
    (child 1 s235 (by decide +kernel) (by decide +kernel))
    (child 3 s230 (by decide +kernel) (by decide +kernel))
    (child 3 s230 (by decide +kernel) (by decide +kernel))
    (child 4 s229 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s413 : Sheet r p 1 ![3,3,1,2,4] (7442/2787785) (0) (0) :=
  close
    (child 1 s236 (by decide +kernel) (by decide +kernel))
    (child 1 s236 (by decide +kernel) (by decide +kernel))
    (child 2 s233 (by decide +kernel) (by decide +kernel))
    (child 3 s231 (by decide +kernel) (by decide +kernel))
    (child 4 s230 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s414 : Sheet r p 1 ![3,3,1,3,3] (119367/22302280) (27/200428228) (1/200228) :=
  close
    (child 1 s237 (by decide +kernel) (by decide +kernel))
    (child 1 s237 (by decide +kernel) (by decide +kernel))
    (child 2 s234 (by decide +kernel) (by decide +kernel))
    (child 3 s232 (by decide +kernel) (by decide +kernel))
    (child 4 s231 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s415 : Sheet r p 1 ![3,3,2,2,3] (13263/2787785) (6/50107057) (1/100114) :=
  close
    (child 1 s238 (by decide +kernel) (by decide +kernel))
    (child 1 s238 (by decide +kernel) (by decide +kernel))
    (child 3 s234 (by decide +kernel) (by decide +kernel))
    (child 3 s234 (by decide +kernel) (by decide +kernel))
    (child 4 s233 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s416 : Sheet r p 1 ![3,4,1,1,4] (-282/2787785) (0) (0) :=
  close
    (child 0 s242 (by decide +kernel) (by decide +kernel))
    (child 1 s239 (by decide +kernel) (by decide +kernel))
    (child 3 s236 (by decide +kernel) (by decide +kernel))
    (child 3 s236 (by decide +kernel) (by decide +kernel))
    (child 4 s235 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s417 : Sheet r p 1 ![3,4,1,2,3] (-12911/2787785) (-41/462526680) (29/3003420) :=
  close
    (child 0 s243 (by decide +kernel) (by decide +kernel))
    (child 1 s240 (by decide +kernel) (by decide +kernel))
    (child 2 s238 (by decide +kernel) (by decide +kernel))
    (child 3 s237 (by decide +kernel) (by decide +kernel))
    (child 4 s236 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s418 : Sheet r p 1 ![3,5,1,1,3] (12444/2787785) (-36/250535285) (13/750855) :=
  close
    (child 0 s244 (by decide +kernel) (by decide +kernel))
    (child 1 s241 (by decide +kernel) (by decide +kernel))
    (child 3 s240 (by decide +kernel) (by decide +kernel))
    (child 3 s240 (by decide +kernel) (by decide +kernel))
    (child 4 s239 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s419 : Sheet r p 1 ![4,4,1,1,3] (-358/253435) (232/751605855) (29/1501710) :=
  close
    (child 1 s244 (by decide +kernel) (by decide +kernel))
    (child 1 s244 (by decide +kernel) (by decide +kernel))
    (child 3 s243 (by decide +kernel) (by decide +kernel))
    (child 3 s243 (by decide +kernel) (by decide +kernel))
    (child 4 s242 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s420 : Sheet r p 2 ![0,0,1,1,10] (-1936/3801525) (0) (0) :=
  close
    (child 1 s270 (by decide +kernel) (by decide +kernel))
    (child 1 s270 (by decide +kernel) (by decide +kernel))
    (child 3 s246 (by decide +kernel) (by decide +kernel))
    (child 3 s246 (by decide +kernel) (by decide +kernel))
    (child 4 s245 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s421 : Sheet r p 2 ![0,0,1,2,9] (-584/8363355) (0) (0) :=
  close
    (child 1 s271 (by decide +kernel) (by decide +kernel))
    (child 1 s271 (by decide +kernel) (by decide +kernel))
    (child 2 s254 (by decide +kernel) (by decide +kernel))
    (child 3 s247 (by decide +kernel) (by decide +kernel))
    (child 4 s246 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s422 : Sheet r p 2 ![0,0,1,3,8] (18/25025) (0) (0) :=
  close
    (child 1 s272 (by decide +kernel) (by decide +kernel))
    (child 1 s272 (by decide +kernel) (by decide +kernel))
    (child 2 s255 (by decide +kernel) (by decide +kernel))
    (child 3 s248 (by decide +kernel) (by decide +kernel))
    (child 4 s247 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s423 : Sheet r p 2 ![0,0,1,4,7] (64/75075) (0) (0) :=
  close
    (child 1 s273 (by decide +kernel) (by decide +kernel))
    (child 1 s273 (by decide +kernel) (by decide +kernel))
    (child 2 s256 (by decide +kernel) (by decide +kernel))
    (child 3 s249 (by decide +kernel) (by decide +kernel))
    (child 4 s248 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s424 : Sheet r p 2 ![0,0,1,5,6] (2/2145) (0) (0) :=
  close
    (child 1 s274 (by decide +kernel) (by decide +kernel))
    (child 1 s274 (by decide +kernel) (by decide +kernel))
    (child 2 s257 (by decide +kernel) (by decide +kernel))
    (child 3 s250 (by decide +kernel) (by decide +kernel))
    (child 4 s249 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s425 : Sheet r p 2 ![0,0,1,6,5] (-8/2145) (0) (0) :=
  close
    (child 1 s275 (by decide +kernel) (by decide +kernel))
    (child 1 s275 (by decide +kernel) (by decide +kernel))
    (child 2 s258 (by decide +kernel) (by decide +kernel))
    (child 3 s251 (by decide +kernel) (by decide +kernel))
    (child 4 s250 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s426 : Sheet r p 2 ![0,0,1,7,4] (64/75075) (0) (0) :=
  close
    (child 1 s276 (by decide +kernel) (by decide +kernel))
    (child 1 s276 (by decide +kernel) (by decide +kernel))
    (child 2 s259 (by decide +kernel) (by decide +kernel))
    (child 3 s252 (by decide +kernel) (by decide +kernel))
    (child 4 s251 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s427 : Sheet r p 2 ![0,0,1,8,3] (18/25025) (0) (0) :=
  close
    (child 1 s277 (by decide +kernel) (by decide +kernel))
    (child 1 s277 (by decide +kernel) (by decide +kernel))
    (child 2 s260 (by decide +kernel) (by decide +kernel))
    (child 3 s253 (by decide +kernel) (by decide +kernel))
    (child 4 s252 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s428 : Sheet r p 2 ![0,0,2,2,8] (24/25025) (0) (0) :=
  close
    (child 1 s278 (by decide +kernel) (by decide +kernel))
    (child 1 s278 (by decide +kernel) (by decide +kernel))
    (child 3 s255 (by decide +kernel) (by decide +kernel))
    (child 3 s255 (by decide +kernel) (by decide +kernel))
    (child 4 s254 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s429 : Sheet r p 2 ![0,0,2,3,7] (-25056/13938925) (0) (0) :=
  close
    (child 1 s279 (by decide +kernel) (by decide +kernel))
    (child 1 s279 (by decide +kernel) (by decide +kernel))
    (child 2 s261 (by decide +kernel) (by decide +kernel))
    (child 3 s256 (by decide +kernel) (by decide +kernel))
    (child 4 s255 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s430 : Sheet r p 2 ![0,0,2,4,6] (-2272/1991275) (0) (0) :=
  close
    (child 1 s280 (by decide +kernel) (by decide +kernel))
    (child 1 s280 (by decide +kernel) (by decide +kernel))
    (child 2 s262 (by decide +kernel) (by decide +kernel))
    (child 3 s257 (by decide +kernel) (by decide +kernel))
    (child 4 s256 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s431 : Sheet r p 2 ![0,0,2,5,5] (8/5005) (0) (0) :=
  close
    (child 1 s281 (by decide +kernel) (by decide +kernel))
    (child 1 s281 (by decide +kernel) (by decide +kernel))
    (child 2 s263 (by decide +kernel) (by decide +kernel))
    (child 3 s258 (by decide +kernel) (by decide +kernel))
    (child 4 s257 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s432 : Sheet r p 2 ![0,0,2,6,4] (16/10725) (0) (0) :=
  close
    (child 1 s282 (by decide +kernel) (by decide +kernel))
    (child 1 s282 (by decide +kernel) (by decide +kernel))
    (child 2 s264 (by decide +kernel) (by decide +kernel))
    (child 3 s259 (by decide +kernel) (by decide +kernel))
    (child 4 s258 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s433 : Sheet r p 2 ![0,0,2,7,3] (-128/25025) (0) (0) :=
  close
    (child 1 s283 (by decide +kernel) (by decide +kernel))
    (child 1 s283 (by decide +kernel) (by decide +kernel))
    (child 2 s265 (by decide +kernel) (by decide +kernel))
    (child 3 s260 (by decide +kernel) (by decide +kernel))
    (child 4 s259 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s434 : Sheet r p 2 ![0,0,3,3,6] (114/398255) (0) (0) :=
  close
    (child 1 s284 (by decide +kernel) (by decide +kernel))
    (child 1 s284 (by decide +kernel) (by decide +kernel))
    (child 3 s262 (by decide +kernel) (by decide +kernel))
    (child 3 s262 (by decide +kernel) (by decide +kernel))
    (child 4 s261 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s435 : Sheet r p 2 ![0,0,3,4,5] (48/25025) (0) (0) :=
  close
    (child 1 s285 (by decide +kernel) (by decide +kernel))
    (child 1 s285 (by decide +kernel) (by decide +kernel))
    (child 2 s266 (by decide +kernel) (by decide +kernel))
    (child 3 s263 (by decide +kernel) (by decide +kernel))
    (child 4 s262 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s436 : Sheet r p 2 ![0,0,3,5,4] (-5976/13938925) (0) (0) :=
  close
    (child 1 s286 (by decide +kernel) (by decide +kernel))
    (child 1 s286 (by decide +kernel) (by decide +kernel))
    (child 2 s267 (by decide +kernel) (by decide +kernel))
    (child 3 s264 (by decide +kernel) (by decide +kernel))
    (child 4 s263 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s437 : Sheet r p 2 ![0,0,3,6,3] (6/3575) (0) (0) :=
  close
    (child 1 s287 (by decide +kernel) (by decide +kernel))
    (child 1 s287 (by decide +kernel) (by decide +kernel))
    (child 2 s268 (by decide +kernel) (by decide +kernel))
    (child 3 s265 (by decide +kernel) (by decide +kernel))
    (child 4 s264 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s438 : Sheet r p 2 ![0,0,4,4,4] (-7968/2787785) (0) (0) :=
  close
    (child 1 s288 (by decide +kernel) (by decide +kernel))
    (child 1 s288 (by decide +kernel) (by decide +kernel))
    (child 3 s267 (by decide +kernel) (by decide +kernel))
    (child 3 s267 (by decide +kernel) (by decide +kernel))
    (child 4 s266 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s439 : Sheet r p 2 ![0,0,4,5,3] (-8808/13938925) (0) (0) :=
  close
    (child 1 s289 (by decide +kernel) (by decide +kernel))
    (child 1 s289 (by decide +kernel) (by decide +kernel))
    (child 2 s269 (by decide +kernel) (by decide +kernel))
    (child 3 s268 (by decide +kernel) (by decide +kernel))
    (child 4 s267 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s440 : Sheet r p 2 ![0,1,1,1,9] (6284/41816775) (0) (0) :=
  close
    (child 0 s340 (by decide +kernel) (by decide +kernel))
    (child 1 s290 (by decide +kernel) (by decide +kernel))
    (child 3 s271 (by decide +kernel) (by decide +kernel))
    (child 3 s271 (by decide +kernel) (by decide +kernel))
    (child 4 s270 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s441 : Sheet r p 2 ![0,1,1,2,8] (11048/41816775) (0) (0) :=
  close
    (child 0 s341 (by decide +kernel) (by decide +kernel))
    (child 1 s291 (by decide +kernel) (by decide +kernel))
    (child 2 s278 (by decide +kernel) (by decide +kernel))
    (child 3 s272 (by decide +kernel) (by decide +kernel))
    (child 4 s271 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s442 : Sheet r p 2 ![0,1,1,3,7] (-33274/41816775) (0) (0) :=
  close
    (child 0 s342 (by decide +kernel) (by decide +kernel))
    (child 1 s292 (by decide +kernel) (by decide +kernel))
    (child 2 s279 (by decide +kernel) (by decide +kernel))
    (child 3 s273 (by decide +kernel) (by decide +kernel))
    (child 4 s272 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s443 : Sheet r p 2 ![0,1,1,4,6] (-2806/3801525) (0) (0) :=
  close
    (child 0 s343 (by decide +kernel) (by decide +kernel))
    (child 1 s293 (by decide +kernel) (by decide +kernel))
    (child 2 s280 (by decide +kernel) (by decide +kernel))
    (child 3 s274 (by decide +kernel) (by decide +kernel))
    (child 4 s273 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s444 : Sheet r p 2 ![0,1,1,5,5] (6/5005) (0) (0) :=
  close
    (child 0 s344 (by decide +kernel) (by decide +kernel))
    (child 1 s294 (by decide +kernel) (by decide +kernel))
    (child 2 s281 (by decide +kernel) (by decide +kernel))
    (child 3 s275 (by decide +kernel) (by decide +kernel))
    (child 4 s274 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s445 : Sheet r p 2 ![0,1,1,6,4] (64/75075) (0) (0) :=
  close
    (child 0 s345 (by decide +kernel) (by decide +kernel))
    (child 1 s295 (by decide +kernel) (by decide +kernel))
    (child 2 s282 (by decide +kernel) (by decide +kernel))
    (child 3 s276 (by decide +kernel) (by decide +kernel))
    (child 4 s275 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s446 : Sheet r p 2 ![0,1,1,7,3] (-122/75075) (0) (0) :=
  close
    (child 0 s346 (by decide +kernel) (by decide +kernel))
    (child 1 s296 (by decide +kernel) (by decide +kernel))
    (child 2 s283 (by decide +kernel) (by decide +kernel))
    (child 3 s277 (by decide +kernel) (by decide +kernel))
    (child 4 s276 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s447 : Sheet r p 2 ![0,1,2,2,7] (-8/25025) (0) (0) :=
  close
    (child 0 s347 (by decide +kernel) (by decide +kernel))
    (child 1 s297 (by decide +kernel) (by decide +kernel))
    (child 3 s279 (by decide +kernel) (by decide +kernel))
    (child 3 s279 (by decide +kernel) (by decide +kernel))
    (child 4 s278 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s448 : Sheet r p 2 ![0,1,2,3,6] (9818/13938925) (0) (0) :=
  close
    (child 0 s348 (by decide +kernel) (by decide +kernel))
    (child 1 s298 (by decide +kernel) (by decide +kernel))
    (child 2 s284 (by decide +kernel) (by decide +kernel))
    (child 3 s280 (by decide +kernel) (by decide +kernel))
    (child 4 s279 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s449 : Sheet r p 2 ![0,1,2,4,5] (8/1267175) (0) (0) :=
  close
    (child 0 s349 (by decide +kernel) (by decide +kernel))
    (child 1 s299 (by decide +kernel) (by decide +kernel))
    (child 2 s285 (by decide +kernel) (by decide +kernel))
    (child 3 s281 (by decide +kernel) (by decide +kernel))
    (child 4 s280 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s450 : Sheet r p 2 ![0,1,2,5,4] (-8/10725) (0) (0) :=
  close
    (child 0 s350 (by decide +kernel) (by decide +kernel))
    (child 1 s300 (by decide +kernel) (by decide +kernel))
    (child 2 s286 (by decide +kernel) (by decide +kernel))
    (child 3 s282 (by decide +kernel) (by decide +kernel))
    (child 4 s281 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s451 : Sheet r p 2 ![0,1,2,6,3] (106/75075) (0) (0) :=
  close
    (child 0 s351 (by decide +kernel) (by decide +kernel))
    (child 1 s301 (by decide +kernel) (by decide +kernel))
    (child 2 s287 (by decide +kernel) (by decide +kernel))
    (child 3 s283 (by decide +kernel) (by decide +kernel))
    (child 4 s282 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s452 : Sheet r p 2 ![0,1,3,3,5] (-7824/13938925) (0) (0) :=
  close
    (child 0 s352 (by decide +kernel) (by decide +kernel))
    (child 1 s302 (by decide +kernel) (by decide +kernel))
    (child 3 s285 (by decide +kernel) (by decide +kernel))
    (child 3 s285 (by decide +kernel) (by decide +kernel))
    (child 4 s284 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s453 : Sheet r p 2 ![0,1,3,4,4] (-6/398255) (0) (0) :=
  close
    (child 0 s353 (by decide +kernel) (by decide +kernel))
    (child 1 s303 (by decide +kernel) (by decide +kernel))
    (child 2 s288 (by decide +kernel) (by decide +kernel))
    (child 3 s286 (by decide +kernel) (by decide +kernel))
    (child 4 s285 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s454 : Sheet r p 2 ![0,1,3,5,3] (-372/1072225) (0) (0) :=
  close
    (child 0 s354 (by decide +kernel) (by decide +kernel))
    (child 1 s304 (by decide +kernel) (by decide +kernel))
    (child 2 s289 (by decide +kernel) (by decide +kernel))
    (child 3 s287 (by decide +kernel) (by decide +kernel))
    (child 4 s286 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s455 : Sheet r p 2 ![0,1,4,4,3] (9384/13938925) (0) (0) :=
  close
    (child 0 s355 (by decide +kernel) (by decide +kernel))
    (child 1 s305 (by decide +kernel) (by decide +kernel))
    (child 3 s289 (by decide +kernel) (by decide +kernel))
    (child 3 s289 (by decide +kernel) (by decide +kernel))
    (child 4 s288 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s456 : Sheet r p 2 ![0,2,1,1,8] (-25222/41816775) (0) (0) :=
  close
    (child 0 s356 (by decide +kernel) (by decide +kernel))
    (child 1 s306 (by decide +kernel) (by decide +kernel))
    (child 3 s291 (by decide +kernel) (by decide +kernel))
    (child 3 s291 (by decide +kernel) (by decide +kernel))
    (child 4 s290 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s457 : Sheet r p 2 ![0,2,1,2,7] (4164/13938925) (0) (0) :=
  close
    (child 0 s357 (by decide +kernel) (by decide +kernel))
    (child 1 s307 (by decide +kernel) (by decide +kernel))
    (child 2 s297 (by decide +kernel) (by decide +kernel))
    (child 3 s292 (by decide +kernel) (by decide +kernel))
    (child 4 s291 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s458 : Sheet r p 2 ![0,2,1,3,6] (9781/41816775) (0) (0) :=
  close
    (child 0 s358 (by decide +kernel) (by decide +kernel))
    (child 1 s308 (by decide +kernel) (by decide +kernel))
    (child 2 s298 (by decide +kernel) (by decide +kernel))
    (child 3 s293 (by decide +kernel) (by decide +kernel))
    (child 4 s292 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s459 : Sheet r p 2 ![0,2,1,4,5] (1576/41816775) (0) (0) :=
  close
    (child 0 s359 (by decide +kernel) (by decide +kernel))
    (child 1 s309 (by decide +kernel) (by decide +kernel))
    (child 2 s299 (by decide +kernel) (by decide +kernel))
    (child 3 s294 (by decide +kernel) (by decide +kernel))
    (child 4 s293 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s460 : Sheet r p 2 ![0,2,1,5,4] (304/8363355) (0) (0) :=
  close
    (child 0 s360 (by decide +kernel) (by decide +kernel))
    (child 1 s310 (by decide +kernel) (by decide +kernel))
    (child 2 s300 (by decide +kernel) (by decide +kernel))
    (child 3 s295 (by decide +kernel) (by decide +kernel))
    (child 4 s294 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s461 : Sheet r p 2 ![0,2,1,6,3] (39331/83633550) (1/143163020) (1/1001140) :=
  close
    (child 0 s361 (by decide +kernel) (by decide +kernel))
    (child 1 s311 (by decide +kernel) (by decide +kernel))
    (child 2 s301 (by decide +kernel) (by decide +kernel))
    (child 3 s296 (by decide +kernel) (by decide +kernel))
    (child 4 s295 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s462 : Sheet r p 2 ![0,2,2,2,6] (101648/41816775) (0) (0) :=
  close
    (child 0 s362 (by decide +kernel) (by decide +kernel))
    (child 1 s312 (by decide +kernel) (by decide +kernel))
    (child 3 s298 (by decide +kernel) (by decide +kernel))
    (child 3 s298 (by decide +kernel) (by decide +kernel))
    (child 4 s297 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s463 : Sheet r p 2 ![0,2,2,3,5] (-19528/13938925) (0) (0) :=
  close
    (child 0 s363 (by decide +kernel) (by decide +kernel))
    (child 1 s313 (by decide +kernel) (by decide +kernel))
    (child 2 s302 (by decide +kernel) (by decide +kernel))
    (child 3 s299 (by decide +kernel) (by decide +kernel))
    (child 4 s298 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s464 : Sheet r p 2 ![0,2,2,4,4] (-172/1672671) (0) (0) :=
  close
    (child 0 s364 (by decide +kernel) (by decide +kernel))
    (child 1 s314 (by decide +kernel) (by decide +kernel))
    (child 2 s303 (by decide +kernel) (by decide +kernel))
    (child 3 s300 (by decide +kernel) (by decide +kernel))
    (child 4 s299 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s465 : Sheet r p 2 ![0,2,2,5,3] (-18322/13938925) (-3/250535285) (1/2002280) :=
  close
    (child 0 s365 (by decide +kernel) (by decide +kernel))
    (child 1 s315 (by decide +kernel) (by decide +kernel))
    (child 2 s304 (by decide +kernel) (by decide +kernel))
    (child 3 s301 (by decide +kernel) (by decide +kernel))
    (child 4 s300 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s466 : Sheet r p 2 ![0,2,3,3,4] (212/1072225) (0) (0) :=
  close
    (child 0 s366 (by decide +kernel) (by decide +kernel))
    (child 1 s316 (by decide +kernel) (by decide +kernel))
    (child 3 s303 (by decide +kernel) (by decide +kernel))
    (child 3 s303 (by decide +kernel) (by decide +kernel))
    (child 4 s302 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s467 : Sheet r p 2 ![0,2,3,4,3] (28597/27877850) (0) (0) :=
  close
    (child 0 s367 (by decide +kernel) (by decide +kernel))
    (child 1 s317 (by decide +kernel) (by decide +kernel))
    (child 2 s305 (by decide +kernel) (by decide +kernel))
    (child 3 s304 (by decide +kernel) (by decide +kernel))
    (child 4 s303 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s468 : Sheet r p 2 ![0,3,1,1,7] (-18754/41816775) (0) (0) :=
  close
    (child 0 s368 (by decide +kernel) (by decide +kernel))
    (child 1 s318 (by decide +kernel) (by decide +kernel))
    (child 3 s307 (by decide +kernel) (by decide +kernel))
    (child 3 s307 (by decide +kernel) (by decide +kernel))
    (child 4 s306 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s469 : Sheet r p 2 ![0,3,1,2,6] (12301/41816775) (0) (0) :=
  close
    (child 0 s369 (by decide +kernel) (by decide +kernel))
    (child 1 s319 (by decide +kernel) (by decide +kernel))
    (child 2 s312 (by decide +kernel) (by decide +kernel))
    (child 3 s308 (by decide +kernel) (by decide +kernel))
    (child 4 s307 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s470 : Sheet r p 2 ![0,3,1,3,5] (291/1072225) (0) (0) :=
  close
    (child 0 s370 (by decide +kernel) (by decide +kernel))
    (child 1 s320 (by decide +kernel) (by decide +kernel))
    (child 2 s313 (by decide +kernel) (by decide +kernel))
    (child 3 s309 (by decide +kernel) (by decide +kernel))
    (child 4 s308 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s471 : Sheet r p 2 ![0,3,1,4,4] (-2213/3216675) (0) (0) :=
  close
    (child 0 s371 (by decide +kernel) (by decide +kernel))
    (child 1 s321 (by decide +kernel) (by decide +kernel))
    (child 2 s314 (by decide +kernel) (by decide +kernel))
    (child 3 s310 (by decide +kernel) (by decide +kernel))
    (child 4 s309 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s472 : Sheet r p 2 ![0,3,1,5,3] (-2091/2534350) (-3/200428228) (1/1001140) :=
  close
    (child 0 s372 (by decide +kernel) (by decide +kernel))
    (child 1 s322 (by decide +kernel) (by decide +kernel))
    (child 2 s315 (by decide +kernel) (by decide +kernel))
    (child 3 s311 (by decide +kernel) (by decide +kernel))
    (child 4 s310 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s473 : Sheet r p 2 ![0,3,2,2,5] (-4/3575) (0) (0) :=
  close
    (child 0 s373 (by decide +kernel) (by decide +kernel))
    (child 1 s323 (by decide +kernel) (by decide +kernel))
    (child 3 s313 (by decide +kernel) (by decide +kernel))
    (child 3 s313 (by decide +kernel) (by decide +kernel))
    (child 4 s312 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s474 : Sheet r p 2 ![0,3,2,3,4] (15364/13938925) (0) (0) :=
  close
    (child 0 s374 (by decide +kernel) (by decide +kernel))
    (child 1 s324 (by decide +kernel) (by decide +kernel))
    (child 2 s316 (by decide +kernel) (by decide +kernel))
    (child 3 s314 (by decide +kernel) (by decide +kernel))
    (child 4 s313 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s475 : Sheet r p 2 ![0,3,2,4,3] (18401/27877850) (9/1002141140) (3/2002280) :=
  close
    (child 0 s375 (by decide +kernel) (by decide +kernel))
    (child 1 s325 (by decide +kernel) (by decide +kernel))
    (child 2 s317 (by decide +kernel) (by decide +kernel))
    (child 3 s315 (by decide +kernel) (by decide +kernel))
    (child 4 s314 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s476 : Sheet r p 2 ![0,3,3,3,3] (-18/25025) (0) (0) :=
  close
    (child 0 s376 (by decide +kernel) (by decide +kernel))
    (child 1 s326 (by decide +kernel) (by decide +kernel))
    (child 3 s317 (by decide +kernel) (by decide +kernel))
    (child 3 s317 (by decide +kernel) (by decide +kernel))
    (child 4 s316 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s477 : Sheet r p 2 ![0,4,1,1,6] (-2878/13938925) (0) (0) :=
  close
    (child 0 s377 (by decide +kernel) (by decide +kernel))
    (child 1 s327 (by decide +kernel) (by decide +kernel))
    (child 3 s319 (by decide +kernel) (by decide +kernel))
    (child 3 s319 (by decide +kernel) (by decide +kernel))
    (child 4 s318 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s478 : Sheet r p 2 ![0,4,1,2,5] (-35528/41816775) (0) (0) :=
  close
    (child 0 s378 (by decide +kernel) (by decide +kernel))
    (child 1 s328 (by decide +kernel) (by decide +kernel))
    (child 2 s323 (by decide +kernel) (by decide +kernel))
    (child 3 s320 (by decide +kernel) (by decide +kernel))
    (child 4 s319 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s479 : Sheet r p 2 ![0,4,1,3,4] (4097/8363355) (0) (0) :=
  close
    (child 0 s379 (by decide +kernel) (by decide +kernel))
    (child 1 s329 (by decide +kernel) (by decide +kernel))
    (child 2 s324 (by decide +kernel) (by decide +kernel))
    (child 3 s321 (by decide +kernel) (by decide +kernel))
    (child 4 s320 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s480 : Sheet r p 2 ![0,4,1,4,3] (11926/41816775) (5/300642342) (29/12013680) :=
  close
    (child 0 s380 (by decide +kernel) (by decide +kernel))
    (child 1 s330 (by decide +kernel) (by decide +kernel))
    (child 2 s325 (by decide +kernel) (by decide +kernel))
    (child 3 s322 (by decide +kernel) (by decide +kernel))
    (child 4 s321 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s481 : Sheet r p 2 ![0,4,2,2,4] (64/75075) (0) (0) :=
  close
    (child 0 s381 (by decide +kernel) (by decide +kernel))
    (child 1 s331 (by decide +kernel) (by decide +kernel))
    (child 3 s324 (by decide +kernel) (by decide +kernel))
    (child 3 s324 (by decide +kernel) (by decide +kernel))
    (child 4 s323 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s482 : Sheet r p 2 ![0,4,2,3,3] (-4727/27877850) (3/200428228) (3/2002280) :=
  close
    (child 0 s382 (by decide +kernel) (by decide +kernel))
    (child 1 s332 (by decide +kernel) (by decide +kernel))
    (child 2 s326 (by decide +kernel) (by decide +kernel))
    (child 3 s325 (by decide +kernel) (by decide +kernel))
    (child 4 s324 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s483 : Sheet r p 2 ![0,5,1,1,5] (6/5005) (0) (0) :=
  close
    (child 0 s383 (by decide +kernel) (by decide +kernel))
    (child 1 s333 (by decide +kernel) (by decide +kernel))
    (child 3 s328 (by decide +kernel) (by decide +kernel))
    (child 3 s328 (by decide +kernel) (by decide +kernel))
    (child 4 s327 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s484 : Sheet r p 2 ![0,5,1,2,4] (-44/41775) (0) (0) :=
  close
    (child 0 s384 (by decide +kernel) (by decide +kernel))
    (child 1 s334 (by decide +kernel) (by decide +kernel))
    (child 2 s331 (by decide +kernel) (by decide +kernel))
    (child 3 s329 (by decide +kernel) (by decide +kernel))
    (child 4 s328 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s485 : Sheet r p 2 ![0,5,1,3,3] (933/2534350) (-1/100214114) (1/300342) :=
  close
    (child 0 s385 (by decide +kernel) (by decide +kernel))
    (child 1 s335 (by decide +kernel) (by decide +kernel))
    (child 2 s332 (by decide +kernel) (by decide +kernel))
    (child 3 s330 (by decide +kernel) (by decide +kernel))
    (child 4 s329 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s486 : Sheet r p 2 ![0,5,2,2,3] (-2138/1991275) (-1/50107057) (1/400456) :=
  close
    (child 0 s386 (by decide +kernel) (by decide +kernel))
    (child 1 s336 (by decide +kernel) (by decide +kernel))
    (child 3 s332 (by decide +kernel) (by decide +kernel))
    (child 3 s332 (by decide +kernel) (by decide +kernel))
    (child 4 s331 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s487 : Sheet r p 2 ![0,6,1,1,4] (64/75075) (0) (0) :=
  close
    (child 0 s387 (by decide +kernel) (by decide +kernel))
    (child 1 s337 (by decide +kernel) (by decide +kernel))
    (child 3 s334 (by decide +kernel) (by decide +kernel))
    (child 3 s334 (by decide +kernel) (by decide +kernel))
    (child 4 s333 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s488 : Sheet r p 2 ![0,6,1,2,3] (107509/83633550) (-1/27531350) (127/15017100) :=
  close
    (child 0 s388 (by decide +kernel) (by decide +kernel))
    (child 1 s338 (by decide +kernel) (by decide +kernel))
    (child 2 s336 (by decide +kernel) (by decide +kernel))
    (child 3 s335 (by decide +kernel) (by decide +kernel))
    (child 4 s334 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s489 : Sheet r p 2 ![0,7,1,1,3] (-68762/8363355) (1/13944450) (11/1072650) :=
  close
    (child 0 s389 (by decide +kernel) (by decide +kernel))
    (child 1 s339 (by decide +kernel) (by decide +kernel))
    (child 3 s338 (by decide +kernel) (by decide +kernel))
    (child 3 s338 (by decide +kernel) (by decide +kernel))
    (child 4 s337 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s490 : Sheet r p 2 ![1,1,1,1,8] (-26828/41816775) (0) (0) :=
  close
    (child 1 s356 (by decide +kernel) (by decide +kernel))
    (child 1 s356 (by decide +kernel) (by decide +kernel))
    (child 3 s341 (by decide +kernel) (by decide +kernel))
    (child 3 s341 (by decide +kernel) (by decide +kernel))
    (child 4 s340 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s491 : Sheet r p 2 ![1,1,1,2,7] (29786/41816775) (0) (0) :=
  close
    (child 1 s357 (by decide +kernel) (by decide +kernel))
    (child 1 s357 (by decide +kernel) (by decide +kernel))
    (child 2 s347 (by decide +kernel) (by decide +kernel))
    (child 3 s342 (by decide +kernel) (by decide +kernel))
    (child 4 s341 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s492 : Sheet r p 2 ![1,1,1,3,6] (8/6825) (0) (0) :=
  close
    (child 1 s358 (by decide +kernel) (by decide +kernel))
    (child 1 s358 (by decide +kernel) (by decide +kernel))
    (child 2 s348 (by decide +kernel) (by decide +kernel))
    (child 3 s343 (by decide +kernel) (by decide +kernel))
    (child 4 s342 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s493 : Sheet r p 2 ![1,1,1,4,5] (-2/2145) (0) (0) :=
  close
    (child 1 s359 (by decide +kernel) (by decide +kernel))
    (child 1 s359 (by decide +kernel) (by decide +kernel))
    (child 2 s349 (by decide +kernel) (by decide +kernel))
    (child 3 s344 (by decide +kernel) (by decide +kernel))
    (child 4 s343 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s494 : Sheet r p 2 ![1,1,1,5,4] (-25183/13938925) (0) (0) :=
  close
    (child 1 s360 (by decide +kernel) (by decide +kernel))
    (child 1 s360 (by decide +kernel) (by decide +kernel))
    (child 2 s350 (by decide +kernel) (by decide +kernel))
    (child 3 s345 (by decide +kernel) (by decide +kernel))
    (child 4 s344 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s495 : Sheet r p 2 ![1,1,1,6,3] (17533/16726710) (-1/143163020) (1/1001140) :=
  close
    (child 1 s361 (by decide +kernel) (by decide +kernel))
    (child 1 s361 (by decide +kernel) (by decide +kernel))
    (child 2 s351 (by decide +kernel) (by decide +kernel))
    (child 3 s346 (by decide +kernel) (by decide +kernel))
    (child 4 s345 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s496 : Sheet r p 2 ![1,1,2,2,6] (-56306/41816775) (0) (0) :=
  close
    (child 1 s362 (by decide +kernel) (by decide +kernel))
    (child 1 s362 (by decide +kernel) (by decide +kernel))
    (child 3 s348 (by decide +kernel) (by decide +kernel))
    (child 3 s348 (by decide +kernel) (by decide +kernel))
    (child 4 s347 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s497 : Sheet r p 2 ![1,1,2,3,5] (-26/1072225) (0) (0) :=
  close
    (child 1 s363 (by decide +kernel) (by decide +kernel))
    (child 1 s363 (by decide +kernel) (by decide +kernel))
    (child 2 s352 (by decide +kernel) (by decide +kernel))
    (child 3 s349 (by decide +kernel) (by decide +kernel))
    (child 4 s348 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s498 : Sheet r p 2 ![1,1,2,4,4] (38216/41816775) (0) (0) :=
  close
    (child 1 s364 (by decide +kernel) (by decide +kernel))
    (child 1 s364 (by decide +kernel) (by decide +kernel))
    (child 2 s353 (by decide +kernel) (by decide +kernel))
    (child 3 s350 (by decide +kernel) (by decide +kernel))
    (child 4 s349 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s499 : Sheet r p 2 ![1,1,2,5,3] (3548/5973825) (3/250535285) (1/1001140) :=
  close
    (child 1 s365 (by decide +kernel) (by decide +kernel))
    (child 1 s365 (by decide +kernel) (by decide +kernel))
    (child 2 s354 (by decide +kernel) (by decide +kernel))
    (child 3 s351 (by decide +kernel) (by decide +kernel))
    (child 4 s350 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s500 : Sheet r p 2 ![1,1,3,3,4] (4003/13938925) (0) (0) :=
  close
    (child 1 s366 (by decide +kernel) (by decide +kernel))
    (child 1 s366 (by decide +kernel) (by decide +kernel))
    (child 3 s353 (by decide +kernel) (by decide +kernel))
    (child 3 s353 (by decide +kernel) (by decide +kernel))
    (child 4 s352 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s501 : Sheet r p 2 ![1,1,3,4,3] (-19777/27877850) (0) (0) :=
  close
    (child 1 s367 (by decide +kernel) (by decide +kernel))
    (child 1 s367 (by decide +kernel) (by decide +kernel))
    (child 2 s355 (by decide +kernel) (by decide +kernel))
    (child 3 s354 (by decide +kernel) (by decide +kernel))
    (child 4 s353 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s502 : Sheet r p 2 ![1,2,1,1,7] (27266/41816775) (0) (0) :=
  close
    (child 0 s390 (by decide +kernel) (by decide +kernel))
    (child 1 s368 (by decide +kernel) (by decide +kernel))
    (child 3 s357 (by decide +kernel) (by decide +kernel))
    (child 3 s357 (by decide +kernel) (by decide +kernel))
    (child 4 s356 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s503 : Sheet r p 2 ![1,2,1,2,6] (-679/459525) (0) (0) :=
  close
    (child 0 s391 (by decide +kernel) (by decide +kernel))
    (child 1 s369 (by decide +kernel) (by decide +kernel))
    (child 2 s362 (by decide +kernel) (by decide +kernel))
    (child 3 s358 (by decide +kernel) (by decide +kernel))
    (child 4 s357 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s504 : Sheet r p 2 ![1,2,1,3,5] (18331/41816775) (0) (0) :=
  close
    (child 0 s392 (by decide +kernel) (by decide +kernel))
    (child 1 s370 (by decide +kernel) (by decide +kernel))
    (child 2 s363 (by decide +kernel) (by decide +kernel))
    (child 3 s359 (by decide +kernel) (by decide +kernel))
    (child 4 s358 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s505 : Sheet r p 2 ![1,2,1,4,4] (14919/13938925) (0) (0) :=
  close
    (child 0 s393 (by decide +kernel) (by decide +kernel))
    (child 1 s371 (by decide +kernel) (by decide +kernel))
    (child 2 s364 (by decide +kernel) (by decide +kernel))
    (child 3 s360 (by decide +kernel) (by decide +kernel))
    (child 4 s359 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s506 : Sheet r p 2 ![1,2,1,5,3] (149/1286670) (1/200428228) (1/500570) :=
  close
    (child 0 s394 (by decide +kernel) (by decide +kernel))
    (child 1 s372 (by decide +kernel) (by decide +kernel))
    (child 2 s365 (by decide +kernel) (by decide +kernel))
    (child 3 s361 (by decide +kernel) (by decide +kernel))
    (child 4 s360 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s507 : Sheet r p 2 ![1,2,2,2,5] (5008/5973825) (0) (0) :=
  close
    (child 0 s395 (by decide +kernel) (by decide +kernel))
    (child 1 s373 (by decide +kernel) (by decide +kernel))
    (child 3 s363 (by decide +kernel) (by decide +kernel))
    (child 3 s363 (by decide +kernel) (by decide +kernel))
    (child 4 s362 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s508 : Sheet r p 2 ![1,2,2,3,4] (262/1672671) (0) (0) :=
  close
    (child 0 s396 (by decide +kernel) (by decide +kernel))
    (child 1 s374 (by decide +kernel) (by decide +kernel))
    (child 2 s366 (by decide +kernel) (by decide +kernel))
    (child 3 s364 (by decide +kernel) (by decide +kernel))
    (child 4 s363 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s509 : Sheet r p 2 ![1,2,2,4,3] (-7937/16726710) (-3/1002141140) (1/572080) :=
  close
    (child 0 s397 (by decide +kernel) (by decide +kernel))
    (child 1 s375 (by decide +kernel) (by decide +kernel))
    (child 2 s367 (by decide +kernel) (by decide +kernel))
    (child 3 s365 (by decide +kernel) (by decide +kernel))
    (child 4 s364 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s510 : Sheet r p 2 ![1,2,3,3,3] (21327/27877850) (0) (0) :=
  close
    (child 0 s398 (by decide +kernel) (by decide +kernel))
    (child 1 s376 (by decide +kernel) (by decide +kernel))
    (child 3 s367 (by decide +kernel) (by decide +kernel))
    (child 3 s367 (by decide +kernel) (by decide +kernel))
    (child 4 s366 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s511 : Sheet r p 2 ![1,3,1,1,6] (8/6825) (0) (0) :=
  close
    (child 0 s399 (by decide +kernel) (by decide +kernel))
    (child 1 s377 (by decide +kernel) (by decide +kernel))
    (child 3 s369 (by decide +kernel) (by decide +kernel))
    (child 3 s369 (by decide +kernel) (by decide +kernel))
    (child 4 s368 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s512 : Sheet r p 2 ![1,3,1,2,5] (13291/41816775) (0) (0) :=
  close
    (child 0 s400 (by decide +kernel) (by decide +kernel))
    (child 1 s378 (by decide +kernel) (by decide +kernel))
    (child 2 s373 (by decide +kernel) (by decide +kernel))
    (child 3 s370 (by decide +kernel) (by decide +kernel))
    (child 4 s369 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s513 : Sheet r p 2 ![1,3,1,3,4] (-77149/83633550) (0) (0) :=
  close
    (child 0 s401 (by decide +kernel) (by decide +kernel))
    (child 1 s379 (by decide +kernel) (by decide +kernel))
    (child 2 s374 (by decide +kernel) (by decide +kernel))
    (child 3 s371 (by decide +kernel) (by decide +kernel))
    (child 4 s370 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s514 : Sheet r p 2 ![1,3,1,4,3] (31609/66906840) (47/6012846840) (23/6006840) :=
  close
    (child 0 s402 (by decide +kernel) (by decide +kernel))
    (child 1 s380 (by decide +kernel) (by decide +kernel))
    (child 2 s375 (by decide +kernel) (by decide +kernel))
    (child 3 s372 (by decide +kernel) (by decide +kernel))
    (child 4 s371 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s515 : Sheet r p 2 ![1,3,2,2,4] (-22151/41816775) (0) (0) :=
  close
    (child 0 s403 (by decide +kernel) (by decide +kernel))
    (child 1 s381 (by decide +kernel) (by decide +kernel))
    (child 3 s374 (by decide +kernel) (by decide +kernel))
    (child 3 s374 (by decide +kernel) (by decide +kernel))
    (child 4 s373 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s516 : Sheet r p 2 ![1,3,2,3,3] (4933/11151140) (-3/501070570) (1/400456) :=
  close
    (child 0 s404 (by decide +kernel) (by decide +kernel))
    (child 1 s382 (by decide +kernel) (by decide +kernel))
    (child 2 s376 (by decide +kernel) (by decide +kernel))
    (child 3 s375 (by decide +kernel) (by decide +kernel))
    (child 4 s374 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s517 : Sheet r p 2 ![1,4,1,1,5] (-5462/5973825) (0) (0) :=
  close
    (child 0 s405 (by decide +kernel) (by decide +kernel))
    (child 1 s383 (by decide +kernel) (by decide +kernel))
    (child 3 s378 (by decide +kernel) (by decide +kernel))
    (child 3 s378 (by decide +kernel) (by decide +kernel))
    (child 4 s377 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s518 : Sheet r p 2 ![1,4,1,2,4] (15843/13938925) (0) (0) :=
  close
    (child 0 s406 (by decide +kernel) (by decide +kernel))
    (child 1 s384 (by decide +kernel) (by decide +kernel))
    (child 2 s381 (by decide +kernel) (by decide +kernel))
    (child 3 s379 (by decide +kernel) (by decide +kernel))
    (child 4 s378 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s519 : Sheet r p 2 ![1,4,1,3,3] (3823/167267100) (-1/109324488) (1/200228) :=
  close
    (child 0 s407 (by decide +kernel) (by decide +kernel))
    (child 1 s385 (by decide +kernel) (by decide +kernel))
    (child 2 s382 (by decide +kernel) (by decide +kernel))
    (child 3 s380 (by decide +kernel) (by decide +kernel))
    (child 4 s379 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s520 : Sheet r p 2 ![1,4,2,2,3] (-116/41816775) (-1/100214114) (13/2002280) :=
  close
    (child 0 s408 (by decide +kernel) (by decide +kernel))
    (child 1 s386 (by decide +kernel) (by decide +kernel))
    (child 3 s382 (by decide +kernel) (by decide +kernel))
    (child 3 s382 (by decide +kernel) (by decide +kernel))
    (child 4 s381 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s521 : Sheet r p 2 ![1,5,1,1,4] (-25847/13938925) (0) (0) :=
  close
    (child 0 s409 (by decide +kernel) (by decide +kernel))
    (child 1 s387 (by decide +kernel) (by decide +kernel))
    (child 3 s384 (by decide +kernel) (by decide +kernel))
    (child 3 s384 (by decide +kernel) (by decide +kernel))
    (child 4 s383 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s522 : Sheet r p 2 ![1,5,1,2,3] (-1021/5973825) (58/1252676425) (109/10011400) :=
  close
    (child 0 s410 (by decide +kernel) (by decide +kernel))
    (child 1 s388 (by decide +kernel) (by decide +kernel))
    (child 2 s386 (by decide +kernel) (by decide +kernel))
    (child 3 s385 (by decide +kernel) (by decide +kernel))
    (child 4 s384 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s523 : Sheet r p 2 ![1,6,1,1,3] (-8549/16726710) (-157/2147445300) (64/3754275) :=
  close
    (child 0 s411 (by decide +kernel) (by decide +kernel))
    (child 1 s389 (by decide +kernel) (by decide +kernel))
    (child 3 s388 (by decide +kernel) (by decide +kernel))
    (child 3 s388 (by decide +kernel) (by decide +kernel))
    (child 4 s387 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s524 : Sheet r p 2 ![2,2,1,1,6] (-53786/41816775) (0) (0) :=
  close
    (child 1 s399 (by decide +kernel) (by decide +kernel))
    (child 1 s399 (by decide +kernel) (by decide +kernel))
    (child 3 s391 (by decide +kernel) (by decide +kernel))
    (child 3 s391 (by decide +kernel) (by decide +kernel))
    (child 4 s390 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s525 : Sheet r p 2 ![2,2,1,2,5] (3712/5973825) (0) (0) :=
  close
    (child 1 s400 (by decide +kernel) (by decide +kernel))
    (child 1 s400 (by decide +kernel) (by decide +kernel))
    (child 2 s395 (by decide +kernel) (by decide +kernel))
    (child 3 s392 (by decide +kernel) (by decide +kernel))
    (child 4 s391 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s526 : Sheet r p 2 ![2,2,1,3,4] (-2768/5973825) (0) (0) :=
  close
    (child 1 s401 (by decide +kernel) (by decide +kernel))
    (child 1 s401 (by decide +kernel) (by decide +kernel))
    (child 2 s396 (by decide +kernel) (by decide +kernel))
    (child 3 s393 (by decide +kernel) (by decide +kernel))
    (child 4 s392 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s527 : Sheet r p 2 ![2,2,1,4,3] (-6571/33453420) (-19/1503211710) (17/6006840) :=
  close
    (child 1 s402 (by decide +kernel) (by decide +kernel))
    (child 1 s402 (by decide +kernel) (by decide +kernel))
    (child 2 s397 (by decide +kernel) (by decide +kernel))
    (child 3 s394 (by decide +kernel) (by decide +kernel))
    (child 4 s393 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s528 : Sheet r p 2 ![2,2,2,2,4] (-1614/1267175) (0) (0) :=
  close
    (child 1 s403 (by decide +kernel) (by decide +kernel))
    (child 1 s403 (by decide +kernel) (by decide +kernel))
    (child 3 s396 (by decide +kernel) (by decide +kernel))
    (child 3 s396 (by decide +kernel) (by decide +kernel))
    (child 4 s395 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s529 : Sheet r p 2 ![2,2,2,3,3] (57613/41816775) (9/501070570) (1/400456) :=
  close
    (child 1 s404 (by decide +kernel) (by decide +kernel))
    (child 1 s404 (by decide +kernel) (by decide +kernel))
    (child 2 s398 (by decide +kernel) (by decide +kernel))
    (child 3 s397 (by decide +kernel) (by decide +kernel))
    (child 4 s396 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s530 : Sheet r p 2 ![2,3,1,1,5] (2014/13938925) (0) (0) :=
  close
    (child 0 s412 (by decide +kernel) (by decide +kernel))
    (child 1 s405 (by decide +kernel) (by decide +kernel))
    (child 3 s400 (by decide +kernel) (by decide +kernel))
    (child 3 s400 (by decide +kernel) (by decide +kernel))
    (child 4 s399 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s531 : Sheet r p 2 ![2,3,1,2,4] (11404/41816775) (0) (0) :=
  close
    (child 0 s413 (by decide +kernel) (by decide +kernel))
    (child 1 s406 (by decide +kernel) (by decide +kernel))
    (child 2 s403 (by decide +kernel) (by decide +kernel))
    (child 3 s401 (by decide +kernel) (by decide +kernel))
    (child 4 s400 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s532 : Sheet r p 2 ![2,3,1,3,3] (1303/4288900) (89/6012846840) (23/6006840) :=
  close
    (child 0 s414 (by decide +kernel) (by decide +kernel))
    (child 1 s407 (by decide +kernel) (by decide +kernel))
    (child 2 s404 (by decide +kernel) (by decide +kernel))
    (child 3 s402 (by decide +kernel) (by decide +kernel))
    (child 4 s401 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s533 : Sheet r p 2 ![2,3,2,2,3] (58243/41816775) (9/501070570) (13/2002280) :=
  close
    (child 0 s415 (by decide +kernel) (by decide +kernel))
    (child 1 s408 (by decide +kernel) (by decide +kernel))
    (child 3 s404 (by decide +kernel) (by decide +kernel))
    (child 3 s404 (by decide +kernel) (by decide +kernel))
    (child 4 s403 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s534 : Sheet r p 2 ![2,4,1,1,4] (6658/8363355) (0) (0) :=
  close
    (child 0 s416 (by decide +kernel) (by decide +kernel))
    (child 1 s409 (by decide +kernel) (by decide +kernel))
    (child 3 s406 (by decide +kernel) (by decide +kernel))
    (child 3 s406 (by decide +kernel) (by decide +kernel))
    (child 4 s405 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s535 : Sheet r p 2 ![2,4,1,2,3] (-3811/11947650) (-74/3758029275) (157/20022800) :=
  close
    (child 0 s417 (by decide +kernel) (by decide +kernel))
    (child 1 s410 (by decide +kernel) (by decide +kernel))
    (child 2 s408 (by decide +kernel) (by decide +kernel))
    (child 3 s407 (by decide +kernel) (by decide +kernel))
    (child 4 s406 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s536 : Sheet r p 2 ![2,5,1,1,3] (43958/41816775) (2/57815835) (179/15017100) :=
  close
    (child 0 s418 (by decide +kernel) (by decide +kernel))
    (child 1 s411 (by decide +kernel) (by decide +kernel))
    (child 3 s410 (by decide +kernel) (by decide +kernel))
    (child 3 s410 (by decide +kernel) (by decide +kernel))
    (child 4 s409 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s537 : Sheet r p 2 ![3,3,1,1,4] (283/13938925) (0) (0) :=
  close
    (child 1 s416 (by decide +kernel) (by decide +kernel))
    (child 1 s416 (by decide +kernel) (by decide +kernel))
    (child 3 s413 (by decide +kernel) (by decide +kernel))
    (child 3 s413 (by decide +kernel) (by decide +kernel))
    (child 4 s412 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s538 : Sheet r p 2 ![3,3,1,2,3] (78431/111511400) (58/3758029275) (103/15017100) :=
  close
    (child 1 s417 (by decide +kernel) (by decide +kernel))
    (child 1 s417 (by decide +kernel) (by decide +kernel))
    (child 2 s415 (by decide +kernel) (by decide +kernel))
    (child 3 s414 (by decide +kernel) (by decide +kernel))
    (child 4 s413 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s539 : Sheet r p 2 ![3,4,1,1,3] (-2514/1991275) (-37/15032117100) (2/178775) :=
  close
    (child 0 s419 (by decide +kernel) (by decide +kernel))
    (child 1 s418 (by decide +kernel) (by decide +kernel))
    (child 3 s417 (by decide +kernel) (by decide +kernel))
    (child 3 s417 (by decide +kernel) (by decide +kernel))
    (child 4 s416 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s540 : Sheet r p 3 ![0,0,1,1,9] (-4856/69694625) (0) (0) :=
  close
    (child 1 s440 (by decide +kernel) (by decide +kernel))
    (child 1 s440 (by decide +kernel) (by decide +kernel))
    (child 3 s421 (by decide +kernel) (by decide +kernel))
    (child 3 s421 (by decide +kernel) (by decide +kernel))
    (child 4 s420 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s541 : Sheet r p 3 ![0,0,1,2,8] (29786/69694625) (0) (0) :=
  close
    (child 1 s441 (by decide +kernel) (by decide +kernel))
    (child 1 s441 (by decide +kernel) (by decide +kernel))
    (child 2 s428 (by decide +kernel) (by decide +kernel))
    (child 3 s422 (by decide +kernel) (by decide +kernel))
    (child 4 s421 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s542 : Sheet r p 3 ![0,0,1,3,7] (-5066/13938925) (0) (0) :=
  close
    (child 1 s442 (by decide +kernel) (by decide +kernel))
    (child 1 s442 (by decide +kernel) (by decide +kernel))
    (child 2 s429 (by decide +kernel) (by decide +kernel))
    (child 3 s423 (by decide +kernel) (by decide +kernel))
    (child 4 s422 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s543 : Sheet r p 3 ![0,0,1,4,6] (-11602/69694625) (0) (0) :=
  close
    (child 1 s443 (by decide +kernel) (by decide +kernel))
    (child 1 s443 (by decide +kernel) (by decide +kernel))
    (child 2 s430 (by decide +kernel) (by decide +kernel))
    (child 3 s424 (by decide +kernel) (by decide +kernel))
    (child 4 s423 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s544 : Sheet r p 3 ![0,0,1,5,5] (6/25025) (0) (0) :=
  close
    (child 1 s444 (by decide +kernel) (by decide +kernel))
    (child 1 s444 (by decide +kernel) (by decide +kernel))
    (child 2 s431 (by decide +kernel) (by decide +kernel))
    (child 3 s425 (by decide +kernel) (by decide +kernel))
    (child 4 s424 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s545 : Sheet r p 3 ![0,0,1,6,4] (8/125125) (0) (0) :=
  close
    (child 1 s445 (by decide +kernel) (by decide +kernel))
    (child 1 s445 (by decide +kernel) (by decide +kernel))
    (child 2 s432 (by decide +kernel) (by decide +kernel))
    (child 3 s426 (by decide +kernel) (by decide +kernel))
    (child 4 s425 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s546 : Sheet r p 3 ![0,0,1,7,3] (-34/25025) (0) (0) :=
  close
    (child 1 s446 (by decide +kernel) (by decide +kernel))
    (child 1 s446 (by decide +kernel) (by decide +kernel))
    (child 2 s433 (by decide +kernel) (by decide +kernel))
    (child 3 s427 (by decide +kernel) (by decide +kernel))
    (child 4 s426 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s547 : Sheet r p 3 ![0,0,2,2,7] (-3512/5361125) (0) (0) :=
  close
    (child 1 s447 (by decide +kernel) (by decide +kernel))
    (child 1 s447 (by decide +kernel) (by decide +kernel))
    (child 3 s429 (by decide +kernel) (by decide +kernel))
    (child 3 s429 (by decide +kernel) (by decide +kernel))
    (child 4 s428 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s548 : Sheet r p 3 ![0,0,2,3,6] (-17334/69694625) (0) (0) :=
  close
    (child 1 s448 (by decide +kernel) (by decide +kernel))
    (child 1 s448 (by decide +kernel) (by decide +kernel))
    (child 2 s434 (by decide +kernel) (by decide +kernel))
    (child 3 s430 (by decide +kernel) (by decide +kernel))
    (child 4 s429 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s549 : Sheet r p 3 ![0,0,2,4,5] (33288/69694625) (0) (0) :=
  close
    (child 1 s449 (by decide +kernel) (by decide +kernel))
    (child 1 s449 (by decide +kernel) (by decide +kernel))
    (child 2 s435 (by decide +kernel) (by decide +kernel))
    (child 3 s431 (by decide +kernel) (by decide +kernel))
    (child 4 s430 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s550 : Sheet r p 3 ![0,0,2,5,4] (16304/69694625) (0) (0) :=
  close
    (child 1 s450 (by decide +kernel) (by decide +kernel))
    (child 1 s450 (by decide +kernel) (by decide +kernel))
    (child 2 s436 (by decide +kernel) (by decide +kernel))
    (child 3 s432 (by decide +kernel) (by decide +kernel))
    (child 4 s431 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s551 : Sheet r p 3 ![0,0,2,6,3] (2/11375) (0) (0) :=
  close
    (child 1 s451 (by decide +kernel) (by decide +kernel))
    (child 1 s451 (by decide +kernel) (by decide +kernel))
    (child 2 s437 (by decide +kernel) (by decide +kernel))
    (child 3 s433 (by decide +kernel) (by decide +kernel))
    (child 4 s432 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s552 : Sheet r p 3 ![0,0,3,3,5] (41814/69694625) (0) (0) :=
  close
    (child 1 s452 (by decide +kernel) (by decide +kernel))
    (child 1 s452 (by decide +kernel) (by decide +kernel))
    (child 3 s435 (by decide +kernel) (by decide +kernel))
    (child 3 s435 (by decide +kernel) (by decide +kernel))
    (child 4 s434 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s553 : Sheet r p 3 ![0,0,3,4,4] (-12/42889) (0) (0) :=
  close
    (child 1 s453 (by decide +kernel) (by decide +kernel))
    (child 1 s453 (by decide +kernel) (by decide +kernel))
    (child 2 s438 (by decide +kernel) (by decide +kernel))
    (child 3 s436 (by decide +kernel) (by decide +kernel))
    (child 4 s435 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s554 : Sheet r p 3 ![0,0,3,5,3] (-1062/69694625) (0) (0) :=
  close
    (child 1 s454 (by decide +kernel) (by decide +kernel))
    (child 1 s454 (by decide +kernel) (by decide +kernel))
    (child 2 s439 (by decide +kernel) (by decide +kernel))
    (child 3 s437 (by decide +kernel) (by decide +kernel))
    (child 4 s436 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s555 : Sheet r p 3 ![0,0,4,4,3] (-2976/5361125) (0) (0) :=
  close
    (child 1 s455 (by decide +kernel) (by decide +kernel))
    (child 1 s455 (by decide +kernel) (by decide +kernel))
    (child 3 s439 (by decide +kernel) (by decide +kernel))
    (child 3 s439 (by decide +kernel) (by decide +kernel))
    (child 4 s438 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s556 : Sheet r p 3 ![0,1,1,1,8] (-1578/13938925) (0) (0) :=
  close
    (child 0 s490 (by decide +kernel) (by decide +kernel))
    (child 1 s456 (by decide +kernel) (by decide +kernel))
    (child 3 s441 (by decide +kernel) (by decide +kernel))
    (child 3 s441 (by decide +kernel) (by decide +kernel))
    (child 4 s440 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s557 : Sheet r p 3 ![0,1,1,2,7] (4/125125) (0) (0) :=
  close
    (child 0 s491 (by decide +kernel) (by decide +kernel))
    (child 1 s457 (by decide +kernel) (by decide +kernel))
    (child 2 s447 (by decide +kernel) (by decide +kernel))
    (child 3 s442 (by decide +kernel) (by decide +kernel))
    (child 4 s441 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s558 : Sheet r p 3 ![0,1,1,3,6] (8037/69694625) (0) (0) :=
  close
    (child 0 s492 (by decide +kernel) (by decide +kernel))
    (child 1 s458 (by decide +kernel) (by decide +kernel))
    (child 2 s448 (by decide +kernel) (by decide +kernel))
    (child 3 s443 (by decide +kernel) (by decide +kernel))
    (child 4 s442 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s559 : Sheet r p 3 ![0,1,1,4,5] (-542/6335875) (0) (0) :=
  close
    (child 0 s493 (by decide +kernel) (by decide +kernel))
    (child 1 s459 (by decide +kernel) (by decide +kernel))
    (child 2 s449 (by decide +kernel) (by decide +kernel))
    (child 3 s444 (by decide +kernel) (by decide +kernel))
    (child 4 s443 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s560 : Sheet r p 3 ![0,1,1,5,4] (-6481/69694625) (0) (0) :=
  close
    (child 0 s494 (by decide +kernel) (by decide +kernel))
    (child 1 s460 (by decide +kernel) (by decide +kernel))
    (child 2 s450 (by decide +kernel) (by decide +kernel))
    (child 3 s445 (by decide +kernel) (by decide +kernel))
    (child 4 s444 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s561 : Sheet r p 3 ![0,1,1,6,3] (54/125125) (0) (1/2502850) :=
  close
    (child 0 s495 (by decide +kernel) (by decide +kernel))
    (child 1 s461 (by decide +kernel) (by decide +kernel))
    (child 2 s451 (by decide +kernel) (by decide +kernel))
    (child 3 s446 (by decide +kernel) (by decide +kernel))
    (child 4 s445 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s562 : Sheet r p 3 ![0,1,2,2,6] (2754/6335875) (0) (0) :=
  close
    (child 0 s496 (by decide +kernel) (by decide +kernel))
    (child 1 s462 (by decide +kernel) (by decide +kernel))
    (child 3 s448 (by decide +kernel) (by decide +kernel))
    (child 3 s448 (by decide +kernel) (by decide +kernel))
    (child 4 s447 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s563 : Sheet r p 3 ![0,1,2,3,5] (-1368/5361125) (0) (0) :=
  close
    (child 0 s497 (by decide +kernel) (by decide +kernel))
    (child 1 s463 (by decide +kernel) (by decide +kernel))
    (child 2 s452 (by decide +kernel) (by decide +kernel))
    (child 3 s449 (by decide +kernel) (by decide +kernel))
    (child 4 s448 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s564 : Sheet r p 3 ![0,1,2,4,4] (786/69694625) (0) (0) :=
  close
    (child 0 s498 (by decide +kernel) (by decide +kernel))
    (child 1 s464 (by decide +kernel) (by decide +kernel))
    (child 2 s453 (by decide +kernel) (by decide +kernel))
    (child 3 s450 (by decide +kernel) (by decide +kernel))
    (child 4 s449 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s565 : Sheet r p 3 ![0,1,2,5,3] (-5596/69694625) (0) (3/10011400) :=
  close
    (child 0 s499 (by decide +kernel) (by decide +kernel))
    (child 1 s465 (by decide +kernel) (by decide +kernel))
    (child 2 s454 (by decide +kernel) (by decide +kernel))
    (child 3 s451 (by decide +kernel) (by decide +kernel))
    (child 4 s450 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s566 : Sheet r p 3 ![0,1,3,3,4] (-27/1267175) (0) (0) :=
  close
    (child 0 s500 (by decide +kernel) (by decide +kernel))
    (child 1 s466 (by decide +kernel) (by decide +kernel))
    (child 3 s453 (by decide +kernel) (by decide +kernel))
    (child 3 s453 (by decide +kernel) (by decide +kernel))
    (child 4 s452 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s567 : Sheet r p 3 ![0,1,3,4,3] (8748/69694625) (0) (0) :=
  close
    (child 0 s501 (by decide +kernel) (by decide +kernel))
    (child 1 s467 (by decide +kernel) (by decide +kernel))
    (child 2 s455 (by decide +kernel) (by decide +kernel))
    (child 3 s454 (by decide +kernel) (by decide +kernel))
    (child 4 s453 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s568 : Sheet r p 3 ![0,2,1,1,7] (394/9956375) (0) (0) :=
  close
    (child 0 s502 (by decide +kernel) (by decide +kernel))
    (child 1 s468 (by decide +kernel) (by decide +kernel))
    (child 3 s457 (by decide +kernel) (by decide +kernel))
    (child 3 s457 (by decide +kernel) (by decide +kernel))
    (child 4 s456 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s569 : Sheet r p 3 ![0,2,1,2,6] (24811/69694625) (0) (0) :=
  close
    (child 0 s503 (by decide +kernel) (by decide +kernel))
    (child 1 s469 (by decide +kernel) (by decide +kernel))
    (child 2 s462 (by decide +kernel) (by decide +kernel))
    (child 3 s458 (by decide +kernel) (by decide +kernel))
    (child 4 s457 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s570 : Sheet r p 3 ![0,2,1,3,5] (-5849/69694625) (0) (0) :=
  close
    (child 0 s504 (by decide +kernel) (by decide +kernel))
    (child 1 s470 (by decide +kernel) (by decide +kernel))
    (child 2 s463 (by decide +kernel) (by decide +kernel))
    (child 3 s459 (by decide +kernel) (by decide +kernel))
    (child 4 s458 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s571 : Sheet r p 3 ![0,2,1,4,4] (64/905125) (0) (0) :=
  close
    (child 0 s505 (by decide +kernel) (by decide +kernel))
    (child 1 s471 (by decide +kernel) (by decide +kernel))
    (child 2 s464 (by decide +kernel) (by decide +kernel))
    (child 3 s460 (by decide +kernel) (by decide +kernel))
    (child 4 s459 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s572 : Sheet r p 3 ![0,2,1,5,3] (-42293/139389250) (-3/1002141140) (9/10011400) :=
  close
    (child 0 s506 (by decide +kernel) (by decide +kernel))
    (child 1 s472 (by decide +kernel) (by decide +kernel))
    (child 2 s465 (by decide +kernel) (by decide +kernel))
    (child 3 s461 (by decide +kernel) (by decide +kernel))
    (child 4 s460 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s573 : Sheet r p 3 ![0,2,2,2,5] (-9084/69694625) (0) (0) :=
  close
    (child 0 s507 (by decide +kernel) (by decide +kernel))
    (child 1 s473 (by decide +kernel) (by decide +kernel))
    (child 3 s463 (by decide +kernel) (by decide +kernel))
    (child 3 s463 (by decide +kernel) (by decide +kernel))
    (child 4 s462 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s574 : Sheet r p 3 ![0,2,2,3,4] (-94/9956375) (0) (0) :=
  close
    (child 0 s508 (by decide +kernel) (by decide +kernel))
    (child 1 s474 (by decide +kernel) (by decide +kernel))
    (child 2 s466 (by decide +kernel) (by decide +kernel))
    (child 3 s464 (by decide +kernel) (by decide +kernel))
    (child 4 s463 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s575 : Sheet r p 3 ![0,2,2,4,3] (-5741/139389250) (-3/2505352850) (3/4004560) :=
  close
    (child 0 s509 (by decide +kernel) (by decide +kernel))
    (child 1 s475 (by decide +kernel) (by decide +kernel))
    (child 2 s467 (by decide +kernel) (by decide +kernel))
    (child 3 s465 (by decide +kernel) (by decide +kernel))
    (child 4 s464 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s576 : Sheet r p 3 ![0,2,3,3,3] (63981/139389250) (0) (0) :=
  close
    (child 0 s510 (by decide +kernel) (by decide +kernel))
    (child 1 s476 (by decide +kernel) (by decide +kernel))
    (child 3 s467 (by decide +kernel) (by decide +kernel))
    (child 3 s467 (by decide +kernel) (by decide +kernel))
    (child 4 s466 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s577 : Sheet r p 3 ![0,3,1,1,6] (3082/13938925) (0) (0) :=
  close
    (child 0 s511 (by decide +kernel) (by decide +kernel))
    (child 1 s477 (by decide +kernel) (by decide +kernel))
    (child 3 s469 (by decide +kernel) (by decide +kernel))
    (child 3 s469 (by decide +kernel) (by decide +kernel))
    (child 4 s468 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s578 : Sheet r p 3 ![0,3,1,2,5] (-11/50687) (0) (0) :=
  close
    (child 0 s512 (by decide +kernel) (by decide +kernel))
    (child 1 s478 (by decide +kernel) (by decide +kernel))
    (child 2 s473 (by decide +kernel) (by decide +kernel))
    (child 3 s470 (by decide +kernel) (by decide +kernel))
    (child 4 s469 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s579 : Sheet r p 3 ![0,3,1,3,4] (1411/27877850) (0) (0) :=
  close
    (child 0 s513 (by decide +kernel) (by decide +kernel))
    (child 1 s479 (by decide +kernel) (by decide +kernel))
    (child 2 s474 (by decide +kernel) (by decide +kernel))
    (child 3 s471 (by decide +kernel) (by decide +kernel))
    (child 4 s470 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s580 : Sheet r p 3 ![0,3,1,4,3] (-1519/79651000) (37/10021411400) (1/572080) :=
  close
    (child 0 s514 (by decide +kernel) (by decide +kernel))
    (child 1 s480 (by decide +kernel) (by decide +kernel))
    (child 2 s475 (by decide +kernel) (by decide +kernel))
    (child 3 s472 (by decide +kernel) (by decide +kernel))
    (child 4 s471 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s581 : Sheet r p 3 ![0,3,2,2,4] (19631/69694625) (0) (0) :=
  close
    (child 0 s515 (by decide +kernel) (by decide +kernel))
    (child 1 s481 (by decide +kernel) (by decide +kernel))
    (child 3 s474 (by decide +kernel) (by decide +kernel))
    (child 3 s474 (by decide +kernel) (by decide +kernel))
    (child 4 s473 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s582 : Sheet r p 3 ![0,3,2,3,3] (14673/55755700) (9/2505352850) (11/10011400) :=
  close
    (child 0 s516 (by decide +kernel) (by decide +kernel))
    (child 1 s482 (by decide +kernel) (by decide +kernel))
    (child 2 s476 (by decide +kernel) (by decide +kernel))
    (child 3 s475 (by decide +kernel) (by decide +kernel))
    (child 4 s474 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s583 : Sheet r p 3 ![0,4,1,1,5] (-22598/69694625) (0) (0) :=
  close
    (child 0 s517 (by decide +kernel) (by decide +kernel))
    (child 1 s483 (by decide +kernel) (by decide +kernel))
    (child 3 s478 (by decide +kernel) (by decide +kernel))
    (child 3 s478 (by decide +kernel) (by decide +kernel))
    (child 4 s477 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s584 : Sheet r p 3 ![0,4,1,2,4] (146/1267175) (0) (0) :=
  close
    (child 0 s518 (by decide +kernel) (by decide +kernel))
    (child 1 s484 (by decide +kernel) (by decide +kernel))
    (child 2 s481 (by decide +kernel) (by decide +kernel))
    (child 3 s479 (by decide +kernel) (by decide +kernel))
    (child 4 s478 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s585 : Sheet r p 3 ![0,4,1,3,3] (5051/25343500) (1/400856456) (7/2860400) :=
  close
    (child 0 s519 (by decide +kernel) (by decide +kernel))
    (child 1 s485 (by decide +kernel) (by decide +kernel))
    (child 2 s482 (by decide +kernel) (by decide +kernel))
    (child 3 s480 (by decide +kernel) (by decide +kernel))
    (child 4 s479 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s586 : Sheet r p 3 ![0,4,2,2,3] (-7849/69694625) (0) (3/1251425) :=
  close
    (child 0 s520 (by decide +kernel) (by decide +kernel))
    (child 1 s486 (by decide +kernel) (by decide +kernel))
    (child 3 s482 (by decide +kernel) (by decide +kernel))
    (child 3 s482 (by decide +kernel) (by decide +kernel))
    (child 4 s481 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s587 : Sheet r p 3 ![0,5,1,1,4] (-26617/69694625) (0) (0) :=
  close
    (child 0 s521 (by decide +kernel) (by decide +kernel))
    (child 1 s487 (by decide +kernel) (by decide +kernel))
    (child 3 s484 (by decide +kernel) (by decide +kernel))
    (child 3 s484 (by decide +kernel) (by decide +kernel))
    (child 4 s483 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s588 : Sheet r p 3 ![0,5,1,2,3] (-1796/13938925) (-1/250535285) (9/1787750) :=
  close
    (child 0 s522 (by decide +kernel) (by decide +kernel))
    (child 1 s488 (by decide +kernel) (by decide +kernel))
    (child 2 s486 (by decide +kernel) (by decide +kernel))
    (child 3 s485 (by decide +kernel) (by decide +kernel))
    (child 4 s484 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s589 : Sheet r p 3 ![0,6,1,1,3] (-148017/139389250) (-53/3579075500) (166/18771375) :=
  close
    (child 0 s523 (by decide +kernel) (by decide +kernel))
    (child 1 s489 (by decide +kernel) (by decide +kernel))
    (child 3 s488 (by decide +kernel) (by decide +kernel))
    (child 3 s488 (by decide +kernel) (by decide +kernel))
    (child 4 s487 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s590 : Sheet r p 3 ![1,1,1,1,7] (4156/9956375) (0) (0) :=
  close
    (child 1 s502 (by decide +kernel) (by decide +kernel))
    (child 1 s502 (by decide +kernel) (by decide +kernel))
    (child 3 s491 (by decide +kernel) (by decide +kernel))
    (child 3 s491 (by decide +kernel) (by decide +kernel))
    (child 4 s490 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s591 : Sheet r p 3 ![1,1,1,2,6] (-33694/69694625) (0) (0) :=
  close
    (child 1 s503 (by decide +kernel) (by decide +kernel))
    (child 1 s503 (by decide +kernel) (by decide +kernel))
    (child 2 s496 (by decide +kernel) (by decide +kernel))
    (child 3 s492 (by decide +kernel) (by decide +kernel))
    (child 4 s491 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s592 : Sheet r p 3 ![1,1,1,3,5] (82/375375) (0) (0) :=
  close
    (child 1 s504 (by decide +kernel) (by decide +kernel))
    (child 1 s504 (by decide +kernel) (by decide +kernel))
    (child 2 s497 (by decide +kernel) (by decide +kernel))
    (child 3 s493 (by decide +kernel) (by decide +kernel))
    (child 4 s492 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s593 : Sheet r p 3 ![1,1,1,4,4] (4397/69694625) (0) (0) :=
  close
    (child 1 s505 (by decide +kernel) (by decide +kernel))
    (child 1 s505 (by decide +kernel) (by decide +kernel))
    (child 2 s498 (by decide +kernel) (by decide +kernel))
    (child 3 s494 (by decide +kernel) (by decide +kernel))
    (child 4 s493 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s594 : Sheet r p 3 ![1,1,1,5,3] (5609/418167750) (3/1002141140) (3/2502850) :=
  close
    (child 1 s506 (by decide +kernel) (by decide +kernel))
    (child 1 s506 (by decide +kernel) (by decide +kernel))
    (child 2 s499 (by decide +kernel) (by decide +kernel))
    (child 3 s495 (by decide +kernel) (by decide +kernel))
    (child 4 s494 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s595 : Sheet r p 3 ![1,1,2,2,5] (302/5361125) (0) (0) :=
  close
    (child 1 s507 (by decide +kernel) (by decide +kernel))
    (child 1 s507 (by decide +kernel) (by decide +kernel))
    (child 3 s497 (by decide +kernel) (by decide +kernel))
    (child 3 s497 (by decide +kernel) (by decide +kernel))
    (child 4 s496 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s596 : Sheet r p 3 ![1,1,2,3,4] (62311/209083875) (0) (0) :=
  close
    (child 1 s508 (by decide +kernel) (by decide +kernel))
    (child 1 s508 (by decide +kernel) (by decide +kernel))
    (child 2 s500 (by decide +kernel) (by decide +kernel))
    (child 3 s498 (by decide +kernel) (by decide +kernel))
    (child 4 s497 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s597 : Sheet r p 3 ![1,1,2,4,3] (-323/10722250) (3/2505352850) (9/10011400) :=
  close
    (child 1 s509 (by decide +kernel) (by decide +kernel))
    (child 1 s509 (by decide +kernel) (by decide +kernel))
    (child 2 s501 (by decide +kernel) (by decide +kernel))
    (child 3 s499 (by decide +kernel) (by decide +kernel))
    (child 4 s498 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s598 : Sheet r p 3 ![1,1,3,3,3] (5553/69694625) (0) (0) :=
  close
    (child 1 s510 (by decide +kernel) (by decide +kernel))
    (child 1 s510 (by decide +kernel) (by decide +kernel))
    (child 3 s501 (by decide +kernel) (by decide +kernel))
    (child 3 s501 (by decide +kernel) (by decide +kernel))
    (child 4 s500 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s599 : Sheet r p 3 ![1,2,1,1,6] (-33694/69694625) (0) (0) :=
  close
    (child 0 s524 (by decide +kernel) (by decide +kernel))
    (child 1 s511 (by decide +kernel) (by decide +kernel))
    (child 3 s503 (by decide +kernel) (by decide +kernel))
    (child 3 s503 (by decide +kernel) (by decide +kernel))
    (child 4 s502 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s600 : Sheet r p 3 ![1,2,1,2,5] (10291/69694625) (0) (0) :=
  close
    (child 0 s525 (by decide +kernel) (by decide +kernel))
    (child 1 s512 (by decide +kernel) (by decide +kernel))
    (child 2 s507 (by decide +kernel) (by decide +kernel))
    (child 3 s504 (by decide +kernel) (by decide +kernel))
    (child 4 s503 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s601 : Sheet r p 3 ![1,2,1,3,4] (17/304122) (0) (0) :=
  close
    (child 0 s526 (by decide +kernel) (by decide +kernel))
    (child 1 s513 (by decide +kernel) (by decide +kernel))
    (child 2 s508 (by decide +kernel) (by decide +kernel))
    (child 3 s505 (by decide +kernel) (by decide +kernel))
    (child 4 s504 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s602 : Sheet r p 3 ![1,2,1,4,3] (330391/1672671000) (-17/30064234200) (5/2402736) :=
  close
    (child 0 s527 (by decide +kernel) (by decide +kernel))
    (child 1 s514 (by decide +kernel) (by decide +kernel))
    (child 2 s509 (by decide +kernel) (by decide +kernel))
    (child 3 s506 (by decide +kernel) (by decide +kernel))
    (child 4 s505 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s603 : Sheet r p 3 ![1,2,2,2,4] (-27257/209083875) (0) (0) :=
  close
    (child 0 s528 (by decide +kernel) (by decide +kernel))
    (child 1 s515 (by decide +kernel) (by decide +kernel))
    (child 3 s508 (by decide +kernel) (by decide +kernel))
    (child 3 s508 (by decide +kernel) (by decide +kernel))
    (child 4 s507 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s604 : Sheet r p 3 ![1,2,2,3,3] (18059/39825500) (9/5010705700) (27/20022800) :=
  close
    (child 0 s529 (by decide +kernel) (by decide +kernel))
    (child 1 s516 (by decide +kernel) (by decide +kernel))
    (child 2 s510 (by decide +kernel) (by decide +kernel))
    (child 3 s509 (by decide +kernel) (by decide +kernel))
    (child 4 s508 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s605 : Sheet r p 3 ![1,3,1,1,5] (3946/19007625) (0) (0) :=
  close
    (child 0 s530 (by decide +kernel) (by decide +kernel))
    (child 1 s517 (by decide +kernel) (by decide +kernel))
    (child 3 s512 (by decide +kernel) (by decide +kernel))
    (child 3 s512 (by decide +kernel) (by decide +kernel))
    (child 4 s511 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s606 : Sheet r p 3 ![1,3,1,2,4] (1769/32166750) (0) (0) :=
  close
    (child 0 s531 (by decide +kernel) (by decide +kernel))
    (child 1 s518 (by decide +kernel) (by decide +kernel))
    (child 2 s515 (by decide +kernel) (by decide +kernel))
    (child 3 s513 (by decide +kernel) (by decide +kernel))
    (child 4 s512 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s607 : Sheet r p 3 ![1,3,1,3,3] (35573/557557000) (3/2004282280) (13/4290600) :=
  close
    (child 0 s532 (by decide +kernel) (by decide +kernel))
    (child 1 s519 (by decide +kernel) (by decide +kernel))
    (child 2 s516 (by decide +kernel) (by decide +kernel))
    (child 3 s514 (by decide +kernel) (by decide +kernel))
    (child 4 s513 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s608 : Sheet r p 3 ![1,3,2,2,3] (48649/139389250) (-1/1252676425) (9/2502850) :=
  close
    (child 0 s533 (by decide +kernel) (by decide +kernel))
    (child 1 s520 (by decide +kernel) (by decide +kernel))
    (child 3 s516 (by decide +kernel) (by decide +kernel))
    (child 3 s516 (by decide +kernel) (by decide +kernel))
    (child 4 s515 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s609 : Sheet r p 3 ![1,4,1,1,4] (381/6335875) (0) (0) :=
  close
    (child 0 s534 (by decide +kernel) (by decide +kernel))
    (child 1 s521 (by decide +kernel) (by decide +kernel))
    (child 3 s518 (by decide +kernel) (by decide +kernel))
    (child 3 s518 (by decide +kernel) (by decide +kernel))
    (child 4 s517 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s610 : Sheet r p 3 ![1,4,1,2,3] (111533/836335500) (3/2004282280) (121/20022800) :=
  close
    (child 0 s535 (by decide +kernel) (by decide +kernel))
    (child 1 s522 (by decide +kernel) (by decide +kernel))
    (child 2 s520 (by decide +kernel) (by decide +kernel))
    (child 3 s519 (by decide +kernel) (by decide +kernel))
    (child 4 s518 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s611 : Sheet r p 3 ![1,5,1,1,3] (-138499/418167750) (271/25053528500) (127/12514250) :=
  close
    (child 0 s536 (by decide +kernel) (by decide +kernel))
    (child 1 s523 (by decide +kernel) (by decide +kernel))
    (child 3 s522 (by decide +kernel) (by decide +kernel))
    (child 3 s522 (by decide +kernel) (by decide +kernel))
    (child 4 s521 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s612 : Sheet r p 3 ![2,2,1,1,5] (3422/69694625) (0) (0) :=
  close
    (child 1 s530 (by decide +kernel) (by decide +kernel))
    (child 1 s530 (by decide +kernel) (by decide +kernel))
    (child 3 s525 (by decide +kernel) (by decide +kernel))
    (child 3 s525 (by decide +kernel) (by decide +kernel))
    (child 4 s524 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s613 : Sheet r p 3 ![2,2,1,2,4] (-23846/209083875) (0) (0) :=
  close
    (child 1 s531 (by decide +kernel) (by decide +kernel))
    (child 1 s531 (by decide +kernel) (by decide +kernel))
    (child 2 s528 (by decide +kernel) (by decide +kernel))
    (child 3 s526 (by decide +kernel) (by decide +kernel))
    (child 4 s525 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s614 : Sheet r p 3 ![2,2,1,3,3] (6719/25343500) (1/143163020) (13/5005700) :=
  close
    (child 1 s532 (by decide +kernel) (by decide +kernel))
    (child 1 s532 (by decide +kernel) (by decide +kernel))
    (child 2 s529 (by decide +kernel) (by decide +kernel))
    (child 3 s527 (by decide +kernel) (by decide +kernel))
    (child 4 s526 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s615 : Sheet r p 3 ![2,2,2,2,3] (7138/8363355) (18/1252676425) (9/2502850) :=
  close
    (child 1 s533 (by decide +kernel) (by decide +kernel))
    (child 1 s533 (by decide +kernel) (by decide +kernel))
    (child 3 s529 (by decide +kernel) (by decide +kernel))
    (child 3 s529 (by decide +kernel) (by decide +kernel))
    (child 4 s528 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s616 : Sheet r p 3 ![2,3,1,1,4] (62989/209083875) (0) (0) :=
  close
    (child 0 s537 (by decide +kernel) (by decide +kernel))
    (child 1 s534 (by decide +kernel) (by decide +kernel))
    (child 3 s531 (by decide +kernel) (by decide +kernel))
    (child 3 s531 (by decide +kernel) (by decide +kernel))
    (child 4 s530 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s617 : Sheet r p 3 ![2,3,1,2,3] (7499/15930200) (857/150321171000) (501/100114000) :=
  close
    (child 0 s538 (by decide +kernel) (by decide +kernel))
    (child 1 s535 (by decide +kernel) (by decide +kernel))
    (child 2 s533 (by decide +kernel) (by decide +kernel))
    (child 3 s532 (by decide +kernel) (by decide +kernel))
    (child 4 s531 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s618 : Sheet r p 3 ![2,4,1,1,3] (-57/5361125) (-109/75160585500) (233/30034200) :=
  close
    (child 0 s539 (by decide +kernel) (by decide +kernel))
    (child 1 s536 (by decide +kernel) (by decide +kernel))
    (child 3 s535 (by decide +kernel) (by decide +kernel))
    (child 3 s535 (by decide +kernel) (by decide +kernel))
    (child 4 s534 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s619 : Sheet r p 3 ![3,3,1,1,3] (-61221/278778500) (1/192719450) (271/37542750) :=
  close
    (child 1 s539 (by decide +kernel) (by decide +kernel))
    (child 1 s539 (by decide +kernel) (by decide +kernel))
    (child 3 s538 (by decide +kernel) (by decide +kernel))
    (child 3 s538 (by decide +kernel) (by decide +kernel))
    (child 4 s537 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s620 : Sheet r p 4 ![0,0,1,1,8] (38936/348473125) (0) (0) :=
  close
    (child 1 s556 (by decide +kernel) (by decide +kernel))
    (child 1 s556 (by decide +kernel) (by decide +kernel))
    (child 3 s541 (by decide +kernel) (by decide +kernel))
    (child 3 s541 (by decide +kernel) (by decide +kernel))
    (child 4 s540 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s621 : Sheet r p 4 ![0,0,1,2,7] (-36744/348473125) (0) (0) :=
  close
    (child 1 s557 (by decide +kernel) (by decide +kernel))
    (child 1 s557 (by decide +kernel) (by decide +kernel))
    (child 2 s547 (by decide +kernel) (by decide +kernel))
    (child 3 s542 (by decide +kernel) (by decide +kernel))
    (child 4 s541 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s622 : Sheet r p 4 ![0,0,1,3,6] (-496/4525625) (0) (0) :=
  close
    (child 1 s558 (by decide +kernel) (by decide +kernel))
    (child 1 s558 (by decide +kernel) (by decide +kernel))
    (child 2 s548 (by decide +kernel) (by decide +kernel))
    (child 3 s543 (by decide +kernel) (by decide +kernel))
    (child 4 s542 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s623 : Sheet r p 4 ![0,0,1,4,5] (26472/348473125) (0) (0) :=
  close
    (child 1 s559 (by decide +kernel) (by decide +kernel))
    (child 1 s559 (by decide +kernel) (by decide +kernel))
    (child 2 s549 (by decide +kernel) (by decide +kernel))
    (child 3 s544 (by decide +kernel) (by decide +kernel))
    (child 4 s543 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s624 : Sheet r p 4 ![0,0,1,5,4] (4/56875) (0) (0) :=
  close
    (child 1 s560 (by decide +kernel) (by decide +kernel))
    (child 1 s560 (by decide +kernel) (by decide +kernel))
    (child 2 s550 (by decide +kernel) (by decide +kernel))
    (child 3 s545 (by decide +kernel) (by decide +kernel))
    (child 4 s544 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s625 : Sheet r p 4 ![0,0,1,6,3] (-32/625625) (0) (1/6257125) :=
  close
    (child 1 s561 (by decide +kernel) (by decide +kernel))
    (child 1 s561 (by decide +kernel) (by decide +kernel))
    (child 2 s551 (by decide +kernel) (by decide +kernel))
    (child 3 s546 (by decide +kernel) (by decide +kernel))
    (child 4 s545 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s626 : Sheet r p 4 ![0,0,2,2,6] (-19736/348473125) (0) (0) :=
  close
    (child 1 s562 (by decide +kernel) (by decide +kernel))
    (child 1 s562 (by decide +kernel) (by decide +kernel))
    (child 3 s548 (by decide +kernel) (by decide +kernel))
    (child 3 s548 (by decide +kernel) (by decide +kernel))
    (child 4 s547 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s627 : Sheet r p 4 ![0,0,2,3,5] (888/13938925) (0) (0) :=
  close
    (child 1 s563 (by decide +kernel) (by decide +kernel))
    (child 1 s563 (by decide +kernel) (by decide +kernel))
    (child 2 s552 (by decide +kernel) (by decide +kernel))
    (child 3 s549 (by decide +kernel) (by decide +kernel))
    (child 4 s548 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s628 : Sheet r p 4 ![0,0,2,4,4] (31664/348473125) (0) (0) :=
  close
    (child 1 s564 (by decide +kernel) (by decide +kernel))
    (child 1 s564 (by decide +kernel) (by decide +kernel))
    (child 2 s553 (by decide +kernel) (by decide +kernel))
    (child 3 s550 (by decide +kernel) (by decide +kernel))
    (child 4 s549 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s629 : Sheet r p 4 ![0,0,2,5,3] (16304/348473125) (0) (3/25028500) :=
  close
    (child 1 s565 (by decide +kernel) (by decide +kernel))
    (child 1 s565 (by decide +kernel) (by decide +kernel))
    (child 2 s554 (by decide +kernel) (by decide +kernel))
    (child 3 s551 (by decide +kernel) (by decide +kernel))
    (child 4 s550 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s630 : Sheet r p 4 ![0,0,3,3,4] (-12/26805625) (0) (0) :=
  close
    (child 1 s566 (by decide +kernel) (by decide +kernel))
    (child 1 s566 (by decide +kernel) (by decide +kernel))
    (child 3 s553 (by decide +kernel) (by decide +kernel))
    (child 3 s553 (by decide +kernel) (by decide +kernel))
    (child 4 s552 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s631 : Sheet r p 4 ![0,0,3,4,3] (-41754/348473125) (0) (0) :=
  close
    (child 1 s567 (by decide +kernel) (by decide +kernel))
    (child 1 s567 (by decide +kernel) (by decide +kernel))
    (child 2 s555 (by decide +kernel) (by decide +kernel))
    (child 3 s554 (by decide +kernel) (by decide +kernel))
    (child 4 s553 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s632 : Sheet r p 4 ![0,1,1,1,7] (28416/348473125) (0) (0) :=
  close
    (child 0 s590 (by decide +kernel) (by decide +kernel))
    (child 1 s568 (by decide +kernel) (by decide +kernel))
    (child 3 s557 (by decide +kernel) (by decide +kernel))
    (child 3 s557 (by decide +kernel) (by decide +kernel))
    (child 4 s556 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s633 : Sheet r p 4 ![0,1,1,2,6] (31676/348473125) (0) (0) :=
  close
    (child 0 s591 (by decide +kernel) (by decide +kernel))
    (child 1 s569 (by decide +kernel) (by decide +kernel))
    (child 2 s562 (by decide +kernel) (by decide +kernel))
    (child 3 s558 (by decide +kernel) (by decide +kernel))
    (child 4 s557 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s634 : Sheet r p 4 ![0,1,1,3,5] (-152/8363355) (0) (0) :=
  close
    (child 0 s592 (by decide +kernel) (by decide +kernel))
    (child 1 s570 (by decide +kernel) (by decide +kernel))
    (child 2 s563 (by decide +kernel) (by decide +kernel))
    (child 3 s559 (by decide +kernel) (by decide +kernel))
    (child 4 s558 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s635 : Sheet r p 4 ![0,1,1,4,4] (-212/31679375) (0) (0) :=
  close
    (child 0 s593 (by decide +kernel) (by decide +kernel))
    (child 1 s571 (by decide +kernel) (by decide +kernel))
    (child 2 s564 (by decide +kernel) (by decide +kernel))
    (child 3 s560 (by decide +kernel) (by decide +kernel))
    (child 4 s559 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s636 : Sheet r p 4 ![0,1,1,5,3] (-6632/1045419375) (0) (1/1787750) :=
  close
    (child 0 s594 (by decide +kernel) (by decide +kernel))
    (child 1 s572 (by decide +kernel) (by decide +kernel))
    (child 2 s565 (by decide +kernel) (by decide +kernel))
    (child 3 s561 (by decide +kernel) (by decide +kernel))
    (child 4 s560 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s637 : Sheet r p 4 ![0,1,2,2,5] (-10432/348473125) (0) (0) :=
  close
    (child 0 s595 (by decide +kernel) (by decide +kernel))
    (child 1 s573 (by decide +kernel) (by decide +kernel))
    (child 3 s563 (by decide +kernel) (by decide +kernel))
    (child 3 s563 (by decide +kernel) (by decide +kernel))
    (child 4 s562 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s638 : Sheet r p 4 ![0,1,2,3,4] (376/80416875) (0) (0) :=
  close
    (child 0 s596 (by decide +kernel) (by decide +kernel))
    (child 1 s574 (by decide +kernel) (by decide +kernel))
    (child 2 s566 (by decide +kernel) (by decide +kernel))
    (child 3 s564 (by decide +kernel) (by decide +kernel))
    (child 4 s563 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s639 : Sheet r p 4 ![0,1,2,4,3] (-1032/348473125) (0) (39/100114000) :=
  close
    (child 0 s597 (by decide +kernel) (by decide +kernel))
    (child 1 s575 (by decide +kernel) (by decide +kernel))
    (child 2 s567 (by decide +kernel) (by decide +kernel))
    (child 3 s565 (by decide +kernel) (by decide +kernel))
    (child 4 s564 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s640 : Sheet r p 4 ![0,1,3,3,3] (107109/696946250) (0) (0) :=
  close
    (child 0 s598 (by decide +kernel) (by decide +kernel))
    (child 1 s576 (by decide +kernel) (by decide +kernel))
    (child 3 s567 (by decide +kernel) (by decide +kernel))
    (child 3 s567 (by decide +kernel) (by decide +kernel))
    (child 4 s566 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s641 : Sheet r p 4 ![0,2,1,1,6] (34096/348473125) (0) (0) :=
  close
    (child 0 s599 (by decide +kernel) (by decide +kernel))
    (child 1 s577 (by decide +kernel) (by decide +kernel))
    (child 3 s569 (by decide +kernel) (by decide +kernel))
    (child 3 s569 (by decide +kernel) (by decide +kernel))
    (child 4 s568 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s642 : Sheet r p 4 ![0,2,1,2,5] (388/26805625) (0) (0) :=
  close
    (child 0 s600 (by decide +kernel) (by decide +kernel))
    (child 1 s578 (by decide +kernel) (by decide +kernel))
    (child 2 s573 (by decide +kernel) (by decide +kernel))
    (child 3 s570 (by decide +kernel) (by decide +kernel))
    (child 4 s569 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s643 : Sheet r p 4 ![0,2,1,3,4] (17533/1045419375) (0) (0) :=
  close
    (child 0 s601 (by decide +kernel) (by decide +kernel))
    (child 1 s579 (by decide +kernel) (by decide +kernel))
    (child 2 s574 (by decide +kernel) (by decide +kernel))
    (child 3 s571 (by decide +kernel) (by decide +kernel))
    (child 4 s570 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s644 : Sheet r p 4 ![0,2,1,4,3] (-39911/2090838750) (-4/18790146375) (47/42906000) :=
  close
    (child 0 s602 (by decide +kernel) (by decide +kernel))
    (child 1 s580 (by decide +kernel) (by decide +kernel))
    (child 2 s575 (by decide +kernel) (by decide +kernel))
    (child 3 s572 (by decide +kernel) (by decide +kernel))
    (child 4 s571 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s645 : Sheet r p 4 ![0,2,2,2,4] (436/1045419375) (0) (0) :=
  close
    (child 0 s603 (by decide +kernel) (by decide +kernel))
    (child 1 s581 (by decide +kernel) (by decide +kernel))
    (child 3 s574 (by decide +kernel) (by decide +kernel))
    (child 3 s574 (by decide +kernel) (by decide +kernel))
    (child 4 s573 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s646 : Sheet r p 4 ![0,2,2,3,3] (156813/696946250) (3/3579075500) (4/6257125) :=
  close
    (child 0 s604 (by decide +kernel) (by decide +kernel))
    (child 1 s582 (by decide +kernel) (by decide +kernel))
    (child 2 s576 (by decide +kernel) (by decide +kernel))
    (child 3 s575 (by decide +kernel) (by decide +kernel))
    (child 4 s574 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s647 : Sheet r p 4 ![0,3,1,1,5] (-9844/149345625) (0) (0) :=
  close
    (child 0 s605 (by decide +kernel) (by decide +kernel))
    (child 1 s583 (by decide +kernel) (by decide +kernel))
    (child 3 s578 (by decide +kernel) (by decide +kernel))
    (child 3 s578 (by decide +kernel) (by decide +kernel))
    (child 4 s577 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s648 : Sheet r p 4 ![0,3,1,2,4] (8527/149345625) (0) (0) :=
  close
    (child 0 s606 (by decide +kernel) (by decide +kernel))
    (child 1 s584 (by decide +kernel) (by decide +kernel))
    (child 2 s581 (by decide +kernel) (by decide +kernel))
    (child 3 s579 (by decide +kernel) (by decide +kernel))
    (child 4 s578 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s649 : Sheet r p 4 ![0,3,1,3,3] (5981/53611250) (113/50107057000) (1/600684) :=
  close
    (child 0 s607 (by decide +kernel) (by decide +kernel))
    (child 1 s585 (by decide +kernel) (by decide +kernel))
    (child 2 s582 (by decide +kernel) (by decide +kernel))
    (child 3 s580 (by decide +kernel) (by decide +kernel))
    (child 4 s579 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s650 : Sheet r p 4 ![0,3,2,2,3] (72789/348473125) (8/6263382125) (41/25028500) :=
  close
    (child 0 s608 (by decide +kernel) (by decide +kernel))
    (child 1 s586 (by decide +kernel) (by decide +kernel))
    (child 3 s582 (by decide +kernel) (by decide +kernel))
    (child 3 s582 (by decide +kernel) (by decide +kernel))
    (child 4 s581 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s651 : Sheet r p 4 ![0,4,1,1,4] (-4/48125) (0) (0) :=
  close
    (child 0 s609 (by decide +kernel) (by decide +kernel))
    (child 1 s587 (by decide +kernel) (by decide +kernel))
    (child 3 s584 (by decide +kernel) (by decide +kernel))
    (child 3 s584 (by decide +kernel) (by decide +kernel))
    (child 4 s583 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s652 : Sheet r p 4 ![0,4,1,2,3] (43157/1045419375) (0) (797/250285000) :=
  close
    (child 0 s610 (by decide +kernel) (by decide +kernel))
    (child 1 s588 (by decide +kernel) (by decide +kernel))
    (child 2 s586 (by decide +kernel) (by decide +kernel))
    (child 3 s585 (by decide +kernel) (by decide +kernel))
    (child 4 s584 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s653 : Sheet r p 4 ![0,5,1,1,3] (-425006/1045419375) (-3/1252676425) (1091/187713750) :=
  close
    (child 0 s611 (by decide +kernel) (by decide +kernel))
    (child 1 s589 (by decide +kernel) (by decide +kernel))
    (child 3 s588 (by decide +kernel) (by decide +kernel))
    (child 3 s588 (by decide +kernel) (by decide +kernel))
    (child 4 s587 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s654 : Sheet r p 4 ![1,1,1,1,6] (-105684/348473125) (0) (0) :=
  close
    (child 1 s599 (by decide +kernel) (by decide +kernel))
    (child 1 s599 (by decide +kernel) (by decide +kernel))
    (child 3 s591 (by decide +kernel) (by decide +kernel))
    (child 3 s591 (by decide +kernel) (by decide +kernel))
    (child 4 s590 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s655 : Sheet r p 4 ![1,1,1,2,5] (2588/149345625) (0) (0) :=
  close
    (child 1 s600 (by decide +kernel) (by decide +kernel))
    (child 1 s600 (by decide +kernel) (by decide +kernel))
    (child 2 s595 (by decide +kernel) (by decide +kernel))
    (child 3 s592 (by decide +kernel) (by decide +kernel))
    (child 4 s591 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s656 : Sheet r p 4 ![1,1,1,3,4] (13141/95038125) (0) (0) :=
  close
    (child 1 s601 (by decide +kernel) (by decide +kernel))
    (child 1 s601 (by decide +kernel) (by decide +kernel))
    (child 2 s596 (by decide +kernel) (by decide +kernel))
    (child 3 s593 (by decide +kernel) (by decide +kernel))
    (child 4 s592 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s657 : Sheet r p 4 ![1,1,1,4,3] (369179/4181677500) (23/37580292750) (47/37542750) :=
  close
    (child 1 s602 (by decide +kernel) (by decide +kernel))
    (child 1 s602 (by decide +kernel) (by decide +kernel))
    (child 2 s597 (by decide +kernel) (by decide +kernel))
    (child 3 s594 (by decide +kernel) (by decide +kernel))
    (child 4 s593 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s658 : Sheet r p 4 ![1,1,2,2,4] (11698/149345625) (0) (0) :=
  close
    (child 1 s603 (by decide +kernel) (by decide +kernel))
    (child 1 s603 (by decide +kernel) (by decide +kernel))
    (child 3 s596 (by decide +kernel) (by decide +kernel))
    (child 3 s596 (by decide +kernel) (by decide +kernel))
    (child 4 s595 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s659 : Sheet r p 4 ![1,1,2,3,3] (262291/1045419375) (6/6263382125) (9/12514250) :=
  close
    (child 1 s604 (by decide +kernel) (by decide +kernel))
    (child 1 s604 (by decide +kernel) (by decide +kernel))
    (child 2 s598 (by decide +kernel) (by decide +kernel))
    (child 3 s597 (by decide +kernel) (by decide +kernel))
    (child 4 s596 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s660 : Sheet r p 4 ![1,2,1,1,5] (2048/149345625) (0) (0) :=
  close
    (child 0 s612 (by decide +kernel) (by decide +kernel))
    (child 1 s605 (by decide +kernel) (by decide +kernel))
    (child 3 s600 (by decide +kernel) (by decide +kernel))
    (child 3 s600 (by decide +kernel) (by decide +kernel))
    (child 4 s599 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s661 : Sheet r p 4 ![1,2,1,2,4] (2956/1045419375) (0) (0) :=
  close
    (child 0 s613 (by decide +kernel) (by decide +kernel))
    (child 1 s606 (by decide +kernel) (by decide +kernel))
    (child 2 s603 (by decide +kernel) (by decide +kernel))
    (child 3 s601 (by decide +kernel) (by decide +kernel))
    (child 4 s600 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s662 : Sheet r p 4 ![1,2,1,3,3] (41251/199127500) (73/37580292750) (34/18771375) :=
  close
    (child 0 s614 (by decide +kernel) (by decide +kernel))
    (child 1 s607 (by decide +kernel) (by decide +kernel))
    (child 2 s604 (by decide +kernel) (by decide +kernel))
    (child 3 s602 (by decide +kernel) (by decide +kernel))
    (child 4 s601 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s663 : Sheet r p 4 ![1,2,2,2,3] (413786/1045419375) (43/12526764250) (99/50057000) :=
  close
    (child 0 s615 (by decide +kernel) (by decide +kernel))
    (child 1 s608 (by decide +kernel) (by decide +kernel))
    (child 3 s604 (by decide +kernel) (by decide +kernel))
    (child 3 s604 (by decide +kernel) (by decide +kernel))
    (child 4 s603 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s664 : Sheet r p 4 ![1,3,1,1,4] (28393/209083875) (0) (0) :=
  close
    (child 0 s616 (by decide +kernel) (by decide +kernel))
    (child 1 s609 (by decide +kernel) (by decide +kernel))
    (child 3 s606 (by decide +kernel) (by decide +kernel))
    (child 3 s606 (by decide +kernel) (by decide +kernel))
    (child 4 s605 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s665 : Sheet r p 4 ![1,3,1,2,3] (13583/63358750) (1187/751605855000) (1327/375427500) :=
  close
    (child 0 s617 (by decide +kernel) (by decide +kernel))
    (child 1 s610 (by decide +kernel) (by decide +kernel))
    (child 2 s608 (by decide +kernel) (by decide +kernel))
    (child 3 s607 (by decide +kernel) (by decide +kernel))
    (child 4 s606 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s666 : Sheet r p 4 ![1,4,1,1,3] (-241/80416875) (929/375802927500) (563/93856875) :=
  close
    (child 0 s618 (by decide +kernel) (by decide +kernel))
    (child 1 s611 (by decide +kernel) (by decide +kernel))
    (child 3 s610 (by decide +kernel) (by decide +kernel))
    (child 3 s610 (by decide +kernel) (by decide +kernel))
    (child 4 s609 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s667 : Sheet r p 4 ![2,2,1,1,4] (88552/1045419375) (0) (0) :=
  close
    (child 1 s616 (by decide +kernel) (by decide +kernel))
    (child 1 s616 (by decide +kernel) (by decide +kernel))
    (child 3 s613 (by decide +kernel) (by decide +kernel))
    (child 3 s613 (by decide +kernel) (by decide +kernel))
    (child 4 s612 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s668 : Sheet r p 4 ![2,2,1,2,3] (73979/190076250) (1231/187901463750) (811/250285000) :=
  close
    (child 1 s617 (by decide +kernel) (by decide +kernel))
    (child 1 s617 (by decide +kernel) (by decide +kernel))
    (child 2 s615 (by decide +kernel) (by decide +kernel))
    (child 3 s614 (by decide +kernel) (by decide +kernel))
    (child 4 s613 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s669 : Sheet r p 4 ![2,3,1,1,3] (211699/1045419375) (569/187901463750) (67/13408125) :=
  close
    (child 0 s619 (by decide +kernel) (by decide +kernel))
    (child 1 s618 (by decide +kernel) (by decide +kernel))
    (child 3 s617 (by decide +kernel) (by decide +kernel))
    (child 3 s617 (by decide +kernel) (by decide +kernel))
    (child 4 s616 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s670 : Sheet r p 5 ![0,0,1,1,7] (8/625625) (0) (0) :=
  close
    (child 1 s632 (by decide +kernel) (by decide +kernel))
    (child 1 s632 (by decide +kernel) (by decide +kernel))
    (child 3 s621 (by decide +kernel) (by decide +kernel))
    (child 3 s621 (by decide +kernel) (by decide +kernel))
    (child 4 s620 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s671 : Sheet r p 5 ![0,0,1,2,6] (-6264/348473125) (0) (0) :=
  close
    (child 1 s633 (by decide +kernel) (by decide +kernel))
    (child 1 s633 (by decide +kernel) (by decide +kernel))
    (child 2 s626 (by decide +kernel) (by decide +kernel))
    (child 3 s622 (by decide +kernel) (by decide +kernel))
    (child 4 s621 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s672 : Sheet r p 5 ![0,0,1,3,5] (-1312/1045419375) (0) (0) :=
  close
    (child 1 s634 (by decide +kernel) (by decide +kernel))
    (child 1 s634 (by decide +kernel) (by decide +kernel))
    (child 2 s627 (by decide +kernel) (by decide +kernel))
    (child 3 s623 (by decide +kernel) (by decide +kernel))
    (child 4 s622 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s673 : Sheet r p 5 ![0,0,1,4,4] (4/89375) (0) (0) :=
  close
    (child 1 s635 (by decide +kernel) (by decide +kernel))
    (child 1 s635 (by decide +kernel) (by decide +kernel))
    (child 2 s628 (by decide +kernel) (by decide +kernel))
    (child 3 s624 (by decide +kernel) (by decide +kernel))
    (child 4 s623 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s674 : Sheet r p 5 ![0,0,1,5,3] (4/375375) (0) (1/3575500) :=
  close
    (child 1 s636 (by decide +kernel) (by decide +kernel))
    (child 1 s636 (by decide +kernel) (by decide +kernel))
    (child 2 s629 (by decide +kernel) (by decide +kernel))
    (child 3 s625 (by decide +kernel) (by decide +kernel))
    (child 4 s624 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s675 : Sheet r p 5 ![0,0,2,2,5] (152/69694625) (0) (0) :=
  close
    (child 1 s637 (by decide +kernel) (by decide +kernel))
    (child 1 s637 (by decide +kernel) (by decide +kernel))
    (child 3 s627 (by decide +kernel) (by decide +kernel))
    (child 3 s627 (by decide +kernel) (by decide +kernel))
    (child 4 s626 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s676 : Sheet r p 5 ![0,0,2,3,4] (6836/209083875) (0) (0) :=
  close
    (child 1 s638 (by decide +kernel) (by decide +kernel))
    (child 1 s638 (by decide +kernel) (by decide +kernel))
    (child 2 s630 (by decide +kernel) (by decide +kernel))
    (child 3 s628 (by decide +kernel) (by decide +kernel))
    (child 4 s627 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s677 : Sheet r p 5 ![0,0,2,4,3] (166/69694625) (0) (9/50057000) :=
  close
    (child 1 s639 (by decide +kernel) (by decide +kernel))
    (child 1 s639 (by decide +kernel) (by decide +kernel))
    (child 2 s631 (by decide +kernel) (by decide +kernel))
    (child 3 s629 (by decide +kernel) (by decide +kernel))
    (child 4 s628 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s678 : Sheet r p 5 ![0,0,3,3,3] (4689/348473125) (0) (0) :=
  close
    (child 1 s640 (by decide +kernel) (by decide +kernel))
    (child 1 s640 (by decide +kernel) (by decide +kernel))
    (child 3 s631 (by decide +kernel) (by decide +kernel))
    (child 3 s631 (by decide +kernel) (by decide +kernel))
    (child 4 s630 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s679 : Sheet r p 5 ![0,1,1,1,6] (4036/348473125) (0) (0) :=
  close
    (child 0 s654 (by decide +kernel) (by decide +kernel))
    (child 1 s641 (by decide +kernel) (by decide +kernel))
    (child 3 s633 (by decide +kernel) (by decide +kernel))
    (child 3 s633 (by decide +kernel) (by decide +kernel))
    (child 4 s632 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s680 : Sheet r p 5 ![0,1,1,2,5] (4/268125) (0) (0) :=
  close
    (child 0 s655 (by decide +kernel) (by decide +kernel))
    (child 1 s642 (by decide +kernel) (by decide +kernel))
    (child 2 s637 (by decide +kernel) (by decide +kernel))
    (child 3 s634 (by decide +kernel) (by decide +kernel))
    (child 4 s633 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s681 : Sheet r p 5 ![0,1,1,3,4] (4272/158396875) (0) (0) :=
  close
    (child 0 s656 (by decide +kernel) (by decide +kernel))
    (child 1 s643 (by decide +kernel) (by decide +kernel))
    (child 2 s638 (by decide +kernel) (by decide +kernel))
    (child 3 s635 (by decide +kernel) (by decide +kernel))
    (child 4 s634 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s682 : Sheet r p 5 ![0,1,1,4,3] (222461/20908387500) (1/12526764250) (33/50057000) :=
  close
    (child 0 s657 (by decide +kernel) (by decide +kernel))
    (child 1 s644 (by decide +kernel) (by decide +kernel))
    (child 2 s639 (by decide +kernel) (by decide +kernel))
    (child 3 s636 (by decide +kernel) (by decide +kernel))
    (child 4 s635 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s683 : Sheet r p 5 ![0,1,2,2,4] (8686/746728125) (0) (0) :=
  close
    (child 0 s658 (by decide +kernel) (by decide +kernel))
    (child 1 s645 (by decide +kernel) (by decide +kernel))
    (child 3 s638 (by decide +kernel) (by decide +kernel))
    (child 3 s638 (by decide +kernel) (by decide +kernel))
    (child 4 s637 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s684 : Sheet r p 5 ![0,1,2,3,3] (659966/5227096875) (9/25053528500) (1/2860400) :=
  close
    (child 0 s659 (by decide +kernel) (by decide +kernel))
    (child 1 s646 (by decide +kernel) (by decide +kernel))
    (child 2 s640 (by decide +kernel) (by decide +kernel))
    (child 3 s639 (by decide +kernel) (by decide +kernel))
    (child 4 s638 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s685 : Sheet r p 5 ![0,2,1,1,5] (4/268125) (0) (0) :=
  close
    (child 0 s660 (by decide +kernel) (by decide +kernel))
    (child 1 s647 (by decide +kernel) (by decide +kernel))
    (child 3 s642 (by decide +kernel) (by decide +kernel))
    (child 3 s642 (by decide +kernel) (by decide +kernel))
    (child 4 s641 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s686 : Sheet r p 5 ![0,2,1,2,4] (13678/746728125) (0) (0) :=
  close
    (child 0 s661 (by decide +kernel) (by decide +kernel))
    (child 1 s648 (by decide +kernel) (by decide +kernel))
    (child 2 s645 (by decide +kernel) (by decide +kernel))
    (child 3 s643 (by decide +kernel) (by decide +kernel))
    (child 4 s642 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s687 : Sheet r p 5 ![0,2,1,3,3] (754659/6969462500) (29/30064234200) (313/300342000) :=
  close
    (child 0 s662 (by decide +kernel) (by decide +kernel))
    (child 1 s649 (by decide +kernel) (by decide +kernel))
    (child 2 s646 (by decide +kernel) (by decide +kernel))
    (child 3 s644 (by decide +kernel) (by decide +kernel))
    (child 4 s643 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s688 : Sheet r p 5 ![0,2,2,2,3] (367676/1742365625) (8/6263382125) (7/7151000) :=
  close
    (child 0 s663 (by decide +kernel) (by decide +kernel))
    (child 1 s650 (by decide +kernel) (by decide +kernel))
    (child 3 s646 (by decide +kernel) (by decide +kernel))
    (child 3 s646 (by decide +kernel) (by decide +kernel))
    (child 4 s645 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s689 : Sheet r p 5 ![0,3,1,1,4] (35181/1742365625) (0) (0) :=
  close
    (child 0 s664 (by decide +kernel) (by decide +kernel))
    (child 1 s651 (by decide +kernel) (by decide +kernel))
    (child 3 s648 (by decide +kernel) (by decide +kernel))
    (child 3 s648 (by decide +kernel) (by decide +kernel))
    (child 4 s647 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s690 : Sheet r p 5 ![0,3,1,2,3] (31522/248909375) (1921/1879014637500) (43/21453000) :=
  close
    (child 0 s665 (by decide +kernel) (by decide +kernel))
    (child 1 s652 (by decide +kernel) (by decide +kernel))
    (child 2 s650 (by decide +kernel) (by decide +kernel))
    (child 3 s649 (by decide +kernel) (by decide +kernel))
    (child 4 s648 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s691 : Sheet r p 5 ![0,4,1,1,3] (-428717/5227096875) (29/1879014637500) (13/3575500) :=
  close
    (child 0 s666 (by decide +kernel) (by decide +kernel))
    (child 1 s653 (by decide +kernel) (by decide +kernel))
    (child 3 s652 (by decide +kernel) (by decide +kernel))
    (child 3 s652 (by decide +kernel) (by decide +kernel))
    (child 4 s651 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s692 : Sheet r p 5 ![1,1,1,1,5] (-19396/402084375) (0) (0) :=
  close
    (child 1 s660 (by decide +kernel) (by decide +kernel))
    (child 1 s660 (by decide +kernel) (by decide +kernel))
    (child 3 s655 (by decide +kernel) (by decide +kernel))
    (child 3 s655 (by decide +kernel) (by decide +kernel))
    (child 4 s654 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s693 : Sheet r p 5 ![1,1,1,2,4] (50093/1045419375) (0) (0) :=
  close
    (child 1 s661 (by decide +kernel) (by decide +kernel))
    (child 1 s661 (by decide +kernel) (by decide +kernel))
    (child 2 s658 (by decide +kernel) (by decide +kernel))
    (child 3 s656 (by decide +kernel) (by decide +kernel))
    (child 4 s655 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s694 : Sheet r p 5 ![1,1,1,3,3] (40979/229762500) (41/37580292750) (1/893875) :=
  close
    (child 1 s662 (by decide +kernel) (by decide +kernel))
    (child 1 s662 (by decide +kernel) (by decide +kernel))
    (child 2 s659 (by decide +kernel) (by decide +kernel))
    (child 3 s657 (by decide +kernel) (by decide +kernel))
    (child 4 s656 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s695 : Sheet r p 5 ![1,1,2,2,3] (286808/1045419375) (1/569398375) (27/25028500) :=
  close
    (child 1 s663 (by decide +kernel) (by decide +kernel))
    (child 1 s663 (by decide +kernel) (by decide +kernel))
    (child 3 s659 (by decide +kernel) (by decide +kernel))
    (child 3 s659 (by decide +kernel) (by decide +kernel))
    (child 4 s658 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s696 : Sheet r p 5 ![1,2,1,1,4] (50153/1045419375) (0) (0) :=
  close
    (child 0 s667 (by decide +kernel) (by decide +kernel))
    (child 1 s664 (by decide +kernel) (by decide +kernel))
    (child 3 s661 (by decide +kernel) (by decide +kernel))
    (child 3 s661 (by decide +kernel) (by decide +kernel))
    (child 4 s660 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s697 : Sheet r p 5 ![1,2,1,2,3] (144493/597382500) (10151/3758029275000) (661/312856250) :=
  close
    (child 0 s668 (by decide +kernel) (by decide +kernel))
    (child 1 s665 (by decide +kernel) (by decide +kernel))
    (child 2 s663 (by decide +kernel) (by decide +kernel))
    (child 3 s662 (by decide +kernel) (by decide +kernel))
    (child 4 s661 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s698 : Sheet r p 5 ![1,3,1,1,3] (22822/149345625) (1627/939507318750) (3391/938568750) :=
  close
    (child 0 s669 (by decide +kernel) (by decide +kernel))
    (child 1 s666 (by decide +kernel) (by decide +kernel))
    (child 3 s665 (by decide +kernel) (by decide +kernel))
    (child 3 s665 (by decide +kernel) (by decide +kernel))
    (child 4 s664 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s699 : Sheet r p 5 ![2,2,1,1,3] (1325719/5227096875) (24/6263382125) (1237/375427500) :=
  close
    (child 1 s669 (by decide +kernel) (by decide +kernel))
    (child 1 s669 (by decide +kernel) (by decide +kernel))
    (child 3 s668 (by decide +kernel) (by decide +kernel))
    (child 3 s668 (by decide +kernel) (by decide +kernel))
    (child 4 s667 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s700 : Sheet r p 6 ![0,0,1,1,6] (0) (0) (0) :=
  close
    (child 1 s679 (by decide +kernel) (by decide +kernel))
    (child 1 s679 (by decide +kernel) (by decide +kernel))
    (child 3 s671 (by decide +kernel) (by decide +kernel))
    (child 3 s671 (by decide +kernel) (by decide +kernel))
    (child 4 s670 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s701 : Sheet r p 6 ![0,0,1,2,5] (8/3128125) (0) (0) :=
  close
    (child 1 s680 (by decide +kernel) (by decide +kernel))
    (child 1 s680 (by decide +kernel) (by decide +kernel))
    (child 2 s675 (by decide +kernel) (by decide +kernel))
    (child 3 s672 (by decide +kernel) (by decide +kernel))
    (child 4 s671 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s702 : Sheet r p 6 ![0,0,1,3,4] (32392/1244546875) (0) (0) :=
  close
    (child 1 s681 (by decide +kernel) (by decide +kernel))
    (child 1 s681 (by decide +kernel) (by decide +kernel))
    (child 2 s676 (by decide +kernel) (by decide +kernel))
    (child 3 s673 (by decide +kernel) (by decide +kernel))
    (child 4 s672 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s703 : Sheet r p 6 ![0,0,1,4,3] (275547/17423656250) (1/31316910625) (89/250285000) :=
  close
    (child 1 s682 (by decide +kernel) (by decide +kernel))
    (child 1 s682 (by decide +kernel) (by decide +kernel))
    (child 2 s677 (by decide +kernel) (by decide +kernel))
    (child 3 s674 (by decide +kernel) (by decide +kernel))
    (child 4 s673 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s704 : Sheet r p 6 ![0,0,2,2,4] (14388/791984375) (0) (0) :=
  close
    (child 1 s683 (by decide +kernel) (by decide +kernel))
    (child 1 s683 (by decide +kernel) (by decide +kernel))
    (child 3 s676 (by decide +kernel) (by decide +kernel))
    (child 3 s676 (by decide +kernel) (by decide +kernel))
    (child 4 s675 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s705 : Sheet r p 6 ![0,0,2,3,3] (524539/8711828125) (9/62633821250) (11/62571250) :=
  close
    (child 1 s684 (by decide +kernel) (by decide +kernel))
    (child 1 s684 (by decide +kernel) (by decide +kernel))
    (child 2 s678 (by decide +kernel) (by decide +kernel))
    (child 3 s677 (by decide +kernel) (by decide +kernel))
    (child 4 s676 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s706 : Sheet r p 6 ![0,1,1,1,5] (76/46921875) (0) (0) :=
  close
    (child 0 s692 (by decide +kernel) (by decide +kernel))
    (child 1 s685 (by decide +kernel) (by decide +kernel))
    (child 3 s680 (by decide +kernel) (by decide +kernel))
    (child 3 s680 (by decide +kernel) (by decide +kernel))
    (child 4 s679 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s707 : Sheet r p 6 ![0,1,1,2,4] (625969/26135484375) (0) (0) :=
  close
    (child 0 s693 (by decide +kernel) (by decide +kernel))
    (child 1 s686 (by decide +kernel) (by decide +kernel))
    (child 2 s683 (by decide +kernel) (by decide +kernel))
    (child 3 s681 (by decide +kernel) (by decide +kernel))
    (child 4 s680 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s708 : Sheet r p 6 ![0,1,1,3,3] (627953/6969462500) (1/2004282280) (17/26816250) :=
  close
    (child 0 s694 (by decide +kernel) (by decide +kernel))
    (child 1 s687 (by decide +kernel) (by decide +kernel))
    (child 2 s684 (by decide +kernel) (by decide +kernel))
    (child 3 s682 (by decide +kernel) (by decide +kernel))
    (child 4 s681 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s709 : Sheet r p 6 ![0,1,2,2,3] (186562/1244546875) (47/62633821250) (69/125142500) :=
  close
    (child 0 s695 (by decide +kernel) (by decide +kernel))
    (child 1 s688 (by decide +kernel) (by decide +kernel))
    (child 3 s684 (by decide +kernel) (by decide +kernel))
    (child 3 s684 (by decide +kernel) (by decide +kernel))
    (child 4 s683 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s710 : Sheet r p 6 ![0,2,1,1,4] (125156/5227096875) (0) (0) :=
  close
    (child 0 s696 (by decide +kernel) (by decide +kernel))
    (child 1 s689 (by decide +kernel) (by decide +kernel))
    (child 3 s686 (by decide +kernel) (by decide +kernel))
    (child 3 s686 (by decide +kernel) (by decide +kernel))
    (child 4 s685 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s711 : Sheet r p 6 ![0,2,1,2,3] (175764/1244546875) (1019/854097562500) (15363/12514250000) :=
  close
    (child 0 s697 (by decide +kernel) (by decide +kernel))
    (child 1 s690 (by decide +kernel) (by decide +kernel))
    (child 2 s688 (by decide +kernel) (by decide +kernel))
    (child 3 s687 (by decide +kernel) (by decide +kernel))
    (child 4 s686 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s712 : Sheet r p 6 ![0,3,1,1,3] (119968/1742365625) (19/25053528500) (1761/782140625) :=
  close
    (child 0 s698 (by decide +kernel) (by decide +kernel))
    (child 1 s691 (by decide +kernel) (by decide +kernel))
    (child 3 s690 (by decide +kernel) (by decide +kernel))
    (child 3 s690 (by decide +kernel) (by decide +kernel))
    (child 4 s689 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s713 : Sheet r p 6 ![1,1,1,1,4] (250104/8711828125) (0) (0) :=
  close
    (child 1 s696 (by decide +kernel) (by decide +kernel))
    (child 1 s696 (by decide +kernel) (by decide +kernel))
    (child 3 s693 (by decide +kernel) (by decide +kernel))
    (child 3 s693 (by decide +kernel) (by decide +kernel))
    (child 4 s692 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s714 : Sheet r p 6 ![1,1,1,2,3] (20581619/104541937500) (5167/3131691062500) (4019/3128562500) :=
  close
    (child 1 s697 (by decide +kernel) (by decide +kernel))
    (child 1 s697 (by decide +kernel) (by decide +kernel))
    (child 2 s695 (by decide +kernel) (by decide +kernel))
    (child 3 s694 (by decide +kernel) (by decide +kernel))
    (child 4 s693 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s715 : Sheet r p 6 ![1,2,1,1,3] (1401109/7467281250) (317/144539587500) (20899/9385687500) :=
  close
    (child 0 s699 (by decide +kernel) (by decide +kernel))
    (child 1 s698 (by decide +kernel) (by decide +kernel))
    (child 3 s697 (by decide +kernel) (by decide +kernel))
    (child 3 s697 (by decide +kernel) (by decide +kernel))
    (child 4 s696 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s716 : Sheet r p 7 ![0,0,1,1,5] (56/33515625) (0) (0) :=
  close
    (child 1 s706 (by decide +kernel) (by decide +kernel))
    (child 1 s706 (by decide +kernel) (by decide +kernel))
    (child 3 s701 (by decide +kernel) (by decide +kernel))
    (child 3 s701 (by decide +kernel) (by decide +kernel))
    (child 4 s700 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s717 : Sheet r p 7 ![0,0,1,2,4] (353402/18668203125) (0) (0) :=
  close
    (child 1 s707 (by decide +kernel) (by decide +kernel))
    (child 1 s707 (by decide +kernel) (by decide +kernel))
    (child 2 s704 (by decide +kernel) (by decide +kernel))
    (child 3 s702 (by decide +kernel) (by decide +kernel))
    (child 4 s701 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s718 : Sheet r p 7 ![0,0,1,3,3] (351277/6222734375) (3/12782412500) (193/536325000) :=
  close
    (child 1 s708 (by decide +kernel) (by decide +kernel))
    (child 1 s708 (by decide +kernel) (by decide +kernel))
    (child 2 s705 (by decide +kernel) (by decide +kernel))
    (child 3 s703 (by decide +kernel) (by decide +kernel))
    (child 4 s702 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s719 : Sheet r p 7 ![0,0,2,2,3] (545602/6222734375) (8/22369221875) (13/44693750) :=
  close
    (child 1 s709 (by decide +kernel) (by decide +kernel))
    (child 1 s709 (by decide +kernel) (by decide +kernel))
    (child 3 s705 (by decide +kernel) (by decide +kernel))
    (child 3 s705 (by decide +kernel) (by decide +kernel))
    (child 4 s704 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s720 : Sheet r p 7 ![0,1,1,1,4] (2670362/130677421875) (0) (0) :=
  close
    (child 0 s713 (by decide +kernel) (by decide +kernel))
    (child 1 s710 (by decide +kernel) (by decide +kernel))
    (child 3 s707 (by decide +kernel) (by decide +kernel))
    (child 3 s707 (by decide +kernel) (by decide +kernel))
    (child 4 s706 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s721 : Sheet r p 7 ![0,1,1,2,3] (953639/7919843750) (169/206485125000) (19831/26816250000) :=
  close
    (child 0 s714 (by decide +kernel) (by decide +kernel))
    (child 1 s711 (by decide +kernel) (by decide +kernel))
    (child 2 s709 (by decide +kernel) (by decide +kernel))
    (child 3 s708 (by decide +kernel) (by decide +kernel))
    (child 4 s707 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s722 : Sheet r p 7 ![0,2,1,1,3] (9807513/87118281250) (597/559230546875) (18593/13408125000) :=
  close
    (child 0 s715 (by decide +kernel) (by decide +kernel))
    (child 1 s712 (by decide +kernel) (by decide +kernel))
    (child 3 s711 (by decide +kernel) (by decide +kernel))
    (child 3 s711 (by decide +kernel) (by decide +kernel))
    (child 4 s710 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s723 : Sheet r p 7 ![1,1,1,1,3] (41697769/261354843750) (2579/1677691640625) (2354/1676015625) :=
  close
    (child 1 s715 (by decide +kernel) (by decide +kernel))
    (child 1 s715 (by decide +kernel) (by decide +kernel))
    (child 3 s714 (by decide +kernel) (by decide +kernel))
    (child 3 s714 (by decide +kernel) (by decide +kernel))
    (child 4 s713 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s724 : Sheet r p 8 ![0,0,1,1,4] (3502232/217795703125) (0) (0) :=
  close
    (child 1 s720 (by decide +kernel) (by decide +kernel))
    (child 1 s720 (by decide +kernel) (by decide +kernel))
    (child 3 s717 (by decide +kernel) (by decide +kernel))
    (child 3 s717 (by decide +kernel) (by decide +kernel))
    (child 4 s716 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s725 : Sheet r p 8 ![0,0,1,2,3] (10555672/130677421875) (68/152517421875) (7139/16760156250) :=
  close
    (child 1 s721 (by decide +kernel) (by decide +kernel))
    (child 1 s721 (by decide +kernel) (by decide +kernel))
    (child 2 s719 (by decide +kernel) (by decide +kernel))
    (child 3 s718 (by decide +kernel) (by decide +kernel))
    (child 4 s717 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s726 : Sheet r p 8 ![0,1,1,1,3] (9957229/93341015625) (5693/6710766562500) (7157/8380078125) :=
  close
    (child 0 s723 (by decide +kernel) (by decide +kernel))
    (child 1 s722 (by decide +kernel) (by decide +kernel))
    (child 3 s721 (by decide +kernel) (by decide +kernel))
    (child 3 s721 (by decide +kernel) (by decide +kernel))
    (child 4 s720 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s727 : Sheet r p 9 ![0,0,1,1,3] (12164982/155568359375) (579/1118461093750) (1/1953125) :=
  close
    (child 1 s726 (by decide +kernel) (by decide +kernel))
    (child 1 s726 (by decide +kernel) (by decide +kernel))
    (child 3 s725 (by decide +kernel) (by decide +kernel))
    (child 3 s725 (by decide +kernel) (by decide +kernel))
    (child 4 s724 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem quote : root ![0,0,1,1,3] (12164982/155568359375) (14475/14316302) :=
  root_make s727 (by decide +kernel)

end Draws.Cylinder.S00113
