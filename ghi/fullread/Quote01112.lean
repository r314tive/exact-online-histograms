import ForcedHead

namespace Draws.Cylinder.S01112
open Five
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def r : Rules := fun i =>
  (if i = 47751966681719737013305350 then (-9283/7272,0) else
   if i < 47751966681719737013305350 then (if i = 7958661241573746946474200 then (-515/404,0) else
   if i < 7958661241573746946474200 then (if i = 7958661111182047023857700 then (1,1/46872) else
   if i < 7958661111182047023857700 then (if i = 7958661110166447457174800 then (-2/3,-1/93744) else
   if i < 7958661110166447457174800 then (if i = 7958661110053603061155200 then (-3203/1818,0) else
   if i < 7958661110053603061155200 then (if i = 7958661109983075313468800 then (1,0) else
   if i < 7958661109983075313468800 then (if i = 7958661109968969765331200 then (1,0) else
   if i < 7958661109968969765331200 then (if i = 7958661109954864224192000 then (-4,0) else
   if i < 7958661109954864224192000 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 7958661109997180862772800 then (-4,0) else
   if i < 7958661109997180862772800 then (-4,-4) else (-4,-4))) else (if i = 7958661110081814159957600 then (1,0) else
   if i < 7958661110081814159957600 then (if i = 7958661110067708610459200 then (1,0) else
   if i < 7958661110067708610459200 then (-4,-4) else (-4,-4)) else (if i = 7958661110152341907644000 then (-779/1212,1/93744) else
   if i < 7958661110152341907644000 then (-4,-4) else (-4,-4)))) else (if i = 7958661110660141690979600 then (3041/3636,0) else
   if i < 7958661110660141690979600 then (if i = 7958661110575508393762400 then (-328/303,-1/93744) else
   if i < 7958661110575508393762400 then (if i = 7958661110561402844264000 then (581/909,0) else
   if i < 7958661110561402844264000 then (if i = 7958661110251080754397400 then (1,1/31248) else
   if i < 7958661110251080754397400 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 7958661110589613943293200 then (1,1/46872) else
   if i < 7958661110589613943293200 then (-4,-4) else (-4,-4))) else (if i = 7958661110758880537739300 then (-2/3,-1/93744) else
   if i < 7958661110758880537739300 then (if i = 7958661110674247240515800 then (-2/3,-1/93744) else
   if i < 7958661110674247240515800 then (-4,-4) else (-4,-4)) else (if i = 7958661111167941474320600 then (1171/1818,0) else
   if i < 7958661111167941474320600 then (-4,-4) else (-4,-4))))) else (if i = 7958661114228845723910150 then (-1415/1212,-1/93744) else
   if i < 7958661114228845723910150 then (if i = 7958661113706940391031000 then (-293/808,1/93744) else
   if i < 7958661113706940391031000 then (if i = 7958661113622307093808400 then (-3/2,-1/93744) else
   if i < 7958661113622307093808400 then (if i = 7958661113608201544277600 then (1,1/46872) else
   if i < 7958661113608201544277600 then (if i = 7958661111266680321081350 then (7/9,0) else
   if i < 7958661111266680321081350 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 7958661113636412643344600 then (1,0) else
   if i < 7958661113636412643344600 then (-4,-4) else (-4,-4))) else (if i = 7958661113805679237791750 then (-353/606,1/93744) else
   if i < 7958661113805679237791750 then (if i = 7958661113721045940568100 then (1,0) else
   if i < 7958661113721045940568100 then (-4,-4) else (-4,-4)) else (if i = 7958661114214740174372900 then (-515/404,-1/93744) else
   if i < 7958661114214740174372900 then (-4,-4) else (-4,-4)))) else (if i = 7958661131917204843659300 then (-4,0) else
   if i < 7958661131917204843659300 then (if i = 7958661131888993744586000 then (1,0) else
   if i < 7958661131888993744586000 then (if i = 7958661117261538874425350 then (1,1/46872) else
   if i < 7958661117261538874425350 then (-4,-4) else (-4,-4)) else (if i = 7958661131903099294122200 then (1,0) else
   if i < 7958661131903099294122200 then (-4,-4) else (-4,-4))) else (if i = 7958661132001838140882950 then (1,0) else
   if i < 7958661132001838140882950 then (if i = 7958661131987732591345700 then (1,0) else
   if i < 7958661131987732591345700 then (-4,-4) else (-4,-4)) else (if i = 7958661132495532374687750 then (2011/3636,0) else
   if i < 7958661132495532374687750 then (-4,-4) else (-4,-4)))))) else (if i = 47751966660293407266184800 then (478/909,0) else
   if i < 47751966660293407266184800 then (if i = 47751966659715079735195200 then (1,0) else
   if i < 47751966659715079735195200 then (if i = 7958661899696371707346950 then (1,0) else
   if i < 7958661899696371707346950 then (if i = 7958661241672485793234950 then (-9283/7272,0) else
   if i < 7958661241672485793234950 then (if i = 7958661241601958045548550 then (1,0) else
   if i < 7958661241601958045548550 then (if i = 7958661241587852496011300 then (1,0) else
   if i < 7958661241587852496011300 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 7958661899682266157809700 then (111/202,0) else
   if i < 7958661899682266157809700 then (-4,-4) else (-4,-4))) else (if i = 47751966659686868637753600 then (1,0) else
   if i < 47751966659686868637753600 then (if i = 7958665848333381425823750 then (-717/202,0) else
   if i < 7958665848333381425823750 then (-4,-4) else (-4,-4)) else (if i = 47751966659700974185891200 then (-3859/1818,0) else
   if i < 47751966659700974185891200 then (-4,-4) else (-4,-4)))) else (if i = 47751966659813818581910800 then (-2/3,0) else
   if i < 47751966659813818581910800 then (if i = 47751966659785607482881600 then (-1595/1818,0) else
   if i < 47751966659785607482881600 then (if i = 47751966659729185284693600 then (1,0) else
   if i < 47751966659729185284693600 then (-4,-4) else (-4,-4)) else (if i = 47751966659799713032380000 then (-111/404,0) else
   if i < 47751966659799713032380000 then (-4,-4) else (-4,-4))) else (if i = 47751966659898451879133400 then (1,0) else
   if i < 47751966659898451879133400 then (if i = 47751966659884346329597200 then (-1321/3636,0) else
   if i < 47751966659884346329597200 then (-4,-4) else (-4,-4)) else (if i = 47751966659983085176356900 then (1,0) else
   if i < 47751966659983085176356900 then (-4,-4) else (-4,-4))))) else (if i = 47751966663354311515767000 then (-111/808,0) else
   if i < 47751966663354311515767000 then (if i = 47751966660490884959698950 then (-557/1818,0) else
   if i < 47751966660490884959698950 then (if i = 47751966660392146112938200 then (-3281/7272,0) else
   if i < 47751966660392146112938200 then (if i = 47751966660321618365251800 then (-2/3,0) else
   if i < 47751966660321618365251800 then (if i = 47751966660307512815715600 then (2713/3636,0) else
   if i < 47751966660307512815715600 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 47751966660406251662475300 then (-2/3,0) else
   if i < 47751966660406251662475300 then (-4,-4) else (-4,-4))) else (if i = 47751966660914051445817350 then (1013/1818,0) else
   if i < 47751966660914051445817350 then (if i = 47751966660899945896280100 then (823/909,0) else
   if i < 47751966660899945896280100 then (-4,-4) else (-4,-4)) else (if i = 47751966663340205966230800 then (1,0) else
   if i < 47751966663340205966230800 then (-4,-4) else (-4,-4)))) else (if i = 47751966663946744596332550 then (3233/3636,0) else
   if i < 47751966663946744596332550 then (if i = 47751966663438944812990500 then (-293/808,0) else
   if i < 47751966663438944812990500 then (if i = 47751966663368417065304100 then (1,0) else
   if i < 47751966663368417065304100 then (-4,-4) else (-4,-4)) else (if i = 47751966663453050362527750 then (-1/4,0) else
   if i < 47751966663453050362527750 then (-4,-4) else (-4,-4))) else (if i = 47751966681635103716081700 then (1,0) else
   if i < 47751966681635103716081700 then (if i = 47751966681620998166544600 then (-697/404,0) else
   if i < 47751966681620998166544600 then (-4,-4) else (-4,-4)) else (if i = 47751966681649209265618950 then (1,0) else
   if i < 47751966681649209265618950 then (-4,-4) else (-4,-4))))))) else (if i = 1719070799748628532051902500 then (-227/303,0) else
   if i < 1719070799748628532051902500 then (if i = 286511799958784172644696100 then (697/1212,0) else
   if i < 286511799958784172644696100 then (if i = 286511799958191739564131600 then (677/1212,0) else
   if i < 286511799958191739564131600 then (if i = 286511799958093000717416000 then (1,0) else
   if i < 286511799958093000717416000 then (if i = 47751967449414270579769350 then (1,0) else
   if i < 47751967449414270579769350 then (if i = 47751966791319856917970950 then (-12533/7272,0) else
   if i < 47751966791319856917970950 then (if i = 47751966791305751368433700 then (-515/404,0) else
   if i < 47751966791305751368433700 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 286511799958078895168112000 then (1,0) else
   if i < 286511799958078895168112000 then (-4,-4) else (-4,-4))) else (if i = 286511799958121211816445200 then (1,0) else
   if i < 286511799958121211816445200 then (if i = 286511799958107106266914400 then (-293/202,0) else
   if i < 286511799958107106266914400 then (-4,-4) else (-4,-4)) else (if i = 286511799958177634014600800 then (91/101,0) else
   if i < 286511799958177634014600800 then (-4,-4) else (-4,-4)))) else (if i = 286511799958375111708114950 then (-49/606,0) else
   if i < 286511799958375111708114950 then (if i = 286511799958276372861354200 then (161/606,0) else
   if i < 286511799958276372861354200 then (if i = 286511799958205845113667800 then (-2/3,0) else
   if i < 286511799958205845113667800 then (-4,-4) else (-4,-4)) else (if i = 286511799958290478410891300 then (-2/3,0) else
   if i < 286511799958290478410891300 then (-4,-4) else (-4,-4))) else (if i = 286511799958699539347472600 then (617/1212,0) else
   if i < 286511799958699539347472600 then (if i = 286511799958685433797936400 then (-1829/606,0) else
   if i < 286511799958685433797936400 then (-4,-4) else (-4,-4)) else (if i = 286511799958713644897009700 then (1,0) else
   if i < 286511799958713644897009700 then (-4,-4) else (-4,-4))))) else (if i = 286511800089697777900191750 then (1,0) else
   if i < 286511800089697777900191750 then (if i = 286511799961760443597062150 then (-3/2,0) else
   if i < 286511799961760443597062150 then (if i = 286511799961732232497987800 then (1,0) else
   if i < 286511799961732232497987800 then (if i = 286511799959291972428038150 then (-982/303,0) else
   if i < 286511799959291972428038150 then (if i = 286511799958798278194233350 then (269/404,0) else
   if i < 286511799958798278194233350 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 286511799961746338047524900 then (-3/2,0) else
   if i < 286511799961746338047524900 then (-4,-4) else (-4,-4))) else (if i = 286511799980013024698302500 then (1,0) else
   if i < 286511799980013024698302500 then (if i = 286511799961830971344748550 then (1,0) else
   if i < 286511799961830971344748550 then (-4,-4) else (-4,-4)) else (if i = 286511799980027130247839750 then (1,0) else
   if i < 286511799980027130247839750 then (-4,-4) else (-4,-4)))) else (if i = 1719070799748473371006992600 then (1,0) else
   if i < 1719070799748473371006992600 then (if i = 1719070799748445159907925600 then (1,0) else
   if i < 1719070799748445159907925600 then (if i = 1719070799748431054358427200 then (-4,0) else
   if i < 1719070799748431054358427200 then (-4,-4) else (-4,-4)) else (if i = 1719070799748459265457456400 then (-2/3,0) else
   if i < 1719070799748459265457456400 then (-4,-4) else (-4,-4))) else (if i = 1719070799748543898754679000 then (-2/3,0) else
   if i < 1719070799748543898754679000 then (if i = 1719070799748529793205142800 then (1,0) else
   if i < 1719070799748529793205142800 then (-4,-4) else (-4,-4)) else (if i = 1719070799748558004304216100 then (1,0) else
   if i < 1719070799748558004304216100 then (-4,-4) else (-4,-4)))))) else (if i = 10314424798491150548131774500 then (-84/101,0) else
   if i < 10314424798491150548131774500 then (if i = 10314424798490544009501679200 then (1,0) else
   if i < 10314424798490544009501679200 then (if i = 1719070799749136331835244550 then (1,0) else
   if i < 1719070799749136331835244550 then (if i = 1719070799749051698538020900 then (-59/101,0) else
   if i < 1719070799749051698538020900 then (if i = 1719070799749037592988483800 then (1,0) else
   if i < 1719070799749037592988483800 then (if i = 1719070799748642637601439750 then (-59/101,0) else
   if i < 1719070799748642637601439750 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 1719070799749065804087558150 then (-84/101,0) else
   if i < 1719070799749065804087558150 then (-4,-4) else (-4,-4))) else (if i = 1719070799752098497238073350 then (1,0) else
   if i < 1719070799752098497238073350 then (if i = 1719070799752084391688536100 then (1,0) else
   if i < 1719070799752084391688536100 then (-4,-4) else (-4,-4)) else (if i = 1719070799770365183888850950 then (-4,0) else
   if i < 1719070799770365183888850950 then (-4,-4) else (-4,-4)))) else (if i = 10314424798490642748348432600 then (-2/3,0) else
   if i < 10314424798490642748348432600 then (if i = 10314424798490572220600746200 then (1,0) else
   if i < 10314424798490572220600746200 then (if i = 10314424798490558115051210000 then (-2/3,0) else
   if i < 10314424798490558115051210000 then (-4,-4) else (-4,-4)) else (if i = 10314424798490586326150283300 then (-4,0) else
   if i < 10314424798490586326150283300 then (-4,-4) else (-4,-4))) else (if i = 10314424798490670959447506950 then (1,0) else
   if i < 10314424798490670959447506950 then (if i = 10314424798490656853897969700 then (1,0) else
   if i < 10314424798490656853897969700 then (-4,-4) else (-4,-4)) else (if i = 10314424798490741487195193350 then (-2/3,0) else
   if i < 10314424798490741487195193350 then (-4,-4) else (-4,-4))))) else (if i = 61886548790943828278991519750 then (1,0) else
   if i < 61886548790943828278991519750 then (if i = 61886548790943249951460491300 then (1,0) else
   if i < 61886548790943249951460491300 then (if i = 61886548790943221740361418000 then (1,0) else
   if i < 61886548790943221740361418000 then (if i = 10314424798494197346831826950 then (1,0) else
   if i < 10314424798494197346831826950 then (if i = 10314424798491164653681311750 then (-59/101,0) else
   if i < 10314424798491164653681311750 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 61886548790943235845910954200 then (-2/3,0) else
   if i < 61886548790943235845910954200 then (-4,-4) else (-4,-4))) else (if i = 61886548790943320479208177700 then (-152/303,0) else
   if i < 61886548790943320479208177700 then (if i = 61886548790943264057010028550 then (1,0) else
   if i < 61886548790943264057010028550 then (-4,-4) else (-4,-4)) else (if i = 61886548790943334584757714950 then (-227/303,0) else
   if i < 61886548790943334584757714950 then (-4,-4) else (-4,-4)))) else (if i = 371319292745659386864366649350 then (1,0) else
   if i < 371319292745659386864366649350 then (if i = 371319292745659302231069425700 then (-84/101,0) else
   if i < 371319292745659302231069425700 then (if i = 371319292745659288125519888600 then (1,0) else
   if i < 371319292745659288125519888600 then (-4,-4) else (-4,-4)) else (if i = 371319292745659316336618962950 then (-152/303,0) else
   if i < 371319292745659316336618962950 then (-4,-4) else (-4,-4))) else (if i = 2227915756473955700542020255750 then (253/303,0) else
   if i < 2227915756473955700542020255750 then (if i = 2227915756473955686436470718500 then (1,0) else
   if i < 2227915756473955686436470718500 then (-4,-4) else (-4,-4)) else (if i = 13367494538843734076302175698950 then (-354/101,0) else
   if i < 13367494538843734076302175698950 then (-4,-4) else (-4,-4))))))))

private def p : X := ![0,1,1,1,2]

private theorem s0 : Sheet r p 0 ![0,1,1,1,11] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s1 : Sheet r p 0 ![0,1,1,2,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s2 : Sheet r p 0 ![0,1,1,3,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s3 : Sheet r p 0 ![0,1,1,4,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s4 : Sheet r p 0 ![0,1,1,5,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s5 : Sheet r p 0 ![0,1,1,6,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s6 : Sheet r p 0 ![0,1,1,7,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s7 : Sheet r p 0 ![0,1,1,8,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s8 : Sheet r p 0 ![0,1,1,9,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s9 : Sheet r p 0 ![0,1,1,10,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s10 : Sheet r p 0 ![0,1,2,2,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s11 : Sheet r p 0 ![0,1,2,3,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s12 : Sheet r p 0 ![0,1,2,4,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s13 : Sheet r p 0 ![0,1,2,5,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s14 : Sheet r p 0 ![0,1,2,6,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s15 : Sheet r p 0 ![0,1,2,7,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s16 : Sheet r p 0 ![0,1,2,8,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s17 : Sheet r p 0 ![0,1,2,9,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s18 : Sheet r p 0 ![0,1,3,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s19 : Sheet r p 0 ![0,1,3,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s20 : Sheet r p 0 ![0,1,3,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s21 : Sheet r p 0 ![0,1,3,6,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s22 : Sheet r p 0 ![0,1,3,7,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s23 : Sheet r p 0 ![0,1,3,8,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s24 : Sheet r p 0 ![0,1,4,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s25 : Sheet r p 0 ![0,1,4,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s26 : Sheet r p 0 ![0,1,4,6,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s27 : Sheet r p 0 ![0,1,4,7,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s28 : Sheet r p 0 ![0,1,5,5,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s29 : Sheet r p 0 ![0,1,5,6,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s30 : Sheet r p 0 ![0,2,2,2,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s31 : Sheet r p 0 ![0,2,2,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s32 : Sheet r p 0 ![0,2,2,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s33 : Sheet r p 0 ![0,2,2,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s34 : Sheet r p 0 ![0,2,2,6,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s35 : Sheet r p 0 ![0,2,2,7,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s36 : Sheet r p 0 ![0,2,2,8,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s37 : Sheet r p 0 ![0,2,3,3,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s38 : Sheet r p 0 ![0,2,3,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s39 : Sheet r p 0 ![0,2,3,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s40 : Sheet r p 0 ![0,2,3,6,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s41 : Sheet r p 0 ![0,2,3,7,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s42 : Sheet r p 0 ![0,2,4,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s43 : Sheet r p 0 ![0,2,4,5,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s44 : Sheet r p 0 ![0,2,4,6,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s45 : Sheet r p 0 ![0,2,5,5,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s46 : Sheet r p 0 ![0,3,3,3,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s47 : Sheet r p 0 ![0,3,3,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s48 : Sheet r p 0 ![0,3,3,5,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s49 : Sheet r p 0 ![0,3,3,6,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s50 : Sheet r p 0 ![0,3,4,4,3] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s51 : Sheet r p 0 ![0,3,4,5,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s52 : Sheet r p 0 ![0,4,4,4,2] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s53 : Sheet r p 0 ![1,1,1,1,10] (-118/9191) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s54 : Sheet r p 0 ![1,1,1,2,9] (460/82719) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s55 : Sheet r p 0 ![1,1,1,3,8] (9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s56 : Sheet r p 0 ![1,1,1,4,7] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s57 : Sheet r p 0 ![1,1,1,5,6] (5/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s58 : Sheet r p 0 ![1,1,1,6,5] (-20/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s59 : Sheet r p 0 ![1,1,1,7,4] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s60 : Sheet r p 0 ![1,1,1,8,3] (9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s61 : Sheet r p 0 ![1,1,1,9,2] (-2390/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s62 : Sheet r p 0 ![1,1,2,2,8] (-608/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s63 : Sheet r p 0 ![1,1,2,3,7] (-3632/303303) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s64 : Sheet r p 0 ![1,1,2,4,6] (-472/43329) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s65 : Sheet r p 0 ![1,1,2,5,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s66 : Sheet r p 0 ![1,1,2,6,4] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s67 : Sheet r p 0 ![1,1,2,7,3] (-25066/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s68 : Sheet r p 0 ![1,1,2,8,2] (12/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s69 : Sheet r p 0 ![1,1,3,3,6] (-2/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s70 : Sheet r p 0 ![1,1,3,4,5] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s71 : Sheet r p 0 ![1,1,3,5,4] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s72 : Sheet r p 0 ![1,1,3,6,3] (-9283/346632) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s73 : Sheet r p 0 ![1,1,3,7,2] (-18566/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s74 : Sheet r p 0 ![1,1,4,4,4] (-78560/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s75 : Sheet r p 0 ![1,1,4,5,3] (6466/303303) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s76 : Sheet r p 0 ![1,1,4,6,2] (4022/389961) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s77 : Sheet r p 0 ![1,1,5,5,2] (20/1001) (5/11729718) (1/46872) :=
  close_leaf (by decide +kernel)

private theorem s78 : Sheet r p 0 ![1,2,2,2,7] (64/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s79 : Sheet r p 0 ![1,2,2,3,6] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s80 : Sheet r p 0 ![1,2,2,4,5] (-384/14443) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s81 : Sheet r p 0 ![1,2,2,5,4] (-48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s82 : Sheet r p 0 ![1,2,2,6,3] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s83 : Sheet r p 0 ![1,2,2,7,2] (64/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s84 : Sheet r p 0 ![1,2,3,3,5] (-2124/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s85 : Sheet r p 0 ![1,2,3,4,4] (2690/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s86 : Sheet r p 0 ![1,2,3,5,3] (-9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s87 : Sheet r p 0 ![1,2,3,6,2] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s88 : Sheet r p 0 ![1,2,4,4,3] (20260/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s89 : Sheet r p 0 ![1,2,4,5,2] (-11320/303303) (-2/5864859) (0) :=
  close_leaf (by decide +kernel)

private theorem s90 : Sheet r p 0 ![1,3,3,3,4] (-105/28886) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s91 : Sheet r p 0 ![1,3,3,4,3] (-2785/202202) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s92 : Sheet r p 0 ![1,3,3,5,2] (-2118/101101) (1/2606604) (1/93744) :=
  close_leaf (by decide +kernel)

private theorem s93 : Sheet r p 0 ![1,3,4,4,2] (40/1287) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s94 : Sheet r p 0 ![2,1,1,1,9] (20/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s95 : Sheet r p 0 ![2,1,1,2,8] (-144/14443) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s96 : Sheet r p 0 ![2,1,1,3,7] (-2432/303303) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s97 : Sheet r p 0 ![2,1,1,4,6] (-224/14443) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s98 : Sheet r p 0 ![2,1,1,5,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s99 : Sheet r p 0 ![2,1,1,6,4] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s100 : Sheet r p 0 ![2,1,1,7,3] (-2060/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s101 : Sheet r p 0 ![2,1,1,8,2] (666/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s102 : Sheet r p 0 ![2,1,2,2,7] (64/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s103 : Sheet r p 0 ![2,1,2,3,6] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s104 : Sheet r p 0 ![2,1,2,4,5] (-1888/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s105 : Sheet r p 0 ![2,1,2,5,4] (-48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s106 : Sheet r p 0 ![2,1,2,6,3] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s107 : Sheet r p 0 ![2,1,2,7,2] (64/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s108 : Sheet r p 0 ![2,1,3,3,5] (-2724/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s109 : Sheet r p 0 ![2,1,3,4,4] (6970/303303) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s110 : Sheet r p 0 ![2,1,3,5,3] (-2637/202202) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s111 : Sheet r p 0 ![2,1,3,6,2] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s112 : Sheet r p 0 ![2,1,4,4,3] (32920/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s113 : Sheet r p 0 ![2,1,4,5,2] (-4120/101101) (-2/5864859) (0) :=
  close_leaf (by decide +kernel)

private theorem s114 : Sheet r p 0 ![2,2,2,2,6] (-64/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s115 : Sheet r p 0 ![2,2,2,3,5] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s116 : Sheet r p 0 ![2,2,2,4,4] (160/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s117 : Sheet r p 0 ![2,2,2,5,3] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s118 : Sheet r p 0 ![2,2,2,6,2] (-64/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s119 : Sheet r p 0 ![2,2,3,3,4] (-40/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s120 : Sheet r p 0 ![2,2,3,4,3] (-40/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s121 : Sheet r p 0 ![2,2,3,5,2] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s122 : Sheet r p 0 ![2,2,4,4,2] (160/3003) (20/17594577) (1/46872) :=
  close_leaf (by decide +kernel)

private theorem s123 : Sheet r p 0 ![2,3,3,3,3] (72/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s124 : Sheet r p 0 ![2,3,3,4,2] (-40/1001) (-5/7819812) (0) :=
  close_leaf (by decide +kernel)

private theorem s125 : Sheet r p 0 ![3,1,1,1,8] (9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s126 : Sheet r p 0 ![3,1,1,2,7] (-32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s127 : Sheet r p 0 ![3,1,1,3,6] (-2/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s128 : Sheet r p 0 ![3,1,1,4,5] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s129 : Sheet r p 0 ![3,1,1,5,4] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s130 : Sheet r p 0 ![3,1,1,6,3] (-2091/57772) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s131 : Sheet r p 0 ![3,1,1,7,2] (-2060/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s132 : Sheet r p 0 ![3,1,2,2,6] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s133 : Sheet r p 0 ![3,1,2,3,5] (-24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s134 : Sheet r p 0 ![3,1,2,4,4] (6170/303303) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s135 : Sheet r p 0 ![3,1,2,5,3] (-999/202202) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s136 : Sheet r p 0 ![3,1,2,6,2] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s137 : Sheet r p 0 ![3,1,3,3,4] (345/28886) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s138 : Sheet r p 0 ![3,1,3,4,3] (-16405/808808) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s139 : Sheet r p 0 ![3,1,3,5,2] (-2637/202202) (1/2606604) (1/93744) :=
  close_leaf (by decide +kernel)

private theorem s140 : Sheet r p 0 ![3,1,4,4,2] (23420/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s141 : Sheet r p 0 ![3,2,2,2,5] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s142 : Sheet r p 0 ![3,2,2,3,4] (-40/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s143 : Sheet r p 0 ![3,2,2,4,3] (-40/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s144 : Sheet r p 0 ![3,2,2,5,2] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s145 : Sheet r p 0 ![3,2,3,3,3] (72/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s146 : Sheet r p 0 ![3,2,3,4,2] (-40/1001) (-5/7819812) (0) :=
  close_leaf (by decide +kernel)

private theorem s147 : Sheet r p 0 ![3,3,3,3,2] (72/1001) (1/434434) (1/31248) :=
  close_leaf (by decide +kernel)

private theorem s148 : Sheet r p 0 ![4,1,1,1,7] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s149 : Sheet r p 0 ![4,1,1,2,6] (-16/1287) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s150 : Sheet r p 0 ![4,1,1,3,5] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s151 : Sheet r p 0 ![4,1,1,4,4] (-73160/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s152 : Sheet r p 0 ![4,1,1,5,3] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s153 : Sheet r p 0 ![4,1,1,6,2] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s154 : Sheet r p 0 ![4,1,2,2,5] (-64/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s155 : Sheet r p 0 ![4,1,2,3,4] (6770/303303) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s156 : Sheet r p 0 ![4,1,2,4,3] (27130/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s157 : Sheet r p 0 ![4,1,2,5,2] (-48/1001) (-2/5864859) (0) :=
  close_leaf (by decide +kernel)

private theorem s158 : Sheet r p 0 ![4,1,3,3,3] (-6605/404404) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s159 : Sheet r p 0 ![4,1,3,4,2] (30410/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s160 : Sheet r p 0 ![4,2,2,2,4] (160/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s161 : Sheet r p 0 ![4,2,2,3,3] (-40/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s162 : Sheet r p 0 ![4,2,2,4,2] (160/3003) (20/17594577) (1/46872) :=
  close_leaf (by decide +kernel)

private theorem s163 : Sheet r p 0 ![4,2,3,3,2] (-40/1001) (-5/7819812) (0) :=
  close_leaf (by decide +kernel)

private theorem s164 : Sheet r p 0 ![5,1,1,1,6] (5/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s165 : Sheet r p 0 ![5,1,1,2,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s166 : Sheet r p 0 ![5,1,1,3,4] (24/1111) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s167 : Sheet r p 0 ![5,1,1,4,3] (3824/303303) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s168 : Sheet r p 0 ![5,1,1,5,2] (20/1001) (5/11729718) (1/46872) :=
  close_leaf (by decide +kernel)

private theorem s169 : Sheet r p 0 ![5,1,2,2,4] (-4688/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s170 : Sheet r p 0 ![5,1,2,3,3] (-999/101101) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s171 : Sheet r p 0 ![5,1,2,4,2] (-10496/303303) (-2/5864859) (0) :=
  close_leaf (by decide +kernel)

private theorem s172 : Sheet r p 0 ![5,1,3,3,2] (-2337/101101) (1/2606604) (1/93744) :=
  close_leaf (by decide +kernel)

private theorem s173 : Sheet r p 0 ![5,2,2,2,3] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s174 : Sheet r p 0 ![5,2,2,3,2] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s175 : Sheet r p 0 ![6,1,1,1,5] (-20/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s176 : Sheet r p 0 ![6,1,1,2,4] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s177 : Sheet r p 0 ![6,1,1,3,3] (-145/7878) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s178 : Sheet r p 0 ![6,1,1,4,2] (4648/389961) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s179 : Sheet r p 0 ![6,1,2,2,3] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s180 : Sheet r p 0 ![6,1,2,3,2] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s181 : Sheet r p 0 ![6,2,2,2,2] (-64/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s182 : Sheet r p 0 ![7,1,1,1,4] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s183 : Sheet r p 0 ![7,1,1,2,3] (-30872/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s184 : Sheet r p 0 ![7,1,1,3,2] (-25624/909909) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s185 : Sheet r p 0 ![7,1,2,2,2] (64/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s186 : Sheet r p 0 ![8,1,1,1,3] (9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s187 : Sheet r p 0 ![8,1,1,2,2] (12/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s188 : Sheet r p 0 ![9,1,1,1,2] (-80/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s189 : Sheet r p 1 ![0,1,1,1,10] (-118/45955) (0) (0) :=
  close
    (child 0 s53 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 4 s0 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s190 : Sheet r p 1 ![0,1,1,2,9] (92/82719) (0) (0) :=
  close
    (child 0 s54 (by decide +kernel) (by decide +kernel))
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 3 s2 (by decide +kernel) (by decide +kernel))
    (child 4 s1 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s191 : Sheet r p 1 ![0,1,1,3,8] (9/5005) (0) (0) :=
  close
    (child 0 s55 (by decide +kernel) (by decide +kernel))
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 3 s3 (by decide +kernel) (by decide +kernel))
    (child 4 s2 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s192 : Sheet r p 1 ![0,1,1,4,7] (32/15015) (0) (0) :=
  close
    (child 0 s56 (by decide +kernel) (by decide +kernel))
    (child 2 s12 (by decide +kernel) (by decide +kernel))
    (child 2 s12 (by decide +kernel) (by decide +kernel))
    (child 3 s4 (by decide +kernel) (by decide +kernel))
    (child 4 s3 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s193 : Sheet r p 1 ![0,1,1,5,6] (1/429) (0) (0) :=
  close
    (child 0 s57 (by decide +kernel) (by decide +kernel))
    (child 2 s13 (by decide +kernel) (by decide +kernel))
    (child 2 s13 (by decide +kernel) (by decide +kernel))
    (child 3 s5 (by decide +kernel) (by decide +kernel))
    (child 4 s4 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s194 : Sheet r p 1 ![0,1,1,6,5] (-4/429) (0) (0) :=
  close
    (child 0 s58 (by decide +kernel) (by decide +kernel))
    (child 2 s14 (by decide +kernel) (by decide +kernel))
    (child 2 s14 (by decide +kernel) (by decide +kernel))
    (child 3 s6 (by decide +kernel) (by decide +kernel))
    (child 4 s5 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s195 : Sheet r p 1 ![0,1,1,7,4] (32/15015) (0) (0) :=
  close
    (child 0 s59 (by decide +kernel) (by decide +kernel))
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 3 s7 (by decide +kernel) (by decide +kernel))
    (child 4 s6 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s196 : Sheet r p 1 ![0,1,1,8,3] (9/5005) (0) (0) :=
  close
    (child 0 s60 (by decide +kernel) (by decide +kernel))
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 3 s8 (by decide +kernel) (by decide +kernel))
    (child 4 s7 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s197 : Sheet r p 1 ![0,1,1,9,2] (-478/101101) (0) (0) :=
  close
    (child 0 s61 (by decide +kernel) (by decide +kernel))
    (child 2 s17 (by decide +kernel) (by decide +kernel))
    (child 2 s17 (by decide +kernel) (by decide +kernel))
    (child 3 s9 (by decide +kernel) (by decide +kernel))
    (child 4 s8 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s198 : Sheet r p 1 ![0,1,2,2,8] (-608/505505) (0) (0) :=
  close
    (child 0 s62 (by decide +kernel) (by decide +kernel))
    (child 1 s30 (by decide +kernel) (by decide +kernel))
    (child 3 s11 (by decide +kernel) (by decide +kernel))
    (child 3 s11 (by decide +kernel) (by decide +kernel))
    (child 4 s10 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s199 : Sheet r p 1 ![0,1,2,3,7] (-3632/1516515) (0) (0) :=
  close
    (child 0 s63 (by decide +kernel) (by decide +kernel))
    (child 1 s31 (by decide +kernel) (by decide +kernel))
    (child 2 s18 (by decide +kernel) (by decide +kernel))
    (child 3 s12 (by decide +kernel) (by decide +kernel))
    (child 4 s11 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s200 : Sheet r p 1 ![0,1,2,4,6] (-472/216645) (0) (0) :=
  close
    (child 0 s64 (by decide +kernel) (by decide +kernel))
    (child 1 s32 (by decide +kernel) (by decide +kernel))
    (child 2 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s13 (by decide +kernel) (by decide +kernel))
    (child 4 s12 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s201 : Sheet r p 1 ![0,1,2,5,5] (4/1001) (0) (0) :=
  close
    (child 0 s65 (by decide +kernel) (by decide +kernel))
    (child 1 s33 (by decide +kernel) (by decide +kernel))
    (child 2 s20 (by decide +kernel) (by decide +kernel))
    (child 3 s14 (by decide +kernel) (by decide +kernel))
    (child 4 s13 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s202 : Sheet r p 1 ![0,1,2,6,4] (8/2145) (0) (0) :=
  close
    (child 0 s66 (by decide +kernel) (by decide +kernel))
    (child 1 s34 (by decide +kernel) (by decide +kernel))
    (child 2 s21 (by decide +kernel) (by decide +kernel))
    (child 3 s15 (by decide +kernel) (by decide +kernel))
    (child 4 s14 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s203 : Sheet r p 1 ![0,1,2,7,3] (-25066/4549545) (0) (0) :=
  close
    (child 0 s67 (by decide +kernel) (by decide +kernel))
    (child 1 s35 (by decide +kernel) (by decide +kernel))
    (child 2 s22 (by decide +kernel) (by decide +kernel))
    (child 3 s16 (by decide +kernel) (by decide +kernel))
    (child 4 s15 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s204 : Sheet r p 1 ![0,1,2,8,2] (12/5005) (0) (0) :=
  close
    (child 0 s68 (by decide +kernel) (by decide +kernel))
    (child 1 s36 (by decide +kernel) (by decide +kernel))
    (child 2 s23 (by decide +kernel) (by decide +kernel))
    (child 3 s17 (by decide +kernel) (by decide +kernel))
    (child 4 s16 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s205 : Sheet r p 1 ![0,1,3,3,6] (-2/715) (0) (0) :=
  close
    (child 0 s69 (by decide +kernel) (by decide +kernel))
    (child 1 s37 (by decide +kernel) (by decide +kernel))
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 4 s18 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s206 : Sheet r p 1 ![0,1,3,4,5] (24/5005) (0) (0) :=
  close
    (child 0 s70 (by decide +kernel) (by decide +kernel))
    (child 1 s38 (by decide +kernel) (by decide +kernel))
    (child 2 s24 (by decide +kernel) (by decide +kernel))
    (child 3 s20 (by decide +kernel) (by decide +kernel))
    (child 4 s19 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s207 : Sheet r p 1 ![0,1,3,5,4] (24/5005) (0) (0) :=
  close
    (child 0 s71 (by decide +kernel) (by decide +kernel))
    (child 1 s39 (by decide +kernel) (by decide +kernel))
    (child 2 s25 (by decide +kernel) (by decide +kernel))
    (child 3 s21 (by decide +kernel) (by decide +kernel))
    (child 4 s20 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s208 : Sheet r p 1 ![0,1,3,6,3] (-9283/1733160) (0) (0) :=
  close
    (child 0 s72 (by decide +kernel) (by decide +kernel))
    (child 1 s40 (by decide +kernel) (by decide +kernel))
    (child 2 s26 (by decide +kernel) (by decide +kernel))
    (child 3 s22 (by decide +kernel) (by decide +kernel))
    (child 4 s21 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s209 : Sheet r p 1 ![0,1,3,7,2] (-18566/4549545) (0) (0) :=
  close
    (child 0 s73 (by decide +kernel) (by decide +kernel))
    (child 1 s41 (by decide +kernel) (by decide +kernel))
    (child 2 s27 (by decide +kernel) (by decide +kernel))
    (child 3 s23 (by decide +kernel) (by decide +kernel))
    (child 4 s22 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s210 : Sheet r p 1 ![0,1,4,4,4] (-15712/909909) (0) (0) :=
  close
    (child 0 s74 (by decide +kernel) (by decide +kernel))
    (child 1 s42 (by decide +kernel) (by decide +kernel))
    (child 3 s25 (by decide +kernel) (by decide +kernel))
    (child 3 s25 (by decide +kernel) (by decide +kernel))
    (child 4 s24 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s211 : Sheet r p 1 ![0,1,4,5,3] (6466/1516515) (0) (0) :=
  close
    (child 0 s75 (by decide +kernel) (by decide +kernel))
    (child 1 s43 (by decide +kernel) (by decide +kernel))
    (child 2 s28 (by decide +kernel) (by decide +kernel))
    (child 3 s26 (by decide +kernel) (by decide +kernel))
    (child 4 s25 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s212 : Sheet r p 1 ![0,1,4,6,2] (4022/1949805) (0) (0) :=
  close
    (child 0 s76 (by decide +kernel) (by decide +kernel))
    (child 1 s44 (by decide +kernel) (by decide +kernel))
    (child 2 s29 (by decide +kernel) (by decide +kernel))
    (child 3 s27 (by decide +kernel) (by decide +kernel))
    (child 4 s26 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s213 : Sheet r p 1 ![0,1,5,5,2] (4/1001) (1/11729718) (1/234360) :=
  close
    (child 0 s77 (by decide +kernel) (by decide +kernel))
    (child 1 s45 (by decide +kernel) (by decide +kernel))
    (child 3 s29 (by decide +kernel) (by decide +kernel))
    (child 3 s29 (by decide +kernel) (by decide +kernel))
    (child 4 s28 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s214 : Sheet r p 1 ![0,2,2,2,7] (64/15015) (0) (0) :=
  close
    (child 0 s78 (by decide +kernel) (by decide +kernel))
    (child 3 s31 (by decide +kernel) (by decide +kernel))
    (child 3 s31 (by decide +kernel) (by decide +kernel))
    (child 3 s31 (by decide +kernel) (by decide +kernel))
    (child 4 s30 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s215 : Sheet r p 1 ![0,2,2,3,6] (4/715) (0) (0) :=
  close
    (child 0 s79 (by decide +kernel) (by decide +kernel))
    (child 2 s37 (by decide +kernel) (by decide +kernel))
    (child 2 s37 (by decide +kernel) (by decide +kernel))
    (child 3 s32 (by decide +kernel) (by decide +kernel))
    (child 4 s31 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s216 : Sheet r p 1 ![0,2,2,4,5] (-384/72215) (0) (0) :=
  close
    (child 0 s80 (by decide +kernel) (by decide +kernel))
    (child 2 s38 (by decide +kernel) (by decide +kernel))
    (child 2 s38 (by decide +kernel) (by decide +kernel))
    (child 3 s33 (by decide +kernel) (by decide +kernel))
    (child 4 s32 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s217 : Sheet r p 1 ![0,2,2,5,4] (-48/5005) (0) (0) :=
  close
    (child 0 s81 (by decide +kernel) (by decide +kernel))
    (child 2 s39 (by decide +kernel) (by decide +kernel))
    (child 2 s39 (by decide +kernel) (by decide +kernel))
    (child 3 s34 (by decide +kernel) (by decide +kernel))
    (child 4 s33 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s218 : Sheet r p 1 ![0,2,2,6,3] (4/715) (0) (0) :=
  close
    (child 0 s82 (by decide +kernel) (by decide +kernel))
    (child 2 s40 (by decide +kernel) (by decide +kernel))
    (child 2 s40 (by decide +kernel) (by decide +kernel))
    (child 3 s35 (by decide +kernel) (by decide +kernel))
    (child 4 s34 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s219 : Sheet r p 1 ![0,2,2,7,2] (64/15015) (0) (0) :=
  close
    (child 0 s83 (by decide +kernel) (by decide +kernel))
    (child 2 s41 (by decide +kernel) (by decide +kernel))
    (child 2 s41 (by decide +kernel) (by decide +kernel))
    (child 3 s36 (by decide +kernel) (by decide +kernel))
    (child 4 s35 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s220 : Sheet r p 1 ![0,2,3,3,5] (-2124/505505) (0) (0) :=
  close
    (child 0 s84 (by decide +kernel) (by decide +kernel))
    (child 1 s46 (by decide +kernel) (by decide +kernel))
    (child 3 s38 (by decide +kernel) (by decide +kernel))
    (child 3 s38 (by decide +kernel) (by decide +kernel))
    (child 4 s37 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s221 : Sheet r p 1 ![0,2,3,4,4] (538/101101) (0) (0) :=
  close
    (child 0 s85 (by decide +kernel) (by decide +kernel))
    (child 1 s47 (by decide +kernel) (by decide +kernel))
    (child 2 s42 (by decide +kernel) (by decide +kernel))
    (child 3 s39 (by decide +kernel) (by decide +kernel))
    (child 4 s38 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s222 : Sheet r p 1 ![0,2,3,5,3] (-9/5005) (0) (0) :=
  close
    (child 0 s86 (by decide +kernel) (by decide +kernel))
    (child 1 s48 (by decide +kernel) (by decide +kernel))
    (child 2 s43 (by decide +kernel) (by decide +kernel))
    (child 3 s40 (by decide +kernel) (by decide +kernel))
    (child 4 s39 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s223 : Sheet r p 1 ![0,2,3,6,2] (4/715) (0) (0) :=
  close
    (child 0 s87 (by decide +kernel) (by decide +kernel))
    (child 1 s49 (by decide +kernel) (by decide +kernel))
    (child 2 s44 (by decide +kernel) (by decide +kernel))
    (child 3 s41 (by decide +kernel) (by decide +kernel))
    (child 4 s40 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s224 : Sheet r p 1 ![0,2,4,4,3] (4052/909909) (0) (0) :=
  close
    (child 0 s88 (by decide +kernel) (by decide +kernel))
    (child 1 s50 (by decide +kernel) (by decide +kernel))
    (child 3 s43 (by decide +kernel) (by decide +kernel))
    (child 3 s43 (by decide +kernel) (by decide +kernel))
    (child 4 s42 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s225 : Sheet r p 1 ![0,2,4,5,2] (-2264/303303) (-2/29324295) (0) :=
  close
    (child 0 s89 (by decide +kernel) (by decide +kernel))
    (child 1 s51 (by decide +kernel) (by decide +kernel))
    (child 2 s45 (by decide +kernel) (by decide +kernel))
    (child 3 s44 (by decide +kernel) (by decide +kernel))
    (child 4 s43 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s226 : Sheet r p 1 ![0,3,3,3,4] (-21/28886) (0) (0) :=
  close
    (child 0 s90 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 4 s46 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s227 : Sheet r p 1 ![0,3,3,4,3] (-557/202202) (0) (0) :=
  close
    (child 0 s91 (by decide +kernel) (by decide +kernel))
    (child 2 s50 (by decide +kernel) (by decide +kernel))
    (child 2 s50 (by decide +kernel) (by decide +kernel))
    (child 3 s48 (by decide +kernel) (by decide +kernel))
    (child 4 s47 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s228 : Sheet r p 1 ![0,3,3,5,2] (-2118/505505) (1/13033020) (1/468720) :=
  close
    (child 0 s92 (by decide +kernel) (by decide +kernel))
    (child 2 s51 (by decide +kernel) (by decide +kernel))
    (child 2 s51 (by decide +kernel) (by decide +kernel))
    (child 3 s49 (by decide +kernel) (by decide +kernel))
    (child 4 s48 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s229 : Sheet r p 1 ![0,3,4,4,2] (8/1287) (0) (0) :=
  close
    (child 0 s93 (by decide +kernel) (by decide +kernel))
    (child 1 s52 (by decide +kernel) (by decide +kernel))
    (child 3 s51 (by decide +kernel) (by decide +kernel))
    (child 3 s51 (by decide +kernel) (by decide +kernel))
    (child 4 s50 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s230 : Sheet r p 1 ![1,1,1,1,9] (1062/505505) (0) (0) :=
  close
    (child 0 s94 (by decide +kernel) (by decide +kernel))
    (child 3 s54 (by decide +kernel) (by decide +kernel))
    (child 3 s54 (by decide +kernel) (by decide +kernel))
    (child 3 s54 (by decide +kernel) (by decide +kernel))
    (child 4 s53 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s231 : Sheet r p 1 ![1,1,1,2,8] (-1355/909909) (0) (0) :=
  close
    (child 0 s95 (by decide +kernel) (by decide +kernel))
    (child 2 s62 (by decide +kernel) (by decide +kernel))
    (child 2 s62 (by decide +kernel) (by decide +kernel))
    (child 3 s55 (by decide +kernel) (by decide +kernel))
    (child 4 s54 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s232 : Sheet r p 1 ![1,1,1,3,7] (-37/15015) (0) (0) :=
  close
    (child 0 s96 (by decide +kernel) (by decide +kernel))
    (child 2 s63 (by decide +kernel) (by decide +kernel))
    (child 2 s63 (by decide +kernel) (by decide +kernel))
    (child 3 s56 (by decide +kernel) (by decide +kernel))
    (child 4 s55 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s233 : Sheet r p 1 ![1,1,1,4,6] (-3/1001) (0) (0) :=
  close
    (child 0 s97 (by decide +kernel) (by decide +kernel))
    (child 2 s64 (by decide +kernel) (by decide +kernel))
    (child 2 s64 (by decide +kernel) (by decide +kernel))
    (child 3 s57 (by decide +kernel) (by decide +kernel))
    (child 4 s56 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s234 : Sheet r p 1 ![1,1,1,5,5] (5/1001) (0) (0) :=
  close
    (child 0 s98 (by decide +kernel) (by decide +kernel))
    (child 2 s65 (by decide +kernel) (by decide +kernel))
    (child 2 s65 (by decide +kernel) (by decide +kernel))
    (child 3 s58 (by decide +kernel) (by decide +kernel))
    (child 4 s57 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s235 : Sheet r p 1 ![1,1,1,6,4] (4/1001) (0) (0) :=
  close
    (child 0 s99 (by decide +kernel) (by decide +kernel))
    (child 2 s66 (by decide +kernel) (by decide +kernel))
    (child 2 s66 (by decide +kernel) (by decide +kernel))
    (child 3 s59 (by decide +kernel) (by decide +kernel))
    (child 4 s58 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s236 : Sheet r p 1 ![1,1,1,7,3] (-10159/909909) (0) (0) :=
  close
    (child 0 s100 (by decide +kernel) (by decide +kernel))
    (child 2 s67 (by decide +kernel) (by decide +kernel))
    (child 2 s67 (by decide +kernel) (by decide +kernel))
    (child 3 s60 (by decide +kernel) (by decide +kernel))
    (child 4 s59 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s237 : Sheet r p 1 ![1,1,1,8,2] (1609/505505) (0) (0) :=
  close
    (child 0 s101 (by decide +kernel) (by decide +kernel))
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 3 s61 (by decide +kernel) (by decide +kernel))
    (child 4 s60 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s238 : Sheet r p 1 ![1,1,2,2,7] (256/101101) (0) (0) :=
  close
    (child 0 s102 (by decide +kernel) (by decide +kernel))
    (child 1 s78 (by decide +kernel) (by decide +kernel))
    (child 3 s63 (by decide +kernel) (by decide +kernel))
    (child 3 s63 (by decide +kernel) (by decide +kernel))
    (child 4 s62 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s239 : Sheet r p 1 ![1,1,2,3,6] (386/101101) (0) (0) :=
  close
    (child 0 s103 (by decide +kernel) (by decide +kernel))
    (child 1 s79 (by decide +kernel) (by decide +kernel))
    (child 2 s69 (by decide +kernel) (by decide +kernel))
    (child 3 s64 (by decide +kernel) (by decide +kernel))
    (child 4 s63 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s240 : Sheet r p 1 ![1,1,2,4,5] (-740/303303) (0) (0) :=
  close
    (child 0 s104 (by decide +kernel) (by decide +kernel))
    (child 1 s80 (by decide +kernel) (by decide +kernel))
    (child 2 s70 (by decide +kernel) (by decide +kernel))
    (child 3 s65 (by decide +kernel) (by decide +kernel))
    (child 4 s64 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s241 : Sheet r p 1 ![1,1,2,5,4] (-20/3003) (0) (0) :=
  close
    (child 0 s105 (by decide +kernel) (by decide +kernel))
    (child 1 s81 (by decide +kernel) (by decide +kernel))
    (child 2 s71 (by decide +kernel) (by decide +kernel))
    (child 3 s66 (by decide +kernel) (by decide +kernel))
    (child 4 s65 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s242 : Sheet r p 1 ![1,1,2,6,3] (29501/7279272) (0) (0) :=
  close
    (child 0 s106 (by decide +kernel) (by decide +kernel))
    (child 1 s82 (by decide +kernel) (by decide +kernel))
    (child 2 s72 (by decide +kernel) (by decide +kernel))
    (child 3 s67 (by decide +kernel) (by decide +kernel))
    (child 4 s66 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s243 : Sheet r p 1 ![1,1,2,7,2] (4/3003) (0) (0) :=
  close
    (child 0 s107 (by decide +kernel) (by decide +kernel))
    (child 1 s83 (by decide +kernel) (by decide +kernel))
    (child 2 s73 (by decide +kernel) (by decide +kernel))
    (child 3 s68 (by decide +kernel) (by decide +kernel))
    (child 4 s67 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s244 : Sheet r p 1 ![1,1,3,3,5] (-2/715) (0) (0) :=
  close
    (child 0 s108 (by decide +kernel) (by decide +kernel))
    (child 1 s84 (by decide +kernel) (by decide +kernel))
    (child 3 s70 (by decide +kernel) (by decide +kernel))
    (child 3 s70 (by decide +kernel) (by decide +kernel))
    (child 4 s69 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s245 : Sheet r p 1 ![1,1,3,4,4] (112/49995) (0) (0) :=
  close
    (child 0 s109 (by decide +kernel) (by decide +kernel))
    (child 1 s85 (by decide +kernel) (by decide +kernel))
    (child 2 s74 (by decide +kernel) (by decide +kernel))
    (child 3 s71 (by decide +kernel) (by decide +kernel))
    (child 4 s70 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s246 : Sheet r p 1 ![1,1,3,5,3] (-8537/12132120) (0) (0) :=
  close
    (child 0 s110 (by decide +kernel) (by decide +kernel))
    (child 1 s86 (by decide +kernel) (by decide +kernel))
    (child 2 s75 (by decide +kernel) (by decide +kernel))
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 4 s71 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s247 : Sheet r p 1 ![1,1,3,6,2] (7573/1985256) (0) (0) :=
  close
    (child 0 s111 (by decide +kernel) (by decide +kernel))
    (child 1 s87 (by decide +kernel) (by decide +kernel))
    (child 2 s76 (by decide +kernel) (by decide +kernel))
    (child 3 s73 (by decide +kernel) (by decide +kernel))
    (child 4 s72 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s248 : Sheet r p 1 ![1,1,4,4,3] (344/116655) (0) (0) :=
  close
    (child 0 s112 (by decide +kernel) (by decide +kernel))
    (child 1 s88 (by decide +kernel) (by decide +kernel))
    (child 3 s75 (by decide +kernel) (by decide +kernel))
    (child 3 s75 (by decide +kernel) (by decide +kernel))
    (child 4 s74 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s249 : Sheet r p 1 ![1,1,4,5,2] (-72232/13648635) (-1/19549530) (1/234360) :=
  close
    (child 0 s113 (by decide +kernel) (by decide +kernel))
    (child 1 s89 (by decide +kernel) (by decide +kernel))
    (child 2 s77 (by decide +kernel) (by decide +kernel))
    (child 3 s76 (by decide +kernel) (by decide +kernel))
    (child 4 s75 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s250 : Sheet r p 1 ![1,2,2,2,6] (-4/455) (0) (0) :=
  close
    (child 0 s114 (by decide +kernel) (by decide +kernel))
    (child 3 s79 (by decide +kernel) (by decide +kernel))
    (child 3 s79 (by decide +kernel) (by decide +kernel))
    (child 3 s79 (by decide +kernel) (by decide +kernel))
    (child 4 s78 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s251 : Sheet r p 1 ![1,2,2,3,5] (148/101101) (0) (0) :=
  close
    (child 0 s115 (by decide +kernel) (by decide +kernel))
    (child 2 s84 (by decide +kernel) (by decide +kernel))
    (child 2 s84 (by decide +kernel) (by decide +kernel))
    (child 3 s80 (by decide +kernel) (by decide +kernel))
    (child 4 s79 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s252 : Sheet r p 1 ![1,2,2,4,4] (9692/1516515) (0) (0) :=
  close
    (child 0 s116 (by decide +kernel) (by decide +kernel))
    (child 2 s85 (by decide +kernel) (by decide +kernel))
    (child 2 s85 (by decide +kernel) (by decide +kernel))
    (child 3 s81 (by decide +kernel) (by decide +kernel))
    (child 4 s80 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s253 : Sheet r p 1 ![1,2,2,5,3] (2/1001) (0) (0) :=
  close
    (child 0 s117 (by decide +kernel) (by decide +kernel))
    (child 2 s86 (by decide +kernel) (by decide +kernel))
    (child 2 s86 (by decide +kernel) (by decide +kernel))
    (child 3 s82 (by decide +kernel) (by decide +kernel))
    (child 4 s81 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s254 : Sheet r p 1 ![1,2,2,6,2] (-4/455) (0) (0) :=
  close
    (child 0 s118 (by decide +kernel) (by decide +kernel))
    (child 2 s87 (by decide +kernel) (by decide +kernel))
    (child 2 s87 (by decide +kernel) (by decide +kernel))
    (child 3 s83 (by decide +kernel) (by decide +kernel))
    (child 4 s82 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s255 : Sheet r p 1 ![1,2,3,3,4] (-329/144430) (0) (0) :=
  close
    (child 0 s119 (by decide +kernel) (by decide +kernel))
    (child 1 s90 (by decide +kernel) (by decide +kernel))
    (child 3 s85 (by decide +kernel) (by decide +kernel))
    (child 3 s85 (by decide +kernel) (by decide +kernel))
    (child 4 s84 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s256 : Sheet r p 1 ![1,2,3,4,3] (-277/99990) (0) (0) :=
  close
    (child 0 s120 (by decide +kernel) (by decide +kernel))
    (child 1 s91 (by decide +kernel) (by decide +kernel))
    (child 2 s88 (by decide +kernel) (by decide +kernel))
    (child 3 s86 (by decide +kernel) (by decide +kernel))
    (child 4 s85 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s257 : Sheet r p 1 ![1,2,3,5,2] (2627/1516515) (1/117297180) (1/468720) :=
  close
    (child 0 s121 (by decide +kernel) (by decide +kernel))
    (child 1 s92 (by decide +kernel) (by decide +kernel))
    (child 2 s89 (by decide +kernel) (by decide +kernel))
    (child 3 s87 (by decide +kernel) (by decide +kernel))
    (child 4 s86 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s258 : Sheet r p 1 ![1,2,4,4,2] (1940/303303) (8/87972885) (1/234360) :=
  close
    (child 0 s122 (by decide +kernel) (by decide +kernel))
    (child 1 s93 (by decide +kernel) (by decide +kernel))
    (child 3 s89 (by decide +kernel) (by decide +kernel))
    (child 3 s89 (by decide +kernel) (by decide +kernel))
    (child 4 s88 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s259 : Sheet r p 1 ![1,3,3,3,3] (27/5005) (0) (0) :=
  close
    (child 0 s123 (by decide +kernel) (by decide +kernel))
    (child 3 s91 (by decide +kernel) (by decide +kernel))
    (child 3 s91 (by decide +kernel) (by decide +kernel))
    (child 3 s91 (by decide +kernel) (by decide +kernel))
    (child 4 s90 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s260 : Sheet r p 1 ![1,3,3,4,2] (-1753/699930) (-1/19549530) (1/468720) :=
  close
    (child 0 s124 (by decide +kernel) (by decide +kernel))
    (child 2 s93 (by decide +kernel) (by decide +kernel))
    (child 2 s93 (by decide +kernel) (by decide +kernel))
    (child 3 s92 (by decide +kernel) (by decide +kernel))
    (child 4 s91 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s261 : Sheet r p 1 ![2,1,1,1,8] (-865/303303) (0) (0) :=
  close
    (child 0 s125 (by decide +kernel) (by decide +kernel))
    (child 3 s95 (by decide +kernel) (by decide +kernel))
    (child 3 s95 (by decide +kernel) (by decide +kernel))
    (child 3 s95 (by decide +kernel) (by decide +kernel))
    (child 4 s94 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s262 : Sheet r p 1 ![2,1,1,2,7] (848/303303) (0) (0) :=
  close
    (child 0 s126 (by decide +kernel) (by decide +kernel))
    (child 2 s102 (by decide +kernel) (by decide +kernel))
    (child 2 s102 (by decide +kernel) (by decide +kernel))
    (child 3 s96 (by decide +kernel) (by decide +kernel))
    (child 4 s95 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s263 : Sheet r p 1 ![2,1,1,3,6] (86/23331) (0) (0) :=
  close
    (child 0 s127 (by decide +kernel) (by decide +kernel))
    (child 2 s103 (by decide +kernel) (by decide +kernel))
    (child 2 s103 (by decide +kernel) (by decide +kernel))
    (child 3 s97 (by decide +kernel) (by decide +kernel))
    (child 4 s96 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s264 : Sheet r p 1 ![2,1,1,4,5] (-180/101101) (0) (0) :=
  close
    (child 0 s128 (by decide +kernel) (by decide +kernel))
    (child 2 s104 (by decide +kernel) (by decide +kernel))
    (child 2 s104 (by decide +kernel) (by decide +kernel))
    (child 3 s98 (by decide +kernel) (by decide +kernel))
    (child 4 s97 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s265 : Sheet r p 1 ![2,1,1,5,4] (-20/3003) (0) (0) :=
  close
    (child 0 s129 (by decide +kernel) (by decide +kernel))
    (child 2 s105 (by decide +kernel) (by decide +kernel))
    (child 2 s105 (by decide +kernel) (by decide +kernel))
    (child 3 s99 (by decide +kernel) (by decide +kernel))
    (child 4 s98 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s266 : Sheet r p 1 ![2,1,1,6,3] (4373/1213212) (0) (0) :=
  close
    (child 0 s130 (by decide +kernel) (by decide +kernel))
    (child 2 s106 (by decide +kernel) (by decide +kernel))
    (child 2 s106 (by decide +kernel) (by decide +kernel))
    (child 3 s100 (by decide +kernel) (by decide +kernel))
    (child 4 s99 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s267 : Sheet r p 1 ![2,1,1,7,2] (2566/1516515) (0) (0) :=
  close
    (child 0 s131 (by decide +kernel) (by decide +kernel))
    (child 2 s107 (by decide +kernel) (by decide +kernel))
    (child 2 s107 (by decide +kernel) (by decide +kernel))
    (child 3 s101 (by decide +kernel) (by decide +kernel))
    (child 4 s100 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s268 : Sheet r p 1 ![2,1,2,2,6] (-4/455) (0) (0) :=
  close
    (child 0 s132 (by decide +kernel) (by decide +kernel))
    (child 1 s114 (by decide +kernel) (by decide +kernel))
    (child 3 s103 (by decide +kernel) (by decide +kernel))
    (child 3 s103 (by decide +kernel) (by decide +kernel))
    (child 4 s102 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s269 : Sheet r p 1 ![2,1,2,3,5] (128/101101) (0) (0) :=
  close
    (child 0 s133 (by decide +kernel) (by decide +kernel))
    (child 1 s115 (by decide +kernel) (by decide +kernel))
    (child 2 s108 (by decide +kernel) (by decide +kernel))
    (child 3 s104 (by decide +kernel) (by decide +kernel))
    (child 4 s103 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s270 : Sheet r p 1 ![2,1,2,4,4] (9092/1516515) (0) (0) :=
  close
    (child 0 s134 (by decide +kernel) (by decide +kernel))
    (child 1 s116 (by decide +kernel) (by decide +kernel))
    (child 2 s109 (by decide +kernel) (by decide +kernel))
    (child 3 s105 (by decide +kernel) (by decide +kernel))
    (child 4 s104 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s271 : Sheet r p 1 ![2,1,2,5,3] (2/1001) (0) (0) :=
  close
    (child 0 s135 (by decide +kernel) (by decide +kernel))
    (child 1 s117 (by decide +kernel) (by decide +kernel))
    (child 2 s110 (by decide +kernel) (by decide +kernel))
    (child 3 s106 (by decide +kernel) (by decide +kernel))
    (child 4 s105 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s272 : Sheet r p 1 ![2,1,2,6,2] (-4/455) (0) (0) :=
  close
    (child 0 s136 (by decide +kernel) (by decide +kernel))
    (child 1 s118 (by decide +kernel) (by decide +kernel))
    (child 2 s111 (by decide +kernel) (by decide +kernel))
    (child 3 s107 (by decide +kernel) (by decide +kernel))
    (child 4 s106 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s273 : Sheet r p 1 ![2,1,3,3,4] (-5459/3033030) (0) (0) :=
  close
    (child 0 s137 (by decide +kernel) (by decide +kernel))
    (child 1 s119 (by decide +kernel) (by decide +kernel))
    (child 3 s109 (by decide +kernel) (by decide +kernel))
    (child 3 s109 (by decide +kernel) (by decide +kernel))
    (child 4 s108 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s274 : Sheet r p 1 ![2,1,3,4,3] (-719/254520) (0) (0) :=
  close
    (child 0 s138 (by decide +kernel) (by decide +kernel))
    (child 1 s120 (by decide +kernel) (by decide +kernel))
    (child 2 s112 (by decide +kernel) (by decide +kernel))
    (child 3 s110 (by decide +kernel) (by decide +kernel))
    (child 4 s109 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s275 : Sheet r p 1 ![2,1,3,5,2] (919/505505) (1/117297180) (1/468720) :=
  close
    (child 0 s139 (by decide +kernel) (by decide +kernel))
    (child 1 s121 (by decide +kernel) (by decide +kernel))
    (child 2 s113 (by decide +kernel) (by decide +kernel))
    (child 3 s111 (by decide +kernel) (by decide +kernel))
    (child 4 s110 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s276 : Sheet r p 1 ![2,1,4,4,2] (292/43329) (8/87972885) (1/234360) :=
  close
    (child 0 s140 (by decide +kernel) (by decide +kernel))
    (child 1 s122 (by decide +kernel) (by decide +kernel))
    (child 3 s113 (by decide +kernel) (by decide +kernel))
    (child 3 s113 (by decide +kernel) (by decide +kernel))
    (child 4 s112 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s277 : Sheet r p 1 ![2,2,2,2,5] (128/15015) (0) (0) :=
  close
    (child 0 s141 (by decide +kernel) (by decide +kernel))
    (child 3 s115 (by decide +kernel) (by decide +kernel))
    (child 3 s115 (by decide +kernel) (by decide +kernel))
    (child 3 s115 (by decide +kernel) (by decide +kernel))
    (child 4 s114 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s278 : Sheet r p 1 ![2,2,2,3,4] (-8/2145) (0) (0) :=
  close
    (child 0 s142 (by decide +kernel) (by decide +kernel))
    (child 2 s119 (by decide +kernel) (by decide +kernel))
    (child 2 s119 (by decide +kernel) (by decide +kernel))
    (child 3 s116 (by decide +kernel) (by decide +kernel))
    (child 4 s115 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s279 : Sheet r p 1 ![2,2,2,4,3] (-8/2145) (0) (0) :=
  close
    (child 0 s143 (by decide +kernel) (by decide +kernel))
    (child 2 s120 (by decide +kernel) (by decide +kernel))
    (child 2 s120 (by decide +kernel) (by decide +kernel))
    (child 3 s117 (by decide +kernel) (by decide +kernel))
    (child 4 s116 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s280 : Sheet r p 1 ![2,2,2,5,2] (128/15015) (0) (0) :=
  close
    (child 0 s144 (by decide +kernel) (by decide +kernel))
    (child 2 s121 (by decide +kernel) (by decide +kernel))
    (child 2 s121 (by decide +kernel) (by decide +kernel))
    (child 3 s118 (by decide +kernel) (by decide +kernel))
    (child 4 s117 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s281 : Sheet r p 1 ![2,2,3,3,3] (24/5005) (0) (0) :=
  close
    (child 0 s145 (by decide +kernel) (by decide +kernel))
    (child 1 s123 (by decide +kernel) (by decide +kernel))
    (child 3 s120 (by decide +kernel) (by decide +kernel))
    (child 3 s120 (by decide +kernel) (by decide +kernel))
    (child 4 s119 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s282 : Sheet r p 1 ![2,2,3,4,2] (-8/2145) (-1/35189154) (1/234360) :=
  close
    (child 0 s146 (by decide +kernel) (by decide +kernel))
    (child 1 s124 (by decide +kernel) (by decide +kernel))
    (child 2 s122 (by decide +kernel) (by decide +kernel))
    (child 3 s121 (by decide +kernel) (by decide +kernel))
    (child 4 s120 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s283 : Sheet r p 1 ![2,3,3,3,2] (24/5005) (1/13033020) (1/156240) :=
  close
    (child 0 s147 (by decide +kernel) (by decide +kernel))
    (child 3 s124 (by decide +kernel) (by decide +kernel))
    (child 3 s124 (by decide +kernel) (by decide +kernel))
    (child 3 s124 (by decide +kernel) (by decide +kernel))
    (child 4 s123 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s284 : Sheet r p 1 ![3,1,1,1,7] (-37/15015) (0) (0) :=
  close
    (child 0 s148 (by decide +kernel) (by decide +kernel))
    (child 3 s126 (by decide +kernel) (by decide +kernel))
    (child 3 s126 (by decide +kernel) (by decide +kernel))
    (child 3 s126 (by decide +kernel) (by decide +kernel))
    (child 4 s125 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s285 : Sheet r p 1 ![3,1,1,2,6] (34/9009) (0) (0) :=
  close
    (child 0 s149 (by decide +kernel) (by decide +kernel))
    (child 2 s132 (by decide +kernel) (by decide +kernel))
    (child 2 s132 (by decide +kernel) (by decide +kernel))
    (child 3 s127 (by decide +kernel) (by decide +kernel))
    (child 4 s126 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s286 : Sheet r p 1 ![3,1,1,3,5] (-2/715) (0) (0) :=
  close
    (child 0 s150 (by decide +kernel) (by decide +kernel))
    (child 2 s133 (by decide +kernel) (by decide +kernel))
    (child 2 s133 (by decide +kernel) (by decide +kernel))
    (child 3 s128 (by decide +kernel) (by decide +kernel))
    (child 4 s127 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s287 : Sheet r p 1 ![3,1,1,4,4] (7492/4549545) (0) (0) :=
  close
    (child 0 s151 (by decide +kernel) (by decide +kernel))
    (child 2 s134 (by decide +kernel) (by decide +kernel))
    (child 2 s134 (by decide +kernel) (by decide +kernel))
    (child 3 s129 (by decide +kernel) (by decide +kernel))
    (child 4 s128 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s288 : Sheet r p 1 ![3,1,1,5,3] (69/183820) (0) (0) :=
  close
    (child 0 s152 (by decide +kernel) (by decide +kernel))
    (child 2 s135 (by decide +kernel) (by decide +kernel))
    (child 2 s135 (by decide +kernel) (by decide +kernel))
    (child 3 s130 (by decide +kernel) (by decide +kernel))
    (child 4 s129 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s289 : Sheet r p 1 ![3,1,1,6,2] (4373/1213212) (0) (0) :=
  close
    (child 0 s153 (by decide +kernel) (by decide +kernel))
    (child 2 s136 (by decide +kernel) (by decide +kernel))
    (child 2 s136 (by decide +kernel) (by decide +kernel))
    (child 3 s131 (by decide +kernel) (by decide +kernel))
    (child 4 s130 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s290 : Sheet r p 1 ![3,1,2,2,5] (4/3003) (0) (0) :=
  close
    (child 0 s154 (by decide +kernel) (by decide +kernel))
    (child 1 s141 (by decide +kernel) (by decide +kernel))
    (child 3 s133 (by decide +kernel) (by decide +kernel))
    (child 3 s133 (by decide +kernel) (by decide +kernel))
    (child 4 s132 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s291 : Sheet r p 1 ![3,1,2,3,4] (-5659/3033030) (0) (0) :=
  close
    (child 0 s155 (by decide +kernel) (by decide +kernel))
    (child 1 s142 (by decide +kernel) (by decide +kernel))
    (child 2 s137 (by decide +kernel) (by decide +kernel))
    (child 3 s134 (by decide +kernel) (by decide +kernel))
    (child 4 s133 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s292 : Sheet r p 1 ![3,1,2,4,3] (-8413/2799720) (0) (0) :=
  close
    (child 0 s156 (by decide +kernel) (by decide +kernel))
    (child 1 s143 (by decide +kernel) (by decide +kernel))
    (child 2 s138 (by decide +kernel) (by decide +kernel))
    (child 3 s135 (by decide +kernel) (by decide +kernel))
    (child 4 s134 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s293 : Sheet r p 1 ![3,1,2,5,2] (2/1001) (1/117297180) (1/468720) :=
  close
    (child 0 s157 (by decide +kernel) (by decide +kernel))
    (child 1 s144 (by decide +kernel) (by decide +kernel))
    (child 2 s139 (by decide +kernel) (by decide +kernel))
    (child 3 s136 (by decide +kernel) (by decide +kernel))
    (child 4 s135 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s294 : Sheet r p 1 ![3,1,3,3,3] (27/5005) (0) (0) :=
  close
    (child 0 s158 (by decide +kernel) (by decide +kernel))
    (child 1 s145 (by decide +kernel) (by decide +kernel))
    (child 3 s138 (by decide +kernel) (by decide +kernel))
    (child 3 s138 (by decide +kernel) (by decide +kernel))
    (child 4 s137 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s295 : Sheet r p 1 ![3,1,3,4,2] (-719/254520) (-1/19549530) (1/468720) :=
  close
    (child 0 s159 (by decide +kernel) (by decide +kernel))
    (child 1 s146 (by decide +kernel) (by decide +kernel))
    (child 2 s140 (by decide +kernel) (by decide +kernel))
    (child 3 s139 (by decide +kernel) (by decide +kernel))
    (child 4 s138 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s296 : Sheet r p 1 ![3,2,2,2,4] (-8/2145) (0) (0) :=
  close
    (child 0 s160 (by decide +kernel) (by decide +kernel))
    (child 3 s142 (by decide +kernel) (by decide +kernel))
    (child 3 s142 (by decide +kernel) (by decide +kernel))
    (child 3 s142 (by decide +kernel) (by decide +kernel))
    (child 4 s141 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s297 : Sheet r p 1 ![3,2,2,3,3] (24/5005) (0) (0) :=
  close
    (child 0 s161 (by decide +kernel) (by decide +kernel))
    (child 2 s145 (by decide +kernel) (by decide +kernel))
    (child 2 s145 (by decide +kernel) (by decide +kernel))
    (child 3 s143 (by decide +kernel) (by decide +kernel))
    (child 4 s142 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s298 : Sheet r p 1 ![3,2,2,4,2] (-8/2145) (-1/35189154) (1/234360) :=
  close
    (child 0 s162 (by decide +kernel) (by decide +kernel))
    (child 2 s146 (by decide +kernel) (by decide +kernel))
    (child 2 s146 (by decide +kernel) (by decide +kernel))
    (child 3 s144 (by decide +kernel) (by decide +kernel))
    (child 4 s143 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s299 : Sheet r p 1 ![3,2,3,3,2] (24/5005) (1/13033020) (1/156240) :=
  close
    (child 0 s163 (by decide +kernel) (by decide +kernel))
    (child 1 s147 (by decide +kernel) (by decide +kernel))
    (child 3 s146 (by decide +kernel) (by decide +kernel))
    (child 3 s146 (by decide +kernel) (by decide +kernel))
    (child 4 s145 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s300 : Sheet r p 1 ![4,1,1,1,6] (-3/1001) (0) (0) :=
  close
    (child 0 s164 (by decide +kernel) (by decide +kernel))
    (child 3 s149 (by decide +kernel) (by decide +kernel))
    (child 3 s149 (by decide +kernel) (by decide +kernel))
    (child 3 s149 (by decide +kernel) (by decide +kernel))
    (child 4 s148 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s301 : Sheet r p 1 ![4,1,1,2,5] (-20/9009) (0) (0) :=
  close
    (child 0 s165 (by decide +kernel) (by decide +kernel))
    (child 2 s154 (by decide +kernel) (by decide +kernel))
    (child 2 s154 (by decide +kernel) (by decide +kernel))
    (child 3 s150 (by decide +kernel) (by decide +kernel))
    (child 4 s149 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s302 : Sheet r p 1 ![4,1,1,3,4] (116/59085) (0) (0) :=
  close
    (child 0 s166 (by decide +kernel) (by decide +kernel))
    (child 2 s155 (by decide +kernel) (by decide +kernel))
    (child 2 s155 (by decide +kernel) (by decide +kernel))
    (child 3 s151 (by decide +kernel) (by decide +kernel))
    (child 4 s150 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s303 : Sheet r p 1 ![4,1,1,4,3] (436/137865) (0) (0) :=
  close
    (child 0 s167 (by decide +kernel) (by decide +kernel))
    (child 2 s156 (by decide +kernel) (by decide +kernel))
    (child 2 s156 (by decide +kernel) (by decide +kernel))
    (child 3 s152 (by decide +kernel) (by decide +kernel))
    (child 4 s151 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s304 : Sheet r p 1 ![4,1,1,5,2] (-20/3003) (-1/19549530) (1/234360) :=
  close
    (child 0 s168 (by decide +kernel) (by decide +kernel))
    (child 2 s157 (by decide +kernel) (by decide +kernel))
    (child 2 s157 (by decide +kernel) (by decide +kernel))
    (child 3 s153 (by decide +kernel) (by decide +kernel))
    (child 4 s152 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s305 : Sheet r p 1 ![4,1,2,2,4] (9172/1516515) (0) (0) :=
  close
    (child 0 s169 (by decide +kernel) (by decide +kernel))
    (child 1 s160 (by decide +kernel) (by decide +kernel))
    (child 3 s155 (by decide +kernel) (by decide +kernel))
    (child 3 s155 (by decide +kernel) (by decide +kernel))
    (child 4 s154 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s306 : Sheet r p 1 ![4,1,2,3,3] (-51089/18198180) (0) (0) :=
  close
    (child 0 s170 (by decide +kernel) (by decide +kernel))
    (child 1 s161 (by decide +kernel) (by decide +kernel))
    (child 2 s158 (by decide +kernel) (by decide +kernel))
    (child 3 s156 (by decide +kernel) (by decide +kernel))
    (child 4 s155 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s307 : Sheet r p 1 ![4,1,2,4,2] (2060/303303) (8/87972885) (1/234360) :=
  close
    (child 0 s171 (by decide +kernel) (by decide +kernel))
    (child 1 s162 (by decide +kernel) (by decide +kernel))
    (child 2 s159 (by decide +kernel) (by decide +kernel))
    (child 3 s157 (by decide +kernel) (by decide +kernel))
    (child 4 s156 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s308 : Sheet r p 1 ![4,1,3,3,2] (-45737/18198180) (-1/19549530) (1/468720) :=
  close
    (child 0 s172 (by decide +kernel) (by decide +kernel))
    (child 1 s163 (by decide +kernel) (by decide +kernel))
    (child 3 s159 (by decide +kernel) (by decide +kernel))
    (child 3 s159 (by decide +kernel) (by decide +kernel))
    (child 4 s158 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s309 : Sheet r p 1 ![4,2,2,2,3] (-8/2145) (0) (0) :=
  close
    (child 0 s173 (by decide +kernel) (by decide +kernel))
    (child 3 s161 (by decide +kernel) (by decide +kernel))
    (child 3 s161 (by decide +kernel) (by decide +kernel))
    (child 3 s161 (by decide +kernel) (by decide +kernel))
    (child 4 s160 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s310 : Sheet r p 1 ![4,2,2,3,2] (-8/2145) (-1/35189154) (1/234360) :=
  close
    (child 0 s174 (by decide +kernel) (by decide +kernel))
    (child 2 s163 (by decide +kernel) (by decide +kernel))
    (child 2 s163 (by decide +kernel) (by decide +kernel))
    (child 3 s162 (by decide +kernel) (by decide +kernel))
    (child 4 s161 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s311 : Sheet r p 1 ![5,1,1,1,5] (5/1001) (0) (0) :=
  close
    (child 0 s175 (by decide +kernel) (by decide +kernel))
    (child 3 s165 (by decide +kernel) (by decide +kernel))
    (child 3 s165 (by decide +kernel) (by decide +kernel))
    (child 3 s165 (by decide +kernel) (by decide +kernel))
    (child 4 s164 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s312 : Sheet r p 1 ![5,1,1,2,4] (-1972/303303) (0) (0) :=
  close
    (child 0 s176 (by decide +kernel) (by decide +kernel))
    (child 2 s169 (by decide +kernel) (by decide +kernel))
    (child 2 s169 (by decide +kernel) (by decide +kernel))
    (child 3 s166 (by decide +kernel) (by decide +kernel))
    (child 4 s165 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s313 : Sheet r p 1 ![5,1,1,3,3] (-343/433290) (0) (0) :=
  close
    (child 0 s177 (by decide +kernel) (by decide +kernel))
    (child 2 s170 (by decide +kernel) (by decide +kernel))
    (child 2 s170 (by decide +kernel) (by decide +kernel))
    (child 3 s167 (by decide +kernel) (by decide +kernel))
    (child 4 s166 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s314 : Sheet r p 1 ![5,1,1,4,2] (-67436/13648635) (-1/19549530) (1/234360) :=
  close
    (child 0 s178 (by decide +kernel) (by decide +kernel))
    (child 2 s171 (by decide +kernel) (by decide +kernel))
    (child 2 s171 (by decide +kernel) (by decide +kernel))
    (child 3 s168 (by decide +kernel) (by decide +kernel))
    (child 4 s167 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s315 : Sheet r p 1 ![5,1,2,2,3] (18/9191) (0) (0) :=
  close
    (child 0 s179 (by decide +kernel) (by decide +kernel))
    (child 1 s173 (by decide +kernel) (by decide +kernel))
    (child 3 s170 (by decide +kernel) (by decide +kernel))
    (child 3 s170 (by decide +kernel) (by decide +kernel))
    (child 4 s169 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s316 : Sheet r p 1 ![5,1,2,3,2] (2524/1516515) (1/117297180) (1/468720) :=
  close
    (child 0 s180 (by decide +kernel) (by decide +kernel))
    (child 1 s174 (by decide +kernel) (by decide +kernel))
    (child 2 s172 (by decide +kernel) (by decide +kernel))
    (child 3 s171 (by decide +kernel) (by decide +kernel))
    (child 4 s170 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s317 : Sheet r p 1 ![5,2,2,2,2] (128/15015) (0) (0) :=
  close
    (child 0 s181 (by decide +kernel) (by decide +kernel))
    (child 3 s174 (by decide +kernel) (by decide +kernel))
    (child 3 s174 (by decide +kernel) (by decide +kernel))
    (child 3 s174 (by decide +kernel) (by decide +kernel))
    (child 4 s173 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s318 : Sheet r p 1 ![6,1,1,1,4] (4/1001) (0) (0) :=
  close
    (child 0 s182 (by decide +kernel) (by decide +kernel))
    (child 3 s176 (by decide +kernel) (by decide +kernel))
    (child 3 s176 (by decide +kernel) (by decide +kernel))
    (child 3 s176 (by decide +kernel) (by decide +kernel))
    (child 4 s175 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s319 : Sheet r p 1 ![6,1,1,2,3] (8101/1819818) (0) (0) :=
  close
    (child 0 s183 (by decide +kernel) (by decide +kernel))
    (child 2 s179 (by decide +kernel) (by decide +kernel))
    (child 2 s179 (by decide +kernel) (by decide +kernel))
    (child 3 s177 (by decide +kernel) (by decide +kernel))
    (child 4 s176 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s320 : Sheet r p 1 ![6,1,1,3,2] (116267/27297270) (0) (0) :=
  close
    (child 0 s184 (by decide +kernel) (by decide +kernel))
    (child 2 s180 (by decide +kernel) (by decide +kernel))
    (child 2 s180 (by decide +kernel) (by decide +kernel))
    (child 3 s178 (by decide +kernel) (by decide +kernel))
    (child 4 s177 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s321 : Sheet r p 1 ![6,1,2,2,2] (-4/455) (0) (0) :=
  close
    (child 0 s185 (by decide +kernel) (by decide +kernel))
    (child 1 s181 (by decide +kernel) (by decide +kernel))
    (child 3 s180 (by decide +kernel) (by decide +kernel))
    (child 3 s180 (by decide +kernel) (by decide +kernel))
    (child 4 s179 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s322 : Sheet r p 1 ![7,1,1,1,3] (-3559/216645) (0) (0) :=
  close
    (child 0 s186 (by decide +kernel) (by decide +kernel))
    (child 3 s183 (by decide +kernel) (by decide +kernel))
    (child 3 s183 (by decide +kernel) (by decide +kernel))
    (child 3 s183 (by decide +kernel) (by decide +kernel))
    (child 4 s182 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s323 : Sheet r p 1 ![7,1,1,2,2] (-108/72215) (0) (0) :=
  close
    (child 0 s187 (by decide +kernel) (by decide +kernel))
    (child 2 s185 (by decide +kernel) (by decide +kernel))
    (child 2 s185 (by decide +kernel) (by decide +kernel))
    (child 3 s184 (by decide +kernel) (by decide +kernel))
    (child 4 s183 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s324 : Sheet r p 1 ![8,1,1,1,2] (1/273) (0) (0) :=
  close
    (child 0 s188 (by decide +kernel) (by decide +kernel))
    (child 3 s187 (by decide +kernel) (by decide +kernel))
    (child 3 s187 (by decide +kernel) (by decide +kernel))
    (child 3 s187 (by decide +kernel) (by decide +kernel))
    (child 4 s186 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s325 : Sheet r p 2 ![0,1,1,1,9] (4352/7582575) (0) (0) :=
  close
    (child 0 s230 (by decide +kernel) (by decide +kernel))
    (child 3 s190 (by decide +kernel) (by decide +kernel))
    (child 3 s190 (by decide +kernel) (by decide +kernel))
    (child 3 s190 (by decide +kernel) (by decide +kernel))
    (child 4 s189 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s326 : Sheet r p 2 ![0,1,1,2,8] (-4478/22747725) (0) (0) :=
  close
    (child 0 s231 (by decide +kernel) (by decide +kernel))
    (child 2 s198 (by decide +kernel) (by decide +kernel))
    (child 2 s198 (by decide +kernel) (by decide +kernel))
    (child 3 s191 (by decide +kernel) (by decide +kernel))
    (child 4 s190 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s327 : Sheet r p 2 ![0,1,1,3,7] (-5042/7582575) (0) (0) :=
  close
    (child 0 s232 (by decide +kernel) (by decide +kernel))
    (child 2 s199 (by decide +kernel) (by decide +kernel))
    (child 2 s199 (by decide +kernel) (by decide +kernel))
    (child 3 s192 (by decide +kernel) (by decide +kernel))
    (child 4 s191 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s328 : Sheet r p 2 ![0,1,1,4,6] (-1462/2527525) (0) (0) :=
  close
    (child 0 s233 (by decide +kernel) (by decide +kernel))
    (child 2 s200 (by decide +kernel) (by decide +kernel))
    (child 2 s200 (by decide +kernel) (by decide +kernel))
    (child 3 s193 (by decide +kernel) (by decide +kernel))
    (child 4 s192 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s329 : Sheet r p 2 ![0,1,1,5,5] (6/5005) (0) (0) :=
  close
    (child 0 s234 (by decide +kernel) (by decide +kernel))
    (child 2 s201 (by decide +kernel) (by decide +kernel))
    (child 2 s201 (by decide +kernel) (by decide +kernel))
    (child 3 s194 (by decide +kernel) (by decide +kernel))
    (child 4 s193 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s330 : Sheet r p 2 ![0,1,1,6,4] (64/75075) (0) (0) :=
  close
    (child 0 s235 (by decide +kernel) (by decide +kernel))
    (child 2 s202 (by decide +kernel) (by decide +kernel))
    (child 2 s202 (by decide +kernel) (by decide +kernel))
    (child 3 s195 (by decide +kernel) (by decide +kernel))
    (child 4 s194 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s331 : Sheet r p 2 ![0,1,1,7,3] (-302/82719) (0) (0) :=
  close
    (child 0 s236 (by decide +kernel) (by decide +kernel))
    (child 2 s203 (by decide +kernel) (by decide +kernel))
    (child 2 s203 (by decide +kernel) (by decide +kernel))
    (child 3 s196 (by decide +kernel) (by decide +kernel))
    (child 4 s195 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s332 : Sheet r p 2 ![0,1,1,8,2] (232/229775) (0) (0) :=
  close
    (child 0 s237 (by decide +kernel) (by decide +kernel))
    (child 2 s204 (by decide +kernel) (by decide +kernel))
    (child 2 s204 (by decide +kernel) (by decide +kernel))
    (child 3 s197 (by decide +kernel) (by decide +kernel))
    (child 4 s196 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s333 : Sheet r p 2 ![0,1,2,2,7] (1216/7582575) (0) (0) :=
  close
    (child 0 s238 (by decide +kernel) (by decide +kernel))
    (child 1 s214 (by decide +kernel) (by decide +kernel))
    (child 3 s199 (by decide +kernel) (by decide +kernel))
    (child 3 s199 (by decide +kernel) (by decide +kernel))
    (child 4 s198 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s334 : Sheet r p 2 ![0,1,2,3,6] (1032/2527525) (0) (0) :=
  close
    (child 0 s239 (by decide +kernel) (by decide +kernel))
    (child 1 s215 (by decide +kernel) (by decide +kernel))
    (child 2 s205 (by decide +kernel) (by decide +kernel))
    (child 3 s200 (by decide +kernel) (by decide +kernel))
    (child 4 s199 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s335 : Sheet r p 2 ![0,1,2,4,5] (-248/1083225) (0) (0) :=
  close
    (child 0 s240 (by decide +kernel) (by decide +kernel))
    (child 1 s216 (by decide +kernel) (by decide +kernel))
    (child 2 s206 (by decide +kernel) (by decide +kernel))
    (child 3 s201 (by decide +kernel) (by decide +kernel))
    (child 4 s200 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s336 : Sheet r p 2 ![0,1,2,5,4] (-8/10725) (0) (0) :=
  close
    (child 0 s241 (by decide +kernel) (by decide +kernel))
    (child 1 s217 (by decide +kernel) (by decide +kernel))
    (child 2 s207 (by decide +kernel) (by decide +kernel))
    (child 3 s202 (by decide +kernel) (by decide +kernel))
    (child 4 s201 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s337 : Sheet r p 2 ![0,1,2,6,3] (45697/90990900) (0) (0) :=
  close
    (child 0 s242 (by decide +kernel) (by decide +kernel))
    (child 1 s218 (by decide +kernel) (by decide +kernel))
    (child 2 s208 (by decide +kernel) (by decide +kernel))
    (child 3 s203 (by decide +kernel) (by decide +kernel))
    (child 4 s202 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s338 : Sheet r p 2 ![0,1,2,7,2] (-8/25025) (0) (0) :=
  close
    (child 0 s243 (by decide +kernel) (by decide +kernel))
    (child 1 s219 (by decide +kernel) (by decide +kernel))
    (child 2 s209 (by decide +kernel) (by decide +kernel))
    (child 3 s204 (by decide +kernel) (by decide +kernel))
    (child 4 s203 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s339 : Sheet r p 2 ![0,1,3,3,5] (-8/194425) (0) (0) :=
  close
    (child 0 s244 (by decide +kernel) (by decide +kernel))
    (child 1 s220 (by decide +kernel) (by decide +kernel))
    (child 3 s206 (by decide +kernel) (by decide +kernel))
    (child 3 s206 (by decide +kernel) (by decide +kernel))
    (child 4 s205 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s340 : Sheet r p 2 ![0,1,3,4,4] (-526/22747725) (0) (0) :=
  close
    (child 0 s245 (by decide +kernel) (by decide +kernel))
    (child 1 s221 (by decide +kernel) (by decide +kernel))
    (child 2 s210 (by decide +kernel) (by decide +kernel))
    (child 3 s207 (by decide +kernel) (by decide +kernel))
    (child 4 s206 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s341 : Sheet r p 2 ![0,1,3,5,3] (1457/6066060) (0) (0) :=
  close
    (child 0 s246 (by decide +kernel) (by decide +kernel))
    (child 1 s222 (by decide +kernel) (by decide +kernel))
    (child 2 s211 (by decide +kernel) (by decide +kernel))
    (child 3 s208 (by decide +kernel) (by decide +kernel))
    (child 4 s207 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s342 : Sheet r p 2 ![0,1,3,6,2] (111091/272972700) (0) (0) :=
  close
    (child 0 s247 (by decide +kernel) (by decide +kernel))
    (child 1 s223 (by decide +kernel) (by decide +kernel))
    (child 2 s212 (by decide +kernel) (by decide +kernel))
    (child 3 s209 (by decide +kernel) (by decide +kernel))
    (child 4 s208 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s343 : Sheet r p 2 ![0,1,4,4,3] (-6088/22747725) (0) (0) :=
  close
    (child 0 s248 (by decide +kernel) (by decide +kernel))
    (child 1 s224 (by decide +kernel) (by decide +kernel))
    (child 3 s211 (by decide +kernel) (by decide +kernel))
    (child 3 s211 (by decide +kernel) (by decide +kernel))
    (child 4 s210 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s344 : Sheet r p 2 ![0,1,4,5,2] (-33224/68243175) (-1/146621475) (1/585900) :=
  close
    (child 0 s249 (by decide +kernel) (by decide +kernel))
    (child 1 s225 (by decide +kernel) (by decide +kernel))
    (child 2 s213 (by decide +kernel) (by decide +kernel))
    (child 3 s212 (by decide +kernel) (by decide +kernel))
    (child 4 s211 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s345 : Sheet r p 2 ![0,2,2,2,6] (184/75075) (0) (0) :=
  close
    (child 0 s250 (by decide +kernel) (by decide +kernel))
    (child 3 s215 (by decide +kernel) (by decide +kernel))
    (child 3 s215 (by decide +kernel) (by decide +kernel))
    (child 3 s215 (by decide +kernel) (by decide +kernel))
    (child 4 s214 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s346 : Sheet r p 2 ![0,2,2,3,5] (-3368/2527525) (0) (0) :=
  close
    (child 0 s251 (by decide +kernel) (by decide +kernel))
    (child 2 s220 (by decide +kernel) (by decide +kernel))
    (child 2 s220 (by decide +kernel) (by decide +kernel))
    (child 3 s216 (by decide +kernel) (by decide +kernel))
    (child 4 s215 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s347 : Sheet r p 2 ![0,2,2,4,4] (248/583275) (0) (0) :=
  close
    (child 0 s252 (by decide +kernel) (by decide +kernel))
    (child 2 s221 (by decide +kernel) (by decide +kernel))
    (child 2 s221 (by decide +kernel) (by decide +kernel))
    (child 3 s217 (by decide +kernel) (by decide +kernel))
    (child 4 s216 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s348 : Sheet r p 2 ![0,2,2,5,3] (-4/3575) (0) (0) :=
  close
    (child 0 s253 (by decide +kernel) (by decide +kernel))
    (child 2 s222 (by decide +kernel) (by decide +kernel))
    (child 2 s222 (by decide +kernel) (by decide +kernel))
    (child 3 s218 (by decide +kernel) (by decide +kernel))
    (child 4 s217 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s349 : Sheet r p 2 ![0,2,2,6,2] (184/75075) (0) (0) :=
  close
    (child 0 s254 (by decide +kernel) (by decide +kernel))
    (child 2 s223 (by decide +kernel) (by decide +kernel))
    (child 2 s223 (by decide +kernel) (by decide +kernel))
    (child 3 s219 (by decide +kernel) (by decide +kernel))
    (child 4 s218 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s350 : Sheet r p 2 ![0,2,3,3,4] (1737/2527525) (0) (0) :=
  close
    (child 0 s255 (by decide +kernel) (by decide +kernel))
    (child 1 s226 (by decide +kernel) (by decide +kernel))
    (child 3 s221 (by decide +kernel) (by decide +kernel))
    (child 3 s221 (by decide +kernel) (by decide +kernel))
    (child 4 s220 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s351 : Sheet r p 2 ![0,2,3,4,3] (11153/22747725) (0) (0) :=
  close
    (child 0 s256 (by decide +kernel) (by decide +kernel))
    (child 1 s227 (by decide +kernel) (by decide +kernel))
    (child 2 s224 (by decide +kernel) (by decide +kernel))
    (child 3 s222 (by decide +kernel) (by decide +kernel))
    (child 4 s221 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s352 : Sheet r p 2 ![0,2,3,5,2] (-1858/1516515) (1/293242950) (1/1171800) :=
  close
    (child 0 s257 (by decide +kernel) (by decide +kernel))
    (child 1 s228 (by decide +kernel) (by decide +kernel))
    (child 2 s225 (by decide +kernel) (by decide +kernel))
    (child 3 s223 (by decide +kernel) (by decide +kernel))
    (child 4 s222 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s353 : Sheet r p 2 ![0,2,4,4,2] (216/505505) (-4/439864425) (1/1171800) :=
  close
    (child 0 s258 (by decide +kernel) (by decide +kernel))
    (child 1 s229 (by decide +kernel) (by decide +kernel))
    (child 3 s225 (by decide +kernel) (by decide +kernel))
    (child 3 s225 (by decide +kernel) (by decide +kernel))
    (child 4 s224 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s354 : Sheet r p 2 ![0,3,3,3,3] (-18/25025) (0) (0) :=
  close
    (child 0 s259 (by decide +kernel) (by decide +kernel))
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 4 s226 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s355 : Sheet r p 2 ![0,3,3,4,2] (13571/22747725) (1/195495300) (1/1171800) :=
  close
    (child 0 s260 (by decide +kernel) (by decide +kernel))
    (child 2 s229 (by decide +kernel) (by decide +kernel))
    (child 2 s229 (by decide +kernel) (by decide +kernel))
    (child 3 s228 (by decide +kernel) (by decide +kernel))
    (child 4 s227 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s356 : Sheet r p 2 ![1,1,1,1,8] (-2638/2527525) (0) (0) :=
  close
    (child 0 s261 (by decide +kernel) (by decide +kernel))
    (child 3 s231 (by decide +kernel) (by decide +kernel))
    (child 3 s231 (by decide +kernel) (by decide +kernel))
    (child 3 s231 (by decide +kernel) (by decide +kernel))
    (child 4 s230 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s357 : Sheet r p 2 ![1,1,1,2,7] (17774/22747725) (0) (0) :=
  close
    (child 0 s262 (by decide +kernel) (by decide +kernel))
    (child 2 s238 (by decide +kernel) (by decide +kernel))
    (child 2 s238 (by decide +kernel) (by decide +kernel))
    (child 3 s232 (by decide +kernel) (by decide +kernel))
    (child 4 s231 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s358 : Sheet r p 2 ![1,1,1,3,6] (8/6825) (0) (0) :=
  close
    (child 0 s263 (by decide +kernel) (by decide +kernel))
    (child 2 s239 (by decide +kernel) (by decide +kernel))
    (child 2 s239 (by decide +kernel) (by decide +kernel))
    (child 3 s233 (by decide +kernel) (by decide +kernel))
    (child 4 s232 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s359 : Sheet r p 2 ![1,1,1,4,5] (-2/2145) (0) (0) :=
  close
    (child 0 s264 (by decide +kernel) (by decide +kernel))
    (child 2 s240 (by decide +kernel) (by decide +kernel))
    (child 2 s240 (by decide +kernel) (by decide +kernel))
    (child 3 s234 (by decide +kernel) (by decide +kernel))
    (child 4 s233 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s360 : Sheet r p 2 ![1,1,1,5,4] (-1/455) (0) (0) :=
  close
    (child 0 s265 (by decide +kernel) (by decide +kernel))
    (child 2 s241 (by decide +kernel) (by decide +kernel))
    (child 2 s241 (by decide +kernel) (by decide +kernel))
    (child 3 s235 (by decide +kernel) (by decide +kernel))
    (child 4 s234 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s361 : Sheet r p 2 ![1,1,1,6,3] (4132/4549545) (0) (0) :=
  close
    (child 0 s266 (by decide +kernel) (by decide +kernel))
    (child 2 s242 (by decide +kernel) (by decide +kernel))
    (child 2 s242 (by decide +kernel) (by decide +kernel))
    (child 3 s236 (by decide +kernel) (by decide +kernel))
    (child 4 s235 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s362 : Sheet r p 2 ![1,1,1,7,2] (-16496/22747725) (0) (0) :=
  close
    (child 0 s267 (by decide +kernel) (by decide +kernel))
    (child 2 s243 (by decide +kernel) (by decide +kernel))
    (child 2 s243 (by decide +kernel) (by decide +kernel))
    (child 3 s237 (by decide +kernel) (by decide +kernel))
    (child 4 s236 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s363 : Sheet r p 2 ![1,1,2,2,6] (-3748/2527525) (0) (0) :=
  close
    (child 0 s268 (by decide +kernel) (by decide +kernel))
    (child 1 s250 (by decide +kernel) (by decide +kernel))
    (child 3 s239 (by decide +kernel) (by decide +kernel))
    (child 3 s239 (by decide +kernel) (by decide +kernel))
    (child 4 s238 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s364 : Sheet r p 2 ![1,1,2,3,5] (284/1083225) (0) (0) :=
  close
    (child 0 s269 (by decide +kernel) (by decide +kernel))
    (child 1 s251 (by decide +kernel) (by decide +kernel))
    (child 2 s244 (by decide +kernel) (by decide +kernel))
    (child 3 s240 (by decide +kernel) (by decide +kernel))
    (child 4 s239 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s365 : Sheet r p 2 ![1,1,2,4,4] (3592/3249675) (0) (0) :=
  close
    (child 0 s270 (by decide +kernel) (by decide +kernel))
    (child 1 s252 (by decide +kernel) (by decide +kernel))
    (child 2 s245 (by decide +kernel) (by decide +kernel))
    (child 3 s241 (by decide +kernel) (by decide +kernel))
    (child 4 s240 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s366 : Sheet r p 2 ![1,1,2,5,3] (137/999900) (0) (0) :=
  close
    (child 0 s271 (by decide +kernel) (by decide +kernel))
    (child 1 s253 (by decide +kernel) (by decide +kernel))
    (child 2 s246 (by decide +kernel) (by decide +kernel))
    (child 3 s242 (by decide +kernel) (by decide +kernel))
    (child 4 s241 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s367 : Sheet r p 2 ![1,1,2,6,2] (-457669/272972700) (0) (0) :=
  close
    (child 0 s272 (by decide +kernel) (by decide +kernel))
    (child 1 s254 (by decide +kernel) (by decide +kernel))
    (child 2 s247 (by decide +kernel) (by decide +kernel))
    (child 3 s243 (by decide +kernel) (by decide +kernel))
    (child 4 s242 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s368 : Sheet r p 2 ![1,1,3,3,4] (-838/1749825) (0) (0) :=
  close
    (child 0 s273 (by decide +kernel) (by decide +kernel))
    (child 1 s255 (by decide +kernel) (by decide +kernel))
    (child 3 s245 (by decide +kernel) (by decide +kernel))
    (child 3 s245 (by decide +kernel) (by decide +kernel))
    (child 4 s244 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s369 : Sheet r p 2 ![1,1,3,4,3] (-51/229775) (0) (0) :=
  close
    (child 0 s274 (by decide +kernel) (by decide +kernel))
    (child 1 s256 (by decide +kernel) (by decide +kernel))
    (child 2 s248 (by decide +kernel) (by decide +kernel))
    (child 3 s246 (by decide +kernel) (by decide +kernel))
    (child 4 s245 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s370 : Sheet r p 2 ![1,1,3,5,2] (5749/20997900) (-1/146621475) (1/585900) :=
  close
    (child 0 s275 (by decide +kernel) (by decide +kernel))
    (child 1 s257 (by decide +kernel) (by decide +kernel))
    (child 2 s249 (by decide +kernel) (by decide +kernel))
    (child 3 s247 (by decide +kernel) (by decide +kernel))
    (child 4 s246 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s371 : Sheet r p 2 ![1,1,4,4,2] (6824/6203925) (1/62837775) (1/292950) :=
  close
    (child 0 s276 (by decide +kernel) (by decide +kernel))
    (child 1 s258 (by decide +kernel) (by decide +kernel))
    (child 3 s249 (by decide +kernel) (by decide +kernel))
    (child 3 s249 (by decide +kernel) (by decide +kernel))
    (child 4 s248 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s372 : Sheet r p 2 ![1,2,2,2,5] (6256/7582575) (0) (0) :=
  close
    (child 0 s277 (by decide +kernel) (by decide +kernel))
    (child 3 s251 (by decide +kernel) (by decide +kernel))
    (child 3 s251 (by decide +kernel) (by decide +kernel))
    (child 3 s251 (by decide +kernel) (by decide +kernel))
    (child 4 s250 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s373 : Sheet r p 2 ![1,2,2,3,4] (-653/7582575) (0) (0) :=
  close
    (child 0 s278 (by decide +kernel) (by decide +kernel))
    (child 2 s255 (by decide +kernel) (by decide +kernel))
    (child 2 s255 (by decide +kernel) (by decide +kernel))
    (child 3 s252 (by decide +kernel) (by decide +kernel))
    (child 4 s251 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s374 : Sheet r p 2 ![1,2,2,4,3] (-4009/22747725) (0) (0) :=
  close
    (child 0 s279 (by decide +kernel) (by decide +kernel))
    (child 2 s256 (by decide +kernel) (by decide +kernel))
    (child 2 s256 (by decide +kernel) (by decide +kernel))
    (child 3 s253 (by decide +kernel) (by decide +kernel))
    (child 4 s252 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s375 : Sheet r p 2 ![1,2,2,5,2] (1576/1516515) (1/293242950) (1/1171800) :=
  close
    (child 0 s280 (by decide +kernel) (by decide +kernel))
    (child 2 s257 (by decide +kernel) (by decide +kernel))
    (child 2 s257 (by decide +kernel) (by decide +kernel))
    (child 3 s254 (by decide +kernel) (by decide +kernel))
    (child 4 s253 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s376 : Sheet r p 2 ![1,2,3,3,3] (21577/45495450) (0) (0) :=
  close
    (child 0 s281 (by decide +kernel) (by decide +kernel))
    (child 1 s259 (by decide +kernel) (by decide +kernel))
    (child 3 s256 (by decide +kernel) (by decide +kernel))
    (child 3 s256 (by decide +kernel) (by decide +kernel))
    (child 4 s255 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s377 : Sheet r p 2 ![1,2,3,4,2] (-797/4549545) (1/251351100) (1/390600) :=
  close
    (child 0 s282 (by decide +kernel) (by decide +kernel))
    (child 1 s260 (by decide +kernel) (by decide +kernel))
    (child 2 s258 (by decide +kernel) (by decide +kernel))
    (child 3 s257 (by decide +kernel) (by decide +kernel))
    (child 4 s256 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s378 : Sheet r p 2 ![1,3,3,3,2] (8117/15165150) (-1/65165100) (1/390600) :=
  close
    (child 0 s283 (by decide +kernel) (by decide +kernel))
    (child 3 s260 (by decide +kernel) (by decide +kernel))
    (child 3 s260 (by decide +kernel) (by decide +kernel))
    (child 3 s260 (by decide +kernel) (by decide +kernel))
    (child 4 s259 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s379 : Sheet r p 2 ![2,1,1,1,7] (4658/7582575) (0) (0) :=
  close
    (child 0 s284 (by decide +kernel) (by decide +kernel))
    (child 3 s262 (by decide +kernel) (by decide +kernel))
    (child 3 s262 (by decide +kernel) (by decide +kernel))
    (child 3 s262 (by decide +kernel) (by decide +kernel))
    (child 4 s261 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s380 : Sheet r p 2 ![2,1,1,2,6] (-2564/1749825) (0) (0) :=
  close
    (child 0 s285 (by decide +kernel) (by decide +kernel))
    (child 2 s268 (by decide +kernel) (by decide +kernel))
    (child 2 s268 (by decide +kernel) (by decide +kernel))
    (child 3 s263 (by decide +kernel) (by decide +kernel))
    (child 4 s262 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s381 : Sheet r p 2 ![2,1,1,3,5] (2488/7582575) (0) (0) :=
  close
    (child 0 s286 (by decide +kernel) (by decide +kernel))
    (child 2 s269 (by decide +kernel) (by decide +kernel))
    (child 2 s269 (by decide +kernel) (by decide +kernel))
    (child 3 s264 (by decide +kernel) (by decide +kernel))
    (child 4 s263 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s382 : Sheet r p 2 ![2,1,1,4,4] (23644/22747725) (0) (0) :=
  close
    (child 0 s287 (by decide +kernel) (by decide +kernel))
    (child 2 s270 (by decide +kernel) (by decide +kernel))
    (child 2 s270 (by decide +kernel) (by decide +kernel))
    (child 3 s265 (by decide +kernel) (by decide +kernel))
    (child 4 s264 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s383 : Sheet r p 2 ![2,1,1,5,3] (307/1166550) (0) (0) :=
  close
    (child 0 s288 (by decide +kernel) (by decide +kernel))
    (child 2 s271 (by decide +kernel) (by decide +kernel))
    (child 2 s271 (by decide +kernel) (by decide +kernel))
    (child 3 s266 (by decide +kernel) (by decide +kernel))
    (child 4 s265 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s384 : Sheet r p 2 ![2,1,1,6,2] (-8777/5055050) (0) (0) :=
  close
    (child 0 s289 (by decide +kernel) (by decide +kernel))
    (child 2 s272 (by decide +kernel) (by decide +kernel))
    (child 2 s272 (by decide +kernel) (by decide +kernel))
    (child 3 s267 (by decide +kernel) (by decide +kernel))
    (child 4 s266 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s385 : Sheet r p 2 ![2,1,2,2,5] (496/689325) (0) (0) :=
  close
    (child 0 s290 (by decide +kernel) (by decide +kernel))
    (child 1 s277 (by decide +kernel) (by decide +kernel))
    (child 3 s269 (by decide +kernel) (by decide +kernel))
    (child 3 s269 (by decide +kernel) (by decide +kernel))
    (child 4 s268 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s386 : Sheet r p 2 ![2,1,2,3,4] (-29/1083225) (0) (0) :=
  close
    (child 0 s291 (by decide +kernel) (by decide +kernel))
    (child 1 s278 (by decide +kernel) (by decide +kernel))
    (child 2 s273 (by decide +kernel) (by decide +kernel))
    (child 3 s270 (by decide +kernel) (by decide +kernel))
    (child 4 s269 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s387 : Sheet r p 2 ![2,1,2,4,3] (-2591/8271900) (0) (0) :=
  close
    (child 0 s292 (by decide +kernel) (by decide +kernel))
    (child 1 s279 (by decide +kernel) (by decide +kernel))
    (child 2 s274 (by decide +kernel) (by decide +kernel))
    (child 3 s271 (by decide +kernel) (by decide +kernel))
    (child 4 s270 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s388 : Sheet r p 2 ![2,1,2,5,2] (8413/7582575) (1/293242950) (1/1171800) :=
  close
    (child 0 s293 (by decide +kernel) (by decide +kernel))
    (child 1 s280 (by decide +kernel) (by decide +kernel))
    (child 2 s275 (by decide +kernel) (by decide +kernel))
    (child 3 s272 (by decide +kernel) (by decide +kernel))
    (child 4 s271 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s389 : Sheet r p 2 ![2,1,3,3,3] (9973/18198180) (0) (0) :=
  close
    (child 0 s294 (by decide +kernel) (by decide +kernel))
    (child 1 s281 (by decide +kernel) (by decide +kernel))
    (child 3 s274 (by decide +kernel) (by decide +kernel))
    (child 3 s274 (by decide +kernel) (by decide +kernel))
    (child 4 s273 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s390 : Sheet r p 2 ![2,1,3,4,2] (-2993/18198180) (1/251351100) (1/390600) :=
  close
    (child 0 s295 (by decide +kernel) (by decide +kernel))
    (child 1 s282 (by decide +kernel) (by decide +kernel))
    (child 2 s276 (by decide +kernel) (by decide +kernel))
    (child 3 s275 (by decide +kernel) (by decide +kernel))
    (child 4 s274 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s391 : Sheet r p 2 ![2,2,2,2,4] (-32/25025) (0) (0) :=
  close
    (child 0 s296 (by decide +kernel) (by decide +kernel))
    (child 3 s278 (by decide +kernel) (by decide +kernel))
    (child 3 s278 (by decide +kernel) (by decide +kernel))
    (child 3 s278 (by decide +kernel) (by decide +kernel))
    (child 4 s277 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s392 : Sheet r p 2 ![2,2,2,3,3] (8/5775) (0) (0) :=
  close
    (child 0 s297 (by decide +kernel) (by decide +kernel))
    (child 2 s281 (by decide +kernel) (by decide +kernel))
    (child 2 s281 (by decide +kernel) (by decide +kernel))
    (child 3 s279 (by decide +kernel) (by decide +kernel))
    (child 4 s278 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s393 : Sheet r p 2 ![2,2,2,4,2] (-32/25025) (-1/58648590) (1/390600) :=
  close
    (child 0 s298 (by decide +kernel) (by decide +kernel))
    (child 2 s282 (by decide +kernel) (by decide +kernel))
    (child 2 s282 (by decide +kernel) (by decide +kernel))
    (child 3 s280 (by decide +kernel) (by decide +kernel))
    (child 4 s279 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s394 : Sheet r p 2 ![2,2,3,3,2] (8/5775) (17/879728850) (1/234360) :=
  close
    (child 0 s299 (by decide +kernel) (by decide +kernel))
    (child 1 s283 (by decide +kernel) (by decide +kernel))
    (child 3 s282 (by decide +kernel) (by decide +kernel))
    (child 3 s282 (by decide +kernel) (by decide +kernel))
    (child 4 s281 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s395 : Sheet r p 2 ![3,1,1,1,6] (8/6825) (0) (0) :=
  close
    (child 0 s300 (by decide +kernel) (by decide +kernel))
    (child 3 s285 (by decide +kernel) (by decide +kernel))
    (child 3 s285 (by decide +kernel) (by decide +kernel))
    (child 3 s285 (by decide +kernel) (by decide +kernel))
    (child 4 s284 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s396 : Sheet r p 2 ![3,1,1,2,5] (64/225225) (0) (0) :=
  close
    (child 0 s301 (by decide +kernel) (by decide +kernel))
    (child 2 s290 (by decide +kernel) (by decide +kernel))
    (child 2 s290 (by decide +kernel) (by decide +kernel))
    (child 3 s286 (by decide +kernel) (by decide +kernel))
    (child 4 s285 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s397 : Sheet r p 2 ![3,1,1,3,4] (-1897/3249675) (0) (0) :=
  close
    (child 0 s302 (by decide +kernel) (by decide +kernel))
    (child 2 s291 (by decide +kernel) (by decide +kernel))
    (child 2 s291 (by decide +kernel) (by decide +kernel))
    (child 3 s287 (by decide +kernel) (by decide +kernel))
    (child 4 s286 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s398 : Sheet r p 2 ![3,1,1,4,3] (-2503/15165150) (0) (0) :=
  close
    (child 0 s303 (by decide +kernel) (by decide +kernel))
    (child 2 s292 (by decide +kernel) (by decide +kernel))
    (child 2 s292 (by decide +kernel) (by decide +kernel))
    (child 3 s288 (by decide +kernel) (by decide +kernel))
    (child 4 s287 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s399 : Sheet r p 2 ![3,1,1,5,2] (307/1166550) (-1/146621475) (1/585900) :=
  close
    (child 0 s304 (by decide +kernel) (by decide +kernel))
    (child 2 s293 (by decide +kernel) (by decide +kernel))
    (child 2 s293 (by decide +kernel) (by decide +kernel))
    (child 3 s289 (by decide +kernel) (by decide +kernel))
    (child 4 s288 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s400 : Sheet r p 2 ![3,1,2,2,4] (-41/2527525) (0) (0) :=
  close
    (child 0 s305 (by decide +kernel) (by decide +kernel))
    (child 1 s296 (by decide +kernel) (by decide +kernel))
    (child 3 s291 (by decide +kernel) (by decide +kernel))
    (child 3 s291 (by decide +kernel) (by decide +kernel))
    (child 4 s290 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s401 : Sheet r p 2 ![3,1,2,3,3] (91417/181981800) (0) (0) :=
  close
    (child 0 s306 (by decide +kernel) (by decide +kernel))
    (child 1 s297 (by decide +kernel) (by decide +kernel))
    (child 2 s294 (by decide +kernel) (by decide +kernel))
    (child 3 s292 (by decide +kernel) (by decide +kernel))
    (child 4 s291 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s402 : Sheet r p 2 ![3,1,2,4,2] (-2801/18198180) (1/251351100) (1/390600) :=
  close
    (child 0 s307 (by decide +kernel) (by decide +kernel))
    (child 1 s298 (by decide +kernel) (by decide +kernel))
    (child 2 s295 (by decide +kernel) (by decide +kernel))
    (child 3 s293 (by decide +kernel) (by decide +kernel))
    (child 4 s292 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s403 : Sheet r p 2 ![3,1,3,3,2] (2049/5055050) (-1/65165100) (1/390600) :=
  close
    (child 0 s308 (by decide +kernel) (by decide +kernel))
    (child 1 s299 (by decide +kernel) (by decide +kernel))
    (child 3 s295 (by decide +kernel) (by decide +kernel))
    (child 3 s295 (by decide +kernel) (by decide +kernel))
    (child 4 s294 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s404 : Sheet r p 2 ![3,2,2,2,3] (8/5775) (0) (0) :=
  close
    (child 0 s309 (by decide +kernel) (by decide +kernel))
    (child 3 s297 (by decide +kernel) (by decide +kernel))
    (child 3 s297 (by decide +kernel) (by decide +kernel))
    (child 3 s297 (by decide +kernel) (by decide +kernel))
    (child 4 s296 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s405 : Sheet r p 2 ![3,2,2,3,2] (8/5775) (17/879728850) (1/234360) :=
  close
    (child 0 s310 (by decide +kernel) (by decide +kernel))
    (child 2 s299 (by decide +kernel) (by decide +kernel))
    (child 2 s299 (by decide +kernel) (by decide +kernel))
    (child 3 s298 (by decide +kernel) (by decide +kernel))
    (child 4 s297 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s406 : Sheet r p 2 ![4,1,1,1,5] (-2/2145) (0) (0) :=
  close
    (child 0 s311 (by decide +kernel) (by decide +kernel))
    (child 3 s301 (by decide +kernel) (by decide +kernel))
    (child 3 s301 (by decide +kernel) (by decide +kernel))
    (child 3 s301 (by decide +kernel) (by decide +kernel))
    (child 4 s300 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s407 : Sheet r p 2 ![4,1,1,2,4] (1868/1749825) (0) (0) :=
  close
    (child 0 s312 (by decide +kernel) (by decide +kernel))
    (child 2 s305 (by decide +kernel) (by decide +kernel))
    (child 2 s305 (by decide +kernel) (by decide +kernel))
    (child 3 s302 (by decide +kernel) (by decide +kernel))
    (child 4 s301 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s408 : Sheet r p 2 ![4,1,1,3,3] (-1942/7582575) (0) (0) :=
  close
    (child 0 s313 (by decide +kernel) (by decide +kernel))
    (child 2 s306 (by decide +kernel) (by decide +kernel))
    (child 2 s306 (by decide +kernel) (by decide +kernel))
    (child 3 s303 (by decide +kernel) (by decide +kernel))
    (child 4 s302 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s409 : Sheet r p 2 ![4,1,1,4,2] (70228/68243175) (1/62837775) (1/292950) :=
  close
    (child 0 s314 (by decide +kernel) (by decide +kernel))
    (child 2 s307 (by decide +kernel) (by decide +kernel))
    (child 2 s307 (by decide +kernel) (by decide +kernel))
    (child 3 s304 (by decide +kernel) (by decide +kernel))
    (child 4 s303 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s410 : Sheet r p 2 ![4,1,2,2,3] (-1739/6499350) (0) (0) :=
  close
    (child 0 s315 (by decide +kernel) (by decide +kernel))
    (child 1 s309 (by decide +kernel) (by decide +kernel))
    (child 3 s306 (by decide +kernel) (by decide +kernel))
    (child 3 s306 (by decide +kernel) (by decide +kernel))
    (child 4 s305 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s411 : Sheet r p 2 ![4,1,2,3,2] (-1081/9099090) (1/251351100) (1/390600) :=
  close
    (child 0 s316 (by decide +kernel) (by decide +kernel))
    (child 1 s310 (by decide +kernel) (by decide +kernel))
    (child 2 s308 (by decide +kernel) (by decide +kernel))
    (child 3 s307 (by decide +kernel) (by decide +kernel))
    (child 4 s306 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s412 : Sheet r p 2 ![4,2,2,2,2] (-32/25025) (-1/58648590) (1/390600) :=
  close
    (child 0 s317 (by decide +kernel) (by decide +kernel))
    (child 3 s310 (by decide +kernel) (by decide +kernel))
    (child 3 s310 (by decide +kernel) (by decide +kernel))
    (child 3 s310 (by decide +kernel) (by decide +kernel))
    (child 4 s309 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s413 : Sheet r p 2 ![5,1,1,1,4] (-1063/505505) (0) (0) :=
  close
    (child 0 s318 (by decide +kernel) (by decide +kernel))
    (child 3 s312 (by decide +kernel) (by decide +kernel))
    (child 3 s312 (by decide +kernel) (by decide +kernel))
    (child 3 s312 (by decide +kernel) (by decide +kernel))
    (child 4 s311 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s414 : Sheet r p 2 ![5,1,1,2,3] (4891/22747725) (0) (0) :=
  close
    (child 0 s319 (by decide +kernel) (by decide +kernel))
    (child 2 s315 (by decide +kernel) (by decide +kernel))
    (child 2 s315 (by decide +kernel) (by decide +kernel))
    (child 3 s313 (by decide +kernel) (by decide +kernel))
    (child 4 s312 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s415 : Sheet r p 2 ![5,1,1,3,2] (1013/2729727) (-1/146621475) (1/585900) :=
  close
    (child 0 s320 (by decide +kernel) (by decide +kernel))
    (child 2 s316 (by decide +kernel) (by decide +kernel))
    (child 2 s316 (by decide +kernel) (by decide +kernel))
    (child 3 s314 (by decide +kernel) (by decide +kernel))
    (child 4 s313 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s416 : Sheet r p 2 ![5,1,2,2,2] (2538/2527525) (1/293242950) (1/1171800) :=
  close
    (child 0 s321 (by decide +kernel) (by decide +kernel))
    (child 1 s317 (by decide +kernel) (by decide +kernel))
    (child 3 s316 (by decide +kernel) (by decide +kernel))
    (child 3 s316 (by decide +kernel) (by decide +kernel))
    (child 4 s315 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s417 : Sheet r p 2 ![6,1,1,1,3] (933/5055050) (0) (0) :=
  close
    (child 0 s322 (by decide +kernel) (by decide +kernel))
    (child 3 s319 (by decide +kernel) (by decide +kernel))
    (child 3 s319 (by decide +kernel) (by decide +kernel))
    (child 3 s319 (by decide +kernel) (by decide +kernel))
    (child 4 s318 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s418 : Sheet r p 2 ![6,1,1,2,2] (-141497/68243175) (0) (0) :=
  close
    (child 0 s323 (by decide +kernel) (by decide +kernel))
    (child 2 s321 (by decide +kernel) (by decide +kernel))
    (child 2 s321 (by decide +kernel) (by decide +kernel))
    (child 3 s320 (by decide +kernel) (by decide +kernel))
    (child 4 s319 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s419 : Sheet r p 2 ![7,1,1,1,2] (-26162/7582575) (0) (0) :=
  close
    (child 0 s324 (by decide +kernel) (by decide +kernel))
    (child 3 s323 (by decide +kernel) (by decide +kernel))
    (child 3 s323 (by decide +kernel) (by decide +kernel))
    (child 3 s323 (by decide +kernel) (by decide +kernel))
    (child 4 s322 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s420 : Sheet r p 3 ![0,1,1,1,8] (-536/2527525) (0) (0) :=
  close
    (child 0 s356 (by decide +kernel) (by decide +kernel))
    (child 3 s326 (by decide +kernel) (by decide +kernel))
    (child 3 s326 (by decide +kernel) (by decide +kernel))
    (child 3 s326 (by decide +kernel) (by decide +kernel))
    (child 4 s325 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s421 : Sheet r p 3 ![0,1,1,2,7] (1822/37912875) (0) (0) :=
  close
    (child 0 s357 (by decide +kernel) (by decide +kernel))
    (child 2 s333 (by decide +kernel) (by decide +kernel))
    (child 2 s333 (by decide +kernel) (by decide +kernel))
    (child 3 s327 (by decide +kernel) (by decide +kernel))
    (child 4 s326 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s422 : Sheet r p 3 ![0,1,1,3,6] (1884/12637625) (0) (0) :=
  close
    (child 0 s358 (by decide +kernel) (by decide +kernel))
    (child 2 s334 (by decide +kernel) (by decide +kernel))
    (child 2 s334 (by decide +kernel) (by decide +kernel))
    (child 3 s328 (by decide +kernel) (by decide +kernel))
    (child 4 s327 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s423 : Sheet r p 3 ![0,1,1,4,5] (-278/1805375) (0) (0) :=
  close
    (child 0 s359 (by decide +kernel) (by decide +kernel))
    (child 2 s335 (by decide +kernel) (by decide +kernel))
    (child 2 s335 (by decide +kernel) (by decide +kernel))
    (child 3 s329 (by decide +kernel) (by decide +kernel))
    (child 4 s328 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s424 : Sheet r p 3 ![0,1,1,5,4] (-41/125125) (0) (0) :=
  close
    (child 0 s360 (by decide +kernel) (by decide +kernel))
    (child 2 s336 (by decide +kernel) (by decide +kernel))
    (child 2 s336 (by decide +kernel) (by decide +kernel))
    (child 3 s330 (by decide +kernel) (by decide +kernel))
    (child 4 s329 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s425 : Sheet r p 3 ![0,1,1,6,3] (-19/107250) (0) (0) :=
  close
    (child 0 s361 (by decide +kernel) (by decide +kernel))
    (child 2 s337 (by decide +kernel) (by decide +kernel))
    (child 2 s337 (by decide +kernel) (by decide +kernel))
    (child 3 s331 (by decide +kernel) (by decide +kernel))
    (child 4 s330 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s426 : Sheet r p 3 ![0,1,1,7,2] (-30374/37912875) (0) (0) :=
  close
    (child 0 s362 (by decide +kernel) (by decide +kernel))
    (child 2 s338 (by decide +kernel) (by decide +kernel))
    (child 2 s338 (by decide +kernel) (by decide +kernel))
    (child 3 s332 (by decide +kernel) (by decide +kernel))
    (child 4 s331 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s427 : Sheet r p 3 ![0,1,2,2,6] (4916/12637625) (0) (0) :=
  close
    (child 0 s363 (by decide +kernel) (by decide +kernel))
    (child 1 s345 (by decide +kernel) (by decide +kernel))
    (child 3 s334 (by decide +kernel) (by decide +kernel))
    (child 3 s334 (by decide +kernel) (by decide +kernel))
    (child 4 s333 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s428 : Sheet r p 3 ![0,1,2,3,5] (-2356/12637625) (0) (0) :=
  close
    (child 0 s364 (by decide +kernel) (by decide +kernel))
    (child 1 s346 (by decide +kernel) (by decide +kernel))
    (child 2 s339 (by decide +kernel) (by decide +kernel))
    (child 3 s335 (by decide +kernel) (by decide +kernel))
    (child 4 s334 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s429 : Sheet r p 3 ![0,1,2,4,4] (1346/12637625) (0) (0) :=
  close
    (child 0 s365 (by decide +kernel) (by decide +kernel))
    (child 1 s347 (by decide +kernel) (by decide +kernel))
    (child 2 s340 (by decide +kernel) (by decide +kernel))
    (child 3 s336 (by decide +kernel) (by decide +kernel))
    (child 4 s335 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s430 : Sheet r p 3 ![0,1,2,5,3] (-209/1060500) (0) (0) :=
  close
    (child 0 s366 (by decide +kernel) (by decide +kernel))
    (child 1 s348 (by decide +kernel) (by decide +kernel))
    (child 2 s341 (by decide +kernel) (by decide +kernel))
    (child 3 s337 (by decide +kernel) (by decide +kernel))
    (child 4 s336 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s431 : Sheet r p 3 ![0,1,2,6,2] (11281/41359500) (0) (0) :=
  close
    (child 0 s367 (by decide +kernel) (by decide +kernel))
    (child 1 s349 (by decide +kernel) (by decide +kernel))
    (child 2 s342 (by decide +kernel) (by decide +kernel))
    (child 3 s338 (by decide +kernel) (by decide +kernel))
    (child 4 s337 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s432 : Sheet r p 3 ![0,1,3,3,4] (131/5416125) (0) (0) :=
  close
    (child 0 s368 (by decide +kernel) (by decide +kernel))
    (child 1 s350 (by decide +kernel) (by decide +kernel))
    (child 3 s340 (by decide +kernel) (by decide +kernel))
    (child 3 s340 (by decide +kernel) (by decide +kernel))
    (child 4 s339 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s433 : Sheet r p 3 ![0,1,3,4,3] (1321/30330300) (0) (0) :=
  close
    (child 0 s369 (by decide +kernel) (by decide +kernel))
    (child 1 s351 (by decide +kernel) (by decide +kernel))
    (child 2 s343 (by decide +kernel) (by decide +kernel))
    (child 3 s341 (by decide +kernel) (by decide +kernel))
    (child 4 s340 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s434 : Sheet r p 3 ![0,1,3,5,2] (-791/4999500) (-1/488738250) (1/1171800) :=
  close
    (child 0 s370 (by decide +kernel) (by decide +kernel))
    (child 1 s352 (by decide +kernel) (by decide +kernel))
    (child 2 s344 (by decide +kernel) (by decide +kernel))
    (child 3 s342 (by decide +kernel) (by decide +kernel))
    (child 4 s341 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s435 : Sheet r p 3 ![0,1,4,4,2] (2168/37912875) (-1/733107375) (1/651000) :=
  close
    (child 0 s371 (by decide +kernel) (by decide +kernel))
    (child 1 s353 (by decide +kernel) (by decide +kernel))
    (child 3 s344 (by decide +kernel) (by decide +kernel))
    (child 3 s344 (by decide +kernel) (by decide +kernel))
    (child 4 s343 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s436 : Sheet r p 3 ![0,2,2,2,5] (-1824/12637625) (0) (0) :=
  close
    (child 0 s372 (by decide +kernel) (by decide +kernel))
    (child 3 s346 (by decide +kernel) (by decide +kernel))
    (child 3 s346 (by decide +kernel) (by decide +kernel))
    (child 3 s346 (by decide +kernel) (by decide +kernel))
    (child 4 s345 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s437 : Sheet r p 3 ![0,2,2,3,4] (963/12637625) (0) (0) :=
  close
    (child 0 s373 (by decide +kernel) (by decide +kernel))
    (child 2 s350 (by decide +kernel) (by decide +kernel))
    (child 2 s350 (by decide +kernel) (by decide +kernel))
    (child 3 s347 (by decide +kernel) (by decide +kernel))
    (child 4 s346 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s438 : Sheet r p 3 ![0,2,2,4,3] (839/37912875) (0) (0) :=
  close
    (child 0 s374 (by decide +kernel) (by decide +kernel))
    (child 2 s351 (by decide +kernel) (by decide +kernel))
    (child 2 s351 (by decide +kernel) (by decide +kernel))
    (child 3 s348 (by decide +kernel) (by decide +kernel))
    (child 4 s347 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s439 : Sheet r p 3 ![0,2,2,5,2] (-8/505505) (1/488738250) (1/1953000) :=
  close
    (child 0 s375 (by decide +kernel) (by decide +kernel))
    (child 2 s352 (by decide +kernel) (by decide +kernel))
    (child 2 s352 (by decide +kernel) (by decide +kernel))
    (child 3 s349 (by decide +kernel) (by decide +kernel))
    (child 4 s348 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s440 : Sheet r p 3 ![0,2,3,3,3] (21577/75825750) (0) (0) :=
  close
    (child 0 s376 (by decide +kernel) (by decide +kernel))
    (child 1 s354 (by decide +kernel) (by decide +kernel))
    (child 3 s351 (by decide +kernel) (by decide +kernel))
    (child 3 s351 (by decide +kernel) (by decide +kernel))
    (child 4 s350 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s441 : Sheet r p 3 ![0,2,3,4,2] (863/37912875) (1/1466214750) (1/976500) :=
  close
    (child 0 s377 (by decide +kernel) (by decide +kernel))
    (child 1 s355 (by decide +kernel) (by decide +kernel))
    (child 2 s353 (by decide +kernel) (by decide +kernel))
    (child 3 s352 (by decide +kernel) (by decide +kernel))
    (child 4 s351 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s442 : Sheet r p 3 ![0,3,3,3,2] (8117/25275250) (0) (1/976500) :=
  close
    (child 0 s378 (by decide +kernel) (by decide +kernel))
    (child 3 s355 (by decide +kernel) (by decide +kernel))
    (child 3 s355 (by decide +kernel) (by decide +kernel))
    (child 3 s355 (by decide +kernel) (by decide +kernel))
    (child 4 s354 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s443 : Sheet r p 3 ![1,1,1,1,7] (2074/5416125) (0) (0) :=
  close
    (child 0 s379 (by decide +kernel) (by decide +kernel))
    (child 3 s357 (by decide +kernel) (by decide +kernel))
    (child 3 s357 (by decide +kernel) (by decide +kernel))
    (child 3 s357 (by decide +kernel) (by decide +kernel))
    (child 4 s356 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s444 : Sheet r p 3 ![1,1,1,2,6] (-62/125125) (0) (0) :=
  close
    (child 0 s380 (by decide +kernel) (by decide +kernel))
    (child 2 s363 (by decide +kernel) (by decide +kernel))
    (child 2 s363 (by decide +kernel) (by decide +kernel))
    (child 3 s358 (by decide +kernel) (by decide +kernel))
    (child 4 s357 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s445 : Sheet r p 3 ![1,1,1,3,5] (82/375375) (0) (0) :=
  close
    (child 0 s381 (by decide +kernel) (by decide +kernel))
    (child 2 s364 (by decide +kernel) (by decide +kernel))
    (child 2 s364 (by decide +kernel) (by decide +kernel))
    (child 3 s359 (by decide +kernel) (by decide +kernel))
    (child 4 s358 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s446 : Sheet r p 3 ![1,1,1,4,4] (3/125125) (0) (0) :=
  close
    (child 0 s382 (by decide +kernel) (by decide +kernel))
    (child 2 s365 (by decide +kernel) (by decide +kernel))
    (child 2 s365 (by decide +kernel) (by decide +kernel))
    (child 3 s360 (by decide +kernel) (by decide +kernel))
    (child 4 s359 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s447 : Sheet r p 3 ![1,1,1,5,3] (-163/1083225) (0) (0) :=
  close
    (child 0 s383 (by decide +kernel) (by decide +kernel))
    (child 2 s366 (by decide +kernel) (by decide +kernel))
    (child 2 s366 (by decide +kernel) (by decide +kernel))
    (child 3 s361 (by decide +kernel) (by decide +kernel))
    (child 4 s360 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s448 : Sheet r p 3 ![1,1,1,6,2] (-334832/341215875) (0) (0) :=
  close
    (child 0 s384 (by decide +kernel) (by decide +kernel))
    (child 2 s367 (by decide +kernel) (by decide +kernel))
    (child 2 s367 (by decide +kernel) (by decide +kernel))
    (child 3 s362 (by decide +kernel) (by decide +kernel))
    (child 4 s361 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s449 : Sheet r p 3 ![1,1,2,2,5] (4/34125) (0) (0) :=
  close
    (child 0 s385 (by decide +kernel) (by decide +kernel))
    (child 1 s372 (by decide +kernel) (by decide +kernel))
    (child 3 s364 (by decide +kernel) (by decide +kernel))
    (child 3 s364 (by decide +kernel) (by decide +kernel))
    (child 4 s363 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s450 : Sheet r p 3 ![1,1,2,3,4] (5882/37912875) (0) (0) :=
  close
    (child 0 s386 (by decide +kernel) (by decide +kernel))
    (child 1 s373 (by decide +kernel) (by decide +kernel))
    (child 2 s368 (by decide +kernel) (by decide +kernel))
    (child 3 s365 (by decide +kernel) (by decide +kernel))
    (child 4 s364 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s451 : Sheet r p 3 ![1,1,2,4,3] (4831/45495450) (0) (0) :=
  close
    (child 0 s387 (by decide +kernel) (by decide +kernel))
    (child 1 s374 (by decide +kernel) (by decide +kernel))
    (child 2 s369 (by decide +kernel) (by decide +kernel))
    (child 3 s366 (by decide +kernel) (by decide +kernel))
    (child 4 s365 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s452 : Sheet r p 3 ![1,1,2,5,2] (11477/64993500) (0) (1/1464750) :=
  close
    (child 0 s388 (by decide +kernel) (by decide +kernel))
    (child 1 s375 (by decide +kernel) (by decide +kernel))
    (child 2 s370 (by decide +kernel) (by decide +kernel))
    (child 3 s367 (by decide +kernel) (by decide +kernel))
    (child 4 s366 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s453 : Sheet r p 3 ![1,1,3,3,3] (431/21664500) (0) (0) :=
  close
    (child 0 s389 (by decide +kernel) (by decide +kernel))
    (child 1 s376 (by decide +kernel) (by decide +kernel))
    (child 3 s369 (by decide +kernel) (by decide +kernel))
    (child 3 s369 (by decide +kernel) (by decide +kernel))
    (child 4 s368 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s454 : Sheet r p 3 ![1,1,3,4,2] (3167/19498050) (1/293242950) (1/488250) :=
  close
    (child 0 s390 (by decide +kernel) (by decide +kernel))
    (child 1 s377 (by decide +kernel) (by decide +kernel))
    (child 2 s371 (by decide +kernel) (by decide +kernel))
    (child 3 s370 (by decide +kernel) (by decide +kernel))
    (child 4 s369 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s455 : Sheet r p 3 ![1,2,2,2,4] (-5399/37912875) (0) (0) :=
  close
    (child 0 s391 (by decide +kernel) (by decide +kernel))
    (child 3 s373 (by decide +kernel) (by decide +kernel))
    (child 3 s373 (by decide +kernel) (by decide +kernel))
    (child 3 s373 (by decide +kernel) (by decide +kernel))
    (child 4 s372 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s456 : Sheet r p 3 ![1,2,2,3,3] (15707/37912875) (0) (0) :=
  close
    (child 0 s392 (by decide +kernel) (by decide +kernel))
    (child 2 s376 (by decide +kernel) (by decide +kernel))
    (child 2 s376 (by decide +kernel) (by decide +kernel))
    (child 3 s374 (by decide +kernel) (by decide +kernel))
    (child 4 s373 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s457 : Sheet r p 3 ![1,2,2,4,2] (-5809/37912875) (-1/879728850) (1/585900) :=
  close
    (child 0 s393 (by decide +kernel) (by decide +kernel))
    (child 2 s377 (by decide +kernel) (by decide +kernel))
    (child 2 s377 (by decide +kernel) (by decide +kernel))
    (child 3 s375 (by decide +kernel) (by decide +kernel))
    (child 4 s374 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s458 : Sheet r p 3 ![1,2,3,3,2] (15502/37912875) (1/418918500) (1/418500) :=
  close
    (child 0 s394 (by decide +kernel) (by decide +kernel))
    (child 1 s378 (by decide +kernel) (by decide +kernel))
    (child 3 s377 (by decide +kernel) (by decide +kernel))
    (child 3 s377 (by decide +kernel) (by decide +kernel))
    (child 4 s376 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s459 : Sheet r p 3 ![2,1,1,1,6] (-1522/2916375) (0) (0) :=
  close
    (child 0 s395 (by decide +kernel) (by decide +kernel))
    (child 3 s380 (by decide +kernel) (by decide +kernel))
    (child 3 s380 (by decide +kernel) (by decide +kernel))
    (child 3 s380 (by decide +kernel) (by decide +kernel))
    (child 4 s379 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s460 : Sheet r p 3 ![2,1,1,2,5] (4/34125) (0) (0) :=
  close
    (child 0 s396 (by decide +kernel) (by decide +kernel))
    (child 2 s385 (by decide +kernel) (by decide +kernel))
    (child 2 s385 (by decide +kernel) (by decide +kernel))
    (child 3 s381 (by decide +kernel) (by decide +kernel))
    (child 4 s380 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s461 : Sheet r p 3 ![2,1,1,3,4] (791/5416125) (0) (0) :=
  close
    (child 0 s397 (by decide +kernel) (by decide +kernel))
    (child 2 s386 (by decide +kernel) (by decide +kernel))
    (child 2 s386 (by decide +kernel) (by decide +kernel))
    (child 3 s382 (by decide +kernel) (by decide +kernel))
    (child 4 s381 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s462 : Sheet r p 3 ![2,1,1,4,3] (23251/227477250) (0) (0) :=
  close
    (child 0 s398 (by decide +kernel) (by decide +kernel))
    (child 2 s387 (by decide +kernel) (by decide +kernel))
    (child 2 s387 (by decide +kernel) (by decide +kernel))
    (child 3 s383 (by decide +kernel) (by decide +kernel))
    (child 4 s382 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s463 : Sheet r p 3 ![2,1,1,5,2] (5101/25275250) (0) (1/1464750) :=
  close
    (child 0 s399 (by decide +kernel) (by decide +kernel))
    (child 2 s388 (by decide +kernel) (by decide +kernel))
    (child 2 s388 (by decide +kernel) (by decide +kernel))
    (child 3 s384 (by decide +kernel) (by decide +kernel))
    (child 4 s383 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s464 : Sheet r p 3 ![2,1,2,2,4] (-4769/37912875) (0) (0) :=
  close
    (child 0 s400 (by decide +kernel) (by decide +kernel))
    (child 1 s391 (by decide +kernel) (by decide +kernel))
    (child 3 s386 (by decide +kernel) (by decide +kernel))
    (child 3 s386 (by decide +kernel) (by decide +kernel))
    (child 4 s385 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s465 : Sheet r p 3 ![2,1,2,3,3] (127123/303303000) (0) (0) :=
  close
    (child 0 s401 (by decide +kernel) (by decide +kernel))
    (child 1 s392 (by decide +kernel) (by decide +kernel))
    (child 2 s389 (by decide +kernel) (by decide +kernel))
    (child 3 s387 (by decide +kernel) (by decide +kernel))
    (child 4 s386 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s466 : Sheet r p 3 ![2,1,2,4,2] (-24289/151651500) (-1/879728850) (1/585900) :=
  close
    (child 0 s402 (by decide +kernel) (by decide +kernel))
    (child 1 s393 (by decide +kernel) (by decide +kernel))
    (child 2 s390 (by decide +kernel) (by decide +kernel))
    (child 3 s388 (by decide +kernel) (by decide +kernel))
    (child 4 s387 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s467 : Sheet r p 3 ![2,1,3,3,2] (12191/30330300) (1/418918500) (1/418500) :=
  close
    (child 0 s403 (by decide +kernel) (by decide +kernel))
    (child 1 s394 (by decide +kernel) (by decide +kernel))
    (child 3 s390 (by decide +kernel) (by decide +kernel))
    (child 3 s390 (by decide +kernel) (by decide +kernel))
    (child 4 s389 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s468 : Sheet r p 3 ![2,2,2,2,3] (64/75075) (0) (0) :=
  close
    (child 0 s404 (by decide +kernel) (by decide +kernel))
    (child 3 s392 (by decide +kernel) (by decide +kernel))
    (child 3 s392 (by decide +kernel) (by decide +kernel))
    (child 3 s392 (by decide +kernel) (by decide +kernel))
    (child 4 s391 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s469 : Sheet r p 3 ![2,2,2,3,2] (64/75075) (2/244369125) (1/325500) :=
  close
    (child 0 s405 (by decide +kernel) (by decide +kernel))
    (child 2 s394 (by decide +kernel) (by decide +kernel))
    (child 2 s394 (by decide +kernel) (by decide +kernel))
    (child 3 s393 (by decide +kernel) (by decide +kernel))
    (child 4 s392 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s470 : Sheet r p 3 ![3,1,1,1,5] (82/375375) (0) (0) :=
  close
    (child 0 s406 (by decide +kernel) (by decide +kernel))
    (child 3 s396 (by decide +kernel) (by decide +kernel))
    (child 3 s396 (by decide +kernel) (by decide +kernel))
    (child 3 s396 (by decide +kernel) (by decide +kernel))
    (child 4 s395 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s471 : Sheet r p 3 ![3,1,1,2,4] (13/88375) (0) (0) :=
  close
    (child 0 s407 (by decide +kernel) (by decide +kernel))
    (child 2 s400 (by decide +kernel) (by decide +kernel))
    (child 2 s400 (by decide +kernel) (by decide +kernel))
    (child 3 s397 (by decide +kernel) (by decide +kernel))
    (child 4 s396 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s472 : Sheet r p 3 ![3,1,1,3,3] (-1/21664500) (0) (0) :=
  close
    (child 0 s408 (by decide +kernel) (by decide +kernel))
    (child 2 s401 (by decide +kernel) (by decide +kernel))
    (child 2 s401 (by decide +kernel) (by decide +kernel))
    (child 3 s398 (by decide +kernel) (by decide +kernel))
    (child 4 s397 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s473 : Sheet r p 3 ![3,1,1,4,2] (111833/682431750) (1/293242950) (1/488250) :=
  close
    (child 0 s409 (by decide +kernel) (by decide +kernel))
    (child 2 s402 (by decide +kernel) (by decide +kernel))
    (child 2 s402 (by decide +kernel) (by decide +kernel))
    (child 3 s399 (by decide +kernel) (by decide +kernel))
    (child 4 s398 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s474 : Sheet r p 3 ![3,1,2,2,3] (63881/151651500) (0) (0) :=
  close
    (child 0 s410 (by decide +kernel) (by decide +kernel))
    (child 1 s404 (by decide +kernel) (by decide +kernel))
    (child 3 s401 (by decide +kernel) (by decide +kernel))
    (child 3 s401 (by decide +kernel) (by decide +kernel))
    (child 4 s400 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s475 : Sheet r p 3 ![3,1,2,3,2] (17507/43329000) (1/418918500) (1/418500) :=
  close
    (child 0 s411 (by decide +kernel) (by decide +kernel))
    (child 1 s405 (by decide +kernel) (by decide +kernel))
    (child 2 s403 (by decide +kernel) (by decide +kernel))
    (child 3 s402 (by decide +kernel) (by decide +kernel))
    (child 4 s401 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s476 : Sheet r p 3 ![3,2,2,2,2] (64/75075) (2/244369125) (1/325500) :=
  close
    (child 0 s412 (by decide +kernel) (by decide +kernel))
    (child 3 s405 (by decide +kernel) (by decide +kernel))
    (child 3 s405 (by decide +kernel) (by decide +kernel))
    (child 3 s405 (by decide +kernel) (by decide +kernel))
    (child 4 s404 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s477 : Sheet r p 3 ![4,1,1,1,4] (423/12637625) (0) (0) :=
  close
    (child 0 s413 (by decide +kernel) (by decide +kernel))
    (child 3 s407 (by decide +kernel) (by decide +kernel))
    (child 3 s407 (by decide +kernel) (by decide +kernel))
    (child 3 s407 (by decide +kernel) (by decide +kernel))
    (child 4 s406 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s478 : Sheet r p 3 ![4,1,1,2,3] (1016/10339875) (0) (0) :=
  close
    (child 0 s414 (by decide +kernel) (by decide +kernel))
    (child 2 s410 (by decide +kernel) (by decide +kernel))
    (child 2 s410 (by decide +kernel) (by decide +kernel))
    (child 3 s408 (by decide +kernel) (by decide +kernel))
    (child 4 s407 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s479 : Sheet r p 3 ![4,1,1,3,2] (4124/22747725) (1/293242950) (1/488250) :=
  close
    (child 0 s415 (by decide +kernel) (by decide +kernel))
    (child 2 s411 (by decide +kernel) (by decide +kernel))
    (child 2 s411 (by decide +kernel) (by decide +kernel))
    (child 3 s409 (by decide +kernel) (by decide +kernel))
    (child 4 s408 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s480 : Sheet r p 3 ![4,1,2,2,2] (-43/275730) (-1/879728850) (1/585900) :=
  close
    (child 0 s416 (by decide +kernel) (by decide +kernel))
    (child 1 s412 (by decide +kernel) (by decide +kernel))
    (child 3 s411 (by decide +kernel) (by decide +kernel))
    (child 3 s411 (by decide +kernel) (by decide +kernel))
    (child 4 s410 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s481 : Sheet r p 3 ![5,1,1,1,3] (-19309/75825750) (0) (0) :=
  close
    (child 0 s417 (by decide +kernel) (by decide +kernel))
    (child 3 s414 (by decide +kernel) (by decide +kernel))
    (child 3 s414 (by decide +kernel) (by decide +kernel))
    (child 3 s414 (by decide +kernel) (by decide +kernel))
    (child 4 s413 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s482 : Sheet r p 3 ![5,1,1,2,2] (1693/16248375) (0) (1/1464750) :=
  close
    (child 0 s418 (by decide +kernel) (by decide +kernel))
    (child 2 s416 (by decide +kernel) (by decide +kernel))
    (child 2 s416 (by decide +kernel) (by decide +kernel))
    (child 3 s415 (by decide +kernel) (by decide +kernel))
    (child 4 s414 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s483 : Sheet r p 3 ![6,1,1,1,2] (-431569/227477250) (0) (0) :=
  close
    (child 0 s419 (by decide +kernel) (by decide +kernel))
    (child 3 s418 (by decide +kernel) (by decide +kernel))
    (child 3 s418 (by decide +kernel) (by decide +kernel))
    (child 3 s418 (by decide +kernel) (by decide +kernel))
    (child 4 s417 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s484 : Sheet r p 4 ![0,1,1,1,7] (11944/189564375) (0) (0) :=
  close
    (child 0 s443 (by decide +kernel) (by decide +kernel))
    (child 3 s421 (by decide +kernel) (by decide +kernel))
    (child 3 s421 (by decide +kernel) (by decide +kernel))
    (child 3 s421 (by decide +kernel) (by decide +kernel))
    (child 4 s420 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s485 : Sheet r p 4 ![0,1,1,2,6] (18184/189564375) (0) (0) :=
  close
    (child 0 s444 (by decide +kernel) (by decide +kernel))
    (child 2 s427 (by decide +kernel) (by decide +kernel))
    (child 2 s427 (by decide +kernel) (by decide +kernel))
    (child 3 s422 (by decide +kernel) (by decide +kernel))
    (child 4 s421 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s486 : Sheet r p 4 ![0,1,1,3,5] (-1208/37912875) (0) (0) :=
  close
    (child 0 s445 (by decide +kernel) (by decide +kernel))
    (child 2 s428 (by decide +kernel) (by decide +kernel))
    (child 2 s428 (by decide +kernel) (by decide +kernel))
    (child 3 s423 (by decide +kernel) (by decide +kernel))
    (child 4 s422 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s487 : Sheet r p 4 ![0,1,1,4,4] (-3092/63188125) (0) (0) :=
  close
    (child 0 s446 (by decide +kernel) (by decide +kernel))
    (child 2 s429 (by decide +kernel) (by decide +kernel))
    (child 2 s429 (by decide +kernel) (by decide +kernel))
    (child 3 s424 (by decide +kernel) (by decide +kernel))
    (child 4 s423 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s488 : Sheet r p 4 ![0,1,1,5,3] (-5684/27080625) (0) (0) :=
  close
    (child 0 s447 (by decide +kernel) (by decide +kernel))
    (child 2 s430 (by decide +kernel) (by decide +kernel))
    (child 2 s430 (by decide +kernel) (by decide +kernel))
    (child 3 s425 (by decide +kernel) (by decide +kernel))
    (child 4 s424 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s489 : Sheet r p 4 ![0,1,1,6,2] (-13786/48745125) (0) (0) :=
  close
    (child 0 s448 (by decide +kernel) (by decide +kernel))
    (child 2 s431 (by decide +kernel) (by decide +kernel))
    (child 2 s431 (by decide +kernel) (by decide +kernel))
    (child 3 s426 (by decide +kernel) (by decide +kernel))
    (child 4 s425 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s490 : Sheet r p 4 ![0,1,2,2,5] (-32/14581875) (0) (0) :=
  close
    (child 0 s449 (by decide +kernel) (by decide +kernel))
    (child 1 s436 (by decide +kernel) (by decide +kernel))
    (child 3 s428 (by decide +kernel) (by decide +kernel))
    (child 3 s428 (by decide +kernel) (by decide +kernel))
    (child 4 s427 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s491 : Sheet r p 4 ![0,1,2,3,4] (6658/189564375) (0) (0) :=
  close
    (child 0 s450 (by decide +kernel) (by decide +kernel))
    (child 1 s437 (by decide +kernel) (by decide +kernel))
    (child 2 s432 (by decide +kernel) (by decide +kernel))
    (child 3 s429 (by decide +kernel) (by decide +kernel))
    (child 4 s428 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s492 : Sheet r p 4 ![0,1,2,4,3] (1321/81241875) (0) (0) :=
  close
    (child 0 s451 (by decide +kernel) (by decide +kernel))
    (child 1 s438 (by decide +kernel) (by decide +kernel))
    (child 2 s433 (by decide +kernel) (by decide +kernel))
    (child 3 s430 (by decide +kernel) (by decide +kernel))
    (child 4 s429 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s493 : Sheet r p 4 ![0,1,2,5,2] (1271/81241875) (0) (1/2441250) :=
  close
    (child 0 s452 (by decide +kernel) (by decide +kernel))
    (child 1 s439 (by decide +kernel) (by decide +kernel))
    (child 2 s434 (by decide +kernel) (by decide +kernel))
    (child 3 s431 (by decide +kernel) (by decide +kernel))
    (child 4 s430 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s494 : Sheet r p 4 ![0,1,3,3,3] (9007/108322500) (0) (0) :=
  close
    (child 0 s453 (by decide +kernel) (by decide +kernel))
    (child 1 s440 (by decide +kernel) (by decide +kernel))
    (child 3 s433 (by decide +kernel) (by decide +kernel))
    (child 3 s433 (by decide +kernel) (by decide +kernel))
    (child 4 s432 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s495 : Sheet r p 4 ![0,1,3,4,2] (43577/1706079375) (1/7331073750) (4/3661875) :=
  close
    (child 0 s454 (by decide +kernel) (by decide +kernel))
    (child 1 s441 (by decide +kernel) (by decide +kernel))
    (child 2 s435 (by decide +kernel) (by decide +kernel))
    (child 3 s434 (by decide +kernel) (by decide +kernel))
    (child 4 s433 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s496 : Sheet r p 4 ![0,2,2,2,4] (-2204/189564375) (0) (0) :=
  close
    (child 0 s455 (by decide +kernel) (by decide +kernel))
    (child 3 s437 (by decide +kernel) (by decide +kernel))
    (child 3 s437 (by decide +kernel) (by decide +kernel))
    (child 3 s437 (by decide +kernel) (by decide +kernel))
    (child 4 s436 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s497 : Sheet r p 4 ![0,2,2,3,3] (41012/189564375) (0) (0) :=
  close
    (child 0 s456 (by decide +kernel) (by decide +kernel))
    (child 2 s440 (by decide +kernel) (by decide +kernel))
    (child 2 s440 (by decide +kernel) (by decide +kernel))
    (child 3 s438 (by decide +kernel) (by decide +kernel))
    (child 4 s437 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s498 : Sheet r p 4 ![0,2,2,4,2] (-3844/189564375) (1/2199322125) (1/1171800) :=
  close
    (child 0 s457 (by decide +kernel) (by decide +kernel))
    (child 2 s441 (by decide +kernel) (by decide +kernel))
    (child 2 s441 (by decide +kernel) (by decide +kernel))
    (child 3 s439 (by decide +kernel) (by decide +kernel))
    (child 4 s438 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s499 : Sheet r p 4 ![0,2,3,3,2] (40192/189564375) (1/1332922500) (4/3661875) :=
  close
    (child 0 s458 (by decide +kernel) (by decide +kernel))
    (child 1 s442 (by decide +kernel) (by decide +kernel))
    (child 3 s441 (by decide +kernel) (by decide +kernel))
    (child 3 s441 (by decide +kernel) (by decide +kernel))
    (child 4 s440 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s500 : Sheet r p 4 ![1,1,1,1,6] (-20542/63188125) (0) (0) :=
  close
    (child 0 s459 (by decide +kernel) (by decide +kernel))
    (child 3 s444 (by decide +kernel) (by decide +kernel))
    (child 3 s444 (by decide +kernel) (by decide +kernel))
    (child 3 s444 (by decide +kernel) (by decide +kernel))
    (child 4 s443 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s501 : Sheet r p 4 ![1,1,1,2,5] (4/268125) (0) (0) :=
  close
    (child 0 s460 (by decide +kernel) (by decide +kernel))
    (child 2 s449 (by decide +kernel) (by decide +kernel))
    (child 2 s449 (by decide +kernel) (by decide +kernel))
    (child 3 s445 (by decide +kernel) (by decide +kernel))
    (child 4 s444 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s502 : Sheet r p 4 ![1,1,1,3,4] (26492/189564375) (0) (0) :=
  close
    (child 0 s461 (by decide +kernel) (by decide +kernel))
    (child 2 s450 (by decide +kernel) (by decide +kernel))
    (child 2 s450 (by decide +kernel) (by decide +kernel))
    (child 3 s446 (by decide +kernel) (by decide +kernel))
    (child 4 s445 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s503 : Sheet r p 4 ![1,1,1,4,3] (8557/227477250) (0) (0) :=
  close
    (child 0 s462 (by decide +kernel) (by decide +kernel))
    (child 2 s451 (by decide +kernel) (by decide +kernel))
    (child 2 s451 (by decide +kernel) (by decide +kernel))
    (child 3 s447 (by decide +kernel) (by decide +kernel))
    (child 4 s446 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s504 : Sheet r p 4 ![1,1,1,5,2] (-5623/48745125) (0) (1/2441250) :=
  close
    (child 0 s463 (by decide +kernel) (by decide +kernel))
    (child 2 s452 (by decide +kernel) (by decide +kernel))
    (child 2 s452 (by decide +kernel) (by decide +kernel))
    (child 3 s448 (by decide +kernel) (by decide +kernel))
    (child 4 s447 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s505 : Sheet r p 4 ![1,1,2,2,4] (1208/37912875) (0) (0) :=
  close
    (child 0 s464 (by decide +kernel) (by decide +kernel))
    (child 1 s455 (by decide +kernel) (by decide +kernel))
    (child 3 s450 (by decide +kernel) (by decide +kernel))
    (child 3 s450 (by decide +kernel) (by decide +kernel))
    (child 4 s449 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s506 : Sheet r p 4 ![1,1,2,3,3] (1014227/4549545000) (0) (0) :=
  close
    (child 0 s465 (by decide +kernel) (by decide +kernel))
    (child 1 s456 (by decide +kernel) (by decide +kernel))
    (child 2 s453 (by decide +kernel) (by decide +kernel))
    (child 3 s451 (by decide +kernel) (by decide +kernel))
    (child 4 s450 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s507 : Sheet r p 4 ![1,1,2,4,2] (44978/1706079375) (1/4398644250) (1/813750) :=
  close
    (child 0 s466 (by decide +kernel) (by decide +kernel))
    (child 1 s457 (by decide +kernel) (by decide +kernel))
    (child 2 s454 (by decide +kernel) (by decide +kernel))
    (child 3 s452 (by decide +kernel) (by decide +kernel))
    (child 4 s451 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s508 : Sheet r p 4 ![1,1,3,3,2] (15772/68243175) (17/7331073750) (13/7323750) :=
  close
    (child 0 s467 (by decide +kernel) (by decide +kernel))
    (child 1 s458 (by decide +kernel) (by decide +kernel))
    (child 3 s454 (by decide +kernel) (by decide +kernel))
    (child 3 s454 (by decide +kernel) (by decide +kernel))
    (child 4 s453 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s509 : Sheet r p 4 ![1,2,2,2,3] (74042/189564375) (0) (0) :=
  close
    (child 0 s468 (by decide +kernel) (by decide +kernel))
    (child 3 s456 (by decide +kernel) (by decide +kernel))
    (child 3 s456 (by decide +kernel) (by decide +kernel))
    (child 3 s456 (by decide +kernel) (by decide +kernel))
    (child 4 s455 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s510 : Sheet r p 4 ![1,2,2,3,2] (73222/189564375) (2/845893125) (1/523125) :=
  close
    (child 0 s469 (by decide +kernel) (by decide +kernel))
    (child 2 s458 (by decide +kernel) (by decide +kernel))
    (child 2 s458 (by decide +kernel) (by decide +kernel))
    (child 3 s457 (by decide +kernel) (by decide +kernel))
    (child 4 s456 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s511 : Sheet r p 4 ![2,1,1,1,5] (1828/189564375) (0) (0) :=
  close
    (child 0 s470 (by decide +kernel) (by decide +kernel))
    (child 3 s460 (by decide +kernel) (by decide +kernel))
    (child 3 s460 (by decide +kernel) (by decide +kernel))
    (child 3 s460 (by decide +kernel) (by decide +kernel))
    (child 4 s459 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s512 : Sheet r p 4 ![2,1,1,2,4] (172/5416125) (0) (0) :=
  close
    (child 0 s471 (by decide +kernel) (by decide +kernel))
    (child 2 s464 (by decide +kernel) (by decide +kernel))
    (child 2 s464 (by decide +kernel) (by decide +kernel))
    (child 3 s461 (by decide +kernel) (by decide +kernel))
    (child 4 s460 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s513 : Sheet r p 4 ![2,1,1,3,3] (2447/11261250) (0) (0) :=
  close
    (child 0 s472 (by decide +kernel) (by decide +kernel))
    (child 2 s465 (by decide +kernel) (by decide +kernel))
    (child 2 s465 (by decide +kernel) (by decide +kernel))
    (child 3 s462 (by decide +kernel) (by decide +kernel))
    (child 4 s461 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s514 : Sheet r p 4 ![2,1,1,4,2] (50356/1706079375) (1/4398644250) (1/813750) :=
  close
    (child 0 s473 (by decide +kernel) (by decide +kernel))
    (child 2 s466 (by decide +kernel) (by decide +kernel))
    (child 2 s466 (by decide +kernel) (by decide +kernel))
    (child 3 s463 (by decide +kernel) (by decide +kernel))
    (child 4 s462 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s515 : Sheet r p 4 ![2,1,2,2,3] (75302/189564375) (0) (0) :=
  close
    (child 0 s474 (by decide +kernel) (by decide +kernel))
    (child 1 s468 (by decide +kernel) (by decide +kernel))
    (child 3 s465 (by decide +kernel) (by decide +kernel))
    (child 3 s465 (by decide +kernel) (by decide +kernel))
    (child 4 s464 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s516 : Sheet r p 4 ![2,1,2,3,2] (145391/379128750) (2/845893125) (1/523125) :=
  close
    (child 0 s475 (by decide +kernel) (by decide +kernel))
    (child 1 s469 (by decide +kernel) (by decide +kernel))
    (child 2 s467 (by decide +kernel) (by decide +kernel))
    (child 3 s466 (by decide +kernel) (by decide +kernel))
    (child 4 s465 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s517 : Sheet r p 4 ![2,2,2,2,2] (64/75075) (8/1221845625) (1/406875) :=
  close
    (child 0 s476 (by decide +kernel) (by decide +kernel))
    (child 3 s469 (by decide +kernel) (by decide +kernel))
    (child 3 s469 (by decide +kernel) (by decide +kernel))
    (child 3 s469 (by decide +kernel) (by decide +kernel))
    (child 4 s468 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s518 : Sheet r p 4 ![3,1,1,1,4] (26282/189564375) (0) (0) :=
  close
    (child 0 s477 (by decide +kernel) (by decide +kernel))
    (child 3 s471 (by decide +kernel) (by decide +kernel))
    (child 3 s471 (by decide +kernel) (by decide +kernel))
    (child 3 s471 (by decide +kernel) (by decide +kernel))
    (child 4 s470 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s519 : Sheet r p 4 ![3,1,1,2,3] (70699/324967500) (0) (0) :=
  close
    (child 0 s478 (by decide +kernel) (by decide +kernel))
    (child 2 s474 (by decide +kernel) (by decide +kernel))
    (child 2 s474 (by decide +kernel) (by decide +kernel))
    (child 3 s472 (by decide +kernel) (by decide +kernel))
    (child 4 s471 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s520 : Sheet r p 4 ![3,1,1,3,2] (3896/16891875) (17/7331073750) (13/7323750) :=
  close
    (child 0 s479 (by decide +kernel) (by decide +kernel))
    (child 2 s475 (by decide +kernel) (by decide +kernel))
    (child 2 s475 (by decide +kernel) (by decide +kernel))
    (child 3 s473 (by decide +kernel) (by decide +kernel))
    (child 4 s472 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s521 : Sheet r p 4 ![3,1,2,2,2] (14603/37912875) (2/845893125) (1/523125) :=
  close
    (child 0 s480 (by decide +kernel) (by decide +kernel))
    (child 1 s476 (by decide +kernel) (by decide +kernel))
    (child 3 s475 (by decide +kernel) (by decide +kernel))
    (child 3 s475 (by decide +kernel) (by decide +kernel))
    (child 4 s474 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s522 : Sheet r p 4 ![4,1,1,1,3] (5581/379128750) (0) (0) :=
  close
    (child 0 s481 (by decide +kernel) (by decide +kernel))
    (child 3 s478 (by decide +kernel) (by decide +kernel))
    (child 3 s478 (by decide +kernel) (by decide +kernel))
    (child 3 s478 (by decide +kernel) (by decide +kernel))
    (child 4 s477 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s523 : Sheet r p 4 ![4,1,1,2,2] (908/63188125) (1/4398644250) (1/813750) :=
  close
    (child 0 s482 (by decide +kernel) (by decide +kernel))
    (child 2 s480 (by decide +kernel) (by decide +kernel))
    (child 2 s480 (by decide +kernel) (by decide +kernel))
    (child 3 s479 (by decide +kernel) (by decide +kernel))
    (child 4 s478 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s524 : Sheet r p 4 ![5,1,1,1,2] (-5977/16248375) (0) (1/2441250) :=
  close
    (child 0 s483 (by decide +kernel) (by decide +kernel))
    (child 3 s482 (by decide +kernel) (by decide +kernel))
    (child 3 s482 (by decide +kernel) (by decide +kernel))
    (child 3 s482 (by decide +kernel) (by decide +kernel))
    (child 4 s481 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s525 : Sheet r p 5 ![0,1,1,1,6] (974/189564375) (0) (0) :=
  close
    (child 0 s500 (by decide +kernel) (by decide +kernel))
    (child 3 s485 (by decide +kernel) (by decide +kernel))
    (child 3 s485 (by decide +kernel) (by decide +kernel))
    (child 3 s485 (by decide +kernel) (by decide +kernel))
    (child 4 s484 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s526 : Sheet r p 5 ![0,1,1,2,5] (4/268125) (0) (0) :=
  close
    (child 0 s501 (by decide +kernel) (by decide +kernel))
    (child 2 s490 (by decide +kernel) (by decide +kernel))
    (child 2 s490 (by decide +kernel) (by decide +kernel))
    (child 3 s486 (by decide +kernel) (by decide +kernel))
    (child 4 s485 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s527 : Sheet r p 5 ![0,1,1,3,4] (628/24303125) (0) (0) :=
  close
    (child 0 s502 (by decide +kernel) (by decide +kernel))
    (child 2 s491 (by decide +kernel) (by decide +kernel))
    (child 2 s491 (by decide +kernel) (by decide +kernel))
    (child 3 s487 (by decide +kernel) (by decide +kernel))
    (child 4 s486 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s528 : Sheet r p 5 ![0,1,1,4,3] (-71537/1895643750) (0) (0) :=
  close
    (child 0 s503 (by decide +kernel) (by decide +kernel))
    (child 2 s492 (by decide +kernel) (by decide +kernel))
    (child 2 s492 (by decide +kernel) (by decide +kernel))
    (child 3 s488 (by decide +kernel) (by decide +kernel))
    (child 4 s487 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s529 : Sheet r p 5 ![0,1,1,5,2] (-5623/48745125) (0) (1/4068750) :=
  close
    (child 0 s504 (by decide +kernel) (by decide +kernel))
    (child 2 s493 (by decide +kernel) (by decide +kernel))
    (child 2 s493 (by decide +kernel) (by decide +kernel))
    (child 3 s489 (by decide +kernel) (by decide +kernel))
    (child 4 s488 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s530 : Sheet r p 5 ![0,1,2,2,4] (16736/947821875) (0) (0) :=
  close
    (child 0 s505 (by decide +kernel) (by decide +kernel))
    (child 1 s496 (by decide +kernel) (by decide +kernel))
    (child 3 s491 (by decide +kernel) (by decide +kernel))
    (child 3 s491 (by decide +kernel) (by decide +kernel))
    (child 4 s490 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s531 : Sheet r p 5 ![0,1,2,3,3] (2610577/22747725000) (0) (0) :=
  close
    (child 0 s506 (by decide +kernel) (by decide +kernel))
    (child 1 s497 (by decide +kernel) (by decide +kernel))
    (child 2 s494 (by decide +kernel) (by decide +kernel))
    (child 3 s492 (by decide +kernel) (by decide +kernel))
    (child 4 s491 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s532 : Sheet r p 5 ![0,1,2,4,2] (108391/8530396875) (1/6109228125) (1/1395000) :=
  close
    (child 0 s507 (by decide +kernel) (by decide +kernel))
    (child 1 s498 (by decide +kernel) (by decide +kernel))
    (child 2 s495 (by decide +kernel) (by decide +kernel))
    (child 3 s493 (by decide +kernel) (by decide +kernel))
    (child 4 s492 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s533 : Sheet r p 5 ![0,1,3,3,2] (3940169/34121587500) (1/1496137500) (37/36618750) :=
  close
    (child 0 s508 (by decide +kernel) (by decide +kernel))
    (child 1 s499 (by decide +kernel) (by decide +kernel))
    (child 3 s495 (by decide +kernel) (by decide +kernel))
    (child 3 s495 (by decide +kernel) (by decide +kernel))
    (child 4 s494 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s534 : Sheet r p 5 ![0,2,2,2,3] (64958/315940625) (0) (0) :=
  close
    (child 0 s509 (by decide +kernel) (by decide +kernel))
    (child 3 s497 (by decide +kernel) (by decide +kernel))
    (child 3 s497 (by decide +kernel) (by decide +kernel))
    (child 3 s497 (by decide +kernel) (by decide +kernel))
    (child 4 s496 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s535 : Sheet r p 5 ![0,2,2,3,2] (190774/947821875) (19/21993221250) (29/29295000) :=
  close
    (child 0 s510 (by decide +kernel) (by decide +kernel))
    (child 2 s499 (by decide +kernel) (by decide +kernel))
    (child 2 s499 (by decide +kernel) (by decide +kernel))
    (child 3 s498 (by decide +kernel) (by decide +kernel))
    (child 4 s497 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s536 : Sheet r p 5 ![1,1,1,1,5] (-51314/947821875) (0) (0) :=
  close
    (child 0 s511 (by decide +kernel) (by decide +kernel))
    (child 3 s501 (by decide +kernel) (by decide +kernel))
    (child 3 s501 (by decide +kernel) (by decide +kernel))
    (child 3 s501 (by decide +kernel) (by decide +kernel))
    (child 4 s500 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s537 : Sheet r p 5 ![1,1,1,2,4] (9484/189564375) (0) (0) :=
  close
    (child 0 s512 (by decide +kernel) (by decide +kernel))
    (child 2 s505 (by decide +kernel) (by decide +kernel))
    (child 2 s505 (by decide +kernel) (by decide +kernel))
    (child 3 s502 (by decide +kernel) (by decide +kernel))
    (child 4 s501 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s538 : Sheet r p 5 ![1,1,1,3,3] (382399/2274772500) (0) (0) :=
  close
    (child 0 s513 (by decide +kernel) (by decide +kernel))
    (child 2 s506 (by decide +kernel) (by decide +kernel))
    (child 2 s506 (by decide +kernel) (by decide +kernel))
    (child 3 s503 (by decide +kernel) (by decide +kernel))
    (child 4 s502 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s539 : Sheet r p 5 ![1,1,1,4,2] (5123/5686931250) (1/7331073750) (1/1220625) :=
  close
    (child 0 s514 (by decide +kernel) (by decide +kernel))
    (child 2 s507 (by decide +kernel) (by decide +kernel))
    (child 2 s507 (by decide +kernel) (by decide +kernel))
    (child 3 s504 (by decide +kernel) (by decide +kernel))
    (child 4 s503 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s540 : Sheet r p 5 ![1,1,2,2,3] (575767/2274772500) (0) (0) :=
  close
    (child 0 s515 (by decide +kernel) (by decide +kernel))
    (child 1 s509 (by decide +kernel) (by decide +kernel))
    (child 3 s506 (by decide +kernel) (by decide +kernel))
    (child 3 s506 (by decide +kernel) (by decide +kernel))
    (child 4 s505 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s541 : Sheet r p 5 ![1,1,2,3,2] (379177/1516515000) (16/10996610625) (1/732375) :=
  close
    (child 0 s516 (by decide +kernel) (by decide +kernel))
    (child 1 s510 (by decide +kernel) (by decide +kernel))
    (child 2 s508 (by decide +kernel) (by decide +kernel))
    (child 3 s507 (by decide +kernel) (by decide +kernel))
    (child 4 s506 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s542 : Sheet r p 5 ![1,2,2,2,2] (644/1340625) (2/733107375) (2/1220625) :=
  close
    (child 0 s517 (by decide +kernel) (by decide +kernel))
    (child 3 s510 (by decide +kernel) (by decide +kernel))
    (child 3 s510 (by decide +kernel) (by decide +kernel))
    (child 3 s510 (by decide +kernel) (by decide +kernel))
    (child 4 s509 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s543 : Sheet r p 5 ![2,1,1,1,4] (3078/63188125) (0) (0) :=
  close
    (child 0 s518 (by decide +kernel) (by decide +kernel))
    (child 3 s512 (by decide +kernel) (by decide +kernel))
    (child 3 s512 (by decide +kernel) (by decide +kernel))
    (child 3 s512 (by decide +kernel) (by decide +kernel))
    (child 4 s511 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s544 : Sheet r p 5 ![2,1,1,2,3] (38249/151651500) (0) (0) :=
  close
    (child 0 s519 (by decide +kernel) (by decide +kernel))
    (child 2 s515 (by decide +kernel) (by decide +kernel))
    (child 2 s515 (by decide +kernel) (by decide +kernel))
    (child 3 s513 (by decide +kernel) (by decide +kernel))
    (child 4 s512 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s545 : Sheet r p 5 ![2,1,1,3,2] (4246183/17060793750) (16/10996610625) (1/732375) :=
  close
    (child 0 s520 (by decide +kernel) (by decide +kernel))
    (child 2 s516 (by decide +kernel) (by decide +kernel))
    (child 2 s516 (by decide +kernel) (by decide +kernel))
    (child 3 s514 (by decide +kernel) (by decide +kernel))
    (child 4 s513 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s546 : Sheet r p 5 ![2,1,2,2,2] (644/1340625) (2/733107375) (2/1220625) :=
  close
    (child 0 s521 (by decide +kernel) (by decide +kernel))
    (child 1 s517 (by decide +kernel) (by decide +kernel))
    (child 3 s516 (by decide +kernel) (by decide +kernel))
    (child 3 s516 (by decide +kernel) (by decide +kernel))
    (child 4 s515 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s547 : Sheet r p 5 ![3,1,1,1,3] (611183/3791287500) (0) (0) :=
  close
    (child 0 s522 (by decide +kernel) (by decide +kernel))
    (child 3 s519 (by decide +kernel) (by decide +kernel))
    (child 3 s519 (by decide +kernel) (by decide +kernel))
    (child 3 s519 (by decide +kernel) (by decide +kernel))
    (child 4 s518 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s548 : Sheet r p 5 ![3,1,1,2,2] (8413807/34121587500) (16/10996610625) (1/732375) :=
  close
    (child 0 s523 (by decide +kernel) (by decide +kernel))
    (child 2 s521 (by decide +kernel) (by decide +kernel))
    (child 2 s521 (by decide +kernel) (by decide +kernel))
    (child 3 s520 (by decide +kernel) (by decide +kernel))
    (child 4 s519 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s549 : Sheet r p 5 ![4,1,1,1,2] (-70523/1137386250) (1/7331073750) (1/1220625) :=
  close
    (child 0 s524 (by decide +kernel) (by decide +kernel))
    (child 3 s523 (by decide +kernel) (by decide +kernel))
    (child 3 s523 (by decide +kernel) (by decide +kernel))
    (child 3 s523 (by decide +kernel) (by decide +kernel))
    (child 4 s522 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s550 : Sheet r p 6 ![0,1,1,1,5] (-4024/4739109375) (0) (0) :=
  close
    (child 0 s536 (by decide +kernel) (by decide +kernel))
    (child 3 s526 (by decide +kernel) (by decide +kernel))
    (child 3 s526 (by decide +kernel) (by decide +kernel))
    (child 3 s526 (by decide +kernel) (by decide +kernel))
    (child 4 s525 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s551 : Sheet r p 6 ![0,1,1,2,4] (119524/4739109375) (0) (0) :=
  close
    (child 0 s537 (by decide +kernel) (by decide +kernel))
    (child 2 s530 (by decide +kernel) (by decide +kernel))
    (child 2 s530 (by decide +kernel) (by decide +kernel))
    (child 3 s527 (by decide +kernel) (by decide +kernel))
    (child 4 s526 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s552 : Sheet r p 6 ![0,1,1,3,3] (731209/9478218750) (0) (0) :=
  close
    (child 0 s538 (by decide +kernel) (by decide +kernel))
    (child 2 s531 (by decide +kernel) (by decide +kernel))
    (child 2 s531 (by decide +kernel) (by decide +kernel))
    (child 3 s528 (by decide +kernel) (by decide +kernel))
    (child 4 s527 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s553 : Sheet r p 6 ![0,1,1,4,2] (-43259/1706079375) (17/183276843750) (61/122062500) :=
  close
    (child 0 s539 (by decide +kernel) (by decide +kernel))
    (child 2 s532 (by decide +kernel) (by decide +kernel))
    (child 2 s532 (by decide +kernel) (by decide +kernel))
    (child 3 s529 (by decide +kernel) (by decide +kernel))
    (child 4 s528 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s554 : Sheet r p 6 ![0,1,2,2,3] (669061/4739109375) (0) (0) :=
  close
    (child 0 s540 (by decide +kernel) (by decide +kernel))
    (child 1 s534 (by decide +kernel) (by decide +kernel))
    (child 3 s531 (by decide +kernel) (by decide +kernel))
    (child 3 s531 (by decide +kernel) (by decide +kernel))
    (child 4 s530 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s555 : Sheet r p 6 ![0,1,2,3,2] (75203/541612500) (1/1586812500) (299/366187500) :=
  close
    (child 0 s541 (by decide +kernel) (by decide +kernel))
    (child 1 s535 (by decide +kernel) (by decide +kernel))
    (child 2 s533 (by decide +kernel) (by decide +kernel))
    (child 3 s532 (by decide +kernel) (by decide +kernel))
    (child 4 s531 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s556 : Sheet r p 6 ![0,2,2,2,2] (12104/46921875) (1/939881250) (1/1085000) :=
  close
    (child 0 s542 (by decide +kernel) (by decide +kernel))
    (child 3 s535 (by decide +kernel) (by decide +kernel))
    (child 3 s535 (by decide +kernel) (by decide +kernel))
    (child 3 s535 (by decide +kernel) (by decide +kernel))
    (child 4 s534 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s557 : Sheet r p 6 ![1,1,1,1,4] (19588/677015625) (0) (0) :=
  close
    (child 0 s543 (by decide +kernel) (by decide +kernel))
    (child 3 s537 (by decide +kernel) (by decide +kernel))
    (child 3 s537 (by decide +kernel) (by decide +kernel))
    (child 3 s537 (by decide +kernel) (by decide +kernel))
    (child 4 s536 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s558 : Sheet r p 6 ![1,1,1,2,3] (185123/947821875) (0) (0) :=
  close
    (child 0 s544 (by decide +kernel) (by decide +kernel))
    (child 2 s540 (by decide +kernel) (by decide +kernel))
    (child 2 s540 (by decide +kernel) (by decide +kernel))
    (child 3 s538 (by decide +kernel) (by decide +kernel))
    (child 4 s537 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s559 : Sheet r p 6 ![1,1,1,3,2] (15661027/85303968750) (1/1110768750) (2/2034375) :=
  close
    (child 0 s545 (by decide +kernel) (by decide +kernel))
    (child 2 s541 (by decide +kernel) (by decide +kernel))
    (child 2 s541 (by decide +kernel) (by decide +kernel))
    (child 3 s539 (by decide +kernel) (by decide +kernel))
    (child 4 s538 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s560 : Sheet r p 6 ![1,1,2,2,2] (9746941/28434656250) (92/54983053125) (22/18309375) :=
  close
    (child 0 s546 (by decide +kernel) (by decide +kernel))
    (child 1 s542 (by decide +kernel) (by decide +kernel))
    (child 3 s541 (by decide +kernel) (by decide +kernel))
    (child 3 s541 (by decide +kernel) (by decide +kernel))
    (child 4 s540 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s561 : Sheet r p 6 ![2,1,1,1,3] (1832269/9478218750) (0) (0) :=
  close
    (child 0 s547 (by decide +kernel) (by decide +kernel))
    (child 3 s544 (by decide +kernel) (by decide +kernel))
    (child 3 s544 (by decide +kernel) (by decide +kernel))
    (child 3 s544 (by decide +kernel) (by decide +kernel))
    (child 4 s543 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s562 : Sheet r p 6 ![2,1,1,2,2] (9715729/28434656250) (92/54983053125) (22/18309375) :=
  close
    (child 0 s548 (by decide +kernel) (by decide +kernel))
    (child 2 s546 (by decide +kernel) (by decide +kernel))
    (child 2 s546 (by decide +kernel) (by decide +kernel))
    (child 3 s545 (by decide +kernel) (by decide +kernel))
    (child 4 s544 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s563 : Sheet r p 6 ![3,1,1,1,2] (433733/2584968750) (1/1110768750) (2/2034375) :=
  close
    (child 0 s549 (by decide +kernel) (by decide +kernel))
    (child 3 s548 (by decide +kernel) (by decide +kernel))
    (child 3 s548 (by decide +kernel) (by decide +kernel))
    (child 3 s548 (by decide +kernel) (by decide +kernel))
    (child 4 s547 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s564 : Sheet r p 7 ![0,1,1,1,4] (163888/7898515625) (0) (0) :=
  close
    (child 0 s557 (by decide +kernel) (by decide +kernel))
    (child 3 s551 (by decide +kernel) (by decide +kernel))
    (child 3 s551 (by decide +kernel) (by decide +kernel))
    (child 3 s551 (by decide +kernel) (by decide +kernel))
    (child 4 s550 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s565 : Sheet r p 7 ![0,1,1,2,3] (1832577/15797031250) (0) (0) :=
  close
    (child 0 s558 (by decide +kernel) (by decide +kernel))
    (child 2 s554 (by decide +kernel) (by decide +kernel))
    (child 2 s554 (by decide +kernel) (by decide +kernel))
    (child 3 s552 (by decide +kernel) (by decide +kernel))
    (child 4 s551 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s566 : Sheet r p 7 ![0,1,1,3,2] (14589301/142173281250) (59/130912031250) (163/261562500) :=
  close
    (child 0 s559 (by decide +kernel) (by decide +kernel))
    (child 2 s555 (by decide +kernel) (by decide +kernel))
    (child 2 s555 (by decide +kernel) (by decide +kernel))
    (child 3 s553 (by decide +kernel) (by decide +kernel))
    (child 4 s552 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s567 : Sheet r p 7 ![0,1,2,2,2] (14496323/71086640625) (157/196368046875) (131/174375000) :=
  close
    (child 0 s560 (by decide +kernel) (by decide +kernel))
    (child 1 s556 (by decide +kernel) (by decide +kernel))
    (child 3 s555 (by decide +kernel) (by decide +kernel))
    (child 3 s555 (by decide +kernel) (by decide +kernel))
    (child 4 s554 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s568 : Sheet r p 7 ![1,1,1,1,3] (33161/205156250) (0) (0) :=
  close
    (child 0 s561 (by decide +kernel) (by decide +kernel))
    (child 3 s558 (by decide +kernel) (by decide +kernel))
    (child 3 s558 (by decide +kernel) (by decide +kernel))
    (child 3 s558 (by decide +kernel) (by decide +kernel))
    (child 4 s557 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s569 : Sheet r p 7 ![1,1,1,2,2] (1090463/3877453125) (1/844593750) (4/4359375) :=
  close
    (child 0 s562 (by decide +kernel) (by decide +kernel))
    (child 2 s560 (by decide +kernel) (by decide +kernel))
    (child 2 s560 (by decide +kernel) (by decide +kernel))
    (child 3 s559 (by decide +kernel) (by decide +kernel))
    (child 4 s558 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s570 : Sheet r p 7 ![2,1,1,1,2] (3583187/12924843750) (1/844593750) (4/4359375) :=
  close
    (child 0 s563 (by decide +kernel) (by decide +kernel))
    (child 3 s562 (by decide +kernel) (by decide +kernel))
    (child 3 s562 (by decide +kernel) (by decide +kernel))
    (child 3 s562 (by decide +kernel) (by decide +kernel))
    (child 4 s561 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s571 : Sheet r p 8 ![0,1,1,1,3] (4189452/39492578125) (0) (0) :=
  close
    (child 0 s568 (by decide +kernel) (by decide +kernel))
    (child 3 s565 (by decide +kernel) (by decide +kernel))
    (child 3 s565 (by decide +kernel) (by decide +kernel))
    (child 3 s565 (by decide +kernel) (by decide +kernel))
    (child 4 s564 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s572 : Sheet r p 8 ![0,1,1,2,2] (193577144/1066299609375) (127/196368046875) (199/326953125) :=
  close
    (child 0 s569 (by decide +kernel) (by decide +kernel))
    (child 2 s567 (by decide +kernel) (by decide +kernel))
    (child 2 s567 (by decide +kernel) (by decide +kernel))
    (child 3 s566 (by decide +kernel) (by decide +kernel))
    (child 4 s565 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s573 : Sheet r p 8 ![1,1,1,1,2] (1657696/6462421875) (2/2111484375) (16/21796875) :=
  close
    (child 0 s570 (by decide +kernel) (by decide +kernel))
    (child 3 s569 (by decide +kernel) (by decide +kernel))
    (child 3 s569 (by decide +kernel) (by decide +kernel))
    (child 3 s569 (by decide +kernel) (by decide +kernel))
    (child 4 s568 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s574 : Sheet r p 9 ![0,1,1,1,2] (35828388/197462890625) (1/1731640625) (1/1953125) :=
  close
    (child 0 s573 (by decide +kernel) (by decide +kernel))
    (child 3 s572 (by decide +kernel) (by decide +kernel))
    (child 3 s572 (by decide +kernel) (by decide +kernel))
    (child 3 s572 (by decide +kernel) (by decide +kernel))
    (child 4 s571 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem quote : root ![0,1,1,1,2] (35828388/197462890625) (5/4433) :=
  root_make s574 (by decide +kernel)

end Draws.Cylinder.S01112
