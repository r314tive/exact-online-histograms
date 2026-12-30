import ForcedHead

namespace Draws.Cylinder.S00014
open Five
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def r : Rules := fun i =>
  (if i = 380041719977839666236973721680871319760938727637100 then (-2/3,0) else
   if i < 380041719977839666236973721680871319760938727637100 then (if i = 63340286662973277706162286946811887219256201838700 then (1,0) else
   if i < 63340286662973277706162286946811887219256201838700 then (if i = 63340286662973277706162286946811886626823121274200 then (19/24,1/25704) else
   if i < 63340286662973277706162286946811886626823121274200 then (if i = 63340286662973277706162286946811886612717571743550 then (1,-1/51408) else
   if i < 63340286662973277706162286946811886612717571743550 then (if i = 63340286662973277706162286946811886612717571738150 then (-113/32,0) else
   if i < 63340286662973277706162286946811886612717571738150 then (if i = 63340286662973277706162286946811886612717571737100 then (17/32,1/102816) else
   if i < 63340286662973277706162286946811886612717571737100 then (if i = 63340286662973277706162286946811886612717571736200 then (1,0) else
   if i < 63340286662973277706162286946811886612717571736200 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 63340286662973277706162286946811886612717571743400 then (-137/48,-1/17136) else
   if i < 63340286662973277706162286946811886612717571743400 then (-4,-4) else (-4,-4))) else (if i = 63340286662973277706162286946811886612717572015500 then (1,-1/2856) else
   if i < 63340286662973277706162286946811886612717572015500 then (if i = 63340286662973277706162286946811886612717571782250 then (1,13/102816) else
   if i < 63340286662973277706162286946811886612717571782250 then (-4,-4) else (-4,-4)) else (if i = 63340286662973277706162286946811886626823121273300 then (-121/144,-1/51408) else
   if i < 63340286662973277706162286946811886626823121273300 then (-4,-4) else (-4,-4)))) else (if i = 63340286662973277706162286946811886711456418496800 then (-1/9,0) else
   if i < 63340286662973277706162286946811886711456418496800 then (if i = 63340286662973277706162286946811886626823121280650 then (-7/48,-5/102816) else
   if i < 63340286662973277706162286946811886626823121280650 then (if i = 63340286662973277706162286946811886626823121274350 then (1,1/102816) else
   if i < 63340286662973277706162286946811886626823121274350 then (-4,-4) else (-4,-4)) else (if i = 63340286662973277706162286946811886626823121319500 then (1,5/51408) else
   if i < 63340286662973277706162286946811886626823121319500 then (-4,-4) else (-4,-4))) else (if i = 63340286662973277706162286946811886711456418497850 then (-7/48,0) else
   if i < 63340286662973277706162286946811886711456418497850 then (if i = 63340286662973277706162286946811886711456418496950 then (-113/432,0) else
   if i < 63340286662973277706162286946811886711456418496950 then (-4,-4) else (-4,-4)) else (if i = 63340286662973277706162286946811886711456418504300 then (-41/24,0) else
   if i < 63340286662973277706162286946811886711456418504300 then (-4,-4) else (-4,-4))))) else (if i = 380041719977839666236973721680871319662199880877400 then (1,0) else
   if i < 380041719977839666236973721680871319662199880877400 then (if i = 63340286662973277706162286946811890266054901891300 then (-58/27,0) else
   if i < 63340286662973277706162286946811890266054901891300 then (if i = 63340286662973277706162286946811887219256201839900 then (1,0) else
   if i < 63340286662973277706162286946811887219256201839900 then (if i = 63340286662973277706162286946811887219256201838850 then (2/27,0) else
   if i < 63340286662973277706162286946811887219256201838850 then (-4,-4) else (-4,-4)) else (if i = 63340286662973277706162286946811890266054901891150 then (2/27,0) else
   if i < 63340286662973277706162286946811890266054901891150 then (-4,-4) else (-4,-4))) else (if i = 63340286662973277706162286946812018231600304095250 then (1,0) else
   if i < 63340286662973277706162286946812018231600304095250 then (if i = 63340286662973277706162286946811908546847102206000 then (1,0) else
   if i < 63340286662973277706162286946811908546847102206000 then (-4,-4) else (-4,-4)) else (if i = 380041719977839666236973721680871319662199880876500 then (-11/9,0) else
   if i < 380041719977839666236973721680871319662199880876500 then (-4,-4) else (-4,-4)))) else (if i = 380041719977839666236973721680871319676305430413600 then (1,0) else
   if i < 380041719977839666236973721680871319676305430413600 then (if i = 380041719977839666236973721680871319662199880883850 then (1,0) else
   if i < 380041719977839666236973721680871319662199880883850 then (if i = 380041719977839666236973721680871319662199880877550 then (1,0) else
   if i < 380041719977839666236973721680871319662199880877550 then (-4,-4) else (-4,-4)) else (if i = 380041719977839666236973721680871319662199880922700 then (-4,0) else
   if i < 380041719977839666236973721680871319662199880922700 then (-4,-4) else (-4,-4))) else (if i = 380041719977839666236973721680871319676305430414650 then (-3/2,0) else
   if i < 380041719977839666236973721680871319676305430414650 then (if i = 380041719977839666236973721680871319676305430413750 then (-97/108,0) else
   if i < 380041719977839666236973721680871319676305430413750 then (-4,-4) else (-4,-4)) else (if i = 380041719977839666236973721680871319676305430421100 then (1,0) else
   if i < 380041719977839666236973721680871319676305430421100 then (-4,-4) else (-4,-4)))))) else (if i = 2280250319867037997421842330085227918565632365822000 then (4/9,0) else
   if i < 2280250319867037997421842330085227918565632365822000 then (if i = 2280250319867037997421842330085227917959093735719350 then (13/108,0) else
   if i < 2280250319867037997421842330085227917959093735719350 then (if i = 380041719977839666236973721680871320268738510979300 then (1,0) else
   if i < 380041719977839666236973721680871320268738510979300 then (if i = 380041719977839666236973721680871319760938727638300 then (1,0) else
   if i < 380041719977839666236973721680871319760938727638300 then (if i = 380041719977839666236973721680871319760938727637250 then (4/9,0) else
   if i < 380041719977839666236973721680871319760938727637250 then (-4,-4) else (-4,-4)) else (if i = 380041719977839666236973721680871320268738510979150 then (-11/9,0) else
   if i < 380041719977839666236973721680871320268738510979150 then (-4,-4) else (-4,-4))) else (if i = 380041719977839666236973721680871341596329411346450 then (-4,0) else
   if i < 380041719977839666236973721680871341596329411346450 then (if i = 380041719977839666236973721680871323315537211031600 then (1,0) else
   if i < 380041719977839666236973721680871323315537211031600 then (-4,-4) else (-4,-4)) else (if i = 2280250319867037997421842330085227917959093735719200 then (4/9,0) else
   if i < 2280250319867037997421842330085227917959093735719200 then (-4,-4) else (-4,-4)))) else (if i = 2280250319867037997421842330085227917973199285256450 then (103/108,0) else
   if i < 2280250319867037997421842330085227917973199285256450 then (if i = 2280250319867037997421842330085227917959093735726700 then (1,0) else
   if i < 2280250319867037997421842330085227917959093735726700 then (if i = 2280250319867037997421842330085227917959093735720250 then (-3/2,0) else
   if i < 2280250319867037997421842330085227917959093735720250 then (-4,-4) else (-4,-4)) else (if i = 2280250319867037997421842330085227917973199285256300 then (-7/3,0) else
   if i < 2280250319867037997421842330085227917973199285256300 then (-4,-4) else (-4,-4))) else (if i = 2280250319867037997421842330085227918057832582479950 then (1,0) else
   if i < 2280250319867037997421842330085227918057832582479950 then (if i = 2280250319867037997421842330085227917973199285257500 then (1,0) else
   if i < 2280250319867037997421842330085227917973199285257500 then (-4,-4) else (-4,-4)) else (if i = 2280250319867037997421842330085227918057832582480100 then (-26/9,0) else
   if i < 2280250319867037997421842330085227918057832582480100 then (-4,-4) else (-4,-4))))) else (if i = 13681501919202227984531053980511367508346995494879250 then (-7/3,0) else
   if i < 13681501919202227984531053980511367508346995494879250 then (if i = 13681501919202227984531053980511367507740456864777500 then (1,0) else
   if i < 13681501919202227984531053980511367507740456864777500 then (if i = 13681501919202227984531053980511367507740456864776300 then (1,0) else
   if i < 13681501919202227984531053980511367507740456864776300 then (if i = 2280250319867037997421842330085227921612431065874450 then (1,0) else
   if i < 2280250319867037997421842330085227921612431065874450 then (-4,-4) else (-4,-4)) else (if i = 13681501919202227984531053980511367507740456864776450 then (-1/54,0) else
   if i < 13681501919202227984531053980511367507740456864776450 then (-4,-4) else (-4,-4))) else (if i = 13681501919202227984531053980511367507754562414313700 then (-1/54,0) else
   if i < 13681501919202227984531053980511367507754562414313700 then (if i = 13681501919202227984531053980511367507754562414313550 then (-31/54,0) else
   if i < 13681501919202227984531053980511367507754562414313550 then (-4,-4) else (-4,-4)) else (if i = 13681501919202227984531053980511367507839195711537200 then (4/9,0) else
   if i < 13681501919202227984531053980511367507839195711537200 then (-4,-4) else (-4,-4)))) else (if i = 82089011515213367907186323883068205046527374485880850 then (1,0) else
   if i < 82089011515213367907186323883068205046527374485880850 then (if i = 82089011515213367907186323883068205046428635639120100 then (-17/18,0) else
   if i < 82089011515213367907186323883068205046428635639120100 then (if i = 82089011515213367907186323883068205046428635639119950 then (-7/18,0) else
   if i < 82089011515213367907186323883068205046428635639119950 then (-4,-4) else (-4,-4)) else (if i = 82089011515213367907186323883068205046442741188657200 then (13/18,0) else
   if i < 82089011515213367907186323883068205046442741188657200 then (-4,-4) else (-4,-4))) else (if i = 492534069091280207443117943298409230278571813834719250 then (-19/6,0) else
   if i < 492534069091280207443117943298409230278571813834719250 then (if i = 492534069091280207443117943298409230278557708285182000 then (1,0) else
   if i < 492534069091280207443117943298409230278557708285182000 then (-4,-4) else (-4,-4)) else (if i = 2955204414547681244658707659790455381671332144161554450 then (1/6,0) else
   if i < 2955204414547681244658707659790455381671332144161554450 then (-4,-4) else (-4,-4)))))))

private def p : X := ![0,0,0,1,4]

private theorem s0 : Sheet r p 0 ![0,0,0,1,13] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s1 : Sheet r p 0 ![0,0,0,2,12] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s2 : Sheet r p 0 ![0,0,0,3,11] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s3 : Sheet r p 0 ![0,0,0,4,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s4 : Sheet r p 0 ![0,0,0,5,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s5 : Sheet r p 0 ![0,0,0,6,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s6 : Sheet r p 0 ![0,0,0,7,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s7 : Sheet r p 0 ![0,0,0,8,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s8 : Sheet r p 0 ![0,0,0,9,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s9 : Sheet r p 0 ![0,0,0,10,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s10 : Sheet r p 0 ![0,0,1,1,12] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s11 : Sheet r p 0 ![0,0,1,2,11] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s12 : Sheet r p 0 ![0,0,1,3,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s13 : Sheet r p 0 ![0,0,1,4,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s14 : Sheet r p 0 ![0,0,1,5,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s15 : Sheet r p 0 ![0,0,1,6,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s16 : Sheet r p 0 ![0,0,1,7,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s17 : Sheet r p 0 ![0,0,1,8,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s18 : Sheet r p 0 ![0,0,1,9,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s19 : Sheet r p 0 ![0,0,2,1,11] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s20 : Sheet r p 0 ![0,0,2,2,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s21 : Sheet r p 0 ![0,0,2,3,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s22 : Sheet r p 0 ![0,0,2,4,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s23 : Sheet r p 0 ![0,0,2,5,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s24 : Sheet r p 0 ![0,0,2,6,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s25 : Sheet r p 0 ![0,0,2,7,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s26 : Sheet r p 0 ![0,0,2,8,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s27 : Sheet r p 0 ![0,0,3,1,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s28 : Sheet r p 0 ![0,0,3,2,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s29 : Sheet r p 0 ![0,0,3,3,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s30 : Sheet r p 0 ![0,0,3,4,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s31 : Sheet r p 0 ![0,0,3,5,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s32 : Sheet r p 0 ![0,0,3,6,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s33 : Sheet r p 0 ![0,0,3,7,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s34 : Sheet r p 0 ![0,0,4,1,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s35 : Sheet r p 0 ![0,0,4,2,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s36 : Sheet r p 0 ![0,0,4,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s37 : Sheet r p 0 ![0,0,4,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s38 : Sheet r p 0 ![0,0,4,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s39 : Sheet r p 0 ![0,0,4,6,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s40 : Sheet r p 0 ![0,0,5,1,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s41 : Sheet r p 0 ![0,0,5,2,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s42 : Sheet r p 0 ![0,0,5,3,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s43 : Sheet r p 0 ![0,0,5,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s44 : Sheet r p 0 ![0,0,5,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s45 : Sheet r p 0 ![0,0,6,1,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s46 : Sheet r p 0 ![0,0,6,2,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s47 : Sheet r p 0 ![0,0,6,3,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s48 : Sheet r p 0 ![0,0,6,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s49 : Sheet r p 0 ![0,0,7,1,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s50 : Sheet r p 0 ![0,0,7,2,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s51 : Sheet r p 0 ![0,0,7,3,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s52 : Sheet r p 0 ![0,0,8,1,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s53 : Sheet r p 0 ![0,0,8,2,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s54 : Sheet r p 0 ![0,0,9,1,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s55 : Sheet r p 0 ![0,1,1,1,11] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s56 : Sheet r p 0 ![0,1,1,2,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s57 : Sheet r p 0 ![0,1,1,3,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s58 : Sheet r p 0 ![0,1,1,4,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s59 : Sheet r p 0 ![0,1,1,5,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s60 : Sheet r p 0 ![0,1,1,6,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s61 : Sheet r p 0 ![0,1,1,7,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s62 : Sheet r p 0 ![0,1,1,8,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s63 : Sheet r p 0 ![0,1,2,1,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s64 : Sheet r p 0 ![0,1,2,2,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s65 : Sheet r p 0 ![0,1,2,3,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s66 : Sheet r p 0 ![0,1,2,4,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s67 : Sheet r p 0 ![0,1,2,5,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s68 : Sheet r p 0 ![0,1,2,6,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s69 : Sheet r p 0 ![0,1,2,7,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s70 : Sheet r p 0 ![0,1,3,1,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s71 : Sheet r p 0 ![0,1,3,2,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s72 : Sheet r p 0 ![0,1,3,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s73 : Sheet r p 0 ![0,1,3,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s74 : Sheet r p 0 ![0,1,3,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s75 : Sheet r p 0 ![0,1,3,6,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s76 : Sheet r p 0 ![0,1,4,1,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s77 : Sheet r p 0 ![0,1,4,2,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s78 : Sheet r p 0 ![0,1,4,3,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s79 : Sheet r p 0 ![0,1,4,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s80 : Sheet r p 0 ![0,1,4,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s81 : Sheet r p 0 ![0,1,5,1,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s82 : Sheet r p 0 ![0,1,5,2,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s83 : Sheet r p 0 ![0,1,5,3,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s84 : Sheet r p 0 ![0,1,5,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s85 : Sheet r p 0 ![0,1,6,1,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s86 : Sheet r p 0 ![0,1,6,2,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s87 : Sheet r p 0 ![0,1,6,3,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s88 : Sheet r p 0 ![0,1,7,1,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s89 : Sheet r p 0 ![0,1,7,2,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s90 : Sheet r p 0 ![0,1,8,1,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s91 : Sheet r p 0 ![0,2,2,1,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s92 : Sheet r p 0 ![0,2,2,2,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s93 : Sheet r p 0 ![0,2,2,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s94 : Sheet r p 0 ![0,2,2,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s95 : Sheet r p 0 ![0,2,2,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s96 : Sheet r p 0 ![0,2,2,6,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s97 : Sheet r p 0 ![0,2,3,1,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s98 : Sheet r p 0 ![0,2,3,2,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s99 : Sheet r p 0 ![0,2,3,3,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s100 : Sheet r p 0 ![0,2,3,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s101 : Sheet r p 0 ![0,2,3,5,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s102 : Sheet r p 0 ![0,2,4,1,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s103 : Sheet r p 0 ![0,2,4,2,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s104 : Sheet r p 0 ![0,2,4,3,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s105 : Sheet r p 0 ![0,2,4,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s106 : Sheet r p 0 ![0,2,5,1,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s107 : Sheet r p 0 ![0,2,5,2,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s108 : Sheet r p 0 ![0,2,5,3,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s109 : Sheet r p 0 ![0,2,6,1,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s110 : Sheet r p 0 ![0,2,6,2,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s111 : Sheet r p 0 ![0,2,7,1,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s112 : Sheet r p 0 ![0,3,3,1,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s113 : Sheet r p 0 ![0,3,3,2,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s114 : Sheet r p 0 ![0,3,3,3,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s115 : Sheet r p 0 ![0,3,3,4,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s116 : Sheet r p 0 ![0,3,4,1,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s117 : Sheet r p 0 ![0,3,4,2,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s118 : Sheet r p 0 ![0,3,4,3,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s119 : Sheet r p 0 ![0,3,5,1,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s120 : Sheet r p 0 ![0,3,5,2,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s121 : Sheet r p 0 ![0,3,6,1,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s122 : Sheet r p 0 ![0,4,4,1,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s123 : Sheet r p 0 ![0,4,4,2,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s124 : Sheet r p 0 ![0,4,5,1,4] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s125 : Sheet r p 0 ![1,1,1,1,10] (1/1638) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s126 : Sheet r p 0 ![1,1,1,2,9] (-190/9009) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s127 : Sheet r p 0 ![1,1,1,3,8] (9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s128 : Sheet r p 0 ![1,1,1,4,7] (-32/1287) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s129 : Sheet r p 0 ![1,1,1,5,6] (5/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s130 : Sheet r p 0 ![1,1,1,6,5] (-20/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s131 : Sheet r p 0 ![1,1,1,7,4] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s132 : Sheet r p 0 ![1,1,2,1,9] (20/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s133 : Sheet r p 0 ![1,1,2,2,8] (2/231) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s134 : Sheet r p 0 ![1,1,2,3,7] (64/9009) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s135 : Sheet r p 0 ![1,1,2,4,6] (32/3861) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s136 : Sheet r p 0 ![1,1,2,5,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s137 : Sheet r p 0 ![1,1,2,6,4] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s138 : Sheet r p 0 ![1,1,3,1,8] (-17/2002) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s139 : Sheet r p 0 ![1,1,3,2,7] (-8/27027) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s140 : Sheet r p 0 ![1,1,3,3,6] (-2/33) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s141 : Sheet r p 0 ![1,1,3,4,5] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s142 : Sheet r p 0 ![1,1,3,5,4] (-464/9009) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s143 : Sheet r p 0 ![1,1,4,1,7] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s144 : Sheet r p 0 ![1,1,4,2,6] (8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s145 : Sheet r p 0 ![1,1,4,3,5] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s146 : Sheet r p 0 ![1,1,4,4,4] (80/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s147 : Sheet r p 0 ![1,1,5,1,6] (5/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s148 : Sheet r p 0 ![1,1,5,2,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s149 : Sheet r p 0 ![1,1,5,3,4] (-41/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s150 : Sheet r p 0 ![1,1,6,1,5] (-20/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s151 : Sheet r p 0 ![1,1,6,2,4] (8/429) (5/2756754) (5/51408) :=
  close_leaf (by decide +kernel)

private theorem s152 : Sheet r p 0 ![1,1,7,1,4] (32/3003) (-4/1072071) (0) :=
  close_leaf (by decide +kernel)

private theorem s153 : Sheet r p 0 ![1,2,2,1,8] (-2/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s154 : Sheet r p 0 ![1,2,2,2,7] (-992/81081) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s155 : Sheet r p 0 ![1,2,2,3,6] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s156 : Sheet r p 0 ![1,2,2,4,5] (-32/819) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s157 : Sheet r p 0 ![1,2,2,5,4] (64/27027) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s158 : Sheet r p 0 ![1,2,3,1,7] (-8/27027) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s159 : Sheet r p 0 ![1,2,3,2,6] (103/3861) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s160 : Sheet r p 0 ![1,2,3,3,5] (16/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s161 : Sheet r p 0 ![1,2,3,4,4] (80/27027) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s162 : Sheet r p 0 ![1,2,4,1,6] (-4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s163 : Sheet r p 0 ![1,2,4,2,5] (-48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s164 : Sheet r p 0 ![1,2,4,3,4] (-5/858) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s165 : Sheet r p 0 ![1,2,5,1,5] (20/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s166 : Sheet r p 0 ![1,2,5,2,4] (-2/429) (-5/3216213) (0) :=
  close_leaf (by decide +kernel)

private theorem s167 : Sheet r p 0 ![1,2,6,1,4] (8/429) (1/424116) (13/102816) :=
  close_leaf (by decide +kernel)

private theorem s168 : Sheet r p 0 ![1,3,3,1,6] (1/396) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s169 : Sheet r p 0 ![1,3,3,2,5] (-97/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s170 : Sheet r p 0 ![1,3,3,3,4] (-565/48048) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s171 : Sheet r p 0 ![1,3,4,1,5] (24/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s172 : Sheet r p 0 ![1,3,4,2,4] (40/1001) (5/12864852) (1/102816) :=
  close_leaf (by decide +kernel)

private theorem s173 : Sheet r p 0 ![1,3,5,1,4] (24/1001) (-1/2144142) (0) :=
  close_leaf (by decide +kernel)

private theorem s174 : Sheet r p 0 ![1,4,4,1,4] (-565/6006) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s175 : Sheet r p 0 ![2,2,2,1,7] (64/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s176 : Sheet r p 0 ![2,2,2,2,6] (-112/1287) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s177 : Sheet r p 0 ![2,2,2,3,5] (-32/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s178 : Sheet r p 0 ![2,2,2,4,4] (160/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s179 : Sheet r p 0 ![2,2,3,1,6] (16/1287) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s180 : Sheet r p 0 ![2,2,3,2,5] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s181 : Sheet r p 0 ![2,2,3,3,4] (-20/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s182 : Sheet r p 0 ![2,2,4,1,5] (32/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s183 : Sheet r p 0 ![2,2,4,2,4] (380/9009) (20/9648639) (1/25704) :=
  close_leaf (by decide +kernel)

private theorem s184 : Sheet r p 0 ![2,2,5,1,4] (-274/3003) (-2/1072071) (0) :=
  close_leaf (by decide +kernel)

private theorem s185 : Sheet r p 0 ![2,3,3,1,5] (-4/91) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s186 : Sheet r p 0 ![2,3,3,2,4] (-55/1092) (-5/4288284) (0) :=
  close_leaf (by decide +kernel)

private theorem s187 : Sheet r p 0 ![2,3,4,1,4] (85/4004) (5/12864852) (1/102816) :=
  close_leaf (by decide +kernel)

private theorem s188 : Sheet r p 0 ![3,3,3,1,4] (45/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s189 : Sheet r p 1 ![0,0,0,1,12] (0) (0) (0) :=
  close
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 4 s0 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s190 : Sheet r p 1 ![0,0,0,2,11] (0) (0) (0) :=
  close
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 3 s2 (by decide +kernel) (by decide +kernel))
    (child 4 s1 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s191 : Sheet r p 1 ![0,0,0,3,10] (0) (0) (0) :=
  close
    (child 2 s12 (by decide +kernel) (by decide +kernel))
    (child 2 s12 (by decide +kernel) (by decide +kernel))
    (child 2 s12 (by decide +kernel) (by decide +kernel))
    (child 3 s3 (by decide +kernel) (by decide +kernel))
    (child 4 s2 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s192 : Sheet r p 1 ![0,0,0,4,9] (0) (0) (0) :=
  close
    (child 2 s13 (by decide +kernel) (by decide +kernel))
    (child 2 s13 (by decide +kernel) (by decide +kernel))
    (child 2 s13 (by decide +kernel) (by decide +kernel))
    (child 3 s4 (by decide +kernel) (by decide +kernel))
    (child 4 s3 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s193 : Sheet r p 1 ![0,0,0,5,8] (0) (0) (0) :=
  close
    (child 2 s14 (by decide +kernel) (by decide +kernel))
    (child 2 s14 (by decide +kernel) (by decide +kernel))
    (child 2 s14 (by decide +kernel) (by decide +kernel))
    (child 3 s5 (by decide +kernel) (by decide +kernel))
    (child 4 s4 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s194 : Sheet r p 1 ![0,0,0,6,7] (0) (0) (0) :=
  close
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 3 s6 (by decide +kernel) (by decide +kernel))
    (child 4 s5 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s195 : Sheet r p 1 ![0,0,0,7,6] (0) (0) (0) :=
  close
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 3 s7 (by decide +kernel) (by decide +kernel))
    (child 4 s6 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s196 : Sheet r p 1 ![0,0,0,8,5] (0) (0) (0) :=
  close
    (child 2 s17 (by decide +kernel) (by decide +kernel))
    (child 2 s17 (by decide +kernel) (by decide +kernel))
    (child 2 s17 (by decide +kernel) (by decide +kernel))
    (child 3 s8 (by decide +kernel) (by decide +kernel))
    (child 4 s7 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s197 : Sheet r p 1 ![0,0,0,9,4] (0) (0) (0) :=
  close
    (child 2 s18 (by decide +kernel) (by decide +kernel))
    (child 2 s18 (by decide +kernel) (by decide +kernel))
    (child 2 s18 (by decide +kernel) (by decide +kernel))
    (child 3 s9 (by decide +kernel) (by decide +kernel))
    (child 4 s8 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s198 : Sheet r p 1 ![0,0,1,1,11] (0) (0) (0) :=
  close
    (child 1 s55 (by decide +kernel) (by decide +kernel))
    (child 1 s55 (by decide +kernel) (by decide +kernel))
    (child 2 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s11 (by decide +kernel) (by decide +kernel))
    (child 4 s10 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s199 : Sheet r p 1 ![0,0,1,2,10] (0) (0) (0) :=
  close
    (child 1 s56 (by decide +kernel) (by decide +kernel))
    (child 1 s56 (by decide +kernel) (by decide +kernel))
    (child 2 s20 (by decide +kernel) (by decide +kernel))
    (child 3 s12 (by decide +kernel) (by decide +kernel))
    (child 4 s11 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s200 : Sheet r p 1 ![0,0,1,3,9] (0) (0) (0) :=
  close
    (child 1 s57 (by decide +kernel) (by decide +kernel))
    (child 1 s57 (by decide +kernel) (by decide +kernel))
    (child 2 s21 (by decide +kernel) (by decide +kernel))
    (child 3 s13 (by decide +kernel) (by decide +kernel))
    (child 4 s12 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s201 : Sheet r p 1 ![0,0,1,4,8] (0) (0) (0) :=
  close
    (child 1 s58 (by decide +kernel) (by decide +kernel))
    (child 1 s58 (by decide +kernel) (by decide +kernel))
    (child 2 s22 (by decide +kernel) (by decide +kernel))
    (child 3 s14 (by decide +kernel) (by decide +kernel))
    (child 4 s13 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s202 : Sheet r p 1 ![0,0,1,5,7] (0) (0) (0) :=
  close
    (child 1 s59 (by decide +kernel) (by decide +kernel))
    (child 1 s59 (by decide +kernel) (by decide +kernel))
    (child 2 s23 (by decide +kernel) (by decide +kernel))
    (child 3 s15 (by decide +kernel) (by decide +kernel))
    (child 4 s14 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s203 : Sheet r p 1 ![0,0,1,6,6] (0) (0) (0) :=
  close
    (child 1 s60 (by decide +kernel) (by decide +kernel))
    (child 1 s60 (by decide +kernel) (by decide +kernel))
    (child 2 s24 (by decide +kernel) (by decide +kernel))
    (child 3 s16 (by decide +kernel) (by decide +kernel))
    (child 4 s15 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s204 : Sheet r p 1 ![0,0,1,7,5] (0) (0) (0) :=
  close
    (child 1 s61 (by decide +kernel) (by decide +kernel))
    (child 1 s61 (by decide +kernel) (by decide +kernel))
    (child 2 s25 (by decide +kernel) (by decide +kernel))
    (child 3 s17 (by decide +kernel) (by decide +kernel))
    (child 4 s16 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s205 : Sheet r p 1 ![0,0,1,8,4] (0) (0) (0) :=
  close
    (child 1 s62 (by decide +kernel) (by decide +kernel))
    (child 1 s62 (by decide +kernel) (by decide +kernel))
    (child 2 s26 (by decide +kernel) (by decide +kernel))
    (child 3 s18 (by decide +kernel) (by decide +kernel))
    (child 4 s17 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s206 : Sheet r p 1 ![0,0,2,1,10] (0) (0) (0) :=
  close
    (child 1 s63 (by decide +kernel) (by decide +kernel))
    (child 1 s63 (by decide +kernel) (by decide +kernel))
    (child 2 s27 (by decide +kernel) (by decide +kernel))
    (child 3 s20 (by decide +kernel) (by decide +kernel))
    (child 4 s19 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s207 : Sheet r p 1 ![0,0,2,2,9] (0) (0) (0) :=
  close
    (child 1 s64 (by decide +kernel) (by decide +kernel))
    (child 1 s64 (by decide +kernel) (by decide +kernel))
    (child 2 s28 (by decide +kernel) (by decide +kernel))
    (child 3 s21 (by decide +kernel) (by decide +kernel))
    (child 4 s20 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s208 : Sheet r p 1 ![0,0,2,3,8] (0) (0) (0) :=
  close
    (child 1 s65 (by decide +kernel) (by decide +kernel))
    (child 1 s65 (by decide +kernel) (by decide +kernel))
    (child 2 s29 (by decide +kernel) (by decide +kernel))
    (child 3 s22 (by decide +kernel) (by decide +kernel))
    (child 4 s21 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s209 : Sheet r p 1 ![0,0,2,4,7] (0) (0) (0) :=
  close
    (child 1 s66 (by decide +kernel) (by decide +kernel))
    (child 1 s66 (by decide +kernel) (by decide +kernel))
    (child 2 s30 (by decide +kernel) (by decide +kernel))
    (child 3 s23 (by decide +kernel) (by decide +kernel))
    (child 4 s22 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s210 : Sheet r p 1 ![0,0,2,5,6] (0) (0) (0) :=
  close
    (child 1 s67 (by decide +kernel) (by decide +kernel))
    (child 1 s67 (by decide +kernel) (by decide +kernel))
    (child 2 s31 (by decide +kernel) (by decide +kernel))
    (child 3 s24 (by decide +kernel) (by decide +kernel))
    (child 4 s23 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s211 : Sheet r p 1 ![0,0,2,6,5] (0) (0) (0) :=
  close
    (child 1 s68 (by decide +kernel) (by decide +kernel))
    (child 1 s68 (by decide +kernel) (by decide +kernel))
    (child 2 s32 (by decide +kernel) (by decide +kernel))
    (child 3 s25 (by decide +kernel) (by decide +kernel))
    (child 4 s24 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s212 : Sheet r p 1 ![0,0,2,7,4] (0) (0) (0) :=
  close
    (child 1 s69 (by decide +kernel) (by decide +kernel))
    (child 1 s69 (by decide +kernel) (by decide +kernel))
    (child 2 s33 (by decide +kernel) (by decide +kernel))
    (child 3 s26 (by decide +kernel) (by decide +kernel))
    (child 4 s25 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s213 : Sheet r p 1 ![0,0,3,1,9] (0) (0) (0) :=
  close
    (child 1 s70 (by decide +kernel) (by decide +kernel))
    (child 1 s70 (by decide +kernel) (by decide +kernel))
    (child 2 s34 (by decide +kernel) (by decide +kernel))
    (child 3 s28 (by decide +kernel) (by decide +kernel))
    (child 4 s27 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s214 : Sheet r p 1 ![0,0,3,2,8] (0) (0) (0) :=
  close
    (child 1 s71 (by decide +kernel) (by decide +kernel))
    (child 1 s71 (by decide +kernel) (by decide +kernel))
    (child 2 s35 (by decide +kernel) (by decide +kernel))
    (child 3 s29 (by decide +kernel) (by decide +kernel))
    (child 4 s28 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s215 : Sheet r p 1 ![0,0,3,3,7] (0) (0) (0) :=
  close
    (child 1 s72 (by decide +kernel) (by decide +kernel))
    (child 1 s72 (by decide +kernel) (by decide +kernel))
    (child 2 s36 (by decide +kernel) (by decide +kernel))
    (child 3 s30 (by decide +kernel) (by decide +kernel))
    (child 4 s29 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s216 : Sheet r p 1 ![0,0,3,4,6] (0) (0) (0) :=
  close
    (child 1 s73 (by decide +kernel) (by decide +kernel))
    (child 1 s73 (by decide +kernel) (by decide +kernel))
    (child 2 s37 (by decide +kernel) (by decide +kernel))
    (child 3 s31 (by decide +kernel) (by decide +kernel))
    (child 4 s30 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s217 : Sheet r p 1 ![0,0,3,5,5] (0) (0) (0) :=
  close
    (child 1 s74 (by decide +kernel) (by decide +kernel))
    (child 1 s74 (by decide +kernel) (by decide +kernel))
    (child 2 s38 (by decide +kernel) (by decide +kernel))
    (child 3 s32 (by decide +kernel) (by decide +kernel))
    (child 4 s31 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s218 : Sheet r p 1 ![0,0,3,6,4] (0) (0) (0) :=
  close
    (child 1 s75 (by decide +kernel) (by decide +kernel))
    (child 1 s75 (by decide +kernel) (by decide +kernel))
    (child 2 s39 (by decide +kernel) (by decide +kernel))
    (child 3 s33 (by decide +kernel) (by decide +kernel))
    (child 4 s32 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s219 : Sheet r p 1 ![0,0,4,1,8] (0) (0) (0) :=
  close
    (child 1 s76 (by decide +kernel) (by decide +kernel))
    (child 1 s76 (by decide +kernel) (by decide +kernel))
    (child 2 s40 (by decide +kernel) (by decide +kernel))
    (child 3 s35 (by decide +kernel) (by decide +kernel))
    (child 4 s34 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s220 : Sheet r p 1 ![0,0,4,2,7] (0) (0) (0) :=
  close
    (child 1 s77 (by decide +kernel) (by decide +kernel))
    (child 1 s77 (by decide +kernel) (by decide +kernel))
    (child 2 s41 (by decide +kernel) (by decide +kernel))
    (child 3 s36 (by decide +kernel) (by decide +kernel))
    (child 4 s35 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s221 : Sheet r p 1 ![0,0,4,3,6] (0) (0) (0) :=
  close
    (child 1 s78 (by decide +kernel) (by decide +kernel))
    (child 1 s78 (by decide +kernel) (by decide +kernel))
    (child 2 s42 (by decide +kernel) (by decide +kernel))
    (child 3 s37 (by decide +kernel) (by decide +kernel))
    (child 4 s36 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s222 : Sheet r p 1 ![0,0,4,4,5] (0) (0) (0) :=
  close
    (child 1 s79 (by decide +kernel) (by decide +kernel))
    (child 1 s79 (by decide +kernel) (by decide +kernel))
    (child 2 s43 (by decide +kernel) (by decide +kernel))
    (child 3 s38 (by decide +kernel) (by decide +kernel))
    (child 4 s37 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s223 : Sheet r p 1 ![0,0,4,5,4] (0) (0) (0) :=
  close
    (child 1 s80 (by decide +kernel) (by decide +kernel))
    (child 1 s80 (by decide +kernel) (by decide +kernel))
    (child 2 s44 (by decide +kernel) (by decide +kernel))
    (child 3 s39 (by decide +kernel) (by decide +kernel))
    (child 4 s38 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s224 : Sheet r p 1 ![0,0,5,1,7] (0) (0) (0) :=
  close
    (child 1 s81 (by decide +kernel) (by decide +kernel))
    (child 1 s81 (by decide +kernel) (by decide +kernel))
    (child 2 s45 (by decide +kernel) (by decide +kernel))
    (child 3 s41 (by decide +kernel) (by decide +kernel))
    (child 4 s40 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s225 : Sheet r p 1 ![0,0,5,2,6] (0) (0) (0) :=
  close
    (child 1 s82 (by decide +kernel) (by decide +kernel))
    (child 1 s82 (by decide +kernel) (by decide +kernel))
    (child 2 s46 (by decide +kernel) (by decide +kernel))
    (child 3 s42 (by decide +kernel) (by decide +kernel))
    (child 4 s41 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s226 : Sheet r p 1 ![0,0,5,3,5] (0) (0) (0) :=
  close
    (child 1 s83 (by decide +kernel) (by decide +kernel))
    (child 1 s83 (by decide +kernel) (by decide +kernel))
    (child 2 s47 (by decide +kernel) (by decide +kernel))
    (child 3 s43 (by decide +kernel) (by decide +kernel))
    (child 4 s42 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s227 : Sheet r p 1 ![0,0,5,4,4] (0) (0) (0) :=
  close
    (child 1 s84 (by decide +kernel) (by decide +kernel))
    (child 1 s84 (by decide +kernel) (by decide +kernel))
    (child 2 s48 (by decide +kernel) (by decide +kernel))
    (child 3 s44 (by decide +kernel) (by decide +kernel))
    (child 4 s43 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s228 : Sheet r p 1 ![0,0,6,1,6] (0) (0) (0) :=
  close
    (child 1 s85 (by decide +kernel) (by decide +kernel))
    (child 1 s85 (by decide +kernel) (by decide +kernel))
    (child 2 s49 (by decide +kernel) (by decide +kernel))
    (child 3 s46 (by decide +kernel) (by decide +kernel))
    (child 4 s45 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s229 : Sheet r p 1 ![0,0,6,2,5] (0) (0) (0) :=
  close
    (child 1 s86 (by decide +kernel) (by decide +kernel))
    (child 1 s86 (by decide +kernel) (by decide +kernel))
    (child 2 s50 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 4 s46 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s230 : Sheet r p 1 ![0,0,6,3,4] (0) (0) (0) :=
  close
    (child 1 s87 (by decide +kernel) (by decide +kernel))
    (child 1 s87 (by decide +kernel) (by decide +kernel))
    (child 2 s51 (by decide +kernel) (by decide +kernel))
    (child 3 s48 (by decide +kernel) (by decide +kernel))
    (child 4 s47 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s231 : Sheet r p 1 ![0,0,7,1,5] (0) (0) (0) :=
  close
    (child 1 s88 (by decide +kernel) (by decide +kernel))
    (child 1 s88 (by decide +kernel) (by decide +kernel))
    (child 2 s52 (by decide +kernel) (by decide +kernel))
    (child 3 s50 (by decide +kernel) (by decide +kernel))
    (child 4 s49 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s232 : Sheet r p 1 ![0,0,7,2,4] (0) (0) (0) :=
  close
    (child 1 s89 (by decide +kernel) (by decide +kernel))
    (child 1 s89 (by decide +kernel) (by decide +kernel))
    (child 2 s53 (by decide +kernel) (by decide +kernel))
    (child 3 s51 (by decide +kernel) (by decide +kernel))
    (child 4 s50 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s233 : Sheet r p 1 ![0,0,8,1,4] (0) (0) (0) :=
  close
    (child 1 s90 (by decide +kernel) (by decide +kernel))
    (child 1 s90 (by decide +kernel) (by decide +kernel))
    (child 2 s54 (by decide +kernel) (by decide +kernel))
    (child 3 s53 (by decide +kernel) (by decide +kernel))
    (child 4 s52 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s234 : Sheet r p 1 ![0,1,1,1,10] (1/8190) (0) (0) :=
  close
    (child 0 s125 (by decide +kernel) (by decide +kernel))
    (child 2 s63 (by decide +kernel) (by decide +kernel))
    (child 2 s63 (by decide +kernel) (by decide +kernel))
    (child 3 s56 (by decide +kernel) (by decide +kernel))
    (child 4 s55 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s235 : Sheet r p 1 ![0,1,1,2,9] (-38/9009) (0) (0) :=
  close
    (child 0 s126 (by decide +kernel) (by decide +kernel))
    (child 2 s64 (by decide +kernel) (by decide +kernel))
    (child 2 s64 (by decide +kernel) (by decide +kernel))
    (child 3 s57 (by decide +kernel) (by decide +kernel))
    (child 4 s56 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s236 : Sheet r p 1 ![0,1,1,3,8] (9/5005) (0) (0) :=
  close
    (child 0 s127 (by decide +kernel) (by decide +kernel))
    (child 2 s65 (by decide +kernel) (by decide +kernel))
    (child 2 s65 (by decide +kernel) (by decide +kernel))
    (child 3 s58 (by decide +kernel) (by decide +kernel))
    (child 4 s57 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s237 : Sheet r p 1 ![0,1,1,4,7] (-32/6435) (0) (0) :=
  close
    (child 0 s128 (by decide +kernel) (by decide +kernel))
    (child 2 s66 (by decide +kernel) (by decide +kernel))
    (child 2 s66 (by decide +kernel) (by decide +kernel))
    (child 3 s59 (by decide +kernel) (by decide +kernel))
    (child 4 s58 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s238 : Sheet r p 1 ![0,1,1,5,6] (1/429) (0) (0) :=
  close
    (child 0 s129 (by decide +kernel) (by decide +kernel))
    (child 2 s67 (by decide +kernel) (by decide +kernel))
    (child 2 s67 (by decide +kernel) (by decide +kernel))
    (child 3 s60 (by decide +kernel) (by decide +kernel))
    (child 4 s59 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s239 : Sheet r p 1 ![0,1,1,6,5] (-4/429) (0) (0) :=
  close
    (child 0 s130 (by decide +kernel) (by decide +kernel))
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 3 s61 (by decide +kernel) (by decide +kernel))
    (child 4 s60 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s240 : Sheet r p 1 ![0,1,1,7,4] (32/15015) (0) (0) :=
  close
    (child 0 s131 (by decide +kernel) (by decide +kernel))
    (child 2 s69 (by decide +kernel) (by decide +kernel))
    (child 2 s69 (by decide +kernel) (by decide +kernel))
    (child 3 s62 (by decide +kernel) (by decide +kernel))
    (child 4 s61 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s241 : Sheet r p 1 ![0,1,2,1,9] (4/3003) (0) (0) :=
  close
    (child 0 s132 (by decide +kernel) (by decide +kernel))
    (child 1 s91 (by decide +kernel) (by decide +kernel))
    (child 2 s70 (by decide +kernel) (by decide +kernel))
    (child 3 s64 (by decide +kernel) (by decide +kernel))
    (child 4 s63 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s242 : Sheet r p 1 ![0,1,2,2,8] (2/1155) (0) (0) :=
  close
    (child 0 s133 (by decide +kernel) (by decide +kernel))
    (child 1 s92 (by decide +kernel) (by decide +kernel))
    (child 2 s71 (by decide +kernel) (by decide +kernel))
    (child 3 s65 (by decide +kernel) (by decide +kernel))
    (child 4 s64 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s243 : Sheet r p 1 ![0,1,2,3,7] (64/45045) (0) (0) :=
  close
    (child 0 s134 (by decide +kernel) (by decide +kernel))
    (child 1 s93 (by decide +kernel) (by decide +kernel))
    (child 2 s72 (by decide +kernel) (by decide +kernel))
    (child 3 s66 (by decide +kernel) (by decide +kernel))
    (child 4 s65 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s244 : Sheet r p 1 ![0,1,2,4,6] (32/19305) (0) (0) :=
  close
    (child 0 s135 (by decide +kernel) (by decide +kernel))
    (child 1 s94 (by decide +kernel) (by decide +kernel))
    (child 2 s73 (by decide +kernel) (by decide +kernel))
    (child 3 s67 (by decide +kernel) (by decide +kernel))
    (child 4 s66 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s245 : Sheet r p 1 ![0,1,2,5,5] (4/1001) (0) (0) :=
  close
    (child 0 s136 (by decide +kernel) (by decide +kernel))
    (child 1 s95 (by decide +kernel) (by decide +kernel))
    (child 2 s74 (by decide +kernel) (by decide +kernel))
    (child 3 s68 (by decide +kernel) (by decide +kernel))
    (child 4 s67 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s246 : Sheet r p 1 ![0,1,2,6,4] (8/2145) (0) (0) :=
  close
    (child 0 s137 (by decide +kernel) (by decide +kernel))
    (child 1 s96 (by decide +kernel) (by decide +kernel))
    (child 2 s75 (by decide +kernel) (by decide +kernel))
    (child 3 s69 (by decide +kernel) (by decide +kernel))
    (child 4 s68 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s247 : Sheet r p 1 ![0,1,3,1,8] (-17/10010) (0) (0) :=
  close
    (child 0 s138 (by decide +kernel) (by decide +kernel))
    (child 1 s97 (by decide +kernel) (by decide +kernel))
    (child 2 s76 (by decide +kernel) (by decide +kernel))
    (child 3 s71 (by decide +kernel) (by decide +kernel))
    (child 4 s70 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s248 : Sheet r p 1 ![0,1,3,2,7] (-8/135135) (0) (0) :=
  close
    (child 0 s139 (by decide +kernel) (by decide +kernel))
    (child 1 s98 (by decide +kernel) (by decide +kernel))
    (child 2 s77 (by decide +kernel) (by decide +kernel))
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 4 s71 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s249 : Sheet r p 1 ![0,1,3,3,6] (-2/165) (0) (0) :=
  close
    (child 0 s140 (by decide +kernel) (by decide +kernel))
    (child 1 s99 (by decide +kernel) (by decide +kernel))
    (child 2 s78 (by decide +kernel) (by decide +kernel))
    (child 3 s73 (by decide +kernel) (by decide +kernel))
    (child 4 s72 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s250 : Sheet r p 1 ![0,1,3,4,5] (24/5005) (0) (0) :=
  close
    (child 0 s141 (by decide +kernel) (by decide +kernel))
    (child 1 s100 (by decide +kernel) (by decide +kernel))
    (child 2 s79 (by decide +kernel) (by decide +kernel))
    (child 3 s74 (by decide +kernel) (by decide +kernel))
    (child 4 s73 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s251 : Sheet r p 1 ![0,1,3,5,4] (-464/45045) (0) (0) :=
  close
    (child 0 s142 (by decide +kernel) (by decide +kernel))
    (child 1 s101 (by decide +kernel) (by decide +kernel))
    (child 2 s80 (by decide +kernel) (by decide +kernel))
    (child 3 s75 (by decide +kernel) (by decide +kernel))
    (child 4 s74 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s252 : Sheet r p 1 ![0,1,4,1,7] (32/15015) (0) (0) :=
  close
    (child 0 s143 (by decide +kernel) (by decide +kernel))
    (child 1 s102 (by decide +kernel) (by decide +kernel))
    (child 2 s81 (by decide +kernel) (by decide +kernel))
    (child 3 s77 (by decide +kernel) (by decide +kernel))
    (child 4 s76 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s253 : Sheet r p 1 ![0,1,4,2,6] (8/2145) (0) (0) :=
  close
    (child 0 s144 (by decide +kernel) (by decide +kernel))
    (child 1 s103 (by decide +kernel) (by decide +kernel))
    (child 2 s82 (by decide +kernel) (by decide +kernel))
    (child 3 s78 (by decide +kernel) (by decide +kernel))
    (child 4 s77 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s254 : Sheet r p 1 ![0,1,4,3,5] (24/5005) (0) (0) :=
  close
    (child 0 s145 (by decide +kernel) (by decide +kernel))
    (child 1 s104 (by decide +kernel) (by decide +kernel))
    (child 2 s83 (by decide +kernel) (by decide +kernel))
    (child 3 s79 (by decide +kernel) (by decide +kernel))
    (child 4 s78 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s255 : Sheet r p 1 ![0,1,4,4,4] (16/3003) (0) (0) :=
  close
    (child 0 s146 (by decide +kernel) (by decide +kernel))
    (child 1 s105 (by decide +kernel) (by decide +kernel))
    (child 2 s84 (by decide +kernel) (by decide +kernel))
    (child 3 s80 (by decide +kernel) (by decide +kernel))
    (child 4 s79 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s256 : Sheet r p 1 ![0,1,5,1,6] (1/429) (0) (0) :=
  close
    (child 0 s147 (by decide +kernel) (by decide +kernel))
    (child 1 s106 (by decide +kernel) (by decide +kernel))
    (child 2 s85 (by decide +kernel) (by decide +kernel))
    (child 3 s82 (by decide +kernel) (by decide +kernel))
    (child 4 s81 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s257 : Sheet r p 1 ![0,1,5,2,5] (4/1001) (0) (0) :=
  close
    (child 0 s148 (by decide +kernel) (by decide +kernel))
    (child 1 s107 (by decide +kernel) (by decide +kernel))
    (child 2 s86 (by decide +kernel) (by decide +kernel))
    (child 3 s83 (by decide +kernel) (by decide +kernel))
    (child 4 s82 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s258 : Sheet r p 1 ![0,1,5,3,4] (-41/5005) (0) (0) :=
  close
    (child 0 s149 (by decide +kernel) (by decide +kernel))
    (child 1 s108 (by decide +kernel) (by decide +kernel))
    (child 2 s87 (by decide +kernel) (by decide +kernel))
    (child 3 s84 (by decide +kernel) (by decide +kernel))
    (child 4 s83 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s259 : Sheet r p 1 ![0,1,6,1,5] (-4/429) (0) (0) :=
  close
    (child 0 s150 (by decide +kernel) (by decide +kernel))
    (child 1 s109 (by decide +kernel) (by decide +kernel))
    (child 2 s88 (by decide +kernel) (by decide +kernel))
    (child 3 s86 (by decide +kernel) (by decide +kernel))
    (child 4 s85 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s260 : Sheet r p 1 ![0,1,6,2,4] (8/2145) (1/2756754) (1/51408) :=
  close
    (child 0 s151 (by decide +kernel) (by decide +kernel))
    (child 1 s110 (by decide +kernel) (by decide +kernel))
    (child 2 s89 (by decide +kernel) (by decide +kernel))
    (child 3 s87 (by decide +kernel) (by decide +kernel))
    (child 4 s86 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s261 : Sheet r p 1 ![0,1,7,1,4] (32/15015) (-4/5360355) (0) :=
  close
    (child 0 s152 (by decide +kernel) (by decide +kernel))
    (child 1 s111 (by decide +kernel) (by decide +kernel))
    (child 2 s90 (by decide +kernel) (by decide +kernel))
    (child 3 s89 (by decide +kernel) (by decide +kernel))
    (child 4 s88 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s262 : Sheet r p 1 ![0,2,2,1,8] (-2/2145) (0) (0) :=
  close
    (child 0 s153 (by decide +kernel) (by decide +kernel))
    (child 2 s97 (by decide +kernel) (by decide +kernel))
    (child 2 s97 (by decide +kernel) (by decide +kernel))
    (child 3 s92 (by decide +kernel) (by decide +kernel))
    (child 4 s91 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s263 : Sheet r p 1 ![0,2,2,2,7] (-992/405405) (0) (0) :=
  close
    (child 0 s154 (by decide +kernel) (by decide +kernel))
    (child 2 s98 (by decide +kernel) (by decide +kernel))
    (child 2 s98 (by decide +kernel) (by decide +kernel))
    (child 3 s93 (by decide +kernel) (by decide +kernel))
    (child 4 s92 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s264 : Sheet r p 1 ![0,2,2,3,6] (4/715) (0) (0) :=
  close
    (child 0 s155 (by decide +kernel) (by decide +kernel))
    (child 2 s99 (by decide +kernel) (by decide +kernel))
    (child 2 s99 (by decide +kernel) (by decide +kernel))
    (child 3 s94 (by decide +kernel) (by decide +kernel))
    (child 4 s93 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s265 : Sheet r p 1 ![0,2,2,4,5] (-32/4095) (0) (0) :=
  close
    (child 0 s156 (by decide +kernel) (by decide +kernel))
    (child 2 s100 (by decide +kernel) (by decide +kernel))
    (child 2 s100 (by decide +kernel) (by decide +kernel))
    (child 3 s95 (by decide +kernel) (by decide +kernel))
    (child 4 s94 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s266 : Sheet r p 1 ![0,2,2,5,4] (64/135135) (0) (0) :=
  close
    (child 0 s157 (by decide +kernel) (by decide +kernel))
    (child 2 s101 (by decide +kernel) (by decide +kernel))
    (child 2 s101 (by decide +kernel) (by decide +kernel))
    (child 3 s96 (by decide +kernel) (by decide +kernel))
    (child 4 s95 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s267 : Sheet r p 1 ![0,2,3,1,7] (-8/135135) (0) (0) :=
  close
    (child 0 s158 (by decide +kernel) (by decide +kernel))
    (child 1 s112 (by decide +kernel) (by decide +kernel))
    (child 2 s102 (by decide +kernel) (by decide +kernel))
    (child 3 s98 (by decide +kernel) (by decide +kernel))
    (child 4 s97 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s268 : Sheet r p 1 ![0,2,3,2,6] (103/19305) (0) (0) :=
  close
    (child 0 s159 (by decide +kernel) (by decide +kernel))
    (child 1 s113 (by decide +kernel) (by decide +kernel))
    (child 2 s103 (by decide +kernel) (by decide +kernel))
    (child 3 s99 (by decide +kernel) (by decide +kernel))
    (child 4 s98 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s269 : Sheet r p 1 ![0,2,3,3,5] (16/5005) (0) (0) :=
  close
    (child 0 s160 (by decide +kernel) (by decide +kernel))
    (child 1 s114 (by decide +kernel) (by decide +kernel))
    (child 2 s104 (by decide +kernel) (by decide +kernel))
    (child 3 s100 (by decide +kernel) (by decide +kernel))
    (child 4 s99 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s270 : Sheet r p 1 ![0,2,3,4,4] (16/27027) (0) (0) :=
  close
    (child 0 s161 (by decide +kernel) (by decide +kernel))
    (child 1 s115 (by decide +kernel) (by decide +kernel))
    (child 2 s105 (by decide +kernel) (by decide +kernel))
    (child 3 s101 (by decide +kernel) (by decide +kernel))
    (child 4 s100 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s271 : Sheet r p 1 ![0,2,4,1,6] (-4/715) (0) (0) :=
  close
    (child 0 s162 (by decide +kernel) (by decide +kernel))
    (child 1 s116 (by decide +kernel) (by decide +kernel))
    (child 2 s106 (by decide +kernel) (by decide +kernel))
    (child 3 s103 (by decide +kernel) (by decide +kernel))
    (child 4 s102 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s272 : Sheet r p 1 ![0,2,4,2,5] (-48/5005) (0) (0) :=
  close
    (child 0 s163 (by decide +kernel) (by decide +kernel))
    (child 1 s117 (by decide +kernel) (by decide +kernel))
    (child 2 s107 (by decide +kernel) (by decide +kernel))
    (child 3 s104 (by decide +kernel) (by decide +kernel))
    (child 4 s103 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s273 : Sheet r p 1 ![0,2,4,3,4] (-1/858) (0) (0) :=
  close
    (child 0 s164 (by decide +kernel) (by decide +kernel))
    (child 1 s118 (by decide +kernel) (by decide +kernel))
    (child 2 s108 (by decide +kernel) (by decide +kernel))
    (child 3 s105 (by decide +kernel) (by decide +kernel))
    (child 4 s104 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s274 : Sheet r p 1 ![0,2,5,1,5] (4/1001) (0) (0) :=
  close
    (child 0 s165 (by decide +kernel) (by decide +kernel))
    (child 1 s119 (by decide +kernel) (by decide +kernel))
    (child 2 s109 (by decide +kernel) (by decide +kernel))
    (child 3 s107 (by decide +kernel) (by decide +kernel))
    (child 4 s106 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s275 : Sheet r p 1 ![0,2,5,2,4] (-2/2145) (-1/3216213) (0) :=
  close
    (child 0 s166 (by decide +kernel) (by decide +kernel))
    (child 1 s120 (by decide +kernel) (by decide +kernel))
    (child 2 s110 (by decide +kernel) (by decide +kernel))
    (child 3 s108 (by decide +kernel) (by decide +kernel))
    (child 4 s107 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s276 : Sheet r p 1 ![0,2,6,1,4] (8/2145) (1/2120580) (13/514080) :=
  close
    (child 0 s167 (by decide +kernel) (by decide +kernel))
    (child 1 s121 (by decide +kernel) (by decide +kernel))
    (child 2 s111 (by decide +kernel) (by decide +kernel))
    (child 3 s110 (by decide +kernel) (by decide +kernel))
    (child 4 s109 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s277 : Sheet r p 1 ![0,3,3,1,6] (1/1980) (0) (0) :=
  close
    (child 0 s168 (by decide +kernel) (by decide +kernel))
    (child 2 s116 (by decide +kernel) (by decide +kernel))
    (child 2 s116 (by decide +kernel) (by decide +kernel))
    (child 3 s113 (by decide +kernel) (by decide +kernel))
    (child 4 s112 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s278 : Sheet r p 1 ![0,3,3,2,5] (-97/15015) (0) (0) :=
  close
    (child 0 s169 (by decide +kernel) (by decide +kernel))
    (child 2 s117 (by decide +kernel) (by decide +kernel))
    (child 2 s117 (by decide +kernel) (by decide +kernel))
    (child 3 s114 (by decide +kernel) (by decide +kernel))
    (child 4 s113 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s279 : Sheet r p 1 ![0,3,3,3,4] (-113/48048) (0) (0) :=
  close
    (child 0 s170 (by decide +kernel) (by decide +kernel))
    (child 2 s118 (by decide +kernel) (by decide +kernel))
    (child 2 s118 (by decide +kernel) (by decide +kernel))
    (child 3 s115 (by decide +kernel) (by decide +kernel))
    (child 4 s114 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s280 : Sheet r p 1 ![0,3,4,1,5] (24/5005) (0) (0) :=
  close
    (child 0 s171 (by decide +kernel) (by decide +kernel))
    (child 1 s122 (by decide +kernel) (by decide +kernel))
    (child 2 s119 (by decide +kernel) (by decide +kernel))
    (child 3 s117 (by decide +kernel) (by decide +kernel))
    (child 4 s116 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s281 : Sheet r p 1 ![0,3,4,2,4] (8/1001) (1/12864852) (1/514080) :=
  close
    (child 0 s172 (by decide +kernel) (by decide +kernel))
    (child 1 s123 (by decide +kernel) (by decide +kernel))
    (child 2 s120 (by decide +kernel) (by decide +kernel))
    (child 3 s118 (by decide +kernel) (by decide +kernel))
    (child 4 s117 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s282 : Sheet r p 1 ![0,3,5,1,4] (24/5005) (-1/10720710) (0) :=
  close
    (child 0 s173 (by decide +kernel) (by decide +kernel))
    (child 1 s124 (by decide +kernel) (by decide +kernel))
    (child 2 s121 (by decide +kernel) (by decide +kernel))
    (child 3 s120 (by decide +kernel) (by decide +kernel))
    (child 4 s119 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s283 : Sheet r p 1 ![0,4,4,1,4] (-113/6006) (0) (0) :=
  close
    (child 0 s174 (by decide +kernel) (by decide +kernel))
    (child 2 s124 (by decide +kernel) (by decide +kernel))
    (child 2 s124 (by decide +kernel) (by decide +kernel))
    (child 3 s123 (by decide +kernel) (by decide +kernel))
    (child 4 s122 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s284 : Sheet r p 1 ![1,1,1,1,9] (-1/10010) (0) (0) :=
  close
    (child 2 s132 (by decide +kernel) (by decide +kernel))
    (child 2 s132 (by decide +kernel) (by decide +kernel))
    (child 2 s132 (by decide +kernel) (by decide +kernel))
    (child 3 s126 (by decide +kernel) (by decide +kernel))
    (child 4 s125 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s285 : Sheet r p 1 ![1,1,1,2,8] (25/9009) (0) (0) :=
  close
    (child 2 s133 (by decide +kernel) (by decide +kernel))
    (child 2 s133 (by decide +kernel) (by decide +kernel))
    (child 2 s133 (by decide +kernel) (by decide +kernel))
    (child 3 s127 (by decide +kernel) (by decide +kernel))
    (child 4 s126 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s286 : Sheet r p 1 ![1,1,1,3,7] (7/6435) (0) (0) :=
  close
    (child 2 s134 (by decide +kernel) (by decide +kernel))
    (child 2 s134 (by decide +kernel) (by decide +kernel))
    (child 2 s134 (by decide +kernel) (by decide +kernel))
    (child 3 s128 (by decide +kernel) (by decide +kernel))
    (child 4 s127 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s287 : Sheet r p 1 ![1,1,1,4,6] (1/429) (0) (0) :=
  close
    (child 2 s135 (by decide +kernel) (by decide +kernel))
    (child 2 s135 (by decide +kernel) (by decide +kernel))
    (child 2 s135 (by decide +kernel) (by decide +kernel))
    (child 3 s129 (by decide +kernel) (by decide +kernel))
    (child 4 s128 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s288 : Sheet r p 1 ![1,1,1,5,5] (5/1001) (0) (0) :=
  close
    (child 2 s136 (by decide +kernel) (by decide +kernel))
    (child 2 s136 (by decide +kernel) (by decide +kernel))
    (child 2 s136 (by decide +kernel) (by decide +kernel))
    (child 3 s130 (by decide +kernel) (by decide +kernel))
    (child 4 s129 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s289 : Sheet r p 1 ![1,1,1,6,4] (4/1001) (0) (0) :=
  close
    (child 2 s137 (by decide +kernel) (by decide +kernel))
    (child 2 s137 (by decide +kernel) (by decide +kernel))
    (child 2 s137 (by decide +kernel) (by decide +kernel))
    (child 3 s131 (by decide +kernel) (by decide +kernel))
    (child 4 s130 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s290 : Sheet r p 1 ![1,1,2,1,8] (-1/2002) (0) (0) :=
  close
    (child 1 s153 (by decide +kernel) (by decide +kernel))
    (child 1 s153 (by decide +kernel) (by decide +kernel))
    (child 2 s138 (by decide +kernel) (by decide +kernel))
    (child 3 s133 (by decide +kernel) (by decide +kernel))
    (child 4 s132 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s291 : Sheet r p 1 ![1,1,2,2,7] (-146/81081) (0) (0) :=
  close
    (child 1 s154 (by decide +kernel) (by decide +kernel))
    (child 1 s154 (by decide +kernel) (by decide +kernel))
    (child 2 s139 (by decide +kernel) (by decide +kernel))
    (child 3 s134 (by decide +kernel) (by decide +kernel))
    (child 4 s133 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s292 : Sheet r p 1 ![1,1,2,3,6] (58/27027) (0) (0) :=
  close
    (child 1 s155 (by decide +kernel) (by decide +kernel))
    (child 1 s155 (by decide +kernel) (by decide +kernel))
    (child 2 s140 (by decide +kernel) (by decide +kernel))
    (child 3 s135 (by decide +kernel) (by decide +kernel))
    (child 4 s134 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s293 : Sheet r p 1 ![1,1,2,4,5] (-20/3861) (0) (0) :=
  close
    (child 1 s156 (by decide +kernel) (by decide +kernel))
    (child 1 s156 (by decide +kernel) (by decide +kernel))
    (child 2 s141 (by decide +kernel) (by decide +kernel))
    (child 3 s136 (by decide +kernel) (by decide +kernel))
    (child 4 s135 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s294 : Sheet r p 1 ![1,1,2,5,4] (-4/2457) (0) (0) :=
  close
    (child 1 s157 (by decide +kernel) (by decide +kernel))
    (child 1 s157 (by decide +kernel) (by decide +kernel))
    (child 2 s142 (by decide +kernel) (by decide +kernel))
    (child 3 s137 (by decide +kernel) (by decide +kernel))
    (child 4 s136 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s295 : Sheet r p 1 ![1,1,3,1,7] (23/90090) (0) (0) :=
  close
    (child 1 s158 (by decide +kernel) (by decide +kernel))
    (child 1 s158 (by decide +kernel) (by decide +kernel))
    (child 2 s143 (by decide +kernel) (by decide +kernel))
    (child 3 s139 (by decide +kernel) (by decide +kernel))
    (child 4 s138 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s296 : Sheet r p 1 ![1,1,3,2,6] (20/9009) (0) (0) :=
  close
    (child 1 s159 (by decide +kernel) (by decide +kernel))
    (child 1 s159 (by decide +kernel) (by decide +kernel))
    (child 2 s144 (by decide +kernel) (by decide +kernel))
    (child 3 s140 (by decide +kernel) (by decide +kernel))
    (child 4 s139 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s297 : Sheet r p 1 ![1,1,3,3,5] (58/15015) (0) (0) :=
  close
    (child 1 s160 (by decide +kernel) (by decide +kernel))
    (child 1 s160 (by decide +kernel) (by decide +kernel))
    (child 2 s145 (by decide +kernel) (by decide +kernel))
    (child 3 s141 (by decide +kernel) (by decide +kernel))
    (child 4 s140 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s298 : Sheet r p 1 ![1,1,3,4,4] (136/135135) (0) (0) :=
  close
    (child 1 s161 (by decide +kernel) (by decide +kernel))
    (child 1 s161 (by decide +kernel) (by decide +kernel))
    (child 2 s146 (by decide +kernel) (by decide +kernel))
    (child 3 s142 (by decide +kernel) (by decide +kernel))
    (child 4 s141 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s299 : Sheet r p 1 ![1,1,4,1,6] (-3/1001) (0) (0) :=
  close
    (child 1 s162 (by decide +kernel) (by decide +kernel))
    (child 1 s162 (by decide +kernel) (by decide +kernel))
    (child 2 s147 (by decide +kernel) (by decide +kernel))
    (child 3 s144 (by decide +kernel) (by decide +kernel))
    (child 4 s143 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s300 : Sheet r p 1 ![1,1,4,2,5] (-20/3003) (0) (0) :=
  close
    (child 1 s163 (by decide +kernel) (by decide +kernel))
    (child 1 s163 (by decide +kernel) (by decide +kernel))
    (child 2 s148 (by decide +kernel) (by decide +kernel))
    (child 3 s145 (by decide +kernel) (by decide +kernel))
    (child 4 s144 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s301 : Sheet r p 1 ![1,1,4,3,4] (-2/5005) (0) (0) :=
  close
    (child 1 s164 (by decide +kernel) (by decide +kernel))
    (child 1 s164 (by decide +kernel) (by decide +kernel))
    (child 2 s149 (by decide +kernel) (by decide +kernel))
    (child 3 s146 (by decide +kernel) (by decide +kernel))
    (child 4 s145 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s302 : Sheet r p 1 ![1,1,5,1,5] (5/1001) (0) (0) :=
  close
    (child 1 s165 (by decide +kernel) (by decide +kernel))
    (child 1 s165 (by decide +kernel) (by decide +kernel))
    (child 2 s150 (by decide +kernel) (by decide +kernel))
    (child 3 s148 (by decide +kernel) (by decide +kernel))
    (child 4 s147 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s303 : Sheet r p 1 ![1,1,5,2,4] (-1/429) (-5/19297278) (1/51408) :=
  close
    (child 1 s166 (by decide +kernel) (by decide +kernel))
    (child 1 s166 (by decide +kernel) (by decide +kernel))
    (child 2 s151 (by decide +kernel) (by decide +kernel))
    (child 3 s149 (by decide +kernel) (by decide +kernel))
    (child 4 s148 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s304 : Sheet r p 1 ![1,1,6,1,4] (4/1001) (1/1786785) (1/14280) :=
  close
    (child 1 s167 (by decide +kernel) (by decide +kernel))
    (child 1 s167 (by decide +kernel) (by decide +kernel))
    (child 2 s152 (by decide +kernel) (by decide +kernel))
    (child 3 s151 (by decide +kernel) (by decide +kernel))
    (child 4 s150 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s305 : Sheet r p 1 ![1,2,2,1,7] (62/81081) (0) (0) :=
  close
    (child 0 s175 (by decide +kernel) (by decide +kernel))
    (child 2 s158 (by decide +kernel) (by decide +kernel))
    (child 2 s158 (by decide +kernel) (by decide +kernel))
    (child 3 s154 (by decide +kernel) (by decide +kernel))
    (child 4 s153 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s306 : Sheet r p 1 ![1,2,2,2,6] (-1454/405405) (0) (0) :=
  close
    (child 0 s176 (by decide +kernel) (by decide +kernel))
    (child 2 s159 (by decide +kernel) (by decide +kernel))
    (child 2 s159 (by decide +kernel) (by decide +kernel))
    (child 3 s155 (by decide +kernel) (by decide +kernel))
    (child 4 s154 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s307 : Sheet r p 1 ![1,2,2,3,5] (-20/9009) (0) (0) :=
  close
    (child 0 s177 (by decide +kernel) (by decide +kernel))
    (child 2 s160 (by decide +kernel) (by decide +kernel))
    (child 2 s160 (by decide +kernel) (by decide +kernel))
    (child 3 s156 (by decide +kernel) (by decide +kernel))
    (child 4 s155 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s308 : Sheet r p 1 ![1,2,2,4,4] (608/135135) (0) (0) :=
  close
    (child 0 s178 (by decide +kernel) (by decide +kernel))
    (child 2 s161 (by decide +kernel) (by decide +kernel))
    (child 2 s161 (by decide +kernel) (by decide +kernel))
    (child 3 s157 (by decide +kernel) (by decide +kernel))
    (child 4 s156 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s309 : Sheet r p 1 ![1,2,3,1,6] (289/108108) (0) (0) :=
  close
    (child 0 s179 (by decide +kernel) (by decide +kernel))
    (child 1 s168 (by decide +kernel) (by decide +kernel))
    (child 2 s162 (by decide +kernel) (by decide +kernel))
    (child 3 s159 (by decide +kernel) (by decide +kernel))
    (child 4 s158 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s310 : Sheet r p 1 ![1,2,3,2,5] (8/3861) (0) (0) :=
  close
    (child 0 s180 (by decide +kernel) (by decide +kernel))
    (child 1 s169 (by decide +kernel) (by decide +kernel))
    (child 2 s163 (by decide +kernel) (by decide +kernel))
    (child 3 s160 (by decide +kernel) (by decide +kernel))
    (child 4 s159 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s311 : Sheet r p 1 ![1,2,3,3,4] (-2293/2162160) (0) (0) :=
  close
    (child 0 s181 (by decide +kernel) (by decide +kernel))
    (child 1 s170 (by decide +kernel) (by decide +kernel))
    (child 2 s164 (by decide +kernel) (by decide +kernel))
    (child 3 s161 (by decide +kernel) (by decide +kernel))
    (child 4 s160 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s312 : Sheet r p 1 ![1,2,4,1,5] (0) (0) (0) :=
  close
    (child 0 s182 (by decide +kernel) (by decide +kernel))
    (child 1 s171 (by decide +kernel) (by decide +kernel))
    (child 2 s165 (by decide +kernel) (by decide +kernel))
    (child 3 s163 (by decide +kernel) (by decide +kernel))
    (child 4 s162 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s313 : Sheet r p 1 ![1,2,4,2,4] (61/12870) (1/5513508) (1/102816) :=
  close
    (child 0 s183 (by decide +kernel) (by decide +kernel))
    (child 1 s172 (by decide +kernel) (by decide +kernel))
    (child 2 s166 (by decide +kernel) (by decide +kernel))
    (child 3 s164 (by decide +kernel) (by decide +kernel))
    (child 4 s163 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s314 : Sheet r p 1 ![1,2,5,1,4] (-20/3003) (-59/192972780) (13/514080) :=
  close
    (child 0 s184 (by decide +kernel) (by decide +kernel))
    (child 1 s173 (by decide +kernel) (by decide +kernel))
    (child 2 s167 (by decide +kernel) (by decide +kernel))
    (child 3 s166 (by decide +kernel) (by decide +kernel))
    (child 4 s165 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s315 : Sheet r p 1 ![1,3,3,1,5] (-929/180180) (0) (0) :=
  close
    (child 0 s185 (by decide +kernel) (by decide +kernel))
    (child 2 s171 (by decide +kernel) (by decide +kernel))
    (child 2 s171 (by decide +kernel) (by decide +kernel))
    (child 3 s169 (by decide +kernel) (by decide +kernel))
    (child 4 s168 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s316 : Sheet r p 1 ![1,3,3,2,4] (-697/240240) (-1/12864852) (1/257040) :=
  close
    (child 0 s186 (by decide +kernel) (by decide +kernel))
    (child 2 s172 (by decide +kernel) (by decide +kernel))
    (child 2 s172 (by decide +kernel) (by decide +kernel))
    (child 3 s170 (by decide +kernel) (by decide +kernel))
    (child 4 s169 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s317 : Sheet r p 1 ![1,3,4,1,4] (181/60060) (1/16081065) (1/257040) :=
  close
    (child 0 s187 (by decide +kernel) (by decide +kernel))
    (child 1 s174 (by decide +kernel) (by decide +kernel))
    (child 2 s173 (by decide +kernel) (by decide +kernel))
    (child 3 s172 (by decide +kernel) (by decide +kernel))
    (child 4 s171 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s318 : Sheet r p 1 ![2,2,2,1,6] (-256/45045) (0) (0) :=
  close
    (child 2 s179 (by decide +kernel) (by decide +kernel))
    (child 2 s179 (by decide +kernel) (by decide +kernel))
    (child 2 s179 (by decide +kernel) (by decide +kernel))
    (child 3 s176 (by decide +kernel) (by decide +kernel))
    (child 4 s175 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s319 : Sheet r p 1 ![2,2,2,2,5] (32/6435) (0) (0) :=
  close
    (child 2 s180 (by decide +kernel) (by decide +kernel))
    (child 2 s180 (by decide +kernel) (by decide +kernel))
    (child 2 s180 (by decide +kernel) (by decide +kernel))
    (child 3 s177 (by decide +kernel) (by decide +kernel))
    (child 4 s176 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s320 : Sheet r p 1 ![2,2,2,3,4] (4/15015) (0) (0) :=
  close
    (child 2 s181 (by decide +kernel) (by decide +kernel))
    (child 2 s181 (by decide +kernel) (by decide +kernel))
    (child 2 s181 (by decide +kernel) (by decide +kernel))
    (child 3 s178 (by decide +kernel) (by decide +kernel))
    (child 4 s177 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s321 : Sheet r p 1 ![2,2,3,1,5] (8/9009) (0) (0) :=
  close
    (child 1 s185 (by decide +kernel) (by decide +kernel))
    (child 1 s185 (by decide +kernel) (by decide +kernel))
    (child 2 s182 (by decide +kernel) (by decide +kernel))
    (child 3 s180 (by decide +kernel) (by decide +kernel))
    (child 4 s179 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s322 : Sheet r p 1 ![2,2,3,2,4] (-311/90090) (-1/19297278) (1/128520) :=
  close
    (child 1 s186 (by decide +kernel) (by decide +kernel))
    (child 1 s186 (by decide +kernel) (by decide +kernel))
    (child 2 s183 (by decide +kernel) (by decide +kernel))
    (child 3 s181 (by decide +kernel) (by decide +kernel))
    (child 4 s180 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s323 : Sheet r p 1 ![2,2,4,1,4] (457/90090) (19/96486390) (1/85680) :=
  close
    (child 1 s187 (by decide +kernel) (by decide +kernel))
    (child 1 s187 (by decide +kernel) (by decide +kernel))
    (child 2 s184 (by decide +kernel) (by decide +kernel))
    (child 3 s183 (by decide +kernel) (by decide +kernel))
    (child 4 s182 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s324 : Sheet r p 1 ![2,3,3,1,4] (-83/60060) (-1/12864852) (1/257040) :=
  close
    (child 0 s188 (by decide +kernel) (by decide +kernel))
    (child 2 s187 (by decide +kernel) (by decide +kernel))
    (child 2 s187 (by decide +kernel) (by decide +kernel))
    (child 3 s186 (by decide +kernel) (by decide +kernel))
    (child 4 s185 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s325 : Sheet r p 2 ![0,0,0,1,11] (0) (0) (0) :=
  close
    (child 2 s198 (by decide +kernel) (by decide +kernel))
    (child 2 s198 (by decide +kernel) (by decide +kernel))
    (child 2 s198 (by decide +kernel) (by decide +kernel))
    (child 3 s190 (by decide +kernel) (by decide +kernel))
    (child 4 s189 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s326 : Sheet r p 2 ![0,0,0,2,10] (0) (0) (0) :=
  close
    (child 2 s199 (by decide +kernel) (by decide +kernel))
    (child 2 s199 (by decide +kernel) (by decide +kernel))
    (child 2 s199 (by decide +kernel) (by decide +kernel))
    (child 3 s191 (by decide +kernel) (by decide +kernel))
    (child 4 s190 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s327 : Sheet r p 2 ![0,0,0,3,9] (0) (0) (0) :=
  close
    (child 2 s200 (by decide +kernel) (by decide +kernel))
    (child 2 s200 (by decide +kernel) (by decide +kernel))
    (child 2 s200 (by decide +kernel) (by decide +kernel))
    (child 3 s192 (by decide +kernel) (by decide +kernel))
    (child 4 s191 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s328 : Sheet r p 2 ![0,0,0,4,8] (0) (0) (0) :=
  close
    (child 2 s201 (by decide +kernel) (by decide +kernel))
    (child 2 s201 (by decide +kernel) (by decide +kernel))
    (child 2 s201 (by decide +kernel) (by decide +kernel))
    (child 3 s193 (by decide +kernel) (by decide +kernel))
    (child 4 s192 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s329 : Sheet r p 2 ![0,0,0,5,7] (0) (0) (0) :=
  close
    (child 2 s202 (by decide +kernel) (by decide +kernel))
    (child 2 s202 (by decide +kernel) (by decide +kernel))
    (child 2 s202 (by decide +kernel) (by decide +kernel))
    (child 3 s194 (by decide +kernel) (by decide +kernel))
    (child 4 s193 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s330 : Sheet r p 2 ![0,0,0,6,6] (0) (0) (0) :=
  close
    (child 2 s203 (by decide +kernel) (by decide +kernel))
    (child 2 s203 (by decide +kernel) (by decide +kernel))
    (child 2 s203 (by decide +kernel) (by decide +kernel))
    (child 3 s195 (by decide +kernel) (by decide +kernel))
    (child 4 s194 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s331 : Sheet r p 2 ![0,0,0,7,5] (0) (0) (0) :=
  close
    (child 2 s204 (by decide +kernel) (by decide +kernel))
    (child 2 s204 (by decide +kernel) (by decide +kernel))
    (child 2 s204 (by decide +kernel) (by decide +kernel))
    (child 3 s196 (by decide +kernel) (by decide +kernel))
    (child 4 s195 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s332 : Sheet r p 2 ![0,0,0,8,4] (0) (0) (0) :=
  close
    (child 2 s205 (by decide +kernel) (by decide +kernel))
    (child 2 s205 (by decide +kernel) (by decide +kernel))
    (child 2 s205 (by decide +kernel) (by decide +kernel))
    (child 3 s197 (by decide +kernel) (by decide +kernel))
    (child 4 s196 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s333 : Sheet r p 2 ![0,0,1,1,10] (1/20475) (0) (0) :=
  close
    (child 1 s234 (by decide +kernel) (by decide +kernel))
    (child 1 s234 (by decide +kernel) (by decide +kernel))
    (child 2 s206 (by decide +kernel) (by decide +kernel))
    (child 3 s199 (by decide +kernel) (by decide +kernel))
    (child 4 s198 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s334 : Sheet r p 2 ![0,0,1,2,9] (-76/45045) (0) (0) :=
  close
    (child 1 s235 (by decide +kernel) (by decide +kernel))
    (child 1 s235 (by decide +kernel) (by decide +kernel))
    (child 2 s207 (by decide +kernel) (by decide +kernel))
    (child 3 s200 (by decide +kernel) (by decide +kernel))
    (child 4 s199 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s335 : Sheet r p 2 ![0,0,1,3,8] (18/25025) (0) (0) :=
  close
    (child 1 s236 (by decide +kernel) (by decide +kernel))
    (child 1 s236 (by decide +kernel) (by decide +kernel))
    (child 2 s208 (by decide +kernel) (by decide +kernel))
    (child 3 s201 (by decide +kernel) (by decide +kernel))
    (child 4 s200 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s336 : Sheet r p 2 ![0,0,1,4,7] (-64/32175) (0) (0) :=
  close
    (child 1 s237 (by decide +kernel) (by decide +kernel))
    (child 1 s237 (by decide +kernel) (by decide +kernel))
    (child 2 s209 (by decide +kernel) (by decide +kernel))
    (child 3 s202 (by decide +kernel) (by decide +kernel))
    (child 4 s201 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s337 : Sheet r p 2 ![0,0,1,5,6] (2/2145) (0) (0) :=
  close
    (child 1 s238 (by decide +kernel) (by decide +kernel))
    (child 1 s238 (by decide +kernel) (by decide +kernel))
    (child 2 s210 (by decide +kernel) (by decide +kernel))
    (child 3 s203 (by decide +kernel) (by decide +kernel))
    (child 4 s202 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s338 : Sheet r p 2 ![0,0,1,6,5] (-8/2145) (0) (0) :=
  close
    (child 1 s239 (by decide +kernel) (by decide +kernel))
    (child 1 s239 (by decide +kernel) (by decide +kernel))
    (child 2 s211 (by decide +kernel) (by decide +kernel))
    (child 3 s204 (by decide +kernel) (by decide +kernel))
    (child 4 s203 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s339 : Sheet r p 2 ![0,0,1,7,4] (64/75075) (0) (0) :=
  close
    (child 1 s240 (by decide +kernel) (by decide +kernel))
    (child 1 s240 (by decide +kernel) (by decide +kernel))
    (child 2 s212 (by decide +kernel) (by decide +kernel))
    (child 3 s205 (by decide +kernel) (by decide +kernel))
    (child 4 s204 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s340 : Sheet r p 2 ![0,0,2,1,9] (8/15015) (0) (0) :=
  close
    (child 1 s241 (by decide +kernel) (by decide +kernel))
    (child 1 s241 (by decide +kernel) (by decide +kernel))
    (child 2 s213 (by decide +kernel) (by decide +kernel))
    (child 3 s207 (by decide +kernel) (by decide +kernel))
    (child 4 s206 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s341 : Sheet r p 2 ![0,0,2,2,8] (4/5775) (0) (0) :=
  close
    (child 1 s242 (by decide +kernel) (by decide +kernel))
    (child 1 s242 (by decide +kernel) (by decide +kernel))
    (child 2 s214 (by decide +kernel) (by decide +kernel))
    (child 3 s208 (by decide +kernel) (by decide +kernel))
    (child 4 s207 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s342 : Sheet r p 2 ![0,0,2,3,7] (128/225225) (0) (0) :=
  close
    (child 1 s243 (by decide +kernel) (by decide +kernel))
    (child 1 s243 (by decide +kernel) (by decide +kernel))
    (child 2 s215 (by decide +kernel) (by decide +kernel))
    (child 3 s209 (by decide +kernel) (by decide +kernel))
    (child 4 s208 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s343 : Sheet r p 2 ![0,0,2,4,6] (64/96525) (0) (0) :=
  close
    (child 1 s244 (by decide +kernel) (by decide +kernel))
    (child 1 s244 (by decide +kernel) (by decide +kernel))
    (child 2 s216 (by decide +kernel) (by decide +kernel))
    (child 3 s210 (by decide +kernel) (by decide +kernel))
    (child 4 s209 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s344 : Sheet r p 2 ![0,0,2,5,5] (8/5005) (0) (0) :=
  close
    (child 1 s245 (by decide +kernel) (by decide +kernel))
    (child 1 s245 (by decide +kernel) (by decide +kernel))
    (child 2 s217 (by decide +kernel) (by decide +kernel))
    (child 3 s211 (by decide +kernel) (by decide +kernel))
    (child 4 s210 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s345 : Sheet r p 2 ![0,0,2,6,4] (16/10725) (0) (0) :=
  close
    (child 1 s246 (by decide +kernel) (by decide +kernel))
    (child 1 s246 (by decide +kernel) (by decide +kernel))
    (child 2 s218 (by decide +kernel) (by decide +kernel))
    (child 3 s212 (by decide +kernel) (by decide +kernel))
    (child 4 s211 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s346 : Sheet r p 2 ![0,0,3,1,8] (-17/25025) (0) (0) :=
  close
    (child 1 s247 (by decide +kernel) (by decide +kernel))
    (child 1 s247 (by decide +kernel) (by decide +kernel))
    (child 2 s219 (by decide +kernel) (by decide +kernel))
    (child 3 s214 (by decide +kernel) (by decide +kernel))
    (child 4 s213 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s347 : Sheet r p 2 ![0,0,3,2,7] (-16/675675) (0) (0) :=
  close
    (child 1 s248 (by decide +kernel) (by decide +kernel))
    (child 1 s248 (by decide +kernel) (by decide +kernel))
    (child 2 s220 (by decide +kernel) (by decide +kernel))
    (child 3 s215 (by decide +kernel) (by decide +kernel))
    (child 4 s214 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s348 : Sheet r p 2 ![0,0,3,3,6] (-4/825) (0) (0) :=
  close
    (child 1 s249 (by decide +kernel) (by decide +kernel))
    (child 1 s249 (by decide +kernel) (by decide +kernel))
    (child 2 s221 (by decide +kernel) (by decide +kernel))
    (child 3 s216 (by decide +kernel) (by decide +kernel))
    (child 4 s215 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s349 : Sheet r p 2 ![0,0,3,4,5] (48/25025) (0) (0) :=
  close
    (child 1 s250 (by decide +kernel) (by decide +kernel))
    (child 1 s250 (by decide +kernel) (by decide +kernel))
    (child 2 s222 (by decide +kernel) (by decide +kernel))
    (child 3 s217 (by decide +kernel) (by decide +kernel))
    (child 4 s216 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s350 : Sheet r p 2 ![0,0,3,5,4] (-928/225225) (0) (0) :=
  close
    (child 1 s251 (by decide +kernel) (by decide +kernel))
    (child 1 s251 (by decide +kernel) (by decide +kernel))
    (child 2 s223 (by decide +kernel) (by decide +kernel))
    (child 3 s218 (by decide +kernel) (by decide +kernel))
    (child 4 s217 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s351 : Sheet r p 2 ![0,0,4,1,7] (64/75075) (0) (0) :=
  close
    (child 1 s252 (by decide +kernel) (by decide +kernel))
    (child 1 s252 (by decide +kernel) (by decide +kernel))
    (child 2 s224 (by decide +kernel) (by decide +kernel))
    (child 3 s220 (by decide +kernel) (by decide +kernel))
    (child 4 s219 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s352 : Sheet r p 2 ![0,0,4,2,6] (16/10725) (0) (0) :=
  close
    (child 1 s253 (by decide +kernel) (by decide +kernel))
    (child 1 s253 (by decide +kernel) (by decide +kernel))
    (child 2 s225 (by decide +kernel) (by decide +kernel))
    (child 3 s221 (by decide +kernel) (by decide +kernel))
    (child 4 s220 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s353 : Sheet r p 2 ![0,0,4,3,5] (48/25025) (0) (0) :=
  close
    (child 1 s254 (by decide +kernel) (by decide +kernel))
    (child 1 s254 (by decide +kernel) (by decide +kernel))
    (child 2 s226 (by decide +kernel) (by decide +kernel))
    (child 3 s222 (by decide +kernel) (by decide +kernel))
    (child 4 s221 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s354 : Sheet r p 2 ![0,0,4,4,4] (32/15015) (0) (0) :=
  close
    (child 1 s255 (by decide +kernel) (by decide +kernel))
    (child 1 s255 (by decide +kernel) (by decide +kernel))
    (child 2 s227 (by decide +kernel) (by decide +kernel))
    (child 3 s223 (by decide +kernel) (by decide +kernel))
    (child 4 s222 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s355 : Sheet r p 2 ![0,0,5,1,6] (2/2145) (0) (0) :=
  close
    (child 1 s256 (by decide +kernel) (by decide +kernel))
    (child 1 s256 (by decide +kernel) (by decide +kernel))
    (child 2 s228 (by decide +kernel) (by decide +kernel))
    (child 3 s225 (by decide +kernel) (by decide +kernel))
    (child 4 s224 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s356 : Sheet r p 2 ![0,0,5,2,5] (8/5005) (0) (0) :=
  close
    (child 1 s257 (by decide +kernel) (by decide +kernel))
    (child 1 s257 (by decide +kernel) (by decide +kernel))
    (child 2 s229 (by decide +kernel) (by decide +kernel))
    (child 3 s226 (by decide +kernel) (by decide +kernel))
    (child 4 s225 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s357 : Sheet r p 2 ![0,0,5,3,4] (-82/25025) (0) (0) :=
  close
    (child 1 s258 (by decide +kernel) (by decide +kernel))
    (child 1 s258 (by decide +kernel) (by decide +kernel))
    (child 2 s230 (by decide +kernel) (by decide +kernel))
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 4 s226 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s358 : Sheet r p 2 ![0,0,6,1,5] (-8/2145) (0) (0) :=
  close
    (child 1 s259 (by decide +kernel) (by decide +kernel))
    (child 1 s259 (by decide +kernel) (by decide +kernel))
    (child 2 s231 (by decide +kernel) (by decide +kernel))
    (child 3 s229 (by decide +kernel) (by decide +kernel))
    (child 4 s228 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s359 : Sheet r p 2 ![0,0,6,2,4] (16/10725) (1/6891885) (1/128520) :=
  close
    (child 1 s260 (by decide +kernel) (by decide +kernel))
    (child 1 s260 (by decide +kernel) (by decide +kernel))
    (child 2 s232 (by decide +kernel) (by decide +kernel))
    (child 3 s230 (by decide +kernel) (by decide +kernel))
    (child 4 s229 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s360 : Sheet r p 2 ![0,0,7,1,4] (64/75075) (-8/26801775) (0) :=
  close
    (child 1 s261 (by decide +kernel) (by decide +kernel))
    (child 1 s261 (by decide +kernel) (by decide +kernel))
    (child 2 s233 (by decide +kernel) (by decide +kernel))
    (child 3 s232 (by decide +kernel) (by decide +kernel))
    (child 4 s231 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s361 : Sheet r p 2 ![0,1,1,1,9] (-23/75075) (0) (0) :=
  close
    (child 0 s284 (by decide +kernel) (by decide +kernel))
    (child 2 s241 (by decide +kernel) (by decide +kernel))
    (child 2 s241 (by decide +kernel) (by decide +kernel))
    (child 3 s235 (by decide +kernel) (by decide +kernel))
    (child 4 s234 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s362 : Sheet r p 2 ![0,1,1,2,8] (172/225225) (0) (0) :=
  close
    (child 0 s285 (by decide +kernel) (by decide +kernel))
    (child 2 s242 (by decide +kernel) (by decide +kernel))
    (child 2 s242 (by decide +kernel) (by decide +kernel))
    (child 3 s236 (by decide +kernel) (by decide +kernel))
    (child 4 s235 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s363 : Sheet r p 2 ![0,1,1,3,7] (34/225225) (0) (0) :=
  close
    (child 0 s286 (by decide +kernel) (by decide +kernel))
    (child 2 s243 (by decide +kernel) (by decide +kernel))
    (child 2 s243 (by decide +kernel) (by decide +kernel))
    (child 3 s237 (by decide +kernel) (by decide +kernel))
    (child 4 s236 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s364 : Sheet r p 2 ![0,1,1,4,6] (58/96525) (0) (0) :=
  close
    (child 0 s287 (by decide +kernel) (by decide +kernel))
    (child 2 s244 (by decide +kernel) (by decide +kernel))
    (child 2 s244 (by decide +kernel) (by decide +kernel))
    (child 3 s238 (by decide +kernel) (by decide +kernel))
    (child 4 s237 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s365 : Sheet r p 2 ![0,1,1,5,5] (6/5005) (0) (0) :=
  close
    (child 0 s288 (by decide +kernel) (by decide +kernel))
    (child 2 s245 (by decide +kernel) (by decide +kernel))
    (child 2 s245 (by decide +kernel) (by decide +kernel))
    (child 3 s239 (by decide +kernel) (by decide +kernel))
    (child 4 s238 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s366 : Sheet r p 2 ![0,1,1,6,4] (64/75075) (0) (0) :=
  close
    (child 0 s289 (by decide +kernel) (by decide +kernel))
    (child 2 s246 (by decide +kernel) (by decide +kernel))
    (child 2 s246 (by decide +kernel) (by decide +kernel))
    (child 3 s240 (by decide +kernel) (by decide +kernel))
    (child 4 s239 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s367 : Sheet r p 2 ![0,1,2,1,8] (-1/75075) (0) (0) :=
  close
    (child 0 s290 (by decide +kernel) (by decide +kernel))
    (child 1 s262 (by decide +kernel) (by decide +kernel))
    (child 2 s247 (by decide +kernel) (by decide +kernel))
    (child 3 s242 (by decide +kernel) (by decide +kernel))
    (child 4 s241 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s368 : Sheet r p 2 ![0,1,2,2,7] (-4/17325) (0) (0) :=
  close
    (child 0 s291 (by decide +kernel) (by decide +kernel))
    (child 1 s263 (by decide +kernel) (by decide +kernel))
    (child 2 s248 (by decide +kernel) (by decide +kernel))
    (child 3 s243 (by decide +kernel) (by decide +kernel))
    (child 4 s242 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s369 : Sheet r p 2 ![0,1,2,3,6] (-16/61425) (0) (0) :=
  close
    (child 0 s292 (by decide +kernel) (by decide +kernel))
    (child 1 s264 (by decide +kernel) (by decide +kernel))
    (child 2 s249 (by decide +kernel) (by decide +kernel))
    (child 3 s244 (by decide +kernel) (by decide +kernel))
    (child 4 s243 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s370 : Sheet r p 2 ![0,1,2,4,5] (-344/675675) (0) (0) :=
  close
    (child 0 s293 (by decide +kernel) (by decide +kernel))
    (child 1 s265 (by decide +kernel) (by decide +kernel))
    (child 2 s250 (by decide +kernel) (by decide +kernel))
    (child 3 s245 (by decide +kernel) (by decide +kernel))
    (child 4 s244 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s371 : Sheet r p 2 ![0,1,2,5,4] (-8/10725) (0) (0) :=
  close
    (child 0 s294 (by decide +kernel) (by decide +kernel))
    (child 1 s266 (by decide +kernel) (by decide +kernel))
    (child 2 s251 (by decide +kernel) (by decide +kernel))
    (child 3 s246 (by decide +kernel) (by decide +kernel))
    (child 4 s245 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s372 : Sheet r p 2 ![0,1,3,1,7] (1/8775) (0) (0) :=
  close
    (child 0 s295 (by decide +kernel) (by decide +kernel))
    (child 1 s267 (by decide +kernel) (by decide +kernel))
    (child 2 s252 (by decide +kernel) (by decide +kernel))
    (child 3 s248 (by decide +kernel) (by decide +kernel))
    (child 4 s247 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s373 : Sheet r p 2 ![0,1,3,2,6] (-11/61425) (0) (0) :=
  close
    (child 0 s296 (by decide +kernel) (by decide +kernel))
    (child 1 s268 (by decide +kernel) (by decide +kernel))
    (child 2 s253 (by decide +kernel) (by decide +kernel))
    (child 3 s249 (by decide +kernel) (by decide +kernel))
    (child 4 s248 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s374 : Sheet r p 2 ![0,1,3,3,5] (68/75075) (0) (0) :=
  close
    (child 0 s297 (by decide +kernel) (by decide +kernel))
    (child 1 s269 (by decide +kernel) (by decide +kernel))
    (child 2 s254 (by decide +kernel) (by decide +kernel))
    (child 3 s250 (by decide +kernel) (by decide +kernel))
    (child 4 s249 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s375 : Sheet r p 2 ![0,1,3,4,4] (64/225225) (0) (0) :=
  close
    (child 0 s298 (by decide +kernel) (by decide +kernel))
    (child 1 s270 (by decide +kernel) (by decide +kernel))
    (child 2 s255 (by decide +kernel) (by decide +kernel))
    (child 3 s251 (by decide +kernel) (by decide +kernel))
    (child 4 s250 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s376 : Sheet r p 2 ![0,1,4,1,6] (-2/25025) (0) (0) :=
  close
    (child 0 s299 (by decide +kernel) (by decide +kernel))
    (child 1 s271 (by decide +kernel) (by decide +kernel))
    (child 2 s256 (by decide +kernel) (by decide +kernel))
    (child 3 s253 (by decide +kernel) (by decide +kernel))
    (child 4 s252 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s377 : Sheet r p 2 ![0,1,4,2,5] (-8/10725) (0) (0) :=
  close
    (child 0 s300 (by decide +kernel) (by decide +kernel))
    (child 1 s272 (by decide +kernel) (by decide +kernel))
    (child 2 s257 (by decide +kernel) (by decide +kernel))
    (child 3 s254 (by decide +kernel) (by decide +kernel))
    (child 4 s253 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s378 : Sheet r p 2 ![0,1,4,3,4] (1/13650) (0) (0) :=
  close
    (child 0 s301 (by decide +kernel) (by decide +kernel))
    (child 1 s273 (by decide +kernel) (by decide +kernel))
    (child 2 s258 (by decide +kernel) (by decide +kernel))
    (child 3 s255 (by decide +kernel) (by decide +kernel))
    (child 4 s254 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s379 : Sheet r p 2 ![0,1,5,1,5] (6/5005) (0) (0) :=
  close
    (child 0 s302 (by decide +kernel) (by decide +kernel))
    (child 1 s274 (by decide +kernel) (by decide +kernel))
    (child 2 s259 (by decide +kernel) (by decide +kernel))
    (child 3 s257 (by decide +kernel) (by decide +kernel))
    (child 4 s256 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s380 : Sheet r p 2 ![0,1,5,2,4] (-8/10725) (-2/48243195) (1/128520) :=
  close
    (child 0 s303 (by decide +kernel) (by decide +kernel))
    (child 1 s275 (by decide +kernel) (by decide +kernel))
    (child 2 s260 (by decide +kernel) (by decide +kernel))
    (child 3 s258 (by decide +kernel) (by decide +kernel))
    (child 4 s257 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s381 : Sheet r p 2 ![0,1,6,1,4] (64/75075) (5/38594556) (59/2570400) :=
  close
    (child 0 s304 (by decide +kernel) (by decide +kernel))
    (child 1 s276 (by decide +kernel) (by decide +kernel))
    (child 2 s261 (by decide +kernel) (by decide +kernel))
    (child 3 s260 (by decide +kernel) (by decide +kernel))
    (child 4 s259 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s382 : Sheet r p 2 ![0,2,2,1,7] (-1108/2027025) (0) (0) :=
  close
    (child 0 s305 (by decide +kernel) (by decide +kernel))
    (child 2 s267 (by decide +kernel) (by decide +kernel))
    (child 2 s267 (by decide +kernel) (by decide +kernel))
    (child 3 s263 (by decide +kernel) (by decide +kernel))
    (child 4 s262 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s383 : Sheet r p 2 ![0,2,2,2,6] (4148/2027025) (0) (0) :=
  close
    (child 0 s306 (by decide +kernel) (by decide +kernel))
    (child 2 s268 (by decide +kernel) (by decide +kernel))
    (child 2 s268 (by decide +kernel) (by decide +kernel))
    (child 3 s264 (by decide +kernel) (by decide +kernel))
    (child 4 s263 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s384 : Sheet r p 2 ![0,2,2,3,5] (8/20475) (0) (0) :=
  close
    (child 0 s307 (by decide +kernel) (by decide +kernel))
    (child 2 s269 (by decide +kernel) (by decide +kernel))
    (child 2 s269 (by decide +kernel) (by decide +kernel))
    (child 3 s265 (by decide +kernel) (by decide +kernel))
    (child 4 s264 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s385 : Sheet r p 2 ![0,2,2,4,4] (-32/96525) (0) (0) :=
  close
    (child 0 s308 (by decide +kernel) (by decide +kernel))
    (child 2 s270 (by decide +kernel) (by decide +kernel))
    (child 2 s270 (by decide +kernel) (by decide +kernel))
    (child 3 s266 (by decide +kernel) (by decide +kernel))
    (child 4 s265 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s386 : Sheet r p 2 ![0,2,3,1,6] (773/1351350) (0) (0) :=
  close
    (child 0 s309 (by decide +kernel) (by decide +kernel))
    (child 1 s277 (by decide +kernel) (by decide +kernel))
    (child 2 s271 (by decide +kernel) (by decide +kernel))
    (child 3 s268 (by decide +kernel) (by decide +kernel))
    (child 4 s267 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s387 : Sheet r p 2 ![0,2,3,2,5] (-736/675675) (0) (0) :=
  close
    (child 0 s310 (by decide +kernel) (by decide +kernel))
    (child 1 s278 (by decide +kernel) (by decide +kernel))
    (child 2 s272 (by decide +kernel) (by decide +kernel))
    (child 3 s269 (by decide +kernel) (by decide +kernel))
    (child 4 s268 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s388 : Sheet r p 2 ![0,2,3,3,4] (-853/5405400) (0) (0) :=
  close
    (child 0 s311 (by decide +kernel) (by decide +kernel))
    (child 1 s279 (by decide +kernel) (by decide +kernel))
    (child 2 s273 (by decide +kernel) (by decide +kernel))
    (child 3 s270 (by decide +kernel) (by decide +kernel))
    (child 4 s269 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s389 : Sheet r p 2 ![0,2,4,1,5] (-32/25025) (0) (0) :=
  close
    (child 0 s312 (by decide +kernel) (by decide +kernel))
    (child 1 s280 (by decide +kernel) (by decide +kernel))
    (child 2 s274 (by decide +kernel) (by decide +kernel))
    (child 3 s272 (by decide +kernel) (by decide +kernel))
    (child 4 s271 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s390 : Sheet r p 2 ![0,2,4,2,4] (47/225225) (-1/96486390) (1/428400) :=
  close
    (child 0 s313 (by decide +kernel) (by decide +kernel))
    (child 1 s281 (by decide +kernel) (by decide +kernel))
    (child 2 s275 (by decide +kernel) (by decide +kernel))
    (child 3 s273 (by decide +kernel) (by decide +kernel))
    (child 4 s272 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s391 : Sheet r p 2 ![0,2,5,1,4] (74/75075) (-23/482431950) (13/1285200) :=
  close
    (child 0 s314 (by decide +kernel) (by decide +kernel))
    (child 1 s282 (by decide +kernel) (by decide +kernel))
    (child 2 s276 (by decide +kernel) (by decide +kernel))
    (child 3 s275 (by decide +kernel) (by decide +kernel))
    (child 4 s274 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s392 : Sheet r p 2 ![0,3,3,1,5] (-137/450450) (0) (0) :=
  close
    (child 0 s315 (by decide +kernel) (by decide +kernel))
    (child 2 s280 (by decide +kernel) (by decide +kernel))
    (child 2 s280 (by decide +kernel) (by decide +kernel))
    (child 3 s278 (by decide +kernel) (by decide +kernel))
    (child 4 s277 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s393 : Sheet r p 2 ![0,3,3,2,4] (171/200200) (1/64324260) (1/642600) :=
  close
    (child 0 s316 (by decide +kernel) (by decide +kernel))
    (child 2 s281 (by decide +kernel) (by decide +kernel))
    (child 2 s281 (by decide +kernel) (by decide +kernel))
    (child 3 s279 (by decide +kernel) (by decide +kernel))
    (child 4 s278 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s394 : Sheet r p 2 ![0,3,4,1,4] (107/300300) (1/107207100) (1/856800) :=
  close
    (child 0 s317 (by decide +kernel) (by decide +kernel))
    (child 1 s283 (by decide +kernel) (by decide +kernel))
    (child 2 s282 (by decide +kernel) (by decide +kernel))
    (child 3 s281 (by decide +kernel) (by decide +kernel))
    (child 4 s280 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s395 : Sheet r p 2 ![1,1,1,1,8] (53/225225) (0) (0) :=
  close
    (child 2 s290 (by decide +kernel) (by decide +kernel))
    (child 2 s290 (by decide +kernel) (by decide +kernel))
    (child 2 s290 (by decide +kernel) (by decide +kernel))
    (child 3 s285 (by decide +kernel) (by decide +kernel))
    (child 4 s284 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s396 : Sheet r p 2 ![1,1,1,2,7] (-16/51975) (0) (0) :=
  close
    (child 2 s291 (by decide +kernel) (by decide +kernel))
    (child 2 s291 (by decide +kernel) (by decide +kernel))
    (child 2 s291 (by decide +kernel) (by decide +kernel))
    (child 3 s286 (by decide +kernel) (by decide +kernel))
    (child 4 s285 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s397 : Sheet r p 2 ![1,1,1,3,6] (148/75075) (0) (0) :=
  close
    (child 2 s292 (by decide +kernel) (by decide +kernel))
    (child 2 s292 (by decide +kernel) (by decide +kernel))
    (child 2 s292 (by decide +kernel) (by decide +kernel))
    (child 3 s287 (by decide +kernel) (by decide +kernel))
    (child 4 s286 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s398 : Sheet r p 2 ![1,1,1,4,5] (-74/45045) (0) (0) :=
  close
    (child 2 s293 (by decide +kernel) (by decide +kernel))
    (child 2 s293 (by decide +kernel) (by decide +kernel))
    (child 2 s293 (by decide +kernel) (by decide +kernel))
    (child 3 s288 (by decide +kernel) (by decide +kernel))
    (child 4 s287 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s399 : Sheet r p 2 ![1,1,1,5,4] (37/45045) (0) (0) :=
  close
    (child 2 s294 (by decide +kernel) (by decide +kernel))
    (child 2 s294 (by decide +kernel) (by decide +kernel))
    (child 2 s294 (by decide +kernel) (by decide +kernel))
    (child 3 s289 (by decide +kernel) (by decide +kernel))
    (child 4 s288 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s400 : Sheet r p 2 ![1,1,2,1,7] (-19/184275) (0) (0) :=
  close
    (child 1 s305 (by decide +kernel) (by decide +kernel))
    (child 1 s305 (by decide +kernel) (by decide +kernel))
    (child 2 s295 (by decide +kernel) (by decide +kernel))
    (child 3 s291 (by decide +kernel) (by decide +kernel))
    (child 4 s290 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s401 : Sheet r p 2 ![1,1,2,2,6] (-1868/2027025) (0) (0) :=
  close
    (child 1 s306 (by decide +kernel) (by decide +kernel))
    (child 1 s306 (by decide +kernel) (by decide +kernel))
    (child 2 s296 (by decide +kernel) (by decide +kernel))
    (child 3 s292 (by decide +kernel) (by decide +kernel))
    (child 4 s291 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s402 : Sheet r p 2 ![1,1,2,3,5] (-488/675675) (0) (0) :=
  close
    (child 1 s307 (by decide +kernel) (by decide +kernel))
    (child 1 s307 (by decide +kernel) (by decide +kernel))
    (child 2 s297 (by decide +kernel) (by decide +kernel))
    (child 3 s293 (by decide +kernel) (by decide +kernel))
    (child 4 s292 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s403 : Sheet r p 2 ![1,1,2,4,4] (16/25025) (0) (0) :=
  close
    (child 1 s308 (by decide +kernel) (by decide +kernel))
    (child 1 s308 (by decide +kernel) (by decide +kernel))
    (child 2 s298 (by decide +kernel) (by decide +kernel))
    (child 3 s294 (by decide +kernel) (by decide +kernel))
    (child 4 s293 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s404 : Sheet r p 2 ![1,1,3,1,6] (652/675675) (0) (0) :=
  close
    (child 1 s309 (by decide +kernel) (by decide +kernel))
    (child 1 s309 (by decide +kernel) (by decide +kernel))
    (child 2 s299 (by decide +kernel) (by decide +kernel))
    (child 3 s296 (by decide +kernel) (by decide +kernel))
    (child 4 s295 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s405 : Sheet r p 2 ![1,1,3,2,5] (482/675675) (0) (0) :=
  close
    (child 1 s310 (by decide +kernel) (by decide +kernel))
    (child 1 s310 (by decide +kernel) (by decide +kernel))
    (child 2 s300 (by decide +kernel) (by decide +kernel))
    (child 3 s297 (by decide +kernel) (by decide +kernel))
    (child 4 s296 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s406 : Sheet r p 2 ![1,1,3,3,4] (2539/5405400) (0) (0) :=
  close
    (child 1 s311 (by decide +kernel) (by decide +kernel))
    (child 1 s311 (by decide +kernel) (by decide +kernel))
    (child 2 s301 (by decide +kernel) (by decide +kernel))
    (child 3 s298 (by decide +kernel) (by decide +kernel))
    (child 4 s297 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s407 : Sheet r p 2 ![1,1,4,1,5] (-2/2145) (0) (0) :=
  close
    (child 1 s312 (by decide +kernel) (by decide +kernel))
    (child 1 s312 (by decide +kernel) (by decide +kernel))
    (child 2 s302 (by decide +kernel) (by decide +kernel))
    (child 3 s300 (by decide +kernel) (by decide +kernel))
    (child 4 s299 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s408 : Sheet r p 2 ![1,1,4,2,4] (4/225225) (1/48243195) (1/128520) :=
  close
    (child 1 s313 (by decide +kernel) (by decide +kernel))
    (child 1 s313 (by decide +kernel) (by decide +kernel))
    (child 2 s303 (by decide +kernel) (by decide +kernel))
    (child 3 s301 (by decide +kernel) (by decide +kernel))
    (child 4 s300 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s409 : Sheet r p 2 ![1,1,5,1,4] (-4/3003) (-1/16081065) (1/35700) :=
  close
    (child 1 s314 (by decide +kernel) (by decide +kernel))
    (child 1 s314 (by decide +kernel) (by decide +kernel))
    (child 2 s304 (by decide +kernel) (by decide +kernel))
    (child 3 s303 (by decide +kernel) (by decide +kernel))
    (child 4 s302 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s410 : Sheet r p 2 ![1,2,2,1,6] (-197/311850) (0) (0) :=
  close
    (child 0 s318 (by decide +kernel) (by decide +kernel))
    (child 2 s309 (by decide +kernel) (by decide +kernel))
    (child 2 s309 (by decide +kernel) (by decide +kernel))
    (child 3 s306 (by decide +kernel) (by decide +kernel))
    (child 4 s305 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s411 : Sheet r p 2 ![1,2,2,2,5] (122/184275) (0) (0) :=
  close
    (child 0 s319 (by decide +kernel) (by decide +kernel))
    (child 2 s310 (by decide +kernel) (by decide +kernel))
    (child 2 s310 (by decide +kernel) (by decide +kernel))
    (child 3 s307 (by decide +kernel) (by decide +kernel))
    (child 4 s306 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s412 : Sheet r p 2 ![1,2,2,3,4] (17/200200) (0) (0) :=
  close
    (child 0 s320 (by decide +kernel) (by decide +kernel))
    (child 2 s311 (by decide +kernel) (by decide +kernel))
    (child 2 s311 (by decide +kernel) (by decide +kernel))
    (child 3 s308 (by decide +kernel) (by decide +kernel))
    (child 4 s307 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s413 : Sheet r p 2 ![1,2,3,1,5] (43/450450) (0) (0) :=
  close
    (child 0 s321 (by decide +kernel) (by decide +kernel))
    (child 1 s315 (by decide +kernel) (by decide +kernel))
    (child 2 s312 (by decide +kernel) (by decide +kernel))
    (child 3 s310 (by decide +kernel) (by decide +kernel))
    (child 4 s309 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s414 : Sheet r p 2 ![1,2,3,2,4] (-31/257400) (1/96486390) (11/2570400) :=
  close
    (child 0 s322 (by decide +kernel) (by decide +kernel))
    (child 1 s316 (by decide +kernel) (by decide +kernel))
    (child 2 s313 (by decide +kernel) (by decide +kernel))
    (child 3 s311 (by decide +kernel) (by decide +kernel))
    (child 4 s310 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s415 : Sheet r p 2 ![1,2,4,1,4] (101/81900) (1/37110150) (13/1285200) :=
  close
    (child 0 s323 (by decide +kernel) (by decide +kernel))
    (child 1 s317 (by decide +kernel) (by decide +kernel))
    (child 2 s314 (by decide +kernel) (by decide +kernel))
    (child 3 s313 (by decide +kernel) (by decide +kernel))
    (child 4 s312 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s416 : Sheet r p 2 ![1,3,3,1,4] (-2459/3603600) (-1/160810650) (1/321300) :=
  close
    (child 0 s324 (by decide +kernel) (by decide +kernel))
    (child 2 s317 (by decide +kernel) (by decide +kernel))
    (child 2 s317 (by decide +kernel) (by decide +kernel))
    (child 3 s316 (by decide +kernel) (by decide +kernel))
    (child 4 s315 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s417 : Sheet r p 2 ![2,2,2,1,5] (8/20475) (0) (0) :=
  close
    (child 2 s321 (by decide +kernel) (by decide +kernel))
    (child 2 s321 (by decide +kernel) (by decide +kernel))
    (child 2 s321 (by decide +kernel) (by decide +kernel))
    (child 3 s319 (by decide +kernel) (by decide +kernel))
    (child 4 s318 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s418 : Sheet r p 2 ![2,2,2,2,4] (-461/450450) (-1/32162130) (1/214200) :=
  close
    (child 2 s322 (by decide +kernel) (by decide +kernel))
    (child 2 s322 (by decide +kernel) (by decide +kernel))
    (child 2 s322 (by decide +kernel) (by decide +kernel))
    (child 3 s320 (by decide +kernel) (by decide +kernel))
    (child 4 s319 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s419 : Sheet r p 2 ![2,2,3,1,4] (-23/450450) (-1/482431950) (1/183600) :=
  close
    (child 1 s324 (by decide +kernel) (by decide +kernel))
    (child 1 s324 (by decide +kernel) (by decide +kernel))
    (child 2 s323 (by decide +kernel) (by decide +kernel))
    (child 3 s322 (by decide +kernel) (by decide +kernel))
    (child 4 s321 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s420 : Sheet r p 3 ![0,0,0,1,10] (1/34125) (0) (0) :=
  close
    (child 2 s333 (by decide +kernel) (by decide +kernel))
    (child 2 s333 (by decide +kernel) (by decide +kernel))
    (child 2 s333 (by decide +kernel) (by decide +kernel))
    (child 3 s326 (by decide +kernel) (by decide +kernel))
    (child 4 s325 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s421 : Sheet r p 3 ![0,0,0,2,9] (-76/75075) (0) (0) :=
  close
    (child 2 s334 (by decide +kernel) (by decide +kernel))
    (child 2 s334 (by decide +kernel) (by decide +kernel))
    (child 2 s334 (by decide +kernel) (by decide +kernel))
    (child 3 s327 (by decide +kernel) (by decide +kernel))
    (child 4 s326 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s422 : Sheet r p 3 ![0,0,0,3,8] (54/125125) (0) (0) :=
  close
    (child 2 s335 (by decide +kernel) (by decide +kernel))
    (child 2 s335 (by decide +kernel) (by decide +kernel))
    (child 2 s335 (by decide +kernel) (by decide +kernel))
    (child 3 s328 (by decide +kernel) (by decide +kernel))
    (child 4 s327 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s423 : Sheet r p 3 ![0,0,0,4,7] (-64/53625) (0) (0) :=
  close
    (child 2 s336 (by decide +kernel) (by decide +kernel))
    (child 2 s336 (by decide +kernel) (by decide +kernel))
    (child 2 s336 (by decide +kernel) (by decide +kernel))
    (child 3 s329 (by decide +kernel) (by decide +kernel))
    (child 4 s328 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s424 : Sheet r p 3 ![0,0,0,5,6] (2/3575) (0) (0) :=
  close
    (child 2 s337 (by decide +kernel) (by decide +kernel))
    (child 2 s337 (by decide +kernel) (by decide +kernel))
    (child 2 s337 (by decide +kernel) (by decide +kernel))
    (child 3 s330 (by decide +kernel) (by decide +kernel))
    (child 4 s329 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s425 : Sheet r p 3 ![0,0,0,6,5] (-8/3575) (0) (0) :=
  close
    (child 2 s338 (by decide +kernel) (by decide +kernel))
    (child 2 s338 (by decide +kernel) (by decide +kernel))
    (child 2 s338 (by decide +kernel) (by decide +kernel))
    (child 3 s331 (by decide +kernel) (by decide +kernel))
    (child 4 s330 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s426 : Sheet r p 3 ![0,0,0,7,4] (64/125125) (0) (0) :=
  close
    (child 2 s339 (by decide +kernel) (by decide +kernel))
    (child 2 s339 (by decide +kernel) (by decide +kernel))
    (child 2 s339 (by decide +kernel) (by decide +kernel))
    (child 3 s332 (by decide +kernel) (by decide +kernel))
    (child 4 s331 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s427 : Sheet r p 3 ![0,0,1,1,9] (-43/125125) (0) (0) :=
  close
    (child 1 s361 (by decide +kernel) (by decide +kernel))
    (child 1 s361 (by decide +kernel) (by decide +kernel))
    (child 2 s340 (by decide +kernel) (by decide +kernel))
    (child 3 s334 (by decide +kernel) (by decide +kernel))
    (child 4 s333 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s428 : Sheet r p 3 ![0,0,1,2,8] (94/375375) (0) (0) :=
  close
    (child 1 s362 (by decide +kernel) (by decide +kernel))
    (child 1 s362 (by decide +kernel) (by decide +kernel))
    (child 2 s341 (by decide +kernel) (by decide +kernel))
    (child 3 s335 (by decide +kernel) (by decide +kernel))
    (child 4 s334 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s429 : Sheet r p 3 ![0,0,1,3,7] (-2/25025) (0) (0) :=
  close
    (child 1 s363 (by decide +kernel) (by decide +kernel))
    (child 1 s363 (by decide +kernel) (by decide +kernel))
    (child 2 s342 (by decide +kernel) (by decide +kernel))
    (child 3 s336 (by decide +kernel) (by decide +kernel))
    (child 4 s335 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s430 : Sheet r p 3 ![0,0,1,4,6] (2/12375) (0) (0) :=
  close
    (child 1 s364 (by decide +kernel) (by decide +kernel))
    (child 1 s364 (by decide +kernel) (by decide +kernel))
    (child 2 s343 (by decide +kernel) (by decide +kernel))
    (child 3 s337 (by decide +kernel) (by decide +kernel))
    (child 4 s336 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s431 : Sheet r p 3 ![0,0,1,5,5] (6/25025) (0) (0) :=
  close
    (child 1 s365 (by decide +kernel) (by decide +kernel))
    (child 1 s365 (by decide +kernel) (by decide +kernel))
    (child 2 s344 (by decide +kernel) (by decide +kernel))
    (child 3 s338 (by decide +kernel) (by decide +kernel))
    (child 4 s337 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s432 : Sheet r p 3 ![0,0,1,6,4] (8/125125) (0) (0) :=
  close
    (child 1 s366 (by decide +kernel) (by decide +kernel))
    (child 1 s366 (by decide +kernel) (by decide +kernel))
    (child 2 s345 (by decide +kernel) (by decide +kernel))
    (child 3 s339 (by decide +kernel) (by decide +kernel))
    (child 4 s338 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s433 : Sheet r p 3 ![0,0,2,1,8] (1/9625) (0) (0) :=
  close
    (child 1 s367 (by decide +kernel) (by decide +kernel))
    (child 1 s367 (by decide +kernel) (by decide +kernel))
    (child 2 s346 (by decide +kernel) (by decide +kernel))
    (child 3 s341 (by decide +kernel) (by decide +kernel))
    (child 4 s340 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s434 : Sheet r p 3 ![0,0,2,2,7] (524/3378375) (0) (0) :=
  close
    (child 1 s368 (by decide +kernel) (by decide +kernel))
    (child 1 s368 (by decide +kernel) (by decide +kernel))
    (child 2 s347 (by decide +kernel) (by decide +kernel))
    (child 3 s342 (by decide +kernel) (by decide +kernel))
    (child 4 s341 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s435 : Sheet r p 3 ![0,0,2,3,6] (-932/1126125) (0) (0) :=
  close
    (child 1 s369 (by decide +kernel) (by decide +kernel))
    (child 1 s369 (by decide +kernel) (by decide +kernel))
    (child 2 s348 (by decide +kernel) (by decide +kernel))
    (child 3 s343 (by decide +kernel) (by decide +kernel))
    (child 4 s342 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s436 : Sheet r p 3 ![0,0,2,4,5] (712/1126125) (0) (0) :=
  close
    (child 1 s370 (by decide +kernel) (by decide +kernel))
    (child 1 s370 (by decide +kernel) (by decide +kernel))
    (child 2 s349 (by decide +kernel) (by decide +kernel))
    (child 3 s344 (by decide +kernel) (by decide +kernel))
    (child 4 s343 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s437 : Sheet r p 3 ![0,0,2,5,4] (-568/1126125) (0) (0) :=
  close
    (child 1 s371 (by decide +kernel) (by decide +kernel))
    (child 1 s371 (by decide +kernel) (by decide +kernel))
    (child 2 s350 (by decide +kernel) (by decide +kernel))
    (child 3 s345 (by decide +kernel) (by decide +kernel))
    (child 4 s344 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s438 : Sheet r p 3 ![0,0,3,1,7] (17/225225) (0) (0) :=
  close
    (child 1 s372 (by decide +kernel) (by decide +kernel))
    (child 1 s372 (by decide +kernel) (by decide +kernel))
    (child 2 s351 (by decide +kernel) (by decide +kernel))
    (child 3 s347 (by decide +kernel) (by decide +kernel))
    (child 4 s346 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s439 : Sheet r p 3 ![0,0,3,2,6] (-842/1126125) (0) (0) :=
  close
    (child 1 s373 (by decide +kernel) (by decide +kernel))
    (child 1 s373 (by decide +kernel) (by decide +kernel))
    (child 2 s352 (by decide +kernel) (by decide +kernel))
    (child 3 s348 (by decide +kernel) (by decide +kernel))
    (child 4 s347 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s440 : Sheet r p 3 ![0,0,3,3,5] (4/25025) (0) (0) :=
  close
    (child 1 s374 (by decide +kernel) (by decide +kernel))
    (child 1 s374 (by decide +kernel) (by decide +kernel))
    (child 2 s353 (by decide +kernel) (by decide +kernel))
    (child 3 s349 (by decide +kernel) (by decide +kernel))
    (child 4 s348 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s441 : Sheet r p 3 ![0,0,3,4,4] (16/160875) (0) (0) :=
  close
    (child 1 s375 (by decide +kernel) (by decide +kernel))
    (child 1 s375 (by decide +kernel) (by decide +kernel))
    (child 2 s354 (by decide +kernel) (by decide +kernel))
    (child 3 s350 (by decide +kernel) (by decide +kernel))
    (child 4 s349 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s442 : Sheet r p 3 ![0,0,4,1,6] (6/9625) (0) (0) :=
  close
    (child 1 s376 (by decide +kernel) (by decide +kernel))
    (child 1 s376 (by decide +kernel) (by decide +kernel))
    (child 2 s355 (by decide +kernel) (by decide +kernel))
    (child 3 s352 (by decide +kernel) (by decide +kernel))
    (child 4 s351 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s443 : Sheet r p 3 ![0,0,4,2,5] (8/11375) (0) (0) :=
  close
    (child 1 s377 (by decide +kernel) (by decide +kernel))
    (child 1 s377 (by decide +kernel) (by decide +kernel))
    (child 2 s356 (by decide +kernel) (by decide +kernel))
    (child 3 s353 (by decide +kernel) (by decide +kernel))
    (child 4 s352 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s444 : Sheet r p 3 ![0,0,4,3,4] (23/125125) (0) (0) :=
  close
    (child 1 s378 (by decide +kernel) (by decide +kernel))
    (child 1 s378 (by decide +kernel) (by decide +kernel))
    (child 2 s357 (by decide +kernel) (by decide +kernel))
    (child 3 s354 (by decide +kernel) (by decide +kernel))
    (child 4 s353 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s445 : Sheet r p 3 ![0,0,5,1,5] (6/25025) (0) (0) :=
  close
    (child 1 s379 (by decide +kernel) (by decide +kernel))
    (child 1 s379 (by decide +kernel) (by decide +kernel))
    (child 2 s358 (by decide +kernel) (by decide +kernel))
    (child 3 s356 (by decide +kernel) (by decide +kernel))
    (child 4 s355 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s446 : Sheet r p 3 ![0,0,5,2,4] (-6/17875) (1/80405325) (1/214200) :=
  close
    (child 1 s380 (by decide +kernel) (by decide +kernel))
    (child 1 s380 (by decide +kernel) (by decide +kernel))
    (child 2 s359 (by decide +kernel) (by decide +kernel))
    (child 3 s357 (by decide +kernel) (by decide +kernel))
    (child 4 s356 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s447 : Sheet r p 3 ![0,0,6,1,4] (8/125125) (1/47297250) (23/2142000) :=
  close
    (child 1 s381 (by decide +kernel) (by decide +kernel))
    (child 1 s381 (by decide +kernel) (by decide +kernel))
    (child 2 s360 (by decide +kernel) (by decide +kernel))
    (child 3 s359 (by decide +kernel) (by decide +kernel))
    (child 4 s358 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s448 : Sheet r p 3 ![0,1,1,1,8] (2/15015) (0) (0) :=
  close
    (child 0 s395 (by decide +kernel) (by decide +kernel))
    (child 2 s367 (by decide +kernel) (by decide +kernel))
    (child 2 s367 (by decide +kernel) (by decide +kernel))
    (child 3 s362 (by decide +kernel) (by decide +kernel))
    (child 4 s361 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s449 : Sheet r p 3 ![0,1,1,2,7] (14/482625) (0) (0) :=
  close
    (child 0 s396 (by decide +kernel) (by decide +kernel))
    (child 2 s368 (by decide +kernel) (by decide +kernel))
    (child 2 s368 (by decide +kernel) (by decide +kernel))
    (child 3 s363 (by decide +kernel) (by decide +kernel))
    (child 4 s362 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s450 : Sheet r p 3 ![0,1,1,3,6] (496/1126125) (0) (0) :=
  close
    (child 0 s397 (by decide +kernel) (by decide +kernel))
    (child 2 s369 (by decide +kernel) (by decide +kernel))
    (child 2 s369 (by decide +kernel) (by decide +kernel))
    (child 3 s364 (by decide +kernel) (by decide +kernel))
    (child 4 s363 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s451 : Sheet r p 3 ![0,1,1,4,5] (-194/1126125) (0) (0) :=
  close
    (child 0 s398 (by decide +kernel) (by decide +kernel))
    (child 2 s370 (by decide +kernel) (by decide +kernel))
    (child 2 s370 (by decide +kernel) (by decide +kernel))
    (child 3 s365 (by decide +kernel) (by decide +kernel))
    (child 4 s364 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s452 : Sheet r p 3 ![0,1,1,5,4] (311/1126125) (0) (0) :=
  close
    (child 0 s399 (by decide +kernel) (by decide +kernel))
    (child 2 s371 (by decide +kernel) (by decide +kernel))
    (child 2 s371 (by decide +kernel) (by decide +kernel))
    (child 3 s366 (by decide +kernel) (by decide +kernel))
    (child 4 s365 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s453 : Sheet r p 3 ![0,1,2,1,7] (-527/3378375) (0) (0) :=
  close
    (child 0 s400 (by decide +kernel) (by decide +kernel))
    (child 1 s382 (by decide +kernel) (by decide +kernel))
    (child 2 s372 (by decide +kernel) (by decide +kernel))
    (child 3 s368 (by decide +kernel) (by decide +kernel))
    (child 4 s367 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s454 : Sheet r p 3 ![0,1,2,2,6] (307/3378375) (0) (0) :=
  close
    (child 0 s401 (by decide +kernel) (by decide +kernel))
    (child 1 s383 (by decide +kernel) (by decide +kernel))
    (child 2 s373 (by decide +kernel) (by decide +kernel))
    (child 3 s369 (by decide +kernel) (by decide +kernel))
    (child 4 s368 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s455 : Sheet r p 3 ![0,1,2,3,5] (-4/102375) (0) (0) :=
  close
    (child 0 s402 (by decide +kernel) (by decide +kernel))
    (child 1 s384 (by decide +kernel) (by decide +kernel))
    (child 2 s374 (by decide +kernel) (by decide +kernel))
    (child 3 s370 (by decide +kernel) (by decide +kernel))
    (child 4 s369 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s456 : Sheet r p 3 ![0,1,2,4,4] (-64/482625) (0) (0) :=
  close
    (child 0 s403 (by decide +kernel) (by decide +kernel))
    (child 1 s385 (by decide +kernel) (by decide +kernel))
    (child 2 s375 (by decide +kernel) (by decide +kernel))
    (child 3 s371 (by decide +kernel) (by decide +kernel))
    (child 4 s370 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s457 : Sheet r p 3 ![0,1,3,1,6] (19/68250) (0) (0) :=
  close
    (child 0 s404 (by decide +kernel) (by decide +kernel))
    (child 1 s386 (by decide +kernel) (by decide +kernel))
    (child 2 s376 (by decide +kernel) (by decide +kernel))
    (child 3 s373 (by decide +kernel) (by decide +kernel))
    (child 4 s372 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s458 : Sheet r p 3 ![0,1,3,2,5] (-89/1126125) (0) (0) :=
  close
    (child 0 s405 (by decide +kernel) (by decide +kernel))
    (child 1 s387 (by decide +kernel) (by decide +kernel))
    (child 2 s377 (by decide +kernel) (by decide +kernel))
    (child 3 s374 (by decide +kernel) (by decide +kernel))
    (child 4 s373 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s459 : Sheet r p 3 ![0,1,3,3,4] (43/136500) (0) (0) :=
  close
    (child 0 s406 (by decide +kernel) (by decide +kernel))
    (child 1 s388 (by decide +kernel) (by decide +kernel))
    (child 2 s378 (by decide +kernel) (by decide +kernel))
    (child 3 s375 (by decide +kernel) (by decide +kernel))
    (child 4 s374 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s460 : Sheet r p 3 ![0,1,4,1,5] (-46/125125) (0) (0) :=
  close
    (child 0 s407 (by decide +kernel) (by decide +kernel))
    (child 1 s389 (by decide +kernel) (by decide +kernel))
    (child 2 s379 (by decide +kernel) (by decide +kernel))
    (child 3 s377 (by decide +kernel) (by decide +kernel))
    (child 4 s376 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s461 : Sheet r p 3 ![0,1,4,2,4] (-179/750750) (-1/160810650) (23/6426000) :=
  close
    (child 0 s408 (by decide +kernel) (by decide +kernel))
    (child 1 s390 (by decide +kernel) (by decide +kernel))
    (child 2 s380 (by decide +kernel) (by decide +kernel))
    (child 3 s378 (by decide +kernel) (by decide +kernel))
    (child 4 s377 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s462 : Sheet r p 3 ![0,1,5,1,4] (24/125125) (-1/229729500) (59/4284000) :=
  close
    (child 0 s409 (by decide +kernel) (by decide +kernel))
    (child 1 s391 (by decide +kernel) (by decide +kernel))
    (child 2 s381 (by decide +kernel) (by decide +kernel))
    (child 3 s380 (by decide +kernel) (by decide +kernel))
    (child 4 s379 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s463 : Sheet r p 3 ![0,2,2,1,6] (2719/6756750) (0) (0) :=
  close
    (child 0 s410 (by decide +kernel) (by decide +kernel))
    (child 2 s386 (by decide +kernel) (by decide +kernel))
    (child 2 s386 (by decide +kernel) (by decide +kernel))
    (child 3 s383 (by decide +kernel) (by decide +kernel))
    (child 4 s382 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s464 : Sheet r p 3 ![0,2,2,2,5] (622/3378375) (0) (0) :=
  close
    (child 0 s411 (by decide +kernel) (by decide +kernel))
    (child 2 s387 (by decide +kernel) (by decide +kernel))
    (child 2 s387 (by decide +kernel) (by decide +kernel))
    (child 3 s384 (by decide +kernel) (by decide +kernel))
    (child 4 s383 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s465 : Sheet r p 3 ![0,2,2,3,4] (-103/3003000) (0) (0) :=
  close
    (child 0 s412 (by decide +kernel) (by decide +kernel))
    (child 2 s388 (by decide +kernel) (by decide +kernel))
    (child 2 s388 (by decide +kernel) (by decide +kernel))
    (child 3 s385 (by decide +kernel) (by decide +kernel))
    (child 4 s384 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s466 : Sheet r p 3 ![0,2,3,1,5] (-43/107250) (0) (0) :=
  close
    (child 0 s413 (by decide +kernel) (by decide +kernel))
    (child 1 s392 (by decide +kernel) (by decide +kernel))
    (child 2 s389 (by decide +kernel) (by decide +kernel))
    (child 3 s387 (by decide +kernel) (by decide +kernel))
    (child 4 s386 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s467 : Sheet r p 3 ![0,2,3,2,4] (-61/1001000) (1/321621300) (1/612000) :=
  close
    (child 0 s414 (by decide +kernel) (by decide +kernel))
    (child 1 s393 (by decide +kernel) (by decide +kernel))
    (child 2 s390 (by decide +kernel) (by decide +kernel))
    (child 3 s388 (by decide +kernel) (by decide +kernel))
    (child 4 s387 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s468 : Sheet r p 3 ![0,2,4,1,4] (113/375375) (-1/229729500) (61/12852000) :=
  close
    (child 0 s415 (by decide +kernel) (by decide +kernel))
    (child 1 s394 (by decide +kernel) (by decide +kernel))
    (child 2 s391 (by decide +kernel) (by decide +kernel))
    (child 3 s390 (by decide +kernel) (by decide +kernel))
    (child 4 s389 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s469 : Sheet r p 3 ![0,3,3,1,4] (697/6006000) (1/178678500) (1/714000) :=
  close
    (child 0 s416 (by decide +kernel) (by decide +kernel))
    (child 2 s394 (by decide +kernel) (by decide +kernel))
    (child 2 s394 (by decide +kernel) (by decide +kernel))
    (child 3 s393 (by decide +kernel) (by decide +kernel))
    (child 4 s392 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s470 : Sheet r p 3 ![1,1,1,1,7] (-86/1126125) (0) (0) :=
  close
    (child 2 s400 (by decide +kernel) (by decide +kernel))
    (child 2 s400 (by decide +kernel) (by decide +kernel))
    (child 2 s400 (by decide +kernel) (by decide +kernel))
    (child 3 s396 (by decide +kernel) (by decide +kernel))
    (child 4 s395 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s471 : Sheet r p 3 ![1,1,1,2,6] (-248/1126125) (0) (0) :=
  close
    (child 2 s401 (by decide +kernel) (by decide +kernel))
    (child 2 s401 (by decide +kernel) (by decide +kernel))
    (child 2 s401 (by decide +kernel) (by decide +kernel))
    (child 3 s397 (by decide +kernel) (by decide +kernel))
    (child 4 s396 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s472 : Sheet r p 3 ![1,1,1,3,5] (-46/125125) (0) (0) :=
  close
    (child 2 s402 (by decide +kernel) (by decide +kernel))
    (child 2 s402 (by decide +kernel) (by decide +kernel))
    (child 2 s402 (by decide +kernel) (by decide +kernel))
    (child 3 s398 (by decide +kernel) (by decide +kernel))
    (child 4 s397 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s473 : Sheet r p 3 ![1,1,1,4,4] (19/86625) (0) (0) :=
  close
    (child 2 s403 (by decide +kernel) (by decide +kernel))
    (child 2 s403 (by decide +kernel) (by decide +kernel))
    (child 2 s403 (by decide +kernel) (by decide +kernel))
    (child 3 s399 (by decide +kernel) (by decide +kernel))
    (child 4 s398 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s474 : Sheet r p 3 ![1,1,2,1,6] (-298/1126125) (0) (0) :=
  close
    (child 1 s410 (by decide +kernel) (by decide +kernel))
    (child 1 s410 (by decide +kernel) (by decide +kernel))
    (child 2 s404 (by decide +kernel) (by decide +kernel))
    (child 3 s401 (by decide +kernel) (by decide +kernel))
    (child 4 s400 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s475 : Sheet r p 3 ![1,1,2,2,5] (38/482625) (0) (0) :=
  close
    (child 1 s411 (by decide +kernel) (by decide +kernel))
    (child 1 s411 (by decide +kernel) (by decide +kernel))
    (child 2 s405 (by decide +kernel) (by decide +kernel))
    (child 3 s402 (by decide +kernel) (by decide +kernel))
    (child 4 s401 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s476 : Sheet r p 3 ![1,1,2,3,4] (1003/9009000) (0) (0) :=
  close
    (child 1 s412 (by decide +kernel) (by decide +kernel))
    (child 1 s412 (by decide +kernel) (by decide +kernel))
    (child 2 s406 (by decide +kernel) (by decide +kernel))
    (child 3 s403 (by decide +kernel) (by decide +kernel))
    (child 4 s402 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s477 : Sheet r p 3 ![1,1,3,1,5] (211/1126125) (0) (0) :=
  close
    (child 1 s413 (by decide +kernel) (by decide +kernel))
    (child 1 s413 (by decide +kernel) (by decide +kernel))
    (child 2 s407 (by decide +kernel) (by decide +kernel))
    (child 3 s405 (by decide +kernel) (by decide +kernel))
    (child 4 s404 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s478 : Sheet r p 3 ![1,1,3,2,4] (5189/27027000) (2/241215975) (1/306000) :=
  close
    (child 1 s414 (by decide +kernel) (by decide +kernel))
    (child 1 s414 (by decide +kernel) (by decide +kernel))
    (child 2 s408 (by decide +kernel) (by decide +kernel))
    (child 3 s406 (by decide +kernel) (by decide +kernel))
    (child 4 s405 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s479 : Sheet r p 3 ![1,1,4,1,4] (1/22750) (1/402026625) (1/89250) :=
  close
    (child 1 s415 (by decide +kernel) (by decide +kernel))
    (child 1 s415 (by decide +kernel) (by decide +kernel))
    (child 2 s409 (by decide +kernel) (by decide +kernel))
    (child 3 s408 (by decide +kernel) (by decide +kernel))
    (child 4 s407 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s480 : Sheet r p 3 ![1,2,2,1,5] (827/6756750) (0) (0) :=
  close
    (child 0 s417 (by decide +kernel) (by decide +kernel))
    (child 2 s413 (by decide +kernel) (by decide +kernel))
    (child 2 s413 (by decide +kernel) (by decide +kernel))
    (child 3 s411 (by decide +kernel) (by decide +kernel))
    (child 4 s410 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s481 : Sheet r p 3 ![1,2,2,2,4] (-8389/81081000) (-1/482431950) (1/378000) :=
  close
    (child 0 s418 (by decide +kernel) (by decide +kernel))
    (child 2 s414 (by decide +kernel) (by decide +kernel))
    (child 2 s414 (by decide +kernel) (by decide +kernel))
    (child 3 s412 (by decide +kernel) (by decide +kernel))
    (child 4 s411 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s482 : Sheet r p 3 ![1,2,3,1,4] (1711/18018000) (1/172297125) (59/12852000) :=
  close
    (child 0 s419 (by decide +kernel) (by decide +kernel))
    (child 1 s416 (by decide +kernel) (by decide +kernel))
    (child 2 s415 (by decide +kernel) (by decide +kernel))
    (child 3 s414 (by decide +kernel) (by decide +kernel))
    (child 4 s413 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s483 : Sheet r p 3 ![2,2,2,1,4] (-59/375375) (-1/134008875) (1/238000) :=
  close
    (child 2 s419 (by decide +kernel) (by decide +kernel))
    (child 2 s419 (by decide +kernel) (by decide +kernel))
    (child 2 s419 (by decide +kernel) (by decide +kernel))
    (child 3 s418 (by decide +kernel) (by decide +kernel))
    (child 4 s417 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s484 : Sheet r p 4 ![0,0,0,1,9] (-36/89375) (0) (0) :=
  close
    (child 2 s427 (by decide +kernel) (by decide +kernel))
    (child 2 s427 (by decide +kernel) (by decide +kernel))
    (child 2 s427 (by decide +kernel) (by decide +kernel))
    (child 3 s421 (by decide +kernel) (by decide +kernel))
    (child 4 s420 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s485 : Sheet r p 4 ![0,0,0,2,8] (64/1876875) (0) (0) :=
  close
    (child 2 s428 (by decide +kernel) (by decide +kernel))
    (child 2 s428 (by decide +kernel) (by decide +kernel))
    (child 2 s428 (by decide +kernel) (by decide +kernel))
    (child 3 s422 (by decide +kernel) (by decide +kernel))
    (child 4 s421 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s486 : Sheet r p 4 ![0,0,0,3,7] (-376/1876875) (0) (0) :=
  close
    (child 2 s429 (by decide +kernel) (by decide +kernel))
    (child 2 s429 (by decide +kernel) (by decide +kernel))
    (child 2 s429 (by decide +kernel) (by decide +kernel))
    (child 3 s423 (by decide +kernel) (by decide +kernel))
    (child 4 s422 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s487 : Sheet r p 4 ![0,0,0,4,6] (-8/268125) (0) (0) :=
  close
    (child 2 s430 (by decide +kernel) (by decide +kernel))
    (child 2 s430 (by decide +kernel) (by decide +kernel))
    (child 2 s430 (by decide +kernel) (by decide +kernel))
    (child 3 s424 (by decide +kernel) (by decide +kernel))
    (child 4 s423 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s488 : Sheet r p 4 ![0,0,0,5,5] (-24/125125) (0) (0) :=
  close
    (child 2 s431 (by decide +kernel) (by decide +kernel))
    (child 2 s431 (by decide +kernel) (by decide +kernel))
    (child 2 s431 (by decide +kernel) (by decide +kernel))
    (child 3 s425 (by decide +kernel) (by decide +kernel))
    (child 4 s424 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s489 : Sheet r p 4 ![0,0,0,6,4] (-192/625625) (0) (0) :=
  close
    (child 2 s432 (by decide +kernel) (by decide +kernel))
    (child 2 s432 (by decide +kernel) (by decide +kernel))
    (child 2 s432 (by decide +kernel) (by decide +kernel))
    (child 3 s426 (by decide +kernel) (by decide +kernel))
    (child 4 s425 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s490 : Sheet r p 4 ![0,0,1,1,8] (8/144375) (0) (0) :=
  close
    (child 1 s448 (by decide +kernel) (by decide +kernel))
    (child 1 s448 (by decide +kernel) (by decide +kernel))
    (child 2 s433 (by decide +kernel) (by decide +kernel))
    (child 3 s428 (by decide +kernel) (by decide +kernel))
    (child 4 s427 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s491 : Sheet r p 4 ![0,0,1,2,7] (48/625625) (0) (0) :=
  close
    (child 1 s449 (by decide +kernel) (by decide +kernel))
    (child 1 s449 (by decide +kernel) (by decide +kernel))
    (child 2 s434 (by decide +kernel) (by decide +kernel))
    (child 3 s429 (by decide +kernel) (by decide +kernel))
    (child 4 s428 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s492 : Sheet r p 4 ![0,0,1,3,6] (152/5630625) (0) (0) :=
  close
    (child 1 s450 (by decide +kernel) (by decide +kernel))
    (child 1 s450 (by decide +kernel) (by decide +kernel))
    (child 2 s435 (by decide +kernel) (by decide +kernel))
    (child 3 s430 (by decide +kernel) (by decide +kernel))
    (child 4 s429 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s493 : Sheet r p 4 ![0,0,1,4,5] (776/5630625) (0) (0) :=
  close
    (child 1 s451 (by decide +kernel) (by decide +kernel))
    (child 1 s451 (by decide +kernel) (by decide +kernel))
    (child 2 s436 (by decide +kernel) (by decide +kernel))
    (child 3 s431 (by decide +kernel) (by decide +kernel))
    (child 4 s430 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s494 : Sheet r p 4 ![0,0,1,5,4] (4/56875) (0) (0) :=
  close
    (child 1 s452 (by decide +kernel) (by decide +kernel))
    (child 1 s452 (by decide +kernel) (by decide +kernel))
    (child 2 s437 (by decide +kernel) (by decide +kernel))
    (child 3 s432 (by decide +kernel) (by decide +kernel))
    (child 4 s431 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s495 : Sheet r p 4 ![0,0,2,1,7] (76/16891875) (0) (0) :=
  close
    (child 1 s453 (by decide +kernel) (by decide +kernel))
    (child 1 s453 (by decide +kernel) (by decide +kernel))
    (child 2 s438 (by decide +kernel) (by decide +kernel))
    (child 3 s434 (by decide +kernel) (by decide +kernel))
    (child 4 s433 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s496 : Sheet r p 4 ![0,0,2,2,6] (-4184/16891875) (0) (0) :=
  close
    (child 1 s454 (by decide +kernel) (by decide +kernel))
    (child 1 s454 (by decide +kernel) (by decide +kernel))
    (child 2 s439 (by decide +kernel) (by decide +kernel))
    (child 3 s435 (by decide +kernel) (by decide +kernel))
    (child 4 s434 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s497 : Sheet r p 4 ![0,0,2,3,5] (-128/5630625) (0) (0) :=
  close
    (child 1 s455 (by decide +kernel) (by decide +kernel))
    (child 1 s455 (by decide +kernel) (by decide +kernel))
    (child 2 s440 (by decide +kernel) (by decide +kernel))
    (child 3 s436 (by decide +kernel) (by decide +kernel))
    (child 4 s435 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s498 : Sheet r p 4 ![0,0,2,4,4] (-128/16891875) (0) (0) :=
  close
    (child 1 s456 (by decide +kernel) (by decide +kernel))
    (child 1 s456 (by decide +kernel) (by decide +kernel))
    (child 2 s441 (by decide +kernel) (by decide +kernel))
    (child 3 s437 (by decide +kernel) (by decide +kernel))
    (child 4 s436 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s499 : Sheet r p 4 ![0,0,3,1,6] (4/39375) (0) (0) :=
  close
    (child 1 s457 (by decide +kernel) (by decide +kernel))
    (child 1 s457 (by decide +kernel) (by decide +kernel))
    (child 2 s442 (by decide +kernel) (by decide +kernel))
    (child 3 s439 (by decide +kernel) (by decide +kernel))
    (child 4 s438 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s500 : Sheet r p 4 ![0,0,3,2,5] (-16/1876875) (0) (0) :=
  close
    (child 1 s458 (by decide +kernel) (by decide +kernel))
    (child 1 s458 (by decide +kernel) (by decide +kernel))
    (child 2 s443 (by decide +kernel) (by decide +kernel))
    (child 3 s440 (by decide +kernel) (by decide +kernel))
    (child 4 s439 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s501 : Sheet r p 4 ![0,0,3,3,4] (2417/11261250) (0) (0) :=
  close
    (child 1 s459 (by decide +kernel) (by decide +kernel))
    (child 1 s459 (by decide +kernel) (by decide +kernel))
    (child 2 s444 (by decide +kernel) (by decide +kernel))
    (child 3 s441 (by decide +kernel) (by decide +kernel))
    (child 4 s440 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s502 : Sheet r p 4 ![0,0,4,1,5] (8/48125) (0) (0) :=
  close
    (child 1 s460 (by decide +kernel) (by decide +kernel))
    (child 1 s460 (by decide +kernel) (by decide +kernel))
    (child 2 s445 (by decide +kernel) (by decide +kernel))
    (child 3 s443 (by decide +kernel) (by decide +kernel))
    (child 4 s442 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s503 : Sheet r p 4 ![0,0,4,2,4] (4/268125) (0) (19/8032500) :=
  close
    (child 1 s461 (by decide +kernel) (by decide +kernel))
    (child 1 s461 (by decide +kernel) (by decide +kernel))
    (child 2 s446 (by decide +kernel) (by decide +kernel))
    (child 3 s444 (by decide +kernel) (by decide +kernel))
    (child 4 s443 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s504 : Sheet r p 4 ![0,0,5,1,4] (4/56875) (2/402026625) (23/2677500) :=
  close
    (child 1 s462 (by decide +kernel) (by decide +kernel))
    (child 1 s462 (by decide +kernel) (by decide +kernel))
    (child 2 s447 (by decide +kernel) (by decide +kernel))
    (child 3 s446 (by decide +kernel) (by decide +kernel))
    (child 4 s445 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s505 : Sheet r p 4 ![0,1,1,1,7] (-764/16891875) (0) (0) :=
  close
    (child 0 s470 (by decide +kernel) (by decide +kernel))
    (child 2 s453 (by decide +kernel) (by decide +kernel))
    (child 2 s453 (by decide +kernel) (by decide +kernel))
    (child 3 s449 (by decide +kernel) (by decide +kernel))
    (child 4 s448 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s506 : Sheet r p 4 ![0,1,1,2,6] (16/185625) (0) (0) :=
  close
    (child 0 s471 (by decide +kernel) (by decide +kernel))
    (child 2 s454 (by decide +kernel) (by decide +kernel))
    (child 2 s454 (by decide +kernel) (by decide +kernel))
    (child 3 s450 (by decide +kernel) (by decide +kernel))
    (child 4 s449 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s507 : Sheet r p 4 ![0,1,1,3,5] (-8/225225) (0) (0) :=
  close
    (child 0 s472 (by decide +kernel) (by decide +kernel))
    (child 2 s455 (by decide +kernel) (by decide +kernel))
    (child 2 s455 (by decide +kernel) (by decide +kernel))
    (child 3 s451 (by decide +kernel) (by decide +kernel))
    (child 4 s450 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s508 : Sheet r p 4 ![0,1,1,4,4] (28/2413125) (0) (0) :=
  close
    (child 0 s473 (by decide +kernel) (by decide +kernel))
    (child 2 s456 (by decide +kernel) (by decide +kernel))
    (child 2 s456 (by decide +kernel) (by decide +kernel))
    (child 3 s452 (by decide +kernel) (by decide +kernel))
    (child 4 s451 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s509 : Sheet r p 4 ![0,1,2,1,6] (1186/16891875) (0) (0) :=
  close
    (child 0 s474 (by decide +kernel) (by decide +kernel))
    (child 1 s463 (by decide +kernel) (by decide +kernel))
    (child 2 s457 (by decide +kernel) (by decide +kernel))
    (child 3 s454 (by decide +kernel) (by decide +kernel))
    (child 4 s453 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s510 : Sheet r p 4 ![0,1,2,2,5] (796/16891875) (0) (0) :=
  close
    (child 0 s475 (by decide +kernel) (by decide +kernel))
    (child 1 s464 (by decide +kernel) (by decide +kernel))
    (child 2 s458 (by decide +kernel) (by decide +kernel))
    (child 3 s455 (by decide +kernel) (by decide +kernel))
    (child 4 s454 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s511 : Sheet r p 4 ![0,1,2,3,4] (1489/33783750) (0) (0) :=
  close
    (child 0 s476 (by decide +kernel) (by decide +kernel))
    (child 1 s465 (by decide +kernel) (by decide +kernel))
    (child 2 s459 (by decide +kernel) (by decide +kernel))
    (child 3 s456 (by decide +kernel) (by decide +kernel))
    (child 4 s455 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s512 : Sheet r p 4 ![0,1,3,1,5] (-86/1126125) (0) (0) :=
  close
    (child 0 s477 (by decide +kernel) (by decide +kernel))
    (child 1 s466 (by decide +kernel) (by decide +kernel))
    (child 2 s460 (by decide +kernel) (by decide +kernel))
    (child 3 s458 (by decide +kernel) (by decide +kernel))
    (child 4 s457 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s513 : Sheet r p 4 ![0,1,3,2,4] (79/3071250) (1/964863900) (109/64260000) :=
  close
    (child 0 s478 (by decide +kernel) (by decide +kernel))
    (child 1 s467 (by decide +kernel) (by decide +kernel))
    (child 2 s461 (by decide +kernel) (by decide +kernel))
    (child 3 s459 (by decide +kernel) (by decide +kernel))
    (child 4 s458 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s514 : Sheet r p 4 ![0,1,4,1,4] (-2/144375) (-1/402026625) (107/16065000) :=
  close
    (child 0 s479 (by decide +kernel) (by decide +kernel))
    (child 1 s468 (by decide +kernel) (by decide +kernel))
    (child 2 s462 (by decide +kernel) (by decide +kernel))
    (child 3 s461 (by decide +kernel) (by decide +kernel))
    (child 4 s460 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s515 : Sheet r p 4 ![0,2,2,1,5] (-314/16891875) (0) (0) :=
  close
    (child 0 s480 (by decide +kernel) (by decide +kernel))
    (child 2 s466 (by decide +kernel) (by decide +kernel))
    (child 2 s466 (by decide +kernel) (by decide +kernel))
    (child 3 s464 (by decide +kernel) (by decide +kernel))
    (child 4 s463 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s516 : Sheet r p 4 ![0,2,2,2,4] (-1531/101351250) (1/1206079875) (19/16065000) :=
  close
    (child 0 s481 (by decide +kernel) (by decide +kernel))
    (child 2 s467 (by decide +kernel) (by decide +kernel))
    (child 2 s467 (by decide +kernel) (by decide +kernel))
    (child 3 s465 (by decide +kernel) (by decide +kernel))
    (child 4 s464 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s517 : Sheet r p 4 ![0,2,3,1,4] (113/11261250) (1/492277500) (53/21420000) :=
  close
    (child 0 s482 (by decide +kernel) (by decide +kernel))
    (child 1 s469 (by decide +kernel) (by decide +kernel))
    (child 2 s468 (by decide +kernel) (by decide +kernel))
    (child 3 s467 (by decide +kernel) (by decide +kernel))
    (child 4 s466 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s518 : Sheet r p 4 ![1,1,1,1,6] (-1228/5630625) (0) (0) :=
  close
    (child 2 s474 (by decide +kernel) (by decide +kernel))
    (child 2 s474 (by decide +kernel) (by decide +kernel))
    (child 2 s474 (by decide +kernel) (by decide +kernel))
    (child 3 s471 (by decide +kernel) (by decide +kernel))
    (child 4 s470 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s519 : Sheet r p 4 ![1,1,1,2,5] (-4/56875) (0) (0) :=
  close
    (child 2 s475 (by decide +kernel) (by decide +kernel))
    (child 2 s475 (by decide +kernel) (by decide +kernel))
    (child 2 s475 (by decide +kernel) (by decide +kernel))
    (child 3 s472 (by decide +kernel) (by decide +kernel))
    (child 4 s471 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s520 : Sheet r p 4 ![1,1,1,3,4] (239/6435000) (0) (0) :=
  close
    (child 2 s476 (by decide +kernel) (by decide +kernel))
    (child 2 s476 (by decide +kernel) (by decide +kernel))
    (child 2 s476 (by decide +kernel) (by decide +kernel))
    (child 3 s473 (by decide +kernel) (by decide +kernel))
    (child 4 s472 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s521 : Sheet r p 4 ![1,1,2,1,5] (64/1299375) (0) (0) :=
  close
    (child 1 s480 (by decide +kernel) (by decide +kernel))
    (child 1 s480 (by decide +kernel) (by decide +kernel))
    (child 2 s477 (by decide +kernel) (by decide +kernel))
    (child 3 s475 (by decide +kernel) (by decide +kernel))
    (child 4 s474 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s522 : Sheet r p 4 ![1,1,2,2,4] (71/2027025) (1/1206079875) (11/6426000) :=
  close
    (child 1 s481 (by decide +kernel) (by decide +kernel))
    (child 1 s481 (by decide +kernel) (by decide +kernel))
    (child 2 s478 (by decide +kernel) (by decide +kernel))
    (child 3 s476 (by decide +kernel) (by decide +kernel))
    (child 4 s475 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s523 : Sheet r p 4 ![1,1,3,1,4] (8287/67567500) (1/223348125) (19/4016250) :=
  close
    (child 1 s482 (by decide +kernel) (by decide +kernel))
    (child 1 s482 (by decide +kernel) (by decide +kernel))
    (child 2 s479 (by decide +kernel) (by decide +kernel))
    (child 3 s478 (by decide +kernel) (by decide +kernel))
    (child 4 s477 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s524 : Sheet r p 4 ![1,2,2,1,4] (419/40540500) (1/2412159750) (103/32130000) :=
  close
    (child 0 s483 (by decide +kernel) (by decide +kernel))
    (child 2 s482 (by decide +kernel) (by decide +kernel))
    (child 2 s482 (by decide +kernel) (by decide +kernel))
    (child 3 s481 (by decide +kernel) (by decide +kernel))
    (child 4 s480 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s525 : Sheet r p 5 ![0,0,0,1,8] (-76/1876875) (0) (0) :=
  close
    (child 2 s490 (by decide +kernel) (by decide +kernel))
    (child 2 s490 (by decide +kernel) (by decide +kernel))
    (child 2 s490 (by decide +kernel) (by decide +kernel))
    (child 3 s485 (by decide +kernel) (by decide +kernel))
    (child 4 s484 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s526 : Sheet r p 5 ![0,0,0,2,7] (8/625625) (0) (0) :=
  close
    (child 2 s491 (by decide +kernel) (by decide +kernel))
    (child 2 s491 (by decide +kernel) (by decide +kernel))
    (child 2 s491 (by decide +kernel) (by decide +kernel))
    (child 3 s486 (by decide +kernel) (by decide +kernel))
    (child 4 s485 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s527 : Sheet r p 5 ![0,0,0,3,6] (-8/268125) (0) (0) :=
  close
    (child 2 s492 (by decide +kernel) (by decide +kernel))
    (child 2 s492 (by decide +kernel) (by decide +kernel))
    (child 2 s492 (by decide +kernel) (by decide +kernel))
    (child 3 s487 (by decide +kernel) (by decide +kernel))
    (child 4 s486 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s528 : Sheet r p 5 ![0,0,0,4,5] (24/625625) (0) (0) :=
  close
    (child 2 s493 (by decide +kernel) (by decide +kernel))
    (child 2 s493 (by decide +kernel) (by decide +kernel))
    (child 2 s493 (by decide +kernel) (by decide +kernel))
    (child 3 s488 (by decide +kernel) (by decide +kernel))
    (child 4 s487 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s529 : Sheet r p 5 ![0,0,0,5,4] (-36/625625) (0) (0) :=
  close
    (child 2 s494 (by decide +kernel) (by decide +kernel))
    (child 2 s494 (by decide +kernel) (by decide +kernel))
    (child 2 s494 (by decide +kernel) (by decide +kernel))
    (child 3 s489 (by decide +kernel) (by decide +kernel))
    (child 4 s488 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s530 : Sheet r p 5 ![0,0,1,1,7] (4/433125) (0) (0) :=
  close
    (child 1 s505 (by decide +kernel) (by decide +kernel))
    (child 1 s505 (by decide +kernel) (by decide +kernel))
    (child 2 s495 (by decide +kernel) (by decide +kernel))
    (child 3 s491 (by decide +kernel) (by decide +kernel))
    (child 4 s490 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s531 : Sheet r p 5 ![0,0,1,2,6] (32/5630625) (0) (0) :=
  close
    (child 1 s506 (by decide +kernel) (by decide +kernel))
    (child 1 s506 (by decide +kernel) (by decide +kernel))
    (child 2 s496 (by decide +kernel) (by decide +kernel))
    (child 3 s492 (by decide +kernel) (by decide +kernel))
    (child 4 s491 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s532 : Sheet r p 5 ![0,0,1,3,5] (16/1126125) (0) (0) :=
  close
    (child 1 s507 (by decide +kernel) (by decide +kernel))
    (child 1 s507 (by decide +kernel) (by decide +kernel))
    (child 2 s497 (by decide +kernel) (by decide +kernel))
    (child 3 s493 (by decide +kernel) (by decide +kernel))
    (child 4 s492 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s533 : Sheet r p 5 ![0,0,1,4,4] (4/89375) (0) (0) :=
  close
    (child 1 s508 (by decide +kernel) (by decide +kernel))
    (child 1 s508 (by decide +kernel) (by decide +kernel))
    (child 2 s498 (by decide +kernel) (by decide +kernel))
    (child 3 s494 (by decide +kernel) (by decide +kernel))
    (child 4 s493 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s534 : Sheet r p 5 ![0,0,2,1,6] (-4/16891875) (0) (0) :=
  close
    (child 1 s509 (by decide +kernel) (by decide +kernel))
    (child 1 s509 (by decide +kernel) (by decide +kernel))
    (child 2 s499 (by decide +kernel) (by decide +kernel))
    (child 3 s496 (by decide +kernel) (by decide +kernel))
    (child 4 s495 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s535 : Sheet r p 5 ![0,0,2,2,5] (-16/433125) (0) (0) :=
  close
    (child 1 s510 (by decide +kernel) (by decide +kernel))
    (child 1 s510 (by decide +kernel) (by decide +kernel))
    (child 2 s500 (by decide +kernel) (by decide +kernel))
    (child 3 s497 (by decide +kernel) (by decide +kernel))
    (child 4 s496 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s536 : Sheet r p 5 ![0,0,2,3,4] (263/4826250) (0) (0) :=
  close
    (child 1 s511 (by decide +kernel) (by decide +kernel))
    (child 1 s511 (by decide +kernel) (by decide +kernel))
    (child 2 s501 (by decide +kernel) (by decide +kernel))
    (child 3 s498 (by decide +kernel) (by decide +kernel))
    (child 4 s497 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s537 : Sheet r p 5 ![0,0,3,1,5] (8/375375) (0) (0) :=
  close
    (child 1 s512 (by decide +kernel) (by decide +kernel))
    (child 1 s512 (by decide +kernel) (by decide +kernel))
    (child 2 s502 (by decide +kernel) (by decide +kernel))
    (child 3 s500 (by decide +kernel) (by decide +kernel))
    (child 4 s499 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s538 : Sheet r p 5 ![0,0,3,2,4] (263/4826250) (1/2412159750) (37/32130000) :=
  close
    (child 1 s513 (by decide +kernel) (by decide +kernel))
    (child 1 s513 (by decide +kernel) (by decide +kernel))
    (child 2 s503 (by decide +kernel) (by decide +kernel))
    (child 3 s501 (by decide +kernel) (by decide +kernel))
    (child 4 s500 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s539 : Sheet r p 5 ![0,0,4,1,4] (4/89375) (0) (13/2677500) :=
  close
    (child 1 s514 (by decide +kernel) (by decide +kernel))
    (child 1 s514 (by decide +kernel) (by decide +kernel))
    (child 2 s504 (by decide +kernel) (by decide +kernel))
    (child 3 s503 (by decide +kernel) (by decide +kernel))
    (child 4 s502 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s540 : Sheet r p 5 ![0,1,1,1,6] (-124/16891875) (0) (0) :=
  close
    (child 0 s518 (by decide +kernel) (by decide +kernel))
    (child 2 s509 (by decide +kernel) (by decide +kernel))
    (child 2 s509 (by decide +kernel) (by decide +kernel))
    (child 3 s506 (by decide +kernel) (by decide +kernel))
    (child 4 s505 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s541 : Sheet r p 5 ![0,1,1,2,5] (4/268125) (0) (0) :=
  close
    (child 0 s519 (by decide +kernel) (by decide +kernel))
    (child 2 s510 (by decide +kernel) (by decide +kernel))
    (child 2 s510 (by decide +kernel) (by decide +kernel))
    (child 3 s507 (by decide +kernel) (by decide +kernel))
    (child 4 s506 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s542 : Sheet r p 5 ![0,1,1,3,4] (1957/96525000) (0) (0) :=
  close
    (child 0 s520 (by decide +kernel) (by decide +kernel))
    (child 2 s511 (by decide +kernel) (by decide +kernel))
    (child 2 s511 (by decide +kernel) (by decide +kernel))
    (child 3 s508 (by decide +kernel) (by decide +kernel))
    (child 4 s507 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s543 : Sheet r p 5 ![0,1,2,1,5] (22/1535625) (0) (0) :=
  close
    (child 0 s521 (by decide +kernel) (by decide +kernel))
    (child 1 s515 (by decide +kernel) (by decide +kernel))
    (child 2 s512 (by decide +kernel) (by decide +kernel))
    (child 3 s510 (by decide +kernel) (by decide +kernel))
    (child 4 s509 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s544 : Sheet r p 5 ![0,1,2,2,4] (1541/56306250) (1/1855507500) (59/64260000) :=
  close
    (child 0 s522 (by decide +kernel) (by decide +kernel))
    (child 1 s516 (by decide +kernel) (by decide +kernel))
    (child 2 s513 (by decide +kernel) (by decide +kernel))
    (child 3 s511 (by decide +kernel) (by decide +kernel))
    (child 4 s510 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s545 : Sheet r p 5 ![0,1,3,1,4] (4607/337837500) (61/60303993750) (1/321300) :=
  close
    (child 0 s523 (by decide +kernel) (by decide +kernel))
    (child 1 s517 (by decide +kernel) (by decide +kernel))
    (child 2 s514 (by decide +kernel) (by decide +kernel))
    (child 3 s513 (by decide +kernel) (by decide +kernel))
    (child 4 s512 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s546 : Sheet r p 5 ![0,2,2,1,4] (-667/1013512500) (32/30151996875) (1/535500) :=
  close
    (child 0 s524 (by decide +kernel) (by decide +kernel))
    (child 2 s517 (by decide +kernel) (by decide +kernel))
    (child 2 s517 (by decide +kernel) (by decide +kernel))
    (child 3 s516 (by decide +kernel) (by decide +kernel))
    (child 4 s515 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s547 : Sheet r p 5 ![1,1,1,1,5] (-8/284375) (0) (0) :=
  close
    (child 2 s521 (by decide +kernel) (by decide +kernel))
    (child 2 s521 (by decide +kernel) (by decide +kernel))
    (child 2 s521 (by decide +kernel) (by decide +kernel))
    (child 3 s519 (by decide +kernel) (by decide +kernel))
    (child 4 s518 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s548 : Sheet r p 5 ![1,1,1,2,4] (1943/135135000) (1/2010133125) (11/10710000) :=
  close
    (child 2 s522 (by decide +kernel) (by decide +kernel))
    (child 2 s522 (by decide +kernel) (by decide +kernel))
    (child 2 s522 (by decide +kernel) (by decide +kernel))
    (child 3 s520 (by decide +kernel) (by decide +kernel))
    (child 4 s519 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s549 : Sheet r p 5 ![1,1,2,1,4] (9227/202702500) (37/30151996875) (59/22950000) :=
  close
    (child 1 s524 (by decide +kernel) (by decide +kernel))
    (child 1 s524 (by decide +kernel) (by decide +kernel))
    (child 2 s523 (by decide +kernel) (by decide +kernel))
    (child 3 s522 (by decide +kernel) (by decide +kernel))
    (child 4 s521 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s550 : Sheet r p 6 ![0,0,0,1,7] (0) (0) (0) :=
  close
    (child 2 s530 (by decide +kernel) (by decide +kernel))
    (child 2 s530 (by decide +kernel) (by decide +kernel))
    (child 2 s530 (by decide +kernel) (by decide +kernel))
    (child 3 s526 (by decide +kernel) (by decide +kernel))
    (child 4 s525 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s551 : Sheet r p 6 ![0,0,0,2,6] (0) (0) (0) :=
  close
    (child 2 s531 (by decide +kernel) (by decide +kernel))
    (child 2 s531 (by decide +kernel) (by decide +kernel))
    (child 2 s531 (by decide +kernel) (by decide +kernel))
    (child 3 s527 (by decide +kernel) (by decide +kernel))
    (child 4 s526 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s552 : Sheet r p 6 ![0,0,0,3,5] (32/3128125) (0) (0) :=
  close
    (child 2 s532 (by decide +kernel) (by decide +kernel))
    (child 2 s532 (by decide +kernel) (by decide +kernel))
    (child 2 s532 (by decide +kernel) (by decide +kernel))
    (child 3 s528 (by decide +kernel) (by decide +kernel))
    (child 4 s527 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s553 : Sheet r p 6 ![0,0,0,4,4] (72/3128125) (0) (0) :=
  close
    (child 2 s533 (by decide +kernel) (by decide +kernel))
    (child 2 s533 (by decide +kernel) (by decide +kernel))
    (child 2 s533 (by decide +kernel) (by decide +kernel))
    (child 3 s529 (by decide +kernel) (by decide +kernel))
    (child 4 s528 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s554 : Sheet r p 6 ![0,0,1,1,6] (0) (0) (0) :=
  close
    (child 1 s540 (by decide +kernel) (by decide +kernel))
    (child 1 s540 (by decide +kernel) (by decide +kernel))
    (child 2 s534 (by decide +kernel) (by decide +kernel))
    (child 3 s531 (by decide +kernel) (by decide +kernel))
    (child 4 s530 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s555 : Sheet r p 6 ![0,0,1,2,5] (8/3128125) (0) (0) :=
  close
    (child 1 s541 (by decide +kernel) (by decide +kernel))
    (child 1 s541 (by decide +kernel) (by decide +kernel))
    (child 2 s535 (by decide +kernel) (by decide +kernel))
    (child 3 s532 (by decide +kernel) (by decide +kernel))
    (child 4 s531 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s556 : Sheet r p 6 ![0,0,1,3,4] (1927/62562500) (0) (0) :=
  close
    (child 1 s542 (by decide +kernel) (by decide +kernel))
    (child 1 s542 (by decide +kernel) (by decide +kernel))
    (child 2 s536 (by decide +kernel) (by decide +kernel))
    (child 3 s533 (by decide +kernel) (by decide +kernel))
    (child 4 s532 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s557 : Sheet r p 6 ![0,0,2,1,5] (8/3128125) (0) (0) :=
  close
    (child 1 s543 (by decide +kernel) (by decide +kernel))
    (child 1 s543 (by decide +kernel) (by decide +kernel))
    (child 2 s537 (by decide +kernel) (by decide +kernel))
    (child 3 s535 (by decide +kernel) (by decide +kernel))
    (child 4 s534 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s558 : Sheet r p 6 ![0,0,2,2,4] (10708/422296875) (1/3350221875) (2/3346875) :=
  close
    (child 1 s544 (by decide +kernel) (by decide +kernel))
    (child 1 s544 (by decide +kernel) (by decide +kernel))
    (child 2 s538 (by decide +kernel) (by decide +kernel))
    (child 3 s536 (by decide +kernel) (by decide +kernel))
    (child 4 s535 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s559 : Sheet r p 6 ![0,0,3,1,4] (4162/140765625) (1/2051156250) (131/53550000) :=
  close
    (child 1 s545 (by decide +kernel) (by decide +kernel))
    (child 1 s545 (by decide +kernel) (by decide +kernel))
    (child 2 s539 (by decide +kernel) (by decide +kernel))
    (child 3 s538 (by decide +kernel) (by decide +kernel))
    (child 4 s537 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s560 : Sheet r p 6 ![0,1,1,1,5] (76/46921875) (0) (0) :=
  close
    (child 0 s547 (by decide +kernel) (by decide +kernel))
    (child 2 s543 (by decide +kernel) (by decide +kernel))
    (child 2 s543 (by decide +kernel) (by decide +kernel))
    (child 3 s541 (by decide +kernel) (by decide +kernel))
    (child 4 s540 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s561 : Sheet r p 6 ![0,1,1,2,4] (35239/1689187500) (19/60303993750) (23/40162500) :=
  close
    (child 0 s548 (by decide +kernel) (by decide +kernel))
    (child 2 s544 (by decide +kernel) (by decide +kernel))
    (child 2 s544 (by decide +kernel) (by decide +kernel))
    (child 3 s542 (by decide +kernel) (by decide +kernel))
    (child 4 s541 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s562 : Sheet r p 6 ![0,1,2,1,4] (3761/187687500) (463/603039937500) (907/535500000) :=
  close
    (child 0 s549 (by decide +kernel) (by decide +kernel))
    (child 1 s546 (by decide +kernel) (by decide +kernel))
    (child 2 s545 (by decide +kernel) (by decide +kernel))
    (child 3 s544 (by decide +kernel) (by decide +kernel))
    (child 4 s543 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s563 : Sheet r p 6 ![1,1,1,1,4] (27659/1126125000) (2/2393015625) (13/7437500) :=
  close
    (child 2 s549 (by decide +kernel) (by decide +kernel))
    (child 2 s549 (by decide +kernel) (by decide +kernel))
    (child 2 s549 (by decide +kernel) (by decide +kernel))
    (child 3 s548 (by decide +kernel) (by decide +kernel))
    (child 4 s547 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s564 : Sheet r p 7 ![0,0,0,1,6] (0) (0) (0) :=
  close
    (child 2 s554 (by decide +kernel) (by decide +kernel))
    (child 2 s554 (by decide +kernel) (by decide +kernel))
    (child 2 s554 (by decide +kernel) (by decide +kernel))
    (child 3 s551 (by decide +kernel) (by decide +kernel))
    (child 4 s550 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s565 : Sheet r p 7 ![0,0,0,2,5] (8/2234375) (0) (0) :=
  close
    (child 2 s555 (by decide +kernel) (by decide +kernel))
    (child 2 s555 (by decide +kernel) (by decide +kernel))
    (child 2 s555 (by decide +kernel) (by decide +kernel))
    (child 3 s552 (by decide +kernel) (by decide +kernel))
    (child 4 s551 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s566 : Sheet r p 7 ![0,0,0,3,4] (1123/44687500) (0) (0) :=
  close
    (child 2 s556 (by decide +kernel) (by decide +kernel))
    (child 2 s556 (by decide +kernel) (by decide +kernel))
    (child 2 s556 (by decide +kernel) (by decide +kernel))
    (child 3 s553 (by decide +kernel) (by decide +kernel))
    (child 4 s552 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s567 : Sheet r p 7 ![0,0,1,1,5] (56/33515625) (0) (0) :=
  close
    (child 1 s560 (by decide +kernel) (by decide +kernel))
    (child 1 s560 (by decide +kernel) (by decide +kernel))
    (child 2 s557 (by decide +kernel) (by decide +kernel))
    (child 3 s555 (by decide +kernel) (by decide +kernel))
    (child 4 s554 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s568 : Sheet r p 7 ![0,0,1,2,4] (2693/134062500) (4/21537140625) (1/2868750) :=
  close
    (child 1 s561 (by decide +kernel) (by decide +kernel))
    (child 1 s561 (by decide +kernel) (by decide +kernel))
    (child 2 s558 (by decide +kernel) (by decide +kernel))
    (child 3 s556 (by decide +kernel) (by decide +kernel))
    (child 4 s555 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s569 : Sheet r p 7 ![0,0,2,1,4] (11771/603281250) (2/4307428125) (41/31875000) :=
  close
    (child 1 s562 (by decide +kernel) (by decide +kernel))
    (child 1 s562 (by decide +kernel) (by decide +kernel))
    (child 2 s559 (by decide +kernel) (by decide +kernel))
    (child 3 s558 (by decide +kernel) (by decide +kernel))
    (child 4 s557 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s570 : Sheet r p 7 ![0,1,1,1,4] (294323/16891875000) (1/1861234375) (131/114750000) :=
  close
    (child 0 s563 (by decide +kernel) (by decide +kernel))
    (child 2 s562 (by decide +kernel) (by decide +kernel))
    (child 2 s562 (by decide +kernel) (by decide +kernel))
    (child 3 s561 (by decide +kernel) (by decide +kernel))
    (child 4 s560 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s571 : Sheet r p 8 ![0,0,0,1,5] (96/55859375) (0) (0) :=
  close
    (child 2 s567 (by decide +kernel) (by decide +kernel))
    (child 2 s567 (by decide +kernel) (by decide +kernel))
    (child 2 s567 (by decide +kernel) (by decide +kernel))
    (child 3 s565 (by decide +kernel) (by decide +kernel))
    (child 4 s564 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s572 : Sheet r p 8 ![0,0,0,2,4] (994/55859375) (4/35895234375) (1/4781250) :=
  close
    (child 2 s568 (by decide +kernel) (by decide +kernel))
    (child 2 s568 (by decide +kernel) (by decide +kernel))
    (child 2 s568 (by decide +kernel) (by decide +kernel))
    (child 3 s566 (by decide +kernel) (by decide +kernel))
    (child 4 s565 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s573 : Sheet r p 8 ![0,0,1,1,4] (17858/1173046875) (4/11596921875) (281/358593750) :=
  close
    (child 1 s570 (by decide +kernel) (by decide +kernel))
    (child 1 s570 (by decide +kernel) (by decide +kernel))
    (child 2 s569 (by decide +kernel) (by decide +kernel))
    (child 3 s568 (by decide +kernel) (by decide +kernel))
    (child 4 s567 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s574 : Sheet r p 9 ![0,0,0,1,4] (25488/1955078125) (32/139592578125) (1/1953125) :=
  close
    (child 2 s573 (by decide +kernel) (by decide +kernel))
    (child 2 s573 (by decide +kernel) (by decide +kernel))
    (child 2 s573 (by decide +kernel) (by decide +kernel))
    (child 3 s572 (by decide +kernel) (by decide +kernel))
    (child 4 s571 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem quote : root ![0,0,0,1,4] (25488/1955078125) (160/357357) :=
  root_make s574 (by decide +kernel)

end Draws.Cylinder.S00014
