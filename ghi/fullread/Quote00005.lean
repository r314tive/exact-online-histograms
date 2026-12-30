import ForcedHead

namespace Draws.Cylinder.S00005
open Five
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def r : Rules := fun i =>
  (if i = 1072139461476102327188594863736626789369714638009610458844104000 then (-2/3,0) else
   if i < 1072139461476102327188594863736626789369714638009610458844104000 then (if i = 178689910246017054531432477289437798228285773001601743140691600 then (1,1/30240) else
   if i < 178689910246017054531432477289437798228285773001601743140691600 then (if i = 178689910246017054531432477289437798228285773001601743140685150 then (-2/3,-1/75600) else
   if i < 178689910246017054531432477289437798228285773001601743140685150 then (if i = 178689910246017054531432477289437798228285773001601743140684250 then (-2/3,1/151200) else
   if i < 178689910246017054531432477289437798228285773001601743140684250 then (if i = 178689910246017054531432477289437798228285773001601743140684100 then (1,0) else
   if i < 178689910246017054531432477289437798228285773001601743140684100 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 178689910246017054531432477289437798228285773001601743140685300 then (1,-1/151200) else
   if i < 178689910246017054531432477289437798228285773001601743140685300 then (-4,-4) else (-4,-4))) else (if i = 1072139461476102327188594863736626789369714638009610458844102950 then (1,0) else
   if i < 1072139461476102327188594863736626789369714638009610458844102950 then (if i = 1072139461476102327188594863736626789369714638009610458844102800 then (-4,0) else
   if i < 1072139461476102327188594863736626789369714638009610458844102800 then (if i = 178689910246017054531432477289437798228285773001601743140730450 then (-4,-1/10080) else
   if i < 178689910246017054531432477289437798228285773001601743140730450 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 1072139461476102327188594863736626789369714638009610458844103100 then (-2/3,0) else
   if i < 1072139461476102327188594863736626789369714638009610458844103100 then (-4,-4) else (-4,-4)))) else (if i = 38597020613139683778789415094518564417309726968345976518387695700 then (-2/3,0) else
   if i < 38597020613139683778789415094518564417309726968345976518387695700 then (if i = 6432836768856613963131569182419760736218287828057662753064616200 then (-2/3,0) else
   if i < 6432836768856613963131569182419760736218287828057662753064616200 then (if i = 6432836768856613963131569182419760736218287828057662753064616050 then (1,0) else
   if i < 6432836768856613963131569182419760736218287828057662753064616050 then (if i = 1072139461476102327188594863736626789369714638009610458844110450 then (1,0) else
   if i < 1072139461476102327188594863736626789369714638009610458844110450 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 6432836768856613963131569182419760736218287828057662753064617250 then (1,0) else
   if i < 6432836768856613963131569182419760736218287828057662753064617250 then (-4,-4) else (-4,-4))) else (if i = 231582123678838102672736490567111386503858361810075859110326173750 then (1,0) else
   if i < 231582123678838102672736490567111386503858361810075859110326173750 then (if i = 38597020613139683778789415094518564417309726968345976518387695850 then (1,0) else
   if i < 38597020613139683778789415094518564417309726968345976518387695850 then (-4,-4) else (-4,-4)) else (if i = 1389492742073028616036418943402668319023150170860455154661957042200 then (-4,0) else
   if i < 1389492742073028616036418943402668319023150170860455154661957042200 then (-4,-4) else (-4,-4)))))

private def p : X := ![0,0,0,0,5]

private theorem s0 : Sheet r p 0 ![0,0,0,0,14] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s1 : Sheet r p 0 ![0,0,0,1,13] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s2 : Sheet r p 0 ![0,0,0,2,12] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s3 : Sheet r p 0 ![0,0,0,3,11] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s4 : Sheet r p 0 ![0,0,0,4,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s5 : Sheet r p 0 ![0,0,0,5,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s6 : Sheet r p 0 ![0,0,0,6,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s7 : Sheet r p 0 ![0,0,0,7,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s8 : Sheet r p 0 ![0,0,0,8,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s9 : Sheet r p 0 ![0,0,0,9,5] (0) (0) (0) :=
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

private theorem s18 : Sheet r p 0 ![0,0,2,2,10] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s19 : Sheet r p 0 ![0,0,2,3,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s20 : Sheet r p 0 ![0,0,2,4,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s21 : Sheet r p 0 ![0,0,2,5,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s22 : Sheet r p 0 ![0,0,2,6,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s23 : Sheet r p 0 ![0,0,2,7,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s24 : Sheet r p 0 ![0,0,3,3,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s25 : Sheet r p 0 ![0,0,3,4,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s26 : Sheet r p 0 ![0,0,3,5,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s27 : Sheet r p 0 ![0,0,3,6,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s28 : Sheet r p 0 ![0,0,4,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s29 : Sheet r p 0 ![0,0,4,5,5] (0) (0) (0) :=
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

private theorem s37 : Sheet r p 0 ![0,1,2,2,9] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s38 : Sheet r p 0 ![0,1,2,3,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s39 : Sheet r p 0 ![0,1,2,4,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s40 : Sheet r p 0 ![0,1,2,5,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s41 : Sheet r p 0 ![0,1,2,6,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s42 : Sheet r p 0 ![0,1,3,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s43 : Sheet r p 0 ![0,1,3,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s44 : Sheet r p 0 ![0,1,3,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s45 : Sheet r p 0 ![0,1,4,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s46 : Sheet r p 0 ![0,2,2,2,8] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s47 : Sheet r p 0 ![0,2,2,3,7] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s48 : Sheet r p 0 ![0,2,2,4,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s49 : Sheet r p 0 ![0,2,2,5,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s50 : Sheet r p 0 ![0,2,3,3,6] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s51 : Sheet r p 0 ![0,2,3,4,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s52 : Sheet r p 0 ![0,3,3,3,5] (0) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s53 : Sheet r p 0 ![1,1,1,1,10] (-4/273) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s54 : Sheet r p 0 ![1,1,1,2,9] (20/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s55 : Sheet r p 0 ![1,1,1,3,8] (9/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s56 : Sheet r p 0 ![1,1,1,4,7] (32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s57 : Sheet r p 0 ![1,1,1,5,6] (5/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s58 : Sheet r p 0 ![1,1,1,6,5] (-20/429) (-1/864864) (0) :=
  close_leaf (by decide +kernel)

private theorem s59 : Sheet r p 0 ![1,1,2,2,8] (-8/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s60 : Sheet r p 0 ![1,1,2,3,7] (-32/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s61 : Sheet r p 0 ![1,1,2,4,6] (-16/1287) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s62 : Sheet r p 0 ![1,1,2,5,5] (20/1001) (1/1513512) (1/30240) :=
  close_leaf (by decide +kernel)

private theorem s63 : Sheet r p 0 ![1,1,3,3,6] (-2/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s64 : Sheet r p 0 ![1,1,3,4,5] (24/1001) (-1/6306300) (0) :=
  close_leaf (by decide +kernel)

private theorem s65 : Sheet r p 0 ![1,2,2,2,7] (64/3003) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s66 : Sheet r p 0 ![1,2,2,3,6] (4/143) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s67 : Sheet r p 0 ![1,2,2,4,5] (-64/3003) (-2/4729725) (0) :=
  close_leaf (by decide +kernel)

private theorem s68 : Sheet r p 0 ![1,2,3,3,5] (-24/1001) (1/4204200) (1/151200) :=
  close_leaf (by decide +kernel)

private theorem s69 : Sheet r p 0 ![2,2,2,2,6] (-64/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s70 : Sheet r p 0 ![2,2,2,3,5] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s71 : Sheet r p 1 ![0,0,0,0,13] (0) (0) (0) :=
  close
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 4 s0 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s72 : Sheet r p 1 ![0,0,0,1,12] (0) (0) (0) :=
  close
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 3 s2 (by decide +kernel) (by decide +kernel))
    (child 4 s1 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s73 : Sheet r p 1 ![0,0,0,2,11] (0) (0) (0) :=
  close
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 3 s3 (by decide +kernel) (by decide +kernel))
    (child 4 s2 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s74 : Sheet r p 1 ![0,0,0,3,10] (0) (0) (0) :=
  close
    (child 2 s12 (by decide +kernel) (by decide +kernel))
    (child 2 s12 (by decide +kernel) (by decide +kernel))
    (child 2 s12 (by decide +kernel) (by decide +kernel))
    (child 3 s4 (by decide +kernel) (by decide +kernel))
    (child 4 s3 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s75 : Sheet r p 1 ![0,0,0,4,9] (0) (0) (0) :=
  close
    (child 2 s13 (by decide +kernel) (by decide +kernel))
    (child 2 s13 (by decide +kernel) (by decide +kernel))
    (child 2 s13 (by decide +kernel) (by decide +kernel))
    (child 3 s5 (by decide +kernel) (by decide +kernel))
    (child 4 s4 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s76 : Sheet r p 1 ![0,0,0,5,8] (0) (0) (0) :=
  close
    (child 2 s14 (by decide +kernel) (by decide +kernel))
    (child 2 s14 (by decide +kernel) (by decide +kernel))
    (child 2 s14 (by decide +kernel) (by decide +kernel))
    (child 3 s6 (by decide +kernel) (by decide +kernel))
    (child 4 s5 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s77 : Sheet r p 1 ![0,0,0,6,7] (0) (0) (0) :=
  close
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 3 s7 (by decide +kernel) (by decide +kernel))
    (child 4 s6 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s78 : Sheet r p 1 ![0,0,0,7,6] (0) (0) (0) :=
  close
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 3 s8 (by decide +kernel) (by decide +kernel))
    (child 4 s7 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s79 : Sheet r p 1 ![0,0,0,8,5] (0) (0) (0) :=
  close
    (child 2 s17 (by decide +kernel) (by decide +kernel))
    (child 2 s17 (by decide +kernel) (by decide +kernel))
    (child 2 s17 (by decide +kernel) (by decide +kernel))
    (child 3 s9 (by decide +kernel) (by decide +kernel))
    (child 4 s8 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s80 : Sheet r p 1 ![0,0,1,1,11] (0) (0) (0) :=
  close
    (child 1 s30 (by decide +kernel) (by decide +kernel))
    (child 1 s30 (by decide +kernel) (by decide +kernel))
    (child 3 s11 (by decide +kernel) (by decide +kernel))
    (child 3 s11 (by decide +kernel) (by decide +kernel))
    (child 4 s10 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s81 : Sheet r p 1 ![0,0,1,2,10] (0) (0) (0) :=
  close
    (child 1 s31 (by decide +kernel) (by decide +kernel))
    (child 1 s31 (by decide +kernel) (by decide +kernel))
    (child 2 s18 (by decide +kernel) (by decide +kernel))
    (child 3 s12 (by decide +kernel) (by decide +kernel))
    (child 4 s11 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s82 : Sheet r p 1 ![0,0,1,3,9] (0) (0) (0) :=
  close
    (child 1 s32 (by decide +kernel) (by decide +kernel))
    (child 1 s32 (by decide +kernel) (by decide +kernel))
    (child 2 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s13 (by decide +kernel) (by decide +kernel))
    (child 4 s12 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s83 : Sheet r p 1 ![0,0,1,4,8] (0) (0) (0) :=
  close
    (child 1 s33 (by decide +kernel) (by decide +kernel))
    (child 1 s33 (by decide +kernel) (by decide +kernel))
    (child 2 s20 (by decide +kernel) (by decide +kernel))
    (child 3 s14 (by decide +kernel) (by decide +kernel))
    (child 4 s13 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s84 : Sheet r p 1 ![0,0,1,5,7] (0) (0) (0) :=
  close
    (child 1 s34 (by decide +kernel) (by decide +kernel))
    (child 1 s34 (by decide +kernel) (by decide +kernel))
    (child 2 s21 (by decide +kernel) (by decide +kernel))
    (child 3 s15 (by decide +kernel) (by decide +kernel))
    (child 4 s14 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s85 : Sheet r p 1 ![0,0,1,6,6] (0) (0) (0) :=
  close
    (child 1 s35 (by decide +kernel) (by decide +kernel))
    (child 1 s35 (by decide +kernel) (by decide +kernel))
    (child 2 s22 (by decide +kernel) (by decide +kernel))
    (child 3 s16 (by decide +kernel) (by decide +kernel))
    (child 4 s15 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s86 : Sheet r p 1 ![0,0,1,7,5] (0) (0) (0) :=
  close
    (child 1 s36 (by decide +kernel) (by decide +kernel))
    (child 1 s36 (by decide +kernel) (by decide +kernel))
    (child 2 s23 (by decide +kernel) (by decide +kernel))
    (child 3 s17 (by decide +kernel) (by decide +kernel))
    (child 4 s16 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s87 : Sheet r p 1 ![0,0,2,2,9] (0) (0) (0) :=
  close
    (child 1 s37 (by decide +kernel) (by decide +kernel))
    (child 1 s37 (by decide +kernel) (by decide +kernel))
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 4 s18 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s88 : Sheet r p 1 ![0,0,2,3,8] (0) (0) (0) :=
  close
    (child 1 s38 (by decide +kernel) (by decide +kernel))
    (child 1 s38 (by decide +kernel) (by decide +kernel))
    (child 2 s24 (by decide +kernel) (by decide +kernel))
    (child 3 s20 (by decide +kernel) (by decide +kernel))
    (child 4 s19 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s89 : Sheet r p 1 ![0,0,2,4,7] (0) (0) (0) :=
  close
    (child 1 s39 (by decide +kernel) (by decide +kernel))
    (child 1 s39 (by decide +kernel) (by decide +kernel))
    (child 2 s25 (by decide +kernel) (by decide +kernel))
    (child 3 s21 (by decide +kernel) (by decide +kernel))
    (child 4 s20 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s90 : Sheet r p 1 ![0,0,2,5,6] (0) (0) (0) :=
  close
    (child 1 s40 (by decide +kernel) (by decide +kernel))
    (child 1 s40 (by decide +kernel) (by decide +kernel))
    (child 2 s26 (by decide +kernel) (by decide +kernel))
    (child 3 s22 (by decide +kernel) (by decide +kernel))
    (child 4 s21 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s91 : Sheet r p 1 ![0,0,2,6,5] (0) (0) (0) :=
  close
    (child 1 s41 (by decide +kernel) (by decide +kernel))
    (child 1 s41 (by decide +kernel) (by decide +kernel))
    (child 2 s27 (by decide +kernel) (by decide +kernel))
    (child 3 s23 (by decide +kernel) (by decide +kernel))
    (child 4 s22 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s92 : Sheet r p 1 ![0,0,3,3,7] (0) (0) (0) :=
  close
    (child 1 s42 (by decide +kernel) (by decide +kernel))
    (child 1 s42 (by decide +kernel) (by decide +kernel))
    (child 3 s25 (by decide +kernel) (by decide +kernel))
    (child 3 s25 (by decide +kernel) (by decide +kernel))
    (child 4 s24 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s93 : Sheet r p 1 ![0,0,3,4,6] (0) (0) (0) :=
  close
    (child 1 s43 (by decide +kernel) (by decide +kernel))
    (child 1 s43 (by decide +kernel) (by decide +kernel))
    (child 2 s28 (by decide +kernel) (by decide +kernel))
    (child 3 s26 (by decide +kernel) (by decide +kernel))
    (child 4 s25 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s94 : Sheet r p 1 ![0,0,3,5,5] (0) (0) (0) :=
  close
    (child 1 s44 (by decide +kernel) (by decide +kernel))
    (child 1 s44 (by decide +kernel) (by decide +kernel))
    (child 2 s29 (by decide +kernel) (by decide +kernel))
    (child 3 s27 (by decide +kernel) (by decide +kernel))
    (child 4 s26 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s95 : Sheet r p 1 ![0,0,4,4,5] (0) (0) (0) :=
  close
    (child 1 s45 (by decide +kernel) (by decide +kernel))
    (child 1 s45 (by decide +kernel) (by decide +kernel))
    (child 3 s29 (by decide +kernel) (by decide +kernel))
    (child 3 s29 (by decide +kernel) (by decide +kernel))
    (child 4 s28 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s96 : Sheet r p 1 ![0,1,1,1,10] (-4/1365) (0) (0) :=
  close
    (child 0 s53 (by decide +kernel) (by decide +kernel))
    (child 3 s31 (by decide +kernel) (by decide +kernel))
    (child 3 s31 (by decide +kernel) (by decide +kernel))
    (child 3 s31 (by decide +kernel) (by decide +kernel))
    (child 4 s30 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s97 : Sheet r p 1 ![0,1,1,2,9] (4/3003) (0) (0) :=
  close
    (child 0 s54 (by decide +kernel) (by decide +kernel))
    (child 2 s37 (by decide +kernel) (by decide +kernel))
    (child 2 s37 (by decide +kernel) (by decide +kernel))
    (child 3 s32 (by decide +kernel) (by decide +kernel))
    (child 4 s31 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s98 : Sheet r p 1 ![0,1,1,3,8] (9/5005) (0) (0) :=
  close
    (child 0 s55 (by decide +kernel) (by decide +kernel))
    (child 2 s38 (by decide +kernel) (by decide +kernel))
    (child 2 s38 (by decide +kernel) (by decide +kernel))
    (child 3 s33 (by decide +kernel) (by decide +kernel))
    (child 4 s32 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s99 : Sheet r p 1 ![0,1,1,4,7] (32/15015) (0) (0) :=
  close
    (child 0 s56 (by decide +kernel) (by decide +kernel))
    (child 2 s39 (by decide +kernel) (by decide +kernel))
    (child 2 s39 (by decide +kernel) (by decide +kernel))
    (child 3 s34 (by decide +kernel) (by decide +kernel))
    (child 4 s33 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s100 : Sheet r p 1 ![0,1,1,5,6] (1/429) (0) (0) :=
  close
    (child 0 s57 (by decide +kernel) (by decide +kernel))
    (child 2 s40 (by decide +kernel) (by decide +kernel))
    (child 2 s40 (by decide +kernel) (by decide +kernel))
    (child 3 s35 (by decide +kernel) (by decide +kernel))
    (child 4 s34 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s101 : Sheet r p 1 ![0,1,1,6,5] (-4/429) (-1/4324320) (0) :=
  close
    (child 0 s58 (by decide +kernel) (by decide +kernel))
    (child 2 s41 (by decide +kernel) (by decide +kernel))
    (child 2 s41 (by decide +kernel) (by decide +kernel))
    (child 3 s36 (by decide +kernel) (by decide +kernel))
    (child 4 s35 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s102 : Sheet r p 1 ![0,1,2,2,8] (-8/5005) (0) (0) :=
  close
    (child 0 s59 (by decide +kernel) (by decide +kernel))
    (child 1 s46 (by decide +kernel) (by decide +kernel))
    (child 3 s38 (by decide +kernel) (by decide +kernel))
    (child 3 s38 (by decide +kernel) (by decide +kernel))
    (child 4 s37 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s103 : Sheet r p 1 ![0,1,2,3,7] (-32/15015) (0) (0) :=
  close
    (child 0 s60 (by decide +kernel) (by decide +kernel))
    (child 1 s47 (by decide +kernel) (by decide +kernel))
    (child 2 s42 (by decide +kernel) (by decide +kernel))
    (child 3 s39 (by decide +kernel) (by decide +kernel))
    (child 4 s38 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s104 : Sheet r p 1 ![0,1,2,4,6] (-16/6435) (0) (0) :=
  close
    (child 0 s61 (by decide +kernel) (by decide +kernel))
    (child 1 s48 (by decide +kernel) (by decide +kernel))
    (child 2 s43 (by decide +kernel) (by decide +kernel))
    (child 3 s40 (by decide +kernel) (by decide +kernel))
    (child 4 s39 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s105 : Sheet r p 1 ![0,1,2,5,5] (4/1001) (1/7567560) (1/151200) :=
  close
    (child 0 s62 (by decide +kernel) (by decide +kernel))
    (child 1 s49 (by decide +kernel) (by decide +kernel))
    (child 2 s44 (by decide +kernel) (by decide +kernel))
    (child 3 s41 (by decide +kernel) (by decide +kernel))
    (child 4 s40 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s106 : Sheet r p 1 ![0,1,3,3,6] (-2/715) (0) (0) :=
  close
    (child 0 s63 (by decide +kernel) (by decide +kernel))
    (child 1 s50 (by decide +kernel) (by decide +kernel))
    (child 3 s43 (by decide +kernel) (by decide +kernel))
    (child 3 s43 (by decide +kernel) (by decide +kernel))
    (child 4 s42 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s107 : Sheet r p 1 ![0,1,3,4,5] (24/5005) (-1/31531500) (0) :=
  close
    (child 0 s64 (by decide +kernel) (by decide +kernel))
    (child 1 s51 (by decide +kernel) (by decide +kernel))
    (child 2 s45 (by decide +kernel) (by decide +kernel))
    (child 3 s44 (by decide +kernel) (by decide +kernel))
    (child 4 s43 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s108 : Sheet r p 1 ![0,2,2,2,7] (64/15015) (0) (0) :=
  close
    (child 0 s65 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 4 s46 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s109 : Sheet r p 1 ![0,2,2,3,6] (4/715) (0) (0) :=
  close
    (child 0 s66 (by decide +kernel) (by decide +kernel))
    (child 2 s50 (by decide +kernel) (by decide +kernel))
    (child 2 s50 (by decide +kernel) (by decide +kernel))
    (child 3 s48 (by decide +kernel) (by decide +kernel))
    (child 4 s47 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s110 : Sheet r p 1 ![0,2,2,4,5] (-64/15015) (-2/23648625) (0) :=
  close
    (child 0 s67 (by decide +kernel) (by decide +kernel))
    (child 2 s51 (by decide +kernel) (by decide +kernel))
    (child 2 s51 (by decide +kernel) (by decide +kernel))
    (child 3 s49 (by decide +kernel) (by decide +kernel))
    (child 4 s48 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s111 : Sheet r p 1 ![0,2,3,3,5] (-24/5005) (1/21021000) (1/756000) :=
  close
    (child 0 s68 (by decide +kernel) (by decide +kernel))
    (child 1 s52 (by decide +kernel) (by decide +kernel))
    (child 3 s51 (by decide +kernel) (by decide +kernel))
    (child 3 s51 (by decide +kernel) (by decide +kernel))
    (child 4 s50 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s112 : Sheet r p 1 ![1,1,1,1,9] (12/5005) (0) (0) :=
  close
    (child 3 s54 (by decide +kernel) (by decide +kernel))
    (child 3 s54 (by decide +kernel) (by decide +kernel))
    (child 3 s54 (by decide +kernel) (by decide +kernel))
    (child 3 s54 (by decide +kernel) (by decide +kernel))
    (child 4 s53 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s113 : Sheet r p 1 ![1,1,1,2,8] (-5/3003) (0) (0) :=
  close
    (child 2 s59 (by decide +kernel) (by decide +kernel))
    (child 2 s59 (by decide +kernel) (by decide +kernel))
    (child 2 s59 (by decide +kernel) (by decide +kernel))
    (child 3 s55 (by decide +kernel) (by decide +kernel))
    (child 4 s54 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s114 : Sheet r p 1 ![1,1,1,3,7] (-37/15015) (0) (0) :=
  close
    (child 2 s60 (by decide +kernel) (by decide +kernel))
    (child 2 s60 (by decide +kernel) (by decide +kernel))
    (child 2 s60 (by decide +kernel) (by decide +kernel))
    (child 3 s56 (by decide +kernel) (by decide +kernel))
    (child 4 s55 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s115 : Sheet r p 1 ![1,1,1,4,6] (-3/1001) (0) (0) :=
  close
    (child 2 s61 (by decide +kernel) (by decide +kernel))
    (child 2 s61 (by decide +kernel) (by decide +kernel))
    (child 2 s61 (by decide +kernel) (by decide +kernel))
    (child 3 s57 (by decide +kernel) (by decide +kernel))
    (child 4 s56 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s116 : Sheet r p 1 ![1,1,1,5,5] (5/1001) (1/6054048) (1/50400) :=
  close
    (child 2 s62 (by decide +kernel) (by decide +kernel))
    (child 2 s62 (by decide +kernel) (by decide +kernel))
    (child 2 s62 (by decide +kernel) (by decide +kernel))
    (child 3 s58 (by decide +kernel) (by decide +kernel))
    (child 4 s57 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s117 : Sheet r p 1 ![1,1,2,2,7] (8/3003) (0) (0) :=
  close
    (child 1 s65 (by decide +kernel) (by decide +kernel))
    (child 1 s65 (by decide +kernel) (by decide +kernel))
    (child 3 s60 (by decide +kernel) (by decide +kernel))
    (child 3 s60 (by decide +kernel) (by decide +kernel))
    (child 4 s59 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s118 : Sheet r p 1 ![1,1,2,3,6] (34/9009) (0) (0) :=
  close
    (child 1 s66 (by decide +kernel) (by decide +kernel))
    (child 1 s66 (by decide +kernel) (by decide +kernel))
    (child 2 s63 (by decide +kernel) (by decide +kernel))
    (child 3 s61 (by decide +kernel) (by decide +kernel))
    (child 4 s60 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s119 : Sheet r p 1 ![1,1,2,4,5] (-20/9009) (-1/14553000) (1/151200) :=
  close
    (child 1 s67 (by decide +kernel) (by decide +kernel))
    (child 1 s67 (by decide +kernel) (by decide +kernel))
    (child 2 s64 (by decide +kernel) (by decide +kernel))
    (child 3 s62 (by decide +kernel) (by decide +kernel))
    (child 4 s61 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s120 : Sheet r p 1 ![1,1,3,3,5] (-2/715) (1/31531500) (1/378000) :=
  close
    (child 1 s68 (by decide +kernel) (by decide +kernel))
    (child 1 s68 (by decide +kernel) (by decide +kernel))
    (child 3 s64 (by decide +kernel) (by decide +kernel))
    (child 3 s64 (by decide +kernel) (by decide +kernel))
    (child 4 s63 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s121 : Sheet r p 1 ![1,2,2,2,6] (-4/455) (0) (0) :=
  close
    (child 0 s69 (by decide +kernel) (by decide +kernel))
    (child 3 s66 (by decide +kernel) (by decide +kernel))
    (child 3 s66 (by decide +kernel) (by decide +kernel))
    (child 3 s66 (by decide +kernel) (by decide +kernel))
    (child 4 s65 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s122 : Sheet r p 1 ![1,2,2,3,5] (4/3003) (1/94594500) (1/378000) :=
  close
    (child 0 s70 (by decide +kernel) (by decide +kernel))
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 3 s67 (by decide +kernel) (by decide +kernel))
    (child 4 s66 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s123 : Sheet r p 1 ![2,2,2,2,5] (128/15015) (0) (0) :=
  close
    (child 3 s70 (by decide +kernel) (by decide +kernel))
    (child 3 s70 (by decide +kernel) (by decide +kernel))
    (child 3 s70 (by decide +kernel) (by decide +kernel))
    (child 3 s70 (by decide +kernel) (by decide +kernel))
    (child 4 s69 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s124 : Sheet r p 2 ![0,0,0,0,12] (0) (0) (0) :=
  close
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 4 s71 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s125 : Sheet r p 2 ![0,0,0,1,11] (0) (0) (0) :=
  close
    (child 2 s80 (by decide +kernel) (by decide +kernel))
    (child 2 s80 (by decide +kernel) (by decide +kernel))
    (child 2 s80 (by decide +kernel) (by decide +kernel))
    (child 3 s73 (by decide +kernel) (by decide +kernel))
    (child 4 s72 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s126 : Sheet r p 2 ![0,0,0,2,10] (0) (0) (0) :=
  close
    (child 2 s81 (by decide +kernel) (by decide +kernel))
    (child 2 s81 (by decide +kernel) (by decide +kernel))
    (child 2 s81 (by decide +kernel) (by decide +kernel))
    (child 3 s74 (by decide +kernel) (by decide +kernel))
    (child 4 s73 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s127 : Sheet r p 2 ![0,0,0,3,9] (0) (0) (0) :=
  close
    (child 2 s82 (by decide +kernel) (by decide +kernel))
    (child 2 s82 (by decide +kernel) (by decide +kernel))
    (child 2 s82 (by decide +kernel) (by decide +kernel))
    (child 3 s75 (by decide +kernel) (by decide +kernel))
    (child 4 s74 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s128 : Sheet r p 2 ![0,0,0,4,8] (0) (0) (0) :=
  close
    (child 2 s83 (by decide +kernel) (by decide +kernel))
    (child 2 s83 (by decide +kernel) (by decide +kernel))
    (child 2 s83 (by decide +kernel) (by decide +kernel))
    (child 3 s76 (by decide +kernel) (by decide +kernel))
    (child 4 s75 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s129 : Sheet r p 2 ![0,0,0,5,7] (0) (0) (0) :=
  close
    (child 2 s84 (by decide +kernel) (by decide +kernel))
    (child 2 s84 (by decide +kernel) (by decide +kernel))
    (child 2 s84 (by decide +kernel) (by decide +kernel))
    (child 3 s77 (by decide +kernel) (by decide +kernel))
    (child 4 s76 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s130 : Sheet r p 2 ![0,0,0,6,6] (0) (0) (0) :=
  close
    (child 2 s85 (by decide +kernel) (by decide +kernel))
    (child 2 s85 (by decide +kernel) (by decide +kernel))
    (child 2 s85 (by decide +kernel) (by decide +kernel))
    (child 3 s78 (by decide +kernel) (by decide +kernel))
    (child 4 s77 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s131 : Sheet r p 2 ![0,0,0,7,5] (0) (0) (0) :=
  close
    (child 2 s86 (by decide +kernel) (by decide +kernel))
    (child 2 s86 (by decide +kernel) (by decide +kernel))
    (child 2 s86 (by decide +kernel) (by decide +kernel))
    (child 3 s79 (by decide +kernel) (by decide +kernel))
    (child 4 s78 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s132 : Sheet r p 2 ![0,0,1,1,10] (-8/6825) (0) (0) :=
  close
    (child 1 s96 (by decide +kernel) (by decide +kernel))
    (child 1 s96 (by decide +kernel) (by decide +kernel))
    (child 3 s81 (by decide +kernel) (by decide +kernel))
    (child 3 s81 (by decide +kernel) (by decide +kernel))
    (child 4 s80 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s133 : Sheet r p 2 ![0,0,1,2,9] (8/15015) (0) (0) :=
  close
    (child 1 s97 (by decide +kernel) (by decide +kernel))
    (child 1 s97 (by decide +kernel) (by decide +kernel))
    (child 2 s87 (by decide +kernel) (by decide +kernel))
    (child 3 s82 (by decide +kernel) (by decide +kernel))
    (child 4 s81 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s134 : Sheet r p 2 ![0,0,1,3,8] (18/25025) (0) (0) :=
  close
    (child 1 s98 (by decide +kernel) (by decide +kernel))
    (child 1 s98 (by decide +kernel) (by decide +kernel))
    (child 2 s88 (by decide +kernel) (by decide +kernel))
    (child 3 s83 (by decide +kernel) (by decide +kernel))
    (child 4 s82 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s135 : Sheet r p 2 ![0,0,1,4,7] (64/75075) (0) (0) :=
  close
    (child 1 s99 (by decide +kernel) (by decide +kernel))
    (child 1 s99 (by decide +kernel) (by decide +kernel))
    (child 2 s89 (by decide +kernel) (by decide +kernel))
    (child 3 s84 (by decide +kernel) (by decide +kernel))
    (child 4 s83 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s136 : Sheet r p 2 ![0,0,1,5,6] (2/2145) (0) (0) :=
  close
    (child 1 s100 (by decide +kernel) (by decide +kernel))
    (child 1 s100 (by decide +kernel) (by decide +kernel))
    (child 2 s90 (by decide +kernel) (by decide +kernel))
    (child 3 s85 (by decide +kernel) (by decide +kernel))
    (child 4 s84 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s137 : Sheet r p 2 ![0,0,1,6,5] (-8/2145) (-1/10810800) (0) :=
  close
    (child 1 s101 (by decide +kernel) (by decide +kernel))
    (child 1 s101 (by decide +kernel) (by decide +kernel))
    (child 2 s91 (by decide +kernel) (by decide +kernel))
    (child 3 s86 (by decide +kernel) (by decide +kernel))
    (child 4 s85 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s138 : Sheet r p 2 ![0,0,2,2,8] (-16/25025) (0) (0) :=
  close
    (child 1 s102 (by decide +kernel) (by decide +kernel))
    (child 1 s102 (by decide +kernel) (by decide +kernel))
    (child 3 s88 (by decide +kernel) (by decide +kernel))
    (child 3 s88 (by decide +kernel) (by decide +kernel))
    (child 4 s87 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s139 : Sheet r p 2 ![0,0,2,3,7] (-64/75075) (0) (0) :=
  close
    (child 1 s103 (by decide +kernel) (by decide +kernel))
    (child 1 s103 (by decide +kernel) (by decide +kernel))
    (child 2 s92 (by decide +kernel) (by decide +kernel))
    (child 3 s89 (by decide +kernel) (by decide +kernel))
    (child 4 s88 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s140 : Sheet r p 2 ![0,0,2,4,6] (-32/32175) (0) (0) :=
  close
    (child 1 s104 (by decide +kernel) (by decide +kernel))
    (child 1 s104 (by decide +kernel) (by decide +kernel))
    (child 2 s93 (by decide +kernel) (by decide +kernel))
    (child 3 s90 (by decide +kernel) (by decide +kernel))
    (child 4 s89 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s141 : Sheet r p 2 ![0,0,2,5,5] (8/5005) (1/18918900) (1/378000) :=
  close
    (child 1 s105 (by decide +kernel) (by decide +kernel))
    (child 1 s105 (by decide +kernel) (by decide +kernel))
    (child 2 s94 (by decide +kernel) (by decide +kernel))
    (child 3 s91 (by decide +kernel) (by decide +kernel))
    (child 4 s90 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s142 : Sheet r p 2 ![0,0,3,3,6] (-4/3575) (0) (0) :=
  close
    (child 1 s106 (by decide +kernel) (by decide +kernel))
    (child 1 s106 (by decide +kernel) (by decide +kernel))
    (child 3 s93 (by decide +kernel) (by decide +kernel))
    (child 3 s93 (by decide +kernel) (by decide +kernel))
    (child 4 s92 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s143 : Sheet r p 2 ![0,0,3,4,5] (48/25025) (-1/78828750) (0) :=
  close
    (child 1 s107 (by decide +kernel) (by decide +kernel))
    (child 1 s107 (by decide +kernel) (by decide +kernel))
    (child 2 s95 (by decide +kernel) (by decide +kernel))
    (child 3 s94 (by decide +kernel) (by decide +kernel))
    (child 4 s93 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s144 : Sheet r p 2 ![0,1,1,1,9] (4/5775) (0) (0) :=
  close
    (child 0 s112 (by decide +kernel) (by decide +kernel))
    (child 3 s97 (by decide +kernel) (by decide +kernel))
    (child 3 s97 (by decide +kernel) (by decide +kernel))
    (child 3 s97 (by decide +kernel) (by decide +kernel))
    (child 4 s96 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s145 : Sheet r p 2 ![0,1,1,2,8] (-2/5775) (0) (0) :=
  close
    (child 0 s113 (by decide +kernel) (by decide +kernel))
    (child 2 s102 (by decide +kernel) (by decide +kernel))
    (child 2 s102 (by decide +kernel) (by decide +kernel))
    (child 3 s98 (by decide +kernel) (by decide +kernel))
    (child 4 s97 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s146 : Sheet r p 2 ![0,1,1,3,7] (-2/3575) (0) (0) :=
  close
    (child 0 s114 (by decide +kernel) (by decide +kernel))
    (child 2 s103 (by decide +kernel) (by decide +kernel))
    (child 2 s103 (by decide +kernel) (by decide +kernel))
    (child 3 s99 (by decide +kernel) (by decide +kernel))
    (child 4 s98 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s147 : Sheet r p 2 ![0,1,1,4,6] (-158/225225) (0) (0) :=
  close
    (child 0 s115 (by decide +kernel) (by decide +kernel))
    (child 2 s104 (by decide +kernel) (by decide +kernel))
    (child 2 s104 (by decide +kernel) (by decide +kernel))
    (child 3 s100 (by decide +kernel) (by decide +kernel))
    (child 4 s99 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s148 : Sheet r p 2 ![0,1,1,5,5] (6/5005) (1/25225200) (1/151200) :=
  close
    (child 0 s116 (by decide +kernel) (by decide +kernel))
    (child 2 s105 (by decide +kernel) (by decide +kernel))
    (child 2 s105 (by decide +kernel) (by decide +kernel))
    (child 3 s101 (by decide +kernel) (by decide +kernel))
    (child 4 s100 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s149 : Sheet r p 2 ![0,1,2,2,7] (16/75075) (0) (0) :=
  close
    (child 0 s117 (by decide +kernel) (by decide +kernel))
    (child 1 s108 (by decide +kernel) (by decide +kernel))
    (child 3 s103 (by decide +kernel) (by decide +kernel))
    (child 3 s103 (by decide +kernel) (by decide +kernel))
    (child 4 s102 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s150 : Sheet r p 2 ![0,1,2,3,6] (8/20475) (0) (0) :=
  close
    (child 0 s118 (by decide +kernel) (by decide +kernel))
    (child 1 s109 (by decide +kernel) (by decide +kernel))
    (child 2 s106 (by decide +kernel) (by decide +kernel))
    (child 3 s104 (by decide +kernel) (by decide +kernel))
    (child 4 s103 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s151 : Sheet r p 2 ![0,1,2,4,5] (-8/225225) (-1/94594500) (1/378000) :=
  close
    (child 0 s119 (by decide +kernel) (by decide +kernel))
    (child 1 s110 (by decide +kernel) (by decide +kernel))
    (child 2 s107 (by decide +kernel) (by decide +kernel))
    (child 3 s105 (by decide +kernel) (by decide +kernel))
    (child 4 s104 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s152 : Sheet r p 2 ![0,1,3,3,5] (-4/25025) (1/315315000) (1/1260000) :=
  close
    (child 0 s120 (by decide +kernel) (by decide +kernel))
    (child 1 s111 (by decide +kernel) (by decide +kernel))
    (child 3 s107 (by decide +kernel) (by decide +kernel))
    (child 3 s107 (by decide +kernel) (by decide +kernel))
    (child 4 s106 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s153 : Sheet r p 2 ![0,2,2,2,6] (184/75075) (0) (0) :=
  close
    (child 0 s121 (by decide +kernel) (by decide +kernel))
    (child 3 s109 (by decide +kernel) (by decide +kernel))
    (child 3 s109 (by decide +kernel) (by decide +kernel))
    (child 3 s109 (by decide +kernel) (by decide +kernel))
    (child 4 s108 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s154 : Sheet r p 2 ![0,2,2,3,5] (-8/5775) (1/236486250) (1/945000) :=
  close
    (child 0 s122 (by decide +kernel) (by decide +kernel))
    (child 2 s111 (by decide +kernel) (by decide +kernel))
    (child 2 s111 (by decide +kernel) (by decide +kernel))
    (child 3 s110 (by decide +kernel) (by decide +kernel))
    (child 4 s109 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s155 : Sheet r p 2 ![1,1,1,1,8] (-64/75075) (0) (0) :=
  close
    (child 3 s113 (by decide +kernel) (by decide +kernel))
    (child 3 s113 (by decide +kernel) (by decide +kernel))
    (child 3 s113 (by decide +kernel) (by decide +kernel))
    (child 3 s113 (by decide +kernel) (by decide +kernel))
    (child 4 s112 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s156 : Sheet r p 2 ![1,1,1,2,7] (58/75075) (0) (0) :=
  close
    (child 2 s117 (by decide +kernel) (by decide +kernel))
    (child 2 s117 (by decide +kernel) (by decide +kernel))
    (child 2 s117 (by decide +kernel) (by decide +kernel))
    (child 3 s114 (by decide +kernel) (by decide +kernel))
    (child 4 s113 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s157 : Sheet r p 2 ![1,1,1,3,6] (8/6825) (0) (0) :=
  close
    (child 2 s118 (by decide +kernel) (by decide +kernel))
    (child 2 s118 (by decide +kernel) (by decide +kernel))
    (child 2 s118 (by decide +kernel) (by decide +kernel))
    (child 3 s115 (by decide +kernel) (by decide +kernel))
    (child 4 s114 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s158 : Sheet r p 2 ![1,1,1,4,5] (-2/2145) (-31/3783780000) (1/126000) :=
  close
    (child 2 s119 (by decide +kernel) (by decide +kernel))
    (child 2 s119 (by decide +kernel) (by decide +kernel))
    (child 2 s119 (by decide +kernel) (by decide +kernel))
    (child 3 s116 (by decide +kernel) (by decide +kernel))
    (child 4 s115 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s159 : Sheet r p 2 ![1,1,2,2,6] (-332/225225) (0) (0) :=
  close
    (child 1 s121 (by decide +kernel) (by decide +kernel))
    (child 1 s121 (by decide +kernel) (by decide +kernel))
    (child 3 s118 (by decide +kernel) (by decide +kernel))
    (child 3 s118 (by decide +kernel) (by decide +kernel))
    (child 4 s117 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s160 : Sheet r p 2 ![1,1,2,3,5] (64/225225) (-1/315315000) (11/3780000) :=
  close
    (child 1 s122 (by decide +kernel) (by decide +kernel))
    (child 1 s122 (by decide +kernel) (by decide +kernel))
    (child 2 s120 (by decide +kernel) (by decide +kernel))
    (child 3 s119 (by decide +kernel) (by decide +kernel))
    (child 4 s118 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s161 : Sheet r p 2 ![1,2,2,2,5] (8/10725) (1/157657500) (1/630000) :=
  close
    (child 0 s123 (by decide +kernel) (by decide +kernel))
    (child 3 s122 (by decide +kernel) (by decide +kernel))
    (child 3 s122 (by decide +kernel) (by decide +kernel))
    (child 3 s122 (by decide +kernel) (by decide +kernel))
    (child 4 s121 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s162 : Sheet r p 3 ![0,0,0,0,11] (0) (0) (0) :=
  close
    (child 3 s125 (by decide +kernel) (by decide +kernel))
    (child 3 s125 (by decide +kernel) (by decide +kernel))
    (child 3 s125 (by decide +kernel) (by decide +kernel))
    (child 3 s125 (by decide +kernel) (by decide +kernel))
    (child 4 s124 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s163 : Sheet r p 3 ![0,0,0,1,10] (-8/11375) (0) (0) :=
  close
    (child 2 s132 (by decide +kernel) (by decide +kernel))
    (child 2 s132 (by decide +kernel) (by decide +kernel))
    (child 2 s132 (by decide +kernel) (by decide +kernel))
    (child 3 s126 (by decide +kernel) (by decide +kernel))
    (child 4 s125 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s164 : Sheet r p 3 ![0,0,0,2,9] (8/25025) (0) (0) :=
  close
    (child 2 s133 (by decide +kernel) (by decide +kernel))
    (child 2 s133 (by decide +kernel) (by decide +kernel))
    (child 2 s133 (by decide +kernel) (by decide +kernel))
    (child 3 s127 (by decide +kernel) (by decide +kernel))
    (child 4 s126 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s165 : Sheet r p 3 ![0,0,0,3,8] (54/125125) (0) (0) :=
  close
    (child 2 s134 (by decide +kernel) (by decide +kernel))
    (child 2 s134 (by decide +kernel) (by decide +kernel))
    (child 2 s134 (by decide +kernel) (by decide +kernel))
    (child 3 s128 (by decide +kernel) (by decide +kernel))
    (child 4 s127 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s166 : Sheet r p 3 ![0,0,0,4,7] (64/125125) (0) (0) :=
  close
    (child 2 s135 (by decide +kernel) (by decide +kernel))
    (child 2 s135 (by decide +kernel) (by decide +kernel))
    (child 2 s135 (by decide +kernel) (by decide +kernel))
    (child 3 s129 (by decide +kernel) (by decide +kernel))
    (child 4 s128 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s167 : Sheet r p 3 ![0,0,0,5,6] (2/3575) (0) (0) :=
  close
    (child 2 s136 (by decide +kernel) (by decide +kernel))
    (child 2 s136 (by decide +kernel) (by decide +kernel))
    (child 2 s136 (by decide +kernel) (by decide +kernel))
    (child 3 s130 (by decide +kernel) (by decide +kernel))
    (child 4 s129 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s168 : Sheet r p 3 ![0,0,0,6,5] (-8/3575) (-1/18018000) (0) :=
  close
    (child 2 s137 (by decide +kernel) (by decide +kernel))
    (child 2 s137 (by decide +kernel) (by decide +kernel))
    (child 2 s137 (by decide +kernel) (by decide +kernel))
    (child 3 s131 (by decide +kernel) (by decide +kernel))
    (child 4 s130 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s169 : Sheet r p 3 ![0,0,1,1,9] (32/125125) (0) (0) :=
  close
    (child 1 s144 (by decide +kernel) (by decide +kernel))
    (child 1 s144 (by decide +kernel) (by decide +kernel))
    (child 3 s133 (by decide +kernel) (by decide +kernel))
    (child 3 s133 (by decide +kernel) (by decide +kernel))
    (child 4 s132 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s170 : Sheet r p 3 ![0,0,1,2,8] (-2/125125) (0) (0) :=
  close
    (child 1 s145 (by decide +kernel) (by decide +kernel))
    (child 1 s145 (by decide +kernel) (by decide +kernel))
    (child 2 s138 (by decide +kernel) (by decide +kernel))
    (child 3 s134 (by decide +kernel) (by decide +kernel))
    (child 4 s133 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s171 : Sheet r p 3 ![0,0,1,3,7] (-2/25025) (0) (0) :=
  close
    (child 1 s146 (by decide +kernel) (by decide +kernel))
    (child 1 s146 (by decide +kernel) (by decide +kernel))
    (child 2 s139 (by decide +kernel) (by decide +kernel))
    (child 3 s135 (by decide +kernel) (by decide +kernel))
    (child 4 s134 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s172 : Sheet r p 3 ![0,0,1,4,6] (-46/375375) (0) (0) :=
  close
    (child 1 s147 (by decide +kernel) (by decide +kernel))
    (child 1 s147 (by decide +kernel) (by decide +kernel))
    (child 2 s140 (by decide +kernel) (by decide +kernel))
    (child 3 s136 (by decide +kernel) (by decide +kernel))
    (child 4 s135 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s173 : Sheet r p 3 ![0,0,1,5,5] (6/25025) (1/126126000) (1/315000) :=
  close
    (child 1 s148 (by decide +kernel) (by decide +kernel))
    (child 1 s148 (by decide +kernel) (by decide +kernel))
    (child 2 s141 (by decide +kernel) (by decide +kernel))
    (child 3 s137 (by decide +kernel) (by decide +kernel))
    (child 4 s136 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s174 : Sheet r p 3 ![0,0,2,2,7] (-48/125125) (0) (0) :=
  close
    (child 1 s149 (by decide +kernel) (by decide +kernel))
    (child 1 s149 (by decide +kernel) (by decide +kernel))
    (child 3 s139 (by decide +kernel) (by decide +kernel))
    (child 3 s139 (by decide +kernel) (by decide +kernel))
    (child 4 s138 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s175 : Sheet r p 3 ![0,0,2,3,6] (-164/375375) (0) (0) :=
  close
    (child 1 s150 (by decide +kernel) (by decide +kernel))
    (child 1 s150 (by decide +kernel) (by decide +kernel))
    (child 2 s142 (by decide +kernel) (by decide +kernel))
    (child 3 s140 (by decide +kernel) (by decide +kernel))
    (child 4 s139 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s176 : Sheet r p 3 ![0,0,2,4,5] (184/375375) (1/262762500) (1/630000) :=
  close
    (child 1 s151 (by decide +kernel) (by decide +kernel))
    (child 1 s151 (by decide +kernel) (by decide +kernel))
    (child 2 s143 (by decide +kernel) (by decide +kernel))
    (child 3 s141 (by decide +kernel) (by decide +kernel))
    (child 4 s140 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s177 : Sheet r p 3 ![0,0,3,3,5] (12/25025) (-1/262762500) (1/3150000) :=
  close
    (child 1 s152 (by decide +kernel) (by decide +kernel))
    (child 1 s152 (by decide +kernel) (by decide +kernel))
    (child 3 s143 (by decide +kernel) (by decide +kernel))
    (child 3 s143 (by decide +kernel) (by decide +kernel))
    (child 4 s142 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s178 : Sheet r p 3 ![0,1,1,1,8] (-6/25025) (0) (0) :=
  close
    (child 0 s155 (by decide +kernel) (by decide +kernel))
    (child 3 s145 (by decide +kernel) (by decide +kernel))
    (child 3 s145 (by decide +kernel) (by decide +kernel))
    (child 3 s145 (by decide +kernel) (by decide +kernel))
    (child 4 s144 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s179 : Sheet r p 3 ![0,1,1,2,7] (2/34125) (0) (0) :=
  close
    (child 0 s156 (by decide +kernel) (by decide +kernel))
    (child 2 s149 (by decide +kernel) (by decide +kernel))
    (child 2 s149 (by decide +kernel) (by decide +kernel))
    (child 3 s146 (by decide +kernel) (by decide +kernel))
    (child 4 s145 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s180 : Sheet r p 3 ![0,1,1,3,6] (4/28875) (0) (0) :=
  close
    (child 0 s157 (by decide +kernel) (by decide +kernel))
    (child 2 s150 (by decide +kernel) (by decide +kernel))
    (child 2 s150 (by decide +kernel) (by decide +kernel))
    (child 3 s147 (by decide +kernel) (by decide +kernel))
    (child 4 s146 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s181 : Sheet r p 3 ![0,1,1,4,5] (-38/375375) (1/485100000) (1/252000) :=
  close
    (child 0 s158 (by decide +kernel) (by decide +kernel))
    (child 2 s151 (by decide +kernel) (by decide +kernel))
    (child 2 s151 (by decide +kernel) (by decide +kernel))
    (child 3 s148 (by decide +kernel) (by decide +kernel))
    (child 4 s147 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s182 : Sheet r p 3 ![0,1,2,2,6] (148/375375) (0) (0) :=
  close
    (child 0 s159 (by decide +kernel) (by decide +kernel))
    (child 1 s153 (by decide +kernel) (by decide +kernel))
    (child 3 s150 (by decide +kernel) (by decide +kernel))
    (child 3 s150 (by decide +kernel) (by decide +kernel))
    (child 4 s149 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s183 : Sheet r p 3 ![0,1,2,3,5] (-68/375375) (-1/788287500) (1/675000) :=
  close
    (child 0 s160 (by decide +kernel) (by decide +kernel))
    (child 1 s154 (by decide +kernel) (by decide +kernel))
    (child 2 s152 (by decide +kernel) (by decide +kernel))
    (child 3 s151 (by decide +kernel) (by decide +kernel))
    (child 4 s150 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s184 : Sheet r p 3 ![0,2,2,2,5] (-24/125125) (1/262762500) (1/1050000) :=
  close
    (child 0 s161 (by decide +kernel) (by decide +kernel))
    (child 3 s154 (by decide +kernel) (by decide +kernel))
    (child 3 s154 (by decide +kernel) (by decide +kernel))
    (child 3 s154 (by decide +kernel) (by decide +kernel))
    (child 4 s153 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s185 : Sheet r p 3 ![1,1,1,1,7] (8/17875) (0) (0) :=
  close
    (child 3 s156 (by decide +kernel) (by decide +kernel))
    (child 3 s156 (by decide +kernel) (by decide +kernel))
    (child 3 s156 (by decide +kernel) (by decide +kernel))
    (child 3 s156 (by decide +kernel) (by decide +kernel))
    (child 4 s155 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s186 : Sheet r p 3 ![1,1,1,2,6] (-62/125125) (0) (0) :=
  close
    (child 2 s159 (by decide +kernel) (by decide +kernel))
    (child 2 s159 (by decide +kernel) (by decide +kernel))
    (child 2 s159 (by decide +kernel) (by decide +kernel))
    (child 3 s157 (by decide +kernel) (by decide +kernel))
    (child 4 s156 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s187 : Sheet r p 3 ![1,1,1,3,5] (82/375375) (-67/18918900000) (1/300000) :=
  close
    (child 2 s160 (by decide +kernel) (by decide +kernel))
    (child 2 s160 (by decide +kernel) (by decide +kernel))
    (child 2 s160 (by decide +kernel) (by decide +kernel))
    (child 3 s158 (by decide +kernel) (by decide +kernel))
    (child 4 s157 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s188 : Sheet r p 3 ![1,1,2,2,5] (4/34125) (1/788287500) (17/9450000) :=
  close
    (child 1 s161 (by decide +kernel) (by decide +kernel))
    (child 1 s161 (by decide +kernel) (by decide +kernel))
    (child 3 s160 (by decide +kernel) (by decide +kernel))
    (child 3 s160 (by decide +kernel) (by decide +kernel))
    (child 4 s159 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s189 : Sheet r p 4 ![0,0,0,0,10] (-32/56875) (0) (0) :=
  close
    (child 3 s163 (by decide +kernel) (by decide +kernel))
    (child 3 s163 (by decide +kernel) (by decide +kernel))
    (child 3 s163 (by decide +kernel) (by decide +kernel))
    (child 3 s163 (by decide +kernel) (by decide +kernel))
    (child 4 s162 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s190 : Sheet r p 4 ![0,0,0,1,9] (48/625625) (0) (0) :=
  close
    (child 2 s169 (by decide +kernel) (by decide +kernel))
    (child 2 s169 (by decide +kernel) (by decide +kernel))
    (child 2 s169 (by decide +kernel) (by decide +kernel))
    (child 3 s164 (by decide +kernel) (by decide +kernel))
    (child 4 s163 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s191 : Sheet r p 4 ![0,0,0,2,8] (8/56875) (0) (0) :=
  close
    (child 2 s170 (by decide +kernel) (by decide +kernel))
    (child 2 s170 (by decide +kernel) (by decide +kernel))
    (child 2 s170 (by decide +kernel) (by decide +kernel))
    (child 3 s165 (by decide +kernel) (by decide +kernel))
    (child 4 s164 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s192 : Sheet r p 4 ![0,0,0,3,7] (8/56875) (0) (0) :=
  close
    (child 2 s171 (by decide +kernel) (by decide +kernel))
    (child 2 s171 (by decide +kernel) (by decide +kernel))
    (child 2 s171 (by decide +kernel) (by decide +kernel))
    (child 3 s166 (by decide +kernel) (by decide +kernel))
    (child 4 s165 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s193 : Sheet r p 4 ![0,0,0,4,6] (8/56875) (0) (0) :=
  close
    (child 2 s172 (by decide +kernel) (by decide +kernel))
    (child 2 s172 (by decide +kernel) (by decide +kernel))
    (child 2 s172 (by decide +kernel) (by decide +kernel))
    (child 3 s167 (by decide +kernel) (by decide +kernel))
    (child 4 s166 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s194 : Sheet r p 4 ![0,0,0,5,5] (-24/125125) (-1/157657500) (1/525000) :=
  close
    (child 2 s173 (by decide +kernel) (by decide +kernel))
    (child 2 s173 (by decide +kernel) (by decide +kernel))
    (child 2 s173 (by decide +kernel) (by decide +kernel))
    (child 3 s168 (by decide +kernel) (by decide +kernel))
    (child 4 s167 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s195 : Sheet r p 4 ![0,0,1,1,8] (-32/625625) (0) (0) :=
  close
    (child 1 s178 (by decide +kernel) (by decide +kernel))
    (child 1 s178 (by decide +kernel) (by decide +kernel))
    (child 3 s170 (by decide +kernel) (by decide +kernel))
    (child 3 s170 (by decide +kernel) (by decide +kernel))
    (child 4 s169 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s196 : Sheet r p 4 ![0,0,1,2,7] (-136/1876875) (0) (0) :=
  close
    (child 1 s179 (by decide +kernel) (by decide +kernel))
    (child 1 s179 (by decide +kernel) (by decide +kernel))
    (child 2 s174 (by decide +kernel) (by decide +kernel))
    (child 3 s171 (by decide +kernel) (by decide +kernel))
    (child 4 s170 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s197 : Sheet r p 4 ![0,0,1,3,6] (-136/1876875) (0) (0) :=
  close
    (child 1 s180 (by decide +kernel) (by decide +kernel))
    (child 1 s180 (by decide +kernel) (by decide +kernel))
    (child 2 s175 (by decide +kernel) (by decide +kernel))
    (child 3 s172 (by decide +kernel) (by decide +kernel))
    (child 4 s171 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s198 : Sheet r p 4 ![0,0,1,4,5] (152/1876875) (1/315315000) (1/393750) :=
  close
    (child 1 s181 (by decide +kernel) (by decide +kernel))
    (child 1 s181 (by decide +kernel) (by decide +kernel))
    (child 2 s176 (by decide +kernel) (by decide +kernel))
    (child 3 s173 (by decide +kernel) (by decide +kernel))
    (child 4 s172 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s199 : Sheet r p 4 ![0,0,2,2,6] (-16/170625) (0) (0) :=
  close
    (child 1 s182 (by decide +kernel) (by decide +kernel))
    (child 1 s182 (by decide +kernel) (by decide +kernel))
    (child 3 s175 (by decide +kernel) (by decide +kernel))
    (child 3 s175 (by decide +kernel) (by decide +kernel))
    (child 4 s174 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s200 : Sheet r p 4 ![0,0,2,3,5] (64/1876875) (-1/1970718750) (23/23625000) :=
  close
    (child 1 s183 (by decide +kernel) (by decide +kernel))
    (child 1 s183 (by decide +kernel) (by decide +kernel))
    (child 2 s177 (by decide +kernel) (by decide +kernel))
    (child 3 s176 (by decide +kernel) (by decide +kernel))
    (child 4 s175 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s201 : Sheet r p 4 ![0,1,1,1,7] (48/625625) (0) (0) :=
  close
    (child 0 s185 (by decide +kernel) (by decide +kernel))
    (child 3 s179 (by decide +kernel) (by decide +kernel))
    (child 3 s179 (by decide +kernel) (by decide +kernel))
    (child 3 s179 (by decide +kernel) (by decide +kernel))
    (child 4 s178 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s202 : Sheet r p 4 ![0,1,1,2,6] (184/1876875) (0) (0) :=
  close
    (child 0 s186 (by decide +kernel) (by decide +kernel))
    (child 2 s182 (by decide +kernel) (by decide +kernel))
    (child 2 s182 (by decide +kernel) (by decide +kernel))
    (child 3 s180 (by decide +kernel) (by decide +kernel))
    (child 4 s179 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s203 : Sheet r p 4 ![0,1,1,3,5] (-8/375375) (-19/23648625000) (97/47250000) :=
  close
    (child 0 s187 (by decide +kernel) (by decide +kernel))
    (child 2 s183 (by decide +kernel) (by decide +kernel))
    (child 2 s183 (by decide +kernel) (by decide +kernel))
    (child 3 s181 (by decide +kernel) (by decide +kernel))
    (child 4 s180 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s204 : Sheet r p 4 ![0,1,2,2,5] (-16/1876875) (1/1970718750) (1/875000) :=
  close
    (child 0 s188 (by decide +kernel) (by decide +kernel))
    (child 1 s184 (by decide +kernel) (by decide +kernel))
    (child 3 s183 (by decide +kernel) (by decide +kernel))
    (child 3 s183 (by decide +kernel) (by decide +kernel))
    (child 4 s182 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s205 : Sheet r p 4 ![1,1,1,1,6] (-192/625625) (0) (0) :=
  close
    (child 3 s186 (by decide +kernel) (by decide +kernel))
    (child 3 s186 (by decide +kernel) (by decide +kernel))
    (child 3 s186 (by decide +kernel) (by decide +kernel))
    (child 3 s186 (by decide +kernel) (by decide +kernel))
    (child 4 s185 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s206 : Sheet r p 4 ![1,1,1,2,5] (4/268125) (1/18918900000) (11/6300000) :=
  close
    (child 2 s188 (by decide +kernel) (by decide +kernel))
    (child 2 s188 (by decide +kernel) (by decide +kernel))
    (child 2 s188 (by decide +kernel) (by decide +kernel))
    (child 3 s187 (by decide +kernel) (by decide +kernel))
    (child 4 s186 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s207 : Sheet r p 5 ![0,0,0,0,9] (-32/625625) (0) (0) :=
  close
    (child 3 s190 (by decide +kernel) (by decide +kernel))
    (child 3 s190 (by decide +kernel) (by decide +kernel))
    (child 3 s190 (by decide +kernel) (by decide +kernel))
    (child 3 s190 (by decide +kernel) (by decide +kernel))
    (child 4 s189 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s208 : Sheet r p 5 ![0,0,0,1,8] (8/625625) (0) (0) :=
  close
    (child 2 s195 (by decide +kernel) (by decide +kernel))
    (child 2 s195 (by decide +kernel) (by decide +kernel))
    (child 2 s195 (by decide +kernel) (by decide +kernel))
    (child 3 s191 (by decide +kernel) (by decide +kernel))
    (child 4 s190 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s209 : Sheet r p 5 ![0,0,0,2,7] (8/625625) (0) (0) :=
  close
    (child 2 s196 (by decide +kernel) (by decide +kernel))
    (child 2 s196 (by decide +kernel) (by decide +kernel))
    (child 2 s196 (by decide +kernel) (by decide +kernel))
    (child 3 s192 (by decide +kernel) (by decide +kernel))
    (child 4 s191 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s210 : Sheet r p 5 ![0,0,0,3,6] (8/625625) (0) (0) :=
  close
    (child 2 s197 (by decide +kernel) (by decide +kernel))
    (child 2 s197 (by decide +kernel) (by decide +kernel))
    (child 2 s197 (by decide +kernel) (by decide +kernel))
    (child 3 s193 (by decide +kernel) (by decide +kernel))
    (child 4 s192 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s211 : Sheet r p 5 ![0,0,0,4,5] (24/625625) (1/1576575000) (1/525000) :=
  close
    (child 2 s198 (by decide +kernel) (by decide +kernel))
    (child 2 s198 (by decide +kernel) (by decide +kernel))
    (child 2 s198 (by decide +kernel) (by decide +kernel))
    (child 3 s194 (by decide +kernel) (by decide +kernel))
    (child 4 s193 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s212 : Sheet r p 5 ![0,0,1,1,7] (-16/1876875) (0) (0) :=
  close
    (child 1 s201 (by decide +kernel) (by decide +kernel))
    (child 1 s201 (by decide +kernel) (by decide +kernel))
    (child 3 s196 (by decide +kernel) (by decide +kernel))
    (child 3 s196 (by decide +kernel) (by decide +kernel))
    (child 4 s195 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s213 : Sheet r p 5 ![0,0,1,2,6] (-16/1876875) (0) (0) :=
  close
    (child 1 s202 (by decide +kernel) (by decide +kernel))
    (child 1 s202 (by decide +kernel) (by decide +kernel))
    (child 2 s199 (by decide +kernel) (by decide +kernel))
    (child 3 s197 (by decide +kernel) (by decide +kernel))
    (child 4 s196 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s214 : Sheet r p 5 ![0,0,1,3,5] (0) (1/4729725000) (1/656250) :=
  close
    (child 1 s203 (by decide +kernel) (by decide +kernel))
    (child 1 s203 (by decide +kernel) (by decide +kernel))
    (child 2 s200 (by decide +kernel) (by decide +kernel))
    (child 3 s198 (by decide +kernel) (by decide +kernel))
    (child 4 s197 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s215 : Sheet r p 5 ![0,0,2,2,5] (-16/1876875) (0) (1/1181250) :=
  close
    (child 1 s204 (by decide +kernel) (by decide +kernel))
    (child 1 s204 (by decide +kernel) (by decide +kernel))
    (child 3 s200 (by decide +kernel) (by decide +kernel))
    (child 3 s200 (by decide +kernel) (by decide +kernel))
    (child 4 s199 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s216 : Sheet r p 5 ![0,1,1,1,6] (8/625625) (0) (0) :=
  close
    (child 0 s205 (by decide +kernel) (by decide +kernel))
    (child 3 s202 (by decide +kernel) (by decide +kernel))
    (child 3 s202 (by decide +kernel) (by decide +kernel))
    (child 3 s202 (by decide +kernel) (by decide +kernel))
    (child 4 s201 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s217 : Sheet r p 5 ![0,1,1,2,5] (4/268125) (1/18918900000) (23/18900000) :=
  close
    (child 0 s206 (by decide +kernel) (by decide +kernel))
    (child 2 s204 (by decide +kernel) (by decide +kernel))
    (child 2 s204 (by decide +kernel) (by decide +kernel))
    (child 3 s203 (by decide +kernel) (by decide +kernel))
    (child 4 s202 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s218 : Sheet r p 5 ![1,1,1,1,5] (-464/9384375) (1/23648625000) (11/7875000) :=
  close
    (child 3 s206 (by decide +kernel) (by decide +kernel))
    (child 3 s206 (by decide +kernel) (by decide +kernel))
    (child 3 s206 (by decide +kernel) (by decide +kernel))
    (child 3 s206 (by decide +kernel) (by decide +kernel))
    (child 4 s205 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s219 : Sheet r p 6 ![0,0,0,0,8] (0) (0) (0) :=
  close
    (child 3 s208 (by decide +kernel) (by decide +kernel))
    (child 3 s208 (by decide +kernel) (by decide +kernel))
    (child 3 s208 (by decide +kernel) (by decide +kernel))
    (child 3 s208 (by decide +kernel) (by decide +kernel))
    (child 4 s207 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s220 : Sheet r p 6 ![0,0,0,1,7] (0) (0) (0) :=
  close
    (child 2 s212 (by decide +kernel) (by decide +kernel))
    (child 2 s212 (by decide +kernel) (by decide +kernel))
    (child 2 s212 (by decide +kernel) (by decide +kernel))
    (child 3 s209 (by decide +kernel) (by decide +kernel))
    (child 4 s208 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s221 : Sheet r p 6 ![0,0,0,2,6] (0) (0) (0) :=
  close
    (child 2 s213 (by decide +kernel) (by decide +kernel))
    (child 2 s213 (by decide +kernel) (by decide +kernel))
    (child 2 s213 (by decide +kernel) (by decide +kernel))
    (child 3 s210 (by decide +kernel) (by decide +kernel))
    (child 4 s209 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s222 : Sheet r p 6 ![0,0,0,3,5] (32/3128125) (1/3941437500) (17/13125000) :=
  close
    (child 2 s214 (by decide +kernel) (by decide +kernel))
    (child 2 s214 (by decide +kernel) (by decide +kernel))
    (child 2 s214 (by decide +kernel) (by decide +kernel))
    (child 3 s211 (by decide +kernel) (by decide +kernel))
    (child 4 s210 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s223 : Sheet r p 6 ![0,0,1,1,6] (0) (0) (0) :=
  close
    (child 1 s216 (by decide +kernel) (by decide +kernel))
    (child 1 s216 (by decide +kernel) (by decide +kernel))
    (child 3 s213 (by decide +kernel) (by decide +kernel))
    (child 3 s213 (by decide +kernel) (by decide +kernel))
    (child 4 s212 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s224 : Sheet r p 6 ![0,0,1,2,5] (8/3128125) (1/15765750000) (227/236250000) :=
  close
    (child 1 s217 (by decide +kernel) (by decide +kernel))
    (child 1 s217 (by decide +kernel) (by decide +kernel))
    (child 2 s215 (by decide +kernel) (by decide +kernel))
    (child 3 s214 (by decide +kernel) (by decide +kernel))
    (child 4 s213 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s225 : Sheet r p 6 ![0,1,1,1,5] (76/46921875) (19/472972500000) (53/52500000) :=
  close
    (child 0 s218 (by decide +kernel) (by decide +kernel))
    (child 3 s217 (by decide +kernel) (by decide +kernel))
    (child 3 s217 (by decide +kernel) (by decide +kernel))
    (child 3 s217 (by decide +kernel) (by decide +kernel))
    (child 4 s216 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s226 : Sheet r p 7 ![0,0,0,0,7] (0) (0) (0) :=
  close
    (child 3 s220 (by decide +kernel) (by decide +kernel))
    (child 3 s220 (by decide +kernel) (by decide +kernel))
    (child 3 s220 (by decide +kernel) (by decide +kernel))
    (child 3 s220 (by decide +kernel) (by decide +kernel))
    (child 4 s219 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s227 : Sheet r p 7 ![0,0,0,1,6] (0) (0) (0) :=
  close
    (child 2 s223 (by decide +kernel) (by decide +kernel))
    (child 2 s223 (by decide +kernel) (by decide +kernel))
    (child 2 s223 (by decide +kernel) (by decide +kernel))
    (child 3 s221 (by decide +kernel) (by decide +kernel))
    (child 4 s220 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s228 : Sheet r p 7 ![0,0,0,2,5] (8/2234375) (1/11261250000) (47/56250000) :=
  close
    (child 2 s224 (by decide +kernel) (by decide +kernel))
    (child 2 s224 (by decide +kernel) (by decide +kernel))
    (child 2 s224 (by decide +kernel) (by decide +kernel))
    (child 3 s222 (by decide +kernel) (by decide +kernel))
    (child 4 s221 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s229 : Sheet r p 7 ![0,0,1,1,5] (56/33515625) (1/24131250000) (133/168750000) :=
  close
    (child 1 s225 (by decide +kernel) (by decide +kernel))
    (child 1 s225 (by decide +kernel) (by decide +kernel))
    (child 3 s224 (by decide +kernel) (by decide +kernel))
    (child 3 s224 (by decide +kernel) (by decide +kernel))
    (child 4 s223 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s230 : Sheet r p 8 ![0,0,0,0,6] (0) (0) (0) :=
  close
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 3 s227 (by decide +kernel) (by decide +kernel))
    (child 4 s226 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s231 : Sheet r p 8 ![0,0,0,1,5] (96/55859375) (1/23460937500) (1/1562500) :=
  close
    (child 2 s229 (by decide +kernel) (by decide +kernel))
    (child 2 s229 (by decide +kernel) (by decide +kernel))
    (child 2 s229 (by decide +kernel) (by decide +kernel))
    (child 3 s228 (by decide +kernel) (by decide +kernel))
    (child 4 s227 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s232 : Sheet r p 9 ![0,0,0,0,5] (384/279296875) (1/29326171875) (1/1953125) :=
  close
    (child 3 s231 (by decide +kernel) (by decide +kernel))
    (child 3 s231 (by decide +kernel) (by decide +kernel))
    (child 3 s231 (by decide +kernel) (by decide +kernel))
    (child 3 s231 (by decide +kernel) (by decide +kernel))
    (child 4 s230 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem quote : root ![0,0,0,0,5] (384/279296875) (1/15015) :=
  root_make s232 (by decide +kernel)

end Draws.Cylinder.S00005
