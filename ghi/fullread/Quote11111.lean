import ForcedHead

namespace Draws.Cylinder.S11111
open Five
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def r : Rules := fun i =>
  (if i = 22004657278156800 then (-4,0) else
   if i < 22004657278156800 then (if i = 1833721439846400 then (-10/3,0) else
   if i < 1833721439846400 then (if i = 916860719923200 then (-1/4,-4/9179775) else
   if i < 916860719923200 then (if i = 846332972236800 then (-2/3,-32/27539325) else
   if i < 846332972236800 then (if i = 423166486118400 then (1,16/9179775) else
   if i < 423166486118400 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 1340027206041600 then (2/3,7/18359550) else
   if i < 1340027206041600 then (if i = 1269499458355200 then (1,32/9179775) else
   if i < 1269499458355200 then (-4,-4) else (-4,-4)) else (-4,-4))) else (if i = 4302192608870400 then (-7/6,-13/6119850) else
   if i < 4302192608870400 then (if i = 3879026122752000 then (-5/12,23/27539325) else
   if i < 3879026122752000 then (if i = 3808498375065600 then (1,0) else
   if i < 3808498375065600 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 7334885759385600 then (1,17/3671910) else
   if i < 7334885759385600 then (if i = 4372720356556800 then (1,-7/18359550) else
   if i < 4372720356556800 then (-4,-4) else (-4,-4)) else (-4,-4)))) else (if i = 131745832678195200 then (-7/6,0) else
   if i < 131745832678195200 then (if i = 22568879259648000 then (1/3,0) else
   if i < 22568879259648000 then (if i = 22145712773529600 then (-7/6,-1/1101573) else
   if i < 22145712773529600 then (if i = 22075185025843200 then (1,1/2203146) else
   if i < 22075185025843200 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 131675304930508800 then (1,-1/734382) else
   if i < 131675304930508800 then (if i = 25601572410163200 then (-3/2,-17/2447940) else
   if i < 25601572410163200 then (-4,-4) else (-4,-4)) else (-4,-4))) else (if i = 789840246339993600 then (1,-17/2447940) else
   if i < 789840246339993600 then (if i = 789769718592307200 then (1/3,1/367191) else
   if i < 789769718592307200 then (if i = 132239526912000000 then (1/2,17/2447940) else
   if i < 132239526912000000 then (-4,-4) else (-4,-4)) else (-4,-4)) else (if i = 28430299314369331200 then (1,1/203995) else
   if i < 28430299314369331200 then (if i = 4738406728310784000 then (-2,-1/815980) else
   if i < 4738406728310784000 then (-4,-4) else (-4,-4)) else (-4,-4)))))

private def p : X := ![1,1,1,1,1]

private theorem s0 : Sheet r p 0 ![1,1,1,1,10] (1/273) (1/55690635) (1/203995) :=
  close_leaf (by decide +kernel)

private theorem s1 : Sheet r p 0 ![1,1,1,2,9] (-40/3003) (-1/122519397) (0) :=
  close_leaf (by decide +kernel)

private theorem s2 : Sheet r p 0 ![1,1,1,3,8] (9/1001) (-51/816795980) (0) :=
  close_leaf (by decide +kernel)

private theorem s3 : Sheet r p 0 ![1,1,1,4,7] (16/3003) (136/1837790955) (17/2447940) :=
  close_leaf (by decide +kernel)

private theorem s4 : Sheet r p 0 ![1,1,1,5,6] (-5/286) (-17/210033252) (0) :=
  close_leaf (by decide +kernel)

private theorem s5 : Sheet r p 0 ![1,1,2,2,8] (4/1001) (4/122519397) (1/367191) :=
  close_leaf (by decide +kernel)

private theorem s6 : Sheet r p 0 ![1,1,2,3,7] (-8/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s7 : Sheet r p 0 ![1,1,2,4,6] (8/1287) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s8 : Sheet r p 0 ![1,1,2,5,5] (20/1001) (34/367558191) (17/3671910) :=
  close_leaf (by decide +kernel)

private theorem s9 : Sheet r p 0 ![1,1,3,3,6] (-7/286) (-1/52508313) (0) :=
  close_leaf (by decide +kernel)

private theorem s10 : Sheet r p 0 ![1,1,3,4,5] (24/1001) (-4/437569275) (0) :=
  close_leaf (by decide +kernel)

private theorem s11 : Sheet r p 0 ![1,1,4,4,4] (-800/9009) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s12 : Sheet r p 0 ![1,2,2,2,7] (64/3003) (-32/1102674573) (0) :=
  close_leaf (by decide +kernel)

private theorem s13 : Sheet r p 0 ![1,2,2,3,6] (4/143) (2/157524939) (1/2203146) :=
  close_leaf (by decide +kernel)

private theorem s14 : Sheet r p 0 ![1,2,2,4,5] (-16/429) (-16/235614225) (0) :=
  close_leaf (by decide +kernel)

private theorem s15 : Sheet r p 0 ![1,2,3,3,5] (-15/1001) (92/3062984925) (23/27539325) :=
  close_leaf (by decide +kernel)

private theorem s16 : Sheet r p 0 ![1,2,3,4,4] (80/3003) (4/262541565) (7/18359550) :=
  close_leaf (by decide +kernel)

private theorem s17 : Sheet r p 0 ![1,3,3,3,4] (-45/4004) (-4/204198995) (0) :=
  close_leaf (by decide +kernel)

private theorem s18 : Sheet r p 0 ![2,2,2,2,6] (-64/429) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s19 : Sheet r p 0 ![2,2,2,3,5] (48/1001) (0) (0) :=
  close_leaf (by decide +kernel)

private theorem s20 : Sheet r p 0 ![2,2,2,4,4] (160/3003) (1024/5513372865) (32/9179775) :=
  close_leaf (by decide +kernel)

private theorem s21 : Sheet r p 0 ![2,2,3,3,4] (-40/1001) (-128/1837790955) (0) :=
  close_leaf (by decide +kernel)

private theorem s22 : Sheet r p 0 ![2,3,3,3,3] (72/1001) (128/1020994975) (16/9179775) :=
  close_leaf (by decide +kernel)

private theorem s23 : Sheet r p 1 ![1,1,1,1,9] (-149/15015) (-3/1020994975) (1/1019975) :=
  close
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 3 s1 (by decide +kernel) (by decide +kernel))
    (child 4 s0 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s24 : Sheet r p 1 ![1,1,1,2,8] (23/15015) (67/12251939700) (1/611985) :=
  close
    (child 2 s5 (by decide +kernel) (by decide +kernel))
    (child 2 s5 (by decide +kernel) (by decide +kernel))
    (child 2 s5 (by decide +kernel) (by decide +kernel))
    (child 3 s2 (by decide +kernel) (by decide +kernel))
    (child 4 s1 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s25 : Sheet r p 1 ![1,1,1,3,7] (-25/3003) (17/7351163820) (17/12239700) :=
  close
    (child 2 s6 (by decide +kernel) (by decide +kernel))
    (child 2 s6 (by decide +kernel) (by decide +kernel))
    (child 2 s6 (by decide +kernel) (by decide +kernel))
    (child 3 s3 (by decide +kernel) (by decide +kernel))
    (child 4 s2 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s26 : Sheet r p 1 ![1,1,1,4,6] (1/770) (-17/12251939700) (17/12239700) :=
  close
    (child 2 s7 (by decide +kernel) (by decide +kernel))
    (child 2 s7 (by decide +kernel) (by decide +kernel))
    (child 2 s7 (by decide +kernel) (by decide +kernel))
    (child 3 s4 (by decide +kernel) (by decide +kernel))
    (child 4 s3 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s27 : Sheet r p 1 ![1,1,1,5,5] (5/1001) (17/735116382) (17/6119850) :=
  close
    (child 2 s8 (by decide +kernel) (by decide +kernel))
    (child 2 s8 (by decide +kernel) (by decide +kernel))
    (child 2 s8 (by decide +kernel) (by decide +kernel))
    (child 4 s4 (by decide +kernel) (by decide +kernel))
    (child 4 s4 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s28 : Sheet r p 1 ![1,1,2,2,7] (4/2145) (-4/787624695) (1/1835955) :=
  close
    (child 1 s12 (by decide +kernel) (by decide +kernel))
    (child 1 s12 (by decide +kernel) (by decide +kernel))
    (child 3 s6 (by decide +kernel) (by decide +kernel))
    (child 3 s6 (by decide +kernel) (by decide +kernel))
    (child 4 s5 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s29 : Sheet r p 1 ![1,1,2,3,6] (49/12870) (1/787624695) (1/5507865) :=
  close
    (child 1 s13 (by decide +kernel) (by decide +kernel))
    (child 1 s13 (by decide +kernel) (by decide +kernel))
    (child 2 s9 (by decide +kernel) (by decide +kernel))
    (child 3 s7 (by decide +kernel) (by decide +kernel))
    (child 4 s6 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s30 : Sheet r p 1 ![1,1,2,4,5] (-4/819) (-482/45944773875) (17/18359550) :=
  close
    (child 1 s14 (by decide +kernel) (by decide +kernel))
    (child 1 s14 (by decide +kernel) (by decide +kernel))
    (child 2 s10 (by decide +kernel) (by decide +kernel))
    (child 3 s8 (by decide +kernel) (by decide +kernel))
    (child 4 s7 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s31 : Sheet r p 1 ![1,1,3,3,5] (-1/770) (19/4176797625) (46/137696625) :=
  close
    (child 1 s15 (by decide +kernel) (by decide +kernel))
    (child 1 s15 (by decide +kernel) (by decide +kernel))
    (child 3 s10 (by decide +kernel) (by decide +kernel))
    (child 3 s10 (by decide +kernel) (by decide +kernel))
    (child 4 s9 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s32 : Sheet r p 1 ![1,1,3,4,4] (16/6435) (16/6563539125) (7/45898875) :=
  close
    (child 1 s16 (by decide +kernel) (by decide +kernel))
    (child 1 s16 (by decide +kernel) (by decide +kernel))
    (child 2 s11 (by decide +kernel) (by decide +kernel))
    (child 4 s10 (by decide +kernel) (by decide +kernel))
    (child 4 s10 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s33 : Sheet r p 1 ![1,2,2,2,6] (-4/455) (2/1102674573) (1/3671910) :=
  close
    (child 0 s18 (by decide +kernel) (by decide +kernel))
    (child 3 s13 (by decide +kernel) (by decide +kernel))
    (child 3 s13 (by decide +kernel) (by decide +kernel))
    (child 3 s13 (by decide +kernel) (by decide +kernel))
    (child 4 s12 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s34 : Sheet r p 1 ![1,2,2,3,5] (2/1155) (134/137834321625) (13/30599250) :=
  close
    (child 0 s19 (by decide +kernel) (by decide +kernel))
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 2 s15 (by decide +kernel) (by decide +kernel))
    (child 3 s14 (by decide +kernel) (by decide +kernel))
    (child 4 s13 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s35 : Sheet r p 1 ![1,2,2,4,4] (32/5005) (2216/137834321625) (13/15299625) :=
  close
    (child 0 s20 (by decide +kernel) (by decide +kernel))
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 2 s16 (by decide +kernel) (by decide +kernel))
    (child 4 s14 (by decide +kernel) (by decide +kernel))
    (child 4 s14 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s36 : Sheet r p 1 ![1,2,3,3,4] (-31/12012) (-8/1392265875) (4/12517875) :=
  close
    (child 0 s21 (by decide +kernel) (by decide +kernel))
    (child 1 s17 (by decide +kernel) (by decide +kernel))
    (child 3 s16 (by decide +kernel) (by decide +kernel))
    (child 3 s16 (by decide +kernel) (by decide +kernel))
    (child 4 s15 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s37 : Sheet r p 1 ![1,3,3,3,3] (27/5005) (48/5104974875) (16/45898875) :=
  close
    (child 0 s22 (by decide +kernel) (by decide +kernel))
    (child 4 s17 (by decide +kernel) (by decide +kernel))
    (child 4 s17 (by decide +kernel) (by decide +kernel))
    (child 4 s17 (by decide +kernel) (by decide +kernel))
    (child 4 s17 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s38 : Sheet r p 1 ![2,2,2,2,5] (128/15015) (0) (0) :=
  close
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 3 s19 (by decide +kernel) (by decide +kernel))
    (child 4 s18 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s39 : Sheet r p 1 ![2,2,2,3,4] (-8/2145) (-128/27566864325) (32/45898875) :=
  close
    (child 2 s21 (by decide +kernel) (by decide +kernel))
    (child 2 s21 (by decide +kernel) (by decide +kernel))
    (child 2 s21 (by decide +kernel) (by decide +kernel))
    (child 3 s20 (by decide +kernel) (by decide +kernel))
    (child 4 s19 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s40 : Sheet r p 1 ![2,2,3,3,3] (24/5005) (128/15314924625) (32/45898875) :=
  close
    (child 1 s22 (by decide +kernel) (by decide +kernel))
    (child 1 s22 (by decide +kernel) (by decide +kernel))
    (child 4 s21 (by decide +kernel) (by decide +kernel))
    (child 4 s21 (by decide +kernel) (by decide +kernel))
    (child 4 s21 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s41 : Sheet r p 2 ![1,1,1,1,8] (-19/25025) (58/15314924625) (23/15299625) :=
  close
    (child 3 s24 (by decide +kernel) (by decide +kernel))
    (child 3 s24 (by decide +kernel) (by decide +kernel))
    (child 3 s24 (by decide +kernel) (by decide +kernel))
    (child 3 s24 (by decide +kernel) (by decide +kernel))
    (child 4 s23 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s42 : Sheet r p 2 ![1,1,1,2,7] (-6/25025) (-137/91889547750) (19/20399500) :=
  close
    (child 2 s28 (by decide +kernel) (by decide +kernel))
    (child 2 s28 (by decide +kernel) (by decide +kernel))
    (child 2 s28 (by decide +kernel) (by decide +kernel))
    (child 3 s25 (by decide +kernel) (by decide +kernel))
    (child 4 s24 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s43 : Sheet r p 2 ![1,1,1,3,6] (2/2275) (29/30629849250) (61/91797750) :=
  close
    (child 2 s29 (by decide +kernel) (by decide +kernel))
    (child 2 s29 (by decide +kernel) (by decide +kernel))
    (child 2 s29 (by decide +kernel) (by decide +kernel))
    (child 3 s26 (by decide +kernel) (by decide +kernel))
    (child 4 s25 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s44 : Sheet r p 2 ![1,1,1,4,5] (-251/150150) (-1789/918895477500) (17/12239700) :=
  close
    (child 2 s30 (by decide +kernel) (by decide +kernel))
    (child 2 s30 (by decide +kernel) (by decide +kernel))
    (child 2 s30 (by decide +kernel) (by decide +kernel))
    (child 3 s27 (by decide +kernel) (by decide +kernel))
    (child 4 s26 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s45 : Sheet r p 2 ![1,1,2,2,6] (-73/45045) (2/9188954775) (8/27539325) :=
  close
    (child 1 s33 (by decide +kernel) (by decide +kernel))
    (child 1 s33 (by decide +kernel) (by decide +kernel))
    (child 3 s29 (by decide +kernel) (by decide +kernel))
    (child 3 s29 (by decide +kernel) (by decide +kernel))
    (child 4 s28 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s46 : Sheet r p 2 ![1,1,2,3,5] (7/32175) (-376/689171608125) (631/1376966250) :=
  close
    (child 1 s34 (by decide +kernel) (by decide +kernel))
    (child 1 s34 (by decide +kernel) (by decide +kernel))
    (child 2 s31 (by decide +kernel) (by decide +kernel))
    (child 3 s30 (by decide +kernel) (by decide +kernel))
    (child 4 s29 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s47 : Sheet r p 2 ![1,1,2,4,4] (248/225225) (268/98453086875) (34/45898875) :=
  close
    (child 1 s35 (by decide +kernel) (by decide +kernel))
    (child 1 s35 (by decide +kernel) (by decide +kernel))
    (child 2 s32 (by decide +kernel) (by decide +kernel))
    (child 4 s30 (by decide +kernel) (by decide +kernel))
    (child 4 s30 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s48 : Sheet r p 2 ![1,1,3,3,4] (-67/225225) (-19/45944773875) (16/62589375) :=
  close
    (child 1 s36 (by decide +kernel) (by decide +kernel))
    (child 1 s36 (by decide +kernel) (by decide +kernel))
    (child 3 s32 (by decide +kernel) (by decide +kernel))
    (child 3 s32 (by decide +kernel) (by decide +kernel))
    (child 4 s31 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s49 : Sheet r p 2 ![1,2,2,2,5] (74/75075) (652/689171608125) (71/229494375) :=
  close
    (child 0 s38 (by decide +kernel) (by decide +kernel))
    (child 3 s34 (by decide +kernel) (by decide +kernel))
    (child 3 s34 (by decide +kernel) (by decide +kernel))
    (child 3 s34 (by decide +kernel) (by decide +kernel))
    (child 4 s33 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s50 : Sheet r p 2 ![1,2,2,3,4] (-23/150150) (2/10939231875) (719/1376966250) :=
  close
    (child 0 s39 (by decide +kernel) (by decide +kernel))
    (child 2 s36 (by decide +kernel) (by decide +kernel))
    (child 2 s36 (by decide +kernel) (by decide +kernel))
    (child 3 s35 (by decide +kernel) (by decide +kernel))
    (child 4 s34 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s51 : Sheet r p 2 ![1,2,3,3,3] (7/14300) (8/76574623125) (92/229494375) :=
  close
    (child 0 s40 (by decide +kernel) (by decide +kernel))
    (child 1 s37 (by decide +kernel) (by decide +kernel))
    (child 4 s36 (by decide +kernel) (by decide +kernel))
    (child 4 s36 (by decide +kernel) (by decide +kernel))
    (child 4 s36 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s52 : Sheet r p 2 ![2,2,2,2,4] (-32/25025) (-512/137834321625) (128/229494375) :=
  close
    (child 3 s39 (by decide +kernel) (by decide +kernel))
    (child 3 s39 (by decide +kernel) (by decide +kernel))
    (child 3 s39 (by decide +kernel) (by decide +kernel))
    (child 3 s39 (by decide +kernel) (by decide +kernel))
    (child 4 s38 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s53 : Sheet r p 2 ![2,2,2,3,3] (8/5775) (2176/689171608125) (32/45898875) :=
  close
    (child 2 s40 (by decide +kernel) (by decide +kernel))
    (child 2 s40 (by decide +kernel) (by decide +kernel))
    (child 2 s40 (by decide +kernel) (by decide +kernel))
    (child 4 s39 (by decide +kernel) (by decide +kernel))
    (child 4 s39 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s54 : Sheet r p 3 ![1,1,1,1,7] (-43/125125) (-4/9188954775) (16/15299625) :=
  close
    (child 3 s42 (by decide +kernel) (by decide +kernel))
    (child 3 s42 (by decide +kernel) (by decide +kernel))
    (child 3 s42 (by decide +kernel) (by decide +kernel))
    (child 3 s42 (by decide +kernel) (by decide +kernel))
    (child 4 s41 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s55 : Sheet r p 3 ![1,1,1,2,6] (-317/375375) (1/45944773875) (151/305992500) :=
  close
    (child 2 s45 (by decide +kernel) (by decide +kernel))
    (child 2 s45 (by decide +kernel) (by decide +kernel))
    (child 2 s45 (by decide +kernel) (by decide +kernel))
    (child 3 s43 (by decide +kernel) (by decide +kernel))
    (child 4 s42 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s56 : Sheet r p 3 ![1,1,1,3,5] (-1/35750) (-2423/4594477387500) (1049/1529962500) :=
  close
    (child 2 s46 (by decide +kernel) (by decide +kernel))
    (child 2 s46 (by decide +kernel) (by decide +kernel))
    (child 2 s46 (by decide +kernel) (by decide +kernel))
    (child 3 s44 (by decide +kernel) (by decide +kernel))
    (child 4 s43 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s57 : Sheet r p 3 ![1,1,1,4,4] (-1/125125) (151/176710668750) (51/50998750) :=
  close
    (child 2 s47 (by decide +kernel) (by decide +kernel))
    (child 2 s47 (by decide +kernel) (by decide +kernel))
    (child 2 s47 (by decide +kernel) (by decide +kernel))
    (child 4 s44 (by decide +kernel) (by decide +kernel))
    (child 4 s44 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s58 : Sheet r p 3 ![1,1,2,2,5] (59/375375) (2/9817259375) (419/1147471875) :=
  close
    (child 1 s49 (by decide +kernel) (by decide +kernel))
    (child 1 s49 (by decide +kernel) (by decide +kernel))
    (child 3 s46 (by decide +kernel) (by decide +kernel))
    (child 3 s46 (by decide +kernel) (by decide +kernel))
    (child 4 s45 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s59 : Sheet r p 3 ![1,1,2,3,4] (23/160875) (163/382873115625) (1147/2294943750) :=
  close
    (child 1 s50 (by decide +kernel) (by decide +kernel))
    (child 1 s50 (by decide +kernel) (by decide +kernel))
    (child 2 s48 (by decide +kernel) (by decide +kernel))
    (child 3 s47 (by decide +kernel) (by decide +kernel))
    (child 4 s46 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s60 : Sheet r p 3 ![1,1,3,3,3] (1/57750) (-79/382873115625) (8/25499375) :=
  close
    (child 1 s51 (by decide +kernel) (by decide +kernel))
    (child 1 s51 (by decide +kernel) (by decide +kernel))
    (child 4 s48 (by decide +kernel) (by decide +kernel))
    (child 4 s48 (by decide +kernel) (by decide +kernel))
    (child 4 s48 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s61 : Sheet r p 3 ![1,2,2,2,4] (-113/750750) (-34/76574623125) (1117/2294943750) :=
  close
    (child 0 s52 (by decide +kernel) (by decide +kernel))
    (child 3 s50 (by decide +kernel) (by decide +kernel))
    (child 3 s50 (by decide +kernel) (by decide +kernel))
    (child 3 s50 (by decide +kernel) (by decide +kernel))
    (child 4 s49 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s62 : Sheet r p 3 ![1,2,2,3,3] (103/250250) (2572/3445858040625) (1751/3442415625) :=
  close
    (child 0 s53 (by decide +kernel) (by decide +kernel))
    (child 2 s51 (by decide +kernel) (by decide +kernel))
    (child 2 s51 (by decide +kernel) (by decide +kernel))
    (child 4 s50 (by decide +kernel) (by decide +kernel))
    (child 4 s50 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s63 : Sheet r p 3 ![2,2,2,2,3] (64/75075) (2048/1148619346875) (256/382490625) :=
  close
    (child 3 s53 (by decide +kernel) (by decide +kernel))
    (child 3 s53 (by decide +kernel) (by decide +kernel))
    (child 3 s53 (by decide +kernel) (by decide +kernel))
    (child 3 s53 (by decide +kernel) (by decide +kernel))
    (child 4 s52 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s64 : Sheet r p 4 ![1,1,1,1,6] (-127/170625) (-16/229723869375) (7/11590625) :=
  close
    (child 3 s55 (by decide +kernel) (by decide +kernel))
    (child 3 s55 (by decide +kernel) (by decide +kernel))
    (child 3 s55 (by decide +kernel) (by decide +kernel))
    (child 3 s55 (by decide +kernel) (by decide +kernel))
    (child 4 s54 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s65 : Sheet r p 4 ![1,1,1,2,5] (-43/536250) (97/4594477387500) (58/127496875) :=
  close
    (child 2 s58 (by decide +kernel) (by decide +kernel))
    (child 2 s58 (by decide +kernel) (by decide +kernel))
    (child 2 s58 (by decide +kernel) (by decide +kernel))
    (child 3 s56 (by decide +kernel) (by decide +kernel))
    (child 4 s55 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s66 : Sheet r p 4 ![1,1,1,3,4] (59/750750) (9/28049312500) (443/695437500) :=
  close
    (child 2 s59 (by decide +kernel) (by decide +kernel))
    (child 2 s59 (by decide +kernel) (by decide +kernel))
    (child 2 s59 (by decide +kernel) (by decide +kernel))
    (child 3 s57 (by decide +kernel) (by decide +kernel))
    (child 4 s56 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s67 : Sheet r p 4 ![1,1,2,2,4] (32/1126125) (64/1914365578125) (2683/5737359375) :=
  close
    (child 1 s61 (by decide +kernel) (by decide +kernel))
    (child 1 s61 (by decide +kernel) (by decide +kernel))
    (child 3 s59 (by decide +kernel) (by decide +kernel))
    (child 3 s59 (by decide +kernel) (by decide +kernel))
    (child 4 s58 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s68 : Sheet r p 4 ![1,1,2,3,3] (2537/11261250) (7367/17229290203125) (8023/17212078125) :=
  close
    (child 1 s62 (by decide +kernel) (by decide +kernel))
    (child 1 s62 (by decide +kernel) (by decide +kernel))
    (child 2 s60 (by decide +kernel) (by decide +kernel))
    (child 4 s59 (by decide +kernel) (by decide +kernel))
    (child 4 s59 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s69 : Sheet r p 4 ![1,2,2,2,3] (727/1876875) (274/382873115625) (1231/2294943750) :=
  close
    (child 0 s63 (by decide +kernel) (by decide +kernel))
    (child 3 s62 (by decide +kernel) (by decide +kernel))
    (child 3 s62 (by decide +kernel) (by decide +kernel))
    (child 3 s62 (by decide +kernel) (by decide +kernel))
    (child 4 s61 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s70 : Sheet r p 4 ![2,2,2,2,2] (64/75075) (2048/1148619346875) (256/382490625) :=
  close
    (child 4 s63 (by decide +kernel) (by decide +kernel))
    (child 4 s63 (by decide +kernel) (by decide +kernel))
    (child 4 s63 (by decide +kernel) (by decide +kernel))
    (child 4 s63 (by decide +kernel) (by decide +kernel))
    (child 4 s63 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s71 : Sheet r p 5 ![1,1,1,1,5] (-1999/9384375) (17/5743096734375) (309/637484375) :=
  close
    (child 3 s65 (by decide +kernel) (by decide +kernel))
    (child 3 s65 (by decide +kernel) (by decide +kernel))
    (child 3 s65 (by decide +kernel) (by decide +kernel))
    (child 3 s65 (by decide +kernel) (by decide +kernel))
    (child 4 s64 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s72 : Sheet r p 5 ![1,1,1,2,4] (157/9384375) (508/5743096734375) (347/695437500) :=
  close
    (child 2 s67 (by decide +kernel) (by decide +kernel))
    (child 2 s67 (by decide +kernel) (by decide +kernel))
    (child 2 s67 (by decide +kernel) (by decide +kernel))
    (child 3 s66 (by decide +kernel) (by decide +kernel))
    (child 4 s65 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s73 : Sheet r p 5 ![1,1,1,3,3] (3127/18768750) (4421/11486193468750) (6133/11474718750) :=
  close
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 2 s68 (by decide +kernel) (by decide +kernel))
    (child 4 s66 (by decide +kernel) (by decide +kernel))
    (child 4 s66 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s74 : Sheet r p 5 ![1,1,2,2,3] (181/721875) (1142/2461327171875) (8512/17212078125) :=
  close
    (child 1 s69 (by decide +kernel) (by decide +kernel))
    (child 1 s69 (by decide +kernel) (by decide +kernel))
    (child 3 s68 (by decide +kernel) (by decide +kernel))
    (child 3 s68 (by decide +kernel) (by decide +kernel))
    (child 4 s67 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s75 : Sheet r p 5 ![1,2,2,2,2] (644/1340625) (5336/5743096734375) (646/1147471875) :=
  close
    (child 0 s70 (by decide +kernel) (by decide +kernel))
    (child 4 s69 (by decide +kernel) (by decide +kernel))
    (child 4 s69 (by decide +kernel) (by decide +kernel))
    (child 4 s69 (by decide +kernel) (by decide +kernel))
    (child 4 s69 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s76 : Sheet r p 6 ![1,1,1,1,4] (-457/15640625) (683/9571827890625) (4744/9562265625) :=
  close
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 3 s72 (by decide +kernel) (by decide +kernel))
    (child 4 s71 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s77 : Sheet r p 6 ![1,1,1,2,3] (5853/31281250) (857/2297238693750) (3851/7649812500) :=
  close
    (child 2 s74 (by decide +kernel) (by decide +kernel))
    (child 2 s74 (by decide +kernel) (by decide +kernel))
    (child 2 s74 (by decide +kernel) (by decide +kernel))
    (child 3 s73 (by decide +kernel) (by decide +kernel))
    (child 4 s72 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s78 : Sheet r p 6 ![1,1,2,2,2] (643/1876875) (2074/3190609296875) (14972/28686796875) :=
  close
    (child 1 s75 (by decide +kernel) (by decide +kernel))
    (child 1 s75 (by decide +kernel) (by decide +kernel))
    (child 4 s74 (by decide +kernel) (by decide +kernel))
    (child 4 s74 (by decide +kernel) (by decide +kernel))
    (child 4 s74 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s79 : Sheet r p 7 ![1,1,1,1,3] (1607/11171875) (44899/143577418359375) (23999/47811328125) :=
  close
    (child 3 s77 (by decide +kernel) (by decide +kernel))
    (child 3 s77 (by decide +kernel) (by decide +kernel))
    (child 3 s77 (by decide +kernel) (by decide +kernel))
    (child 3 s77 (by decide +kernel) (by decide +kernel))
    (child 4 s76 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s80 : Sheet r p 7 ![1,1,1,2,2] (21928/78203125) (77423/143577418359375) (49199/95622656250) :=
  close
    (child 2 s78 (by decide +kernel) (by decide +kernel))
    (child 2 s78 (by decide +kernel) (by decide +kernel))
    (child 2 s78 (by decide +kernel) (by decide +kernel))
    (child 4 s77 (by decide +kernel) (by decide +kernel))
    (child 4 s77 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s81 : Sheet r p 8 ![1,1,1,1,2] (98961/391015625) (39399/79765232421875) (1/1953125) :=
  close
    (child 3 s80 (by decide +kernel) (by decide +kernel))
    (child 3 s80 (by decide +kernel) (by decide +kernel))
    (child 3 s80 (by decide +kernel) (by decide +kernel))
    (child 3 s80 (by decide +kernel) (by decide +kernel))
    (child 4 s79 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private theorem s82 : Sheet r p 9 ![1,1,1,1,1] (98961/391015625) (39399/79765232421875) (1/1953125) :=
  close
    (child 4 s81 (by decide +kernel) (by decide +kernel))
    (child 4 s81 (by decide +kernel) (by decide +kernel))
    (child 4 s81 (by decide +kernel) (by decide +kernel))
    (child 4 s81 (by decide +kernel) (by decide +kernel))
    (child 4 s81 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

theorem quote : root ![1,1,1,1,1] (98961/391015625) (39399/40839799) :=
  root_make s82 (by decide +kernel)

end Draws.Cylinder.S11111
