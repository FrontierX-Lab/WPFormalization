import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideSolve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticRowsFive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticRowsSix
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastTests

/-! Vanishing of the last three genus-four string sums by the five- and six-point equations. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open WP.Analysis.DifferentialPolynomials

private theorem down (P : PsiTheory) (d : List ℤ) :
    defect P 4 (0 :: d) =
      ∑ i ∈ Finset.range d.length, defect P 4 (d.set i (d[i]! - 1)) := by
  have hs : WP.Stable 4 d.length := by unfold WP.Stable; omega
  simp only [defect,geometricPsi_string 4 d hs,P.string 4 d hs,Finset.sum_sub_distrib]

private theorem one_at (P : PsiTheory) (d e : List ℤ) (he : e.Perm (1 :: d)) :
    defect P 4 e = (6 + (d.length : ℝ)) * defect P 4 d := by
  have hs : WP.Stable 4 d.length := by unfold WP.Stable; omega
  rw [defect_perm P 4 _ _ he,defect,geometricPsi_dilaton 4 d hs,P.dilaton 4 d hs,defect]
  push_cast
  ring

private theorem sum₁ (P : PsiTheory) :
    defect P 4 [0,7,3,2,2] = defect P 4 [6,3,2,2] +
      defect P 4 [7,2,2,2] + 18 * defect P 4 [7,3,2] := by
  norm_num [down,Finset.sum_range_succ,one_at P [7,3,2] [7,3,1,2] (by decide),
    one_at P [7,3,2] [7,3,2,1] (by decide)]
  ring

private theorem sum₂ (P : PsiTheory) :
    defect P 4 [0,6,3,3,2] = defect P 4 [5,3,3,2] +
      2 * defect P 4 [6,3,2,2] + 9 * defect P 4 [6,3,3] := by
  norm_num [down,Finset.sum_range_succ,one_at P [6,3,3] [6,3,3,1] (by decide),
    defect_perm P 4 [6,2,3,2] [6,3,2,2] (by decide)]
  ring

private theorem sum₃ (P : PsiTheory) :
    defect P 4 [0,6,3,2,2,2] = defect P 4 [5,3,2,2,2] +
      defect P 4 [6,2,2,2,2] + 30 * defect P 4 [6,3,2,2] := by
  norm_num [down,Finset.sum_range_succ,one_at P [6,3,2,2] [6,3,1,2,2] (by decide),
    one_at P [6,3,2,2] [6,3,2,1,2] (by decide),one_at P [6,3,2,2] [6,3,2,2,1] (by decide)]
  ring

set_option maxHeartbeats 15000000 in
-- Simultaneously eliminate the two genera in the 70 exact rational equations.
set_option maxRecDepth 16384 in
theorem six_three_twos (h : Quartic.FromFive) :
    defect topologicalPsiTheory 4 [0,7,3,2,2] = 0 := by
  let P := topologicalPsiTheory
  have hz := (Cubic.agreement_iff_pivot P).mpr (four_four h)
  have za : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (hz _)
  have zb : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (hz _)
  have a0 : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
  have a1 : defect P 4 [8,2,2] = 0 := (Tower.primitive P 4 le_rfl).symm.trans a0
  have a2 : defect P 4 [7,4] = 0 := seven_four h
  have a3 : defect P 4 [7,3,2] = 0 := seven_three_two h
  have a4 : defect P 4 [6,4,2] = 0 := six_four_two h
  have a5 : defect P 4 [6,3,3] = 0 := six_three_three h
  have a6 : defect P 4 [5,4,3] = 0 := five_four_three h
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,_,_,_⟩ := short_rows P h
  obtain ⟨w0,w1,w2,w3,w4,w5,_,w7,w8,w9,_,w11,w12,_⟩ := wide_rows P h
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,_⟩ := last_rows P h
  change defect P 4 [0,7,3,2,2] = 0
  rw [sum₁ P]
  linear_combination
    1373685411196181 / 47496971349 * a1 +
    224475073609168 / 522466684839 * a2 +
    128125353478382593 / 526646418317712 * row411 P +
    2173548 / 738827 * row414 P +
    173370810851227 / 949939426980 * row421 P +
    5041961 / 11082405 * row422 P +
    582244 / 738827 * row423 P +
    59043336435077 / 316646475660 * row430 P +
    27909593 / 3694135 * row431 P +
    85709530851958 / 10686818553525 * row511 P +
    113721975345953 / 8549454842820 * row521 P +
    3109652 / 3694135 * row522 P +
    12582479 / 11082405 * row531 P +
    817180 / 738827 * row532 P +
    4406584 / 738827 * row541 P +
    16561272 / 738827 * row550 P +
    884613396212 / 5277441261 * t0 +
    5391421118720 / 5277441261 * t1 +
    84227875629716 / 15832323783 * t10 +
    132985103722744 / 58051853871 * t11 +
    765907036212500 / 15832323783 * t12 +
    7067130974176 / 5277441261 * t2 +
    1503623680468 / 1759147087 * t4 +
    55060535603164 / 15832323783 * t5 +
    101033575852300 / 15832323783 * t6 +
    61638881237570 / 15832323783 * t7 +
    96916889180384 / 15832323783 * t9 +
    12216288 / 738827 * w0 +
    34391280 / 738827 * w1 +
    2085888 / 738827 * w11 +
    971264 / 738827 * w12 +
    14262752 / 738827 * w5 +
    8594208 / 738827 * w7 +
    13813184 / 738827 * w8 +
    553800 / 738827 * x0 +
    368888 / 738827 * x2 +
    32448 / 738827 * x3 +
    71942 / 2216481 * x5 +
    221153349053 / 759951541584 * za +
    1104544720825 / 759951541584 * zb -
    1448325617033995 / 58051853871 * a0 -
    220667152 / 6649443 * a3 -
    4691776 / 6649443 * a4 -
    25325536 / 2216481 * a5 -
    17889496 / 2216481 * a6 -
    15409605547426879643 / 42131713465416960 * row410 P -
    31220179 / 3694135 * row413 P -
    1081837494840421981 / 5266464183177120 * row420 P -
    707772 / 738827 * row432 P -
    248545628 / 11082405 * row440 P -
    2644980 / 738827 * row441 P -
    13248593205171493 / 940440032710200 * row510 P -
    24838237311173 / 8549454842820 * row512 P -
    130949 / 3694135 * row513 P -
    325368730526177 / 14249091404700 * row520 P -
    132860 / 738827 * row523 P -
    12936938866267 / 1424909140470 * row530 P -
    53909128 / 11082405 * row540 P -
    1608115953080 / 15832323783 * t3 -
    2147622499644440 / 58051853871 * t8 -
    44736384 / 738827 * w2 -
    31064208 / 738827 * w3 -
    13323072 / 738827 * w4 -
    3905440 / 738827 * w9 -
    781560 / 738827 * x1 -
    287768 / 2216481 * x4 -
    553488 / 738827 * x6 -
    933400 / 738827 * x7 -
    1102400 / 2216481 * x8 -
    569400 / 738827 * x9

set_option maxHeartbeats 15000000 in
-- Simultaneously eliminate the two genera in the 70 exact rational equations.
set_option maxRecDepth 16384 in
theorem five_three_three_two (h : Quartic.FromFive) :
    defect topologicalPsiTheory 4 [0,6,3,3,2] = 0 := by
  let P := topologicalPsiTheory
  have hz := (Cubic.agreement_iff_pivot P).mpr (four_four h)
  have za : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (hz _)
  have zb : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (hz _)
  have a0 : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
  have a1 : defect P 4 [8,2,2] = 0 := (Tower.primitive P 4 le_rfl).symm.trans a0
  have a2 : defect P 4 [7,4] = 0 := seven_four h
  have a3 : defect P 4 [7,3,2] = 0 := seven_three_two h
  have a4 : defect P 4 [6,4,2] = 0 := six_four_two h
  have a5 : defect P 4 [6,3,3] = 0 := six_three_three h
  have a6 : defect P 4 [5,4,3] = 0 := five_four_three h
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,_,_,_⟩ := short_rows P h
  obtain ⟨w0,w1,w2,w3,w4,w5,_,w7,w8,w9,_,w11,w12,_⟩ := wide_rows P h
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,_⟩ := last_rows P h
  change defect P 4 [0,6,3,3,2] = 0
  rw [sum₂ P]
  linear_combination
    533341099635989 / 142490914047 * a1 +
    26064871364672449 / 126395140396250880 * row410 P +
    65516578631176529 / 7899696274765680 * row411 P +
    41892839 / 11082405 * row413 P +
    637635230568495647 / 15799392549531360 * row420 P +
    754439119 / 33247215 * row422 P +
    26109679224511 / 316646475660 * row430 P +
    2241356 / 738827 * row432 P +
    23300412 / 3694135 * row440 P +
    3634020 / 738827 * row441 P +
    4530497634811889 / 2821320098130600 * row510 P +
    18763310705776 / 32060455660575 * row511 P +
    1307161113739 / 25648364528460 * row512 P +
    9345752 / 11082405 * row513 P +
    275643977191531 / 42747274214100 * row520 P +
    21373758858101 / 25648364528460 * row521 P +
    5827978 / 3694135 * row522 P +
    499772 / 738827 * row523 P +
    66052690674191 / 4274727421410 * row530 P +
    5514236 / 2216481 * row532 P +
    24918244 / 33247215 * row540 P +
    3436813095716 / 47496971349 * t10 +
    11816279144488 / 47496971349 * t3 +
    38209000411036 / 47496971349 * t5 +
    105761148916514 / 47496971349 * t7 +
    73196424422576 / 47496971349 * t9 +
    225190112 / 738827 * w0 +
    33862416 / 738827 * w1 +
    4961376 / 738827 * w12 +
    12936448 / 738827 * w4 +
    8466752 / 738827 * w5 +
    12106528 / 738827 * w7 +
    1074528 / 738827 * x0 +
    150410 / 2216481 * x5 +
    397904 / 738827 * x6 +
    353392 / 738827 * x7 +
    2141880 / 738827 * x9 -
    2652753177561349 / 522466684839 * a0 -
    504604774216276 / 1567400054517 * a2 -
    1955144404 / 19948329 * a3 -
    410494504 / 19948329 * a4 -
    91899520 / 6649443 * a5 -
    12062180 / 2216481 * a6 -
    176540 / 738827 * row414 P -
    71516851702507 / 2849818280940 * row421 P -
    5558436 / 738827 * row423 P -
    203048833 / 11082405 * row431 P -
    63812372 / 33247215 * row531 P -
    4046224 / 2216481 * row541 P -
    35111440 / 2216481 * row550 P -
    269882985736 / 15832323783 * t0 -
    1908187958768 / 15832323783 * t1 -
    3024366050435912 / 174155561613 * t11 -
    125514941837740 / 47496971349 * t12 -
    2259259489760 / 15832323783 * t2 -
    1573897653692 / 5277441261 * t4 -
    61168880795204 / 47496971349 * t6 -
    1569471372129752 / 174155561613 * t8 -
    3085488 / 738827 * w11 -
    116917024 / 738827 * w2 -
    54539184 / 738827 * w3 -
    50688064 / 2216481 * w8 -
    5712896 / 738827 * w9 -
    217776 / 738827 * x1 -
    756080 / 738827 * x2 -
    543088 / 738827 * x3 -
    601640 / 2216481 * x4 -
    3221192 / 2216481 * x8 -
    33735373217 / 1139927312376 * za -
    174939091327 / 1139927312376 * zb

set_option maxHeartbeats 15000000 in
-- Simultaneously eliminate the two genera in the 75 exact rational equations.
set_option maxRecDepth 16384 in
theorem five_three_twos (h : Quartic.FromFive) :
    defect topologicalPsiTheory 4 [0,6,3,2,2,2] = 0 := by
  let P := topologicalPsiTheory
  have hz := (Cubic.agreement_iff_pivot P).mpr (four_four h)
  have za : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (hz _)
  have zb : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (hz _)
  have a0 : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
  have a1 : defect P 4 [8,2,2] = 0 := (Tower.primitive P 4 le_rfl).symm.trans a0
  have a2 : defect P 4 [7,4] = 0 := seven_four h
  have a3 : defect P 4 [7,3,2] = 0 := seven_three_two h
  have a4 : defect P 4 [6,4,2] = 0 := six_four_two h
  have a5 : defect P 4 [6,3,3] = 0 := six_three_three h
  have a6 : defect P 4 [5,4,3] = 0 := five_four_three h
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,_,_,_⟩ := short_rows P h
  obtain ⟨w0,w1,w2,w3,w4,w5,_,w7,w8,w9,_,w11,w12,_⟩ := wide_rows P h
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10⟩ := last_rows P h
  change defect P 4 [0,6,3,2,2,2] = 0
  rw [sum₃ P]
  linear_combination
    10585784007008295349 / 8232808367160 * a1 +
    2309347750097556241 / 90560892038760 * a2 +
    70318538939 / 288142530 * a4 +
    5194956028157079282871 / 456426895875350400 * row411 P +
    601655291 / 3694135 * row414 P +
    1479523901764238497 / 164656167343200 * row421 P +
    1358521871 / 7388270 * row423 P +
    131160245620752819 / 18295129704800 * row430 P +
    735839538417 / 960475100 * row431 P +
    504 / 5 * row433 P +
    425914519 / 7388270 * row441 P +
    423013099545911839 / 1139927312376000 * row511 P +
    70852769110238653 / 113992731237600 * row521 P +
    1420235553 / 73882700 * row522 P +
    7419214127 / 73882700 * row531 P +
    18024363 / 1477654 * row532 P +
    1319767974 / 3694135 * row541 P +
    5594542422 / 3694135 * row550 P +
    126 * row551 P +
    71999560097444 / 8795735435 * t0 +
    88829835866569 / 1759147087 * t1 +
    13206581134107109 / 52774412610 * t10 +
    38728008818842903 / 96753089785 * t11 +
    24703684958076635 / 10554882522 * t12 +
    577473422567797 / 8795735435 * t2 +
    798563238715851 / 17591470870 * t4 +
    8082423709177811 / 52774412610 * t5 +
    3461409791514913 / 10554882522 * t6 +
    3144657743288929 / 21109765044 * t7 +
    13993782941560681 / 52774412610 * t9 +
    13696241706 / 9604751 * w1 +
    13025215854 / 48023755 * w11 +
    42838043766 / 48023755 * w5 +
    12348759024 / 48023755 * w7 +
    67978045212 / 48023755 * w8 +
    9380412 / 738827 * x0 +
    7 / 50 * x10 +
    171985038 / 3694135 * x2 +
    60701238 / 3694135 * x3 +
    674939 / 738827 * x8 +
    17999890024361 / 1266585902640 * za +
    144294508552537 / 2026537444224 * zb -
    6522818043367704181 / 6037392802584 * a0 -
    40997375074 / 28814253 * a3 -
    102288678227 / 384190040 * a5 -
    64181831819 / 192095020 * a6 -
    18094138067921503788067 / 1043261476286515200 * row410 P -
    1019417820727 / 1920950200 * row413 P -
    9497517197329236011687 / 912853791750700800 * row420 P -
    385867496957 / 960475100 * row422 P -
    84 / 5 * row424 P -
    1303241661 / 7388270 * row432 P -
    1374050718259 / 960475100 * row440 P -
    8735634430173430283 / 12539200436136000 * row510 P -
    15587499325265023 / 113992731237600 * row512 P -
    1189057911 / 73882700 * row513 P -
    113654754004403651 / 94993942698000 * row520 P -
    33477423 / 1477654 * row523 P -
    3331127408059373 / 4749697134900 * row530 P -
    10470485807 / 36941350 * row540 P -
    756 * row560 P -
    56121317129878 / 5277441261 * t3 -
    31394394936655303 / 19350617957 * t8 -
    188615693196 / 48023755 * w0 -
    140356776 / 3694135 * w12 -
    30900342942 / 48023755 * w2 -
    38536773534 / 48023755 * w3 -
    55438197696 / 48023755 * w4 -
    1695962184 / 9604751 * w9 -
    38075346 / 738827 * x1 -
    17826386 / 3694135 * x4 -
    13251617 / 7388270 * x5 -
    187619058 / 3694135 * x6 -
    57205302 / 738827 * x7 -
    71737335 / 738827 * x9

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
