import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFourthSolve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideTests

/-! The three remaining short genus-four pairings recovered from the four-point tests. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open WP.Analysis.DifferentialPolynomials

set_option maxHeartbeats 9000000 in
-- Simultaneously eliminate the two genera in the 52 exact rational equations.
set_option maxRecDepth 16384 in
theorem six_four_two (h : Quartic.FromFive) :
    defect topologicalPsiTheory 4 [6,4,2] = 0 := by
  let P := topologicalPsiTheory
  have hz := (Cubic.agreement_iff_pivot P).mpr (four_four h)
  have za : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (hz _)
  have zb : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (hz _)
  have a0 : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
  have a1 : defect P 4 [8,2,2] = 0 := (Tower.primitive P 4 le_rfl).symm.trans a0
  have a2 : defect P 4 [7,4] = 0 := seven_four h
  have a3 : defect P 4 [7,3,2] = 0 := seven_three_two h
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,_,_,_⟩ := short_rows P h
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := wide_rows P h
  change defect P 4 [6,4,2] = 0
  linear_combination
    2414379926879 / 19643250 * a0 +
    125124292913 / 1119665250 * a2 +
    426447380707073083 / 632028640320000 * row410 P +
    20987271361399991 / 79003580040000 * row420 P +
    1195121695573 / 100769872500 * row510 P +
    3454814129 / 337506750 * row512 P +
    134303 / 16625 * row522 P +
    36231 / 1750 * row531 P +
    525486 / 16625 * row540 P +
    156861666 / 5654875 * t1 +
    702562821272 / 17417015 * t11 +
    702819078 / 2083375 * t4 +
    1169100614344 / 87085075 * t8 +
    576 / 95 * w9 -
    372239194492 / 2850057 * a1 -
    65887 / 475 * a3 -
    21958375312211491 / 39501790020000 * row411 P -
    196218 / 2375 * row413 P -
    1570875014963 / 2850057000 * row421 P -
    132036 / 2375 * row422 P -
    44248156627 / 39584125 * row430 P -
    63054 / 2375 * row431 P -
    7272 / 2375 * row440 P -
    2126715341257 / 128252565000 * row511 P -
    153777 / 33250 * row513 P -
    124968537629 / 21375427500 * row520 P -
    35824118473 / 1832179500 * row521 P -
    7269824107 / 122145300 * row530 P -
    518319659 / 5654875 * t0 -
    58524746384 / 16964625 * t10 -
    153066535024 / 3392925 * t12 -
    29063044504 / 39584125 * t2 -
    9928817158 / 16964625 * t3 -
    147031663948 / 118752375 * t5 -
    6585156682 / 16964625 * t6 -
    592024315688 / 118752375 * t7 -
    63645627968 / 16964625 * t9 -
    1135584 / 475 * w0 -
    281088 / 475 * w1 -
    22896 / 475 * w10 -
    5184 / 475 * w11 -
    1152 / 95 * w12 -
    384 / 475 * w13 -
    89424 / 475 * w2 -
    549072 / 3325 * w3 -
    96336 / 475 * w4 -
    576 / 19 * w5 -
    638208 / 3325 * w6 -
    11664 / 95 * w7 -
    1872 / 475 * w8 -
    518319659 / 3257208000 * za -
    191155367 / 240004800 * zb

set_option maxHeartbeats 9000000 in
-- Simultaneously eliminate the two genera in the 52 exact rational equations.
set_option maxRecDepth 16384 in
theorem six_three_three (h : Quartic.FromFive) :
    defect topologicalPsiTheory 4 [6,3,3] = 0 := by
  let P := topologicalPsiTheory
  have hz := (Cubic.agreement_iff_pivot P).mpr (four_four h)
  have za : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (hz _)
  have zb : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (hz _)
  have a0 : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
  have a1 : defect P 4 [8,2,2] = 0 := (Tower.primitive P 4 le_rfl).symm.trans a0
  have a2 : defect P 4 [7,4] = 0 := seven_four h
  have a3 : defect P 4 [7,3,2] = 0 := seven_three_two h
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,_,_,_⟩ := short_rows P h
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := wide_rows P h
  change defect P 4 [6,3,3] = 0
  linear_combination
    493943911865 / 2850057 * a1 +
    9447824603 / 186610875 * a2 +
    79318 / 475 * a3 +
    15390575855649787 / 19750895010000 * row411 P +
    242352 / 2375 * row413 P +
    359528932547 / 475009500 * row421 P +
    164604 / 2375 * row422 P +
    695589546361 / 475009500 * row430 P +
    72156 / 2375 * row431 P +
    13008 / 2375 * row440 P +
    3003571682423 / 128252565000 * row511 P +
    13377 / 2375 * row513 P +
    368324943779 / 12825256500 * row521 P +
    14873595269 / 213754275 * row530 P +
    1026550876 / 5654875 * t0 +
    2105700376 / 5654875 * t1 +
    106466755876 / 16964625 * t10 +
    251949484436 / 3392925 * t12 +
    57468277256 / 39584125 * t2 +
    12568454912 / 16964625 * t3 +
    312796840772 / 118752375 * t5 +
    48517372748 / 16964625 * t6 +
    857957703382 / 118752375 * t7 +
    113270664052 / 16964625 * t9 +
    1382976 / 475 * w0 +
    354672 / 475 * w1 +
    28224 / 475 * w10 +
    5616 / 475 * w11 +
    1248 / 95 * w12 +
    416 / 475 * w13 +
    120816 / 475 * w2 +
    673488 / 3325 * w3 +
    114624 / 475 * w4 +
    624 / 19 * w5 +
    791712 / 3325 * w6 +
    14688 / 95 * w7 +
    3168 / 475 * w8 +
    256637719 / 814302000 * za +
    47263151 / 30000600 * zb -
    1591192548103 / 9821625 * a0 -
    27935001877116071 / 28728574560000 * row410 P -
    16171083150457787 / 39501790020000 * row420 P -
    3529808786426 / 176347276875 * row510 P -
    9380361887 / 675013500 * row512 P -
    8678162636 / 5343856875 * row520 P -
    170092 / 16625 * row522 P -
    22867 / 875 * row531 P -
    626704 / 16625 * row540 P -
    811847935288 / 17417015 * t11 -
    95558892 / 2083375 * t4 -
    2458164938216 / 87085075 * t8 -
    624 / 95 * w9

set_option maxHeartbeats 9000000 in
-- Simultaneously eliminate the two genera in the 52 exact rational equations.
set_option maxRecDepth 16384 in
theorem five_four_three (h : Quartic.FromFive) :
    defect topologicalPsiTheory 4 [5,4,3] = 0 := by
  let P := topologicalPsiTheory
  have hz := (Cubic.agreement_iff_pivot P).mpr (four_four h)
  have za : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (hz _)
  have zb : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (hz _)
  have a0 : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
  have a1 : defect P 4 [8,2,2] = 0 := (Tower.primitive P 4 le_rfl).symm.trans a0
  have a2 : defect P 4 [7,4] = 0 := seven_four h
  have a3 : defect P 4 [7,3,2] = 0 := seven_three_two h
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,_,_,_⟩ := short_rows P h
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := wide_rows P h
  change defect P 4 [5,4,3] = 0
  linear_combination
    4685889278651 / 19643250 * a0 +
    42557040274917491 / 28728574560000 * row410 P +
    12651204187299301 / 19750895010000 * row420 P +
    22625708502059 / 705389107500 * row510 P +
    3987793147 / 192861000 * row512 P +
    42118298456 / 5343856875 * row520 P +
    246532 / 16625 * row522 P +
    65039 / 1750 * row531 P +
    853684 / 16625 * row540 P +
    1153755228028 / 17417015 * t11 +
    4147072612436 / 87085075 * t8 +
    864 / 95 * w9 -
    1459337133367 / 5700114 * a1 -
    26370019517 / 124407250 * a2 -
    115978 / 475 * a3 -
    11605126746680801 / 9875447505000 * row411 P -
    348192 / 2375 * row413 P -
    89911710527 / 79168250 * row421 P -
    234534 / 2375 * row422 P -
    2042944409837 / 950019000 * row430 P -
    99426 / 2375 * row431 P -
    26868 / 2375 * row440 P -
    9094394199241 / 256505130000 * row511 P -
    265863 / 33250 * row513 P -
    1135491180343 / 25650513000 * row521 P -
    83395486421 / 855017100 * row530 P -
    1703185471 / 5654875 * t0 -
    4289756146 / 5654875 * t1 -
    176183901946 / 16964625 * t10 -
    400289253806 / 3392925 * t12 -
    95610533876 / 39584125 * t2 -
    18508958702 / 16964625 * t3 -
    290983368 / 2083375 * t4 -
    529007053562 / 118752375 * t5 -
    92657476808 / 16964625 * t6 -
    1322722410997 / 118752375 * t7 -
    185385808192 / 16964625 * t9 -
    1963296 / 475 * w0 -
    510552 / 475 * w1 -
    41184 / 475 * w10 -
    7776 / 475 * w11 -
    1728 / 95 * w12 -
    576 / 475 * w13 -
    182016 / 475 * w2 -
    946728 / 3325 * w3 -
    165024 / 475 * w4 -
    864 / 19 * w5 -
    1135152 / 3325 * w6 -
    4320 / 19 * w7 -
    5088 / 475 * w8 -
    1703185471 / 3257208000 * za -
    628711213 / 240004800 * zb

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
