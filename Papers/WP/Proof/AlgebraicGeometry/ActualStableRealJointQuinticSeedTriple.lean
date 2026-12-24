import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSeedPair

/-! Genus-four string sums from the mixed rows of the fifth genus. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

set_option maxHeartbeats 22000000 in
-- Elimination in the two measured kernels and the actual split equations.
set_option maxRecDepth 16384 in
theorem read_7_3_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [7,3,2] +
      defect P 4 [8,2,2] +
      8 * defect P 4 [8,3] = 0 := by
  have a : defect P 4 [10] = 0 := sub_eq_zero.mpr (single P 4 (by decide))
  have b : defect P 4 [9,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 9 1 (.inr (by decide))))
  have z : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  have z₃ : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,_,t11,_,t13,_,t15⟩ := short_five P h
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := wide_discrepancies P
  obtain ⟨rw0,rw1,rw2,rw3,rw4,rw5,rw6,rw7,rw8,rw9,rw10,rw11,rw12,rw13⟩ := four_mixed h
  rw [rw0] at w0
  rw [rw1] at w1
  rw [rw2] at w2
  rw [rw3] at w3
  rw [rw4] at w4
  rw [rw5] at w5
  rw [rw6] at w6
  rw [rw7] at w7
  rw [rw8] at w8
  rw [rw9] at w9
  rw [rw10] at w10
  rw [rw11] at w11
  rw [rw12] at w12
  rw [rw13] at w13
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,_⟩ := long_discrepancies P
  obtain ⟨rx0,rx1,rx2,rx3,rx4,rx5,rx6,rx7,rx8,rx9,rx10,_⟩ := five_mixed h
  rw [rx0] at x0
  rw [rx1] at x1
  rw [rx2] at x2
  rw [rx3] at x3
  rw [rx4] at x4
  rw [rx5] at x5
  rw [rx6] at x6
  rw [rx7] at x7
  rw [rx8] at x8
  rw [rx9] at x9
  rw [rx10] at x10
  linear_combination (norm := (simp only [a,b]; ring1))
    2320967002206364447 / 890432365960756080 * row412 P +
    465269046450 / 8413004213537 * row414 P +
    276884622813490811527 / 26119349401515511680 * row420 P +
    287580844009493123 / 890432365960756080 * row421 P +
    520122682950 / 8413004213537 * row423 P +
    531598617050469301 / 296810788653585360 * row430 P +
    251665348350 / 8413004213537 * row432 P +
    645694247250 / 8413004213537 * row441 P +
    162690741792790208257 / 685632921789782181600 * row510 P +
    3721214252121691 / 95403467781509580 * row512 P +
    37461219072894696209 / 93495398425879388400 * row520 P +
    14533813901477 / 2650096327264155 * row522 P +
    69866613743670757 / 222608091490189020 * row530 P +
    3244266506611 / 80305949311035 * row531 P +
    28877369437358 / 883365442421385 * row540 P +
    12657627285080815232 / 22673046355482215 * t11 +
    124901362847814176 / 22673046355482215 * t8 +
    13210514477856 / 8413004213537 * w2 +
    26313303643608 / 58891029494759 * w3 +
    1102192834080 / 8413004213537 * w9 +
    21005744500 / 8413004213537 * x4 +
    3085524000 / 8413004213537 * x6 +
    156421395000 / 8413004213537 * x7 +
    78254144800 / 8413004213537 * x8 -
    16343540177626816961167 / 77736158933081880 * a -
    7917025656542620649081 / 326491867518943896 * b -
    375497938110094117 / 40811483439867987 * read_7_4 P h -
    14825811445067503823 / 163245933759471948 * read_8_3 P h -
    108227801468847 / 168260084270740 * row413 P -
    40407659473547 / 84130042135370 * row422 P -
    41339575732891 / 168260084270740 * row431 P -
    5453513938872 / 42065021067685 * row440 P -
    23834778607029551759 / 186990796851758776800 * row511 P -
    37410428343353 / 883365442421385 * row513 P -
    58854423993301313 / 333912137235283530 * row521 P -
    19922859450 / 1201857744791 * row523 P -
    56951197550 / 1201857744791 * row532 P -
    125574133100 / 1201857744791 * row541 P -
    383621751500 / 1201857744791 * row550 P -
    2310690804330233 / 824474412926626 * t0 -
    5312519579838263 / 412237206463313 * t1 -
    40446552753427209584 / 22673046355482215 * t13 -
    32016717269896786024 / 4534609271096443 * t15 -
    28328409248098856 / 1236711619389939 * t2 -
    1998860997004495 / 412237206463313 * t3 -
    5224882687449945 / 412237206463313 * t4 -
    951119817939616 / 412237206463313 * t5 -
    1736155104742903 / 25239012640611 * t6 -
    3894820925941413 / 58891029494759 * t7 -
    26887643019873688 / 176673088484277 * t9 -
    157140628713584 / 8413004213537 * w0 -
    1589683186664 / 1201857744791 * w1 -
    2805814245216 / 8413004213537 * w10 -
    588844080144 / 8413004213537 * w11 -
    371050253760 / 8413004213537 * w12 -
    21264947344 / 8413004213537 * w13 -
    16404204880416 / 8413004213537 * w4 -
    3448582167600 / 8413004213537 * w5 -
    52658527775008 / 58891029494759 * w6 -
    6155283268560 / 8413004213537 * w7 -
    675177422112 / 8413004213537 * w8 -
    226396099800 / 8413004213537 * x0 -
    12678213600 / 8413004213537 * x1 -
    328482484200 / 8413004213537 * x10 -
    91861399500 / 8413004213537 * x2 -
    11537666400 / 8413004213537 * x3 -
    5251436125 / 8413004213537 * x5 -
    433444541400 / 8413004213537 * x9 -
    74775118444412431 / 7123458927686048640 * z -
    35260481661089555 / 1424691785537209728 * z₃

theorem value_read_7_3_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [0,8,3,2] = 0 := by
  have lower : defect P 4 [0,8,3,2] =
      defect P 4 [7,3,2] +
      defect P 4 [8,2,2] +
      8 * defect P 4 [8,3] := by
    rw [descend]
    norm_num [Finset.sum_range_succ,
      last_one P [8,3] [8,3,1] (by decide)]
  rw [lower]
  exact read_7_3_2 P h

set_option maxHeartbeats 22000000 in
-- Elimination in the two measured kernels and the actual split equations.
set_option maxRecDepth 16384 in
theorem read_6_4_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [6,4,2] +
      defect P 4 [7,3,2] +
      8 * defect P 4 [7,4] = 0 := by
  have a : defect P 4 [10] = 0 := sub_eq_zero.mpr (single P 4 (by decide))
  have b : defect P 4 [9,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 9 1 (.inr (by decide))))
  have z : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  have z₃ : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,_,t11,_,t13,_,t15⟩ := short_five P h
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := wide_discrepancies P
  obtain ⟨rw0,rw1,rw2,rw3,rw4,rw5,rw6,rw7,rw8,rw9,rw10,rw11,rw12,rw13⟩ := four_mixed h
  rw [rw0] at w0
  rw [rw1] at w1
  rw [rw2] at w2
  rw [rw3] at w3
  rw [rw4] at w4
  rw [rw5] at w5
  rw [rw6] at w6
  rw [rw7] at w7
  rw [rw8] at w8
  rw [rw9] at w9
  rw [rw10] at w10
  rw [rw11] at w11
  rw [rw12] at w12
  rw [rw13] at w13
  linear_combination (norm := (simp only [a,b]; ring1))
    2220231407 / 1536150 * read_7_4 P h +
    1581936056 / 768075 * read_8_3 P h +
    331227577 / 1396500 * row412 P +
    251176337 / 931000 * row421 P +
    2170337 / 299250 * row512 P +
    134303 / 16625 * row522 P +
    36231 / 1750 * row531 P +
    525486 / 16625 * row540 P +
    6540651 / 23275 * t0 +
    52689702 / 23275 * t1 +
    61503377832 / 1280125 * t11 +
    156254301216 / 1280125 * t13 +
    107119318176 / 256025 * t15 +
    52303368 / 23275 * t2 +
    11979162 / 4655 * t4 +
    28788084 / 23275 * t5 +
    5598294 / 475 * t6 +
    33787104 / 3325 * t9 +
    576 / 95 * w9 +
    3290293 / 22344000 * z +
    2179489 / 893760 * z₃ -
    49568337237 / 66500 * a -
    3503489939321 / 3072300 * b -
    65412 / 475 * read_7_3_2 P h -
    196218 / 2375 * row413 P -
    23412410099 / 737352000 * row420 P -
    132036 / 2375 * row422 P -
    102656509 / 465500 * row430 P -
    63054 / 2375 * row431 P -
    7272 / 2375 * row440 P -
    5950152871 / 358435000 * row510 P -
    434148611 / 73316250 * row511 P -
    153777 / 33250 * row513 P -
    4778047703 / 73316250 * row520 P -
    11668189 / 4189500 * row521 P -
    9149933 / 73500 * row530 P -
    1567878 / 4655 * t3 -
    5026788 / 3325 * t7 -
    13976454024 / 1280125 * t8 -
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
    1872 / 475 * w8

theorem value_read_6_4_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [0,7,4,2] = 0 := by
  have lower : defect P 4 [0,7,4,2] =
      defect P 4 [6,4,2] +
      defect P 4 [7,3,2] +
      8 * defect P 4 [7,4] := by
    rw [descend]
    norm_num [Finset.sum_range_succ,
      last_one P [7,4] [7,4,1] (by decide)]
  rw [lower]
  exact read_6_4_2 P h

set_option maxHeartbeats 22000000 in
-- Elimination in the two measured kernels and the actual split equations.
set_option maxRecDepth 16384 in
theorem read_6_3_3 (P : PsiTheory) (h : Seed) :
    defect P 4 [6,3,3] +
      2 * defect P 4 [7,3,2] = 0 := by
  have a : defect P 4 [10] = 0 := sub_eq_zero.mpr (single P 4 (by decide))
  have b : defect P 4 [9,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 9 1 (.inr (by decide))))
  have z : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  have z₃ : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,_,t11,_,t13,_,t15⟩ := short_five P h
  obtain ⟨w0,w1,w2,w3,w4,_,w6,w7,w8,_,w10,_,_,_⟩ := wide_discrepancies P
  obtain ⟨rw0,rw1,rw2,rw3,rw4,_,rw6,rw7,rw8,_,rw10,_,_,_⟩ := four_mixed h
  rw [rw0] at w0
  rw [rw1] at w1
  rw [rw2] at w2
  rw [rw3] at w3
  rw [rw4] at w4
  rw [rw6] at w6
  rw [rw7] at w7
  rw [rw8] at w8
  rw [rw10] at w10
  linear_combination (norm := (simp only [a,b]; ring1))
    99 / 5 * read_7_3_2 P h +
    627 / 50 * row413 P +
    46901263 / 313600 * row420 P +
    227 / 25 * row422 P +
    4566661 / 58800 * row430 P +
    81 / 50 * row431 P +
    54 / 25 * row440 P +
    320125039 / 45276000 * row510 P +
    871 / 1400 * row513 P +
    192610457 / 9261000 * row520 P +
    6072443 / 176400 * row530 P +
    19135038 / 13475 * t8 +
    1608 / 5 * w0 +
    528 / 5 * w1 +
    36 / 5 * w10 +
    252 / 5 * w2 +
    828 / 35 * w3 +
    108 / 5 * w4 +
    1056 / 35 * w6 +
    108 / 5 * w7 +
    12 / 5 * w8 -
    80346978039 / 30800 * a -
    6596198473 / 129360 * b -
    13 / 12 * read_6_4_2 P h -
    29843393 / 64680 * read_7_4 P h -
    2760811 / 1617 * read_8_3 P h -
    3907313 / 176400 * row412 P -
    21845279 / 352800 * row421 P -
    614029 / 2315250 * row511 P -
    42653 / 37800 * row512 P -
    802919 / 529200 * row521 P -
    3107 / 2100 * row522 P -
    741 / 200 * row531 P -
    1209 / 350 * row540 P -
    100269 / 980 * t0 -
    345397 / 490 * t1 -
    108174534 / 13475 * t11 -
    649362792 / 13475 * t13 -
    522587832 / 2695 * t15 -
    200902 / 245 * t2 -
    7943 / 490 * t3 -
    385983 / 490 * t4 -
    51363 / 245 * t5 -
    35893 / 10 * t6 -
    1209 / 35 * t7 -
    149708 / 35 * t9 -
    494233 / 2822400 * z -
    502073 / 564480 * z₃

theorem value_read_6_3_3 (P : PsiTheory) (h : Seed) :
    defect P 4 [0,7,3,3] = 0 := by
  have lower : defect P 4 [0,7,3,3] =
      defect P 4 [6,3,3] +
      2 * defect P 4 [7,3,2] := by
    rw [descend]
    norm_num [Finset.sum_range_succ,
      defect_perm P 4 [7,2,3] [7,3,2] (by decide)]
    ring
  rw [lower]
  exact read_6_3_3 P h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
