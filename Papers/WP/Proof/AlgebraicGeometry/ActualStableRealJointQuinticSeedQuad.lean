import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSeedTriple

/-! Genus-four string sums from the mixed rows of the fifth genus. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

set_option maxHeartbeats 22000000 in
-- Elimination in the two measured kernels and the actual split equations.
set_option maxRecDepth 16384 in
theorem read_6_3_2_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [6,3,2,2] +
      defect P 4 [7,2,2,2] +
      18 * defect P 4 [7,3,2] = 0 := by
  have a : defect P 4 [10] = 0 := sub_eq_zero.mpr (single P 4 (by decide))
  have b : defect P 4 [9,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 9 1 (.inr (by decide))))
  have z : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  have z₃ : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,_,t11,_,t13,_,t15⟩ := short_five P h
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,_,w11,w12,_⟩ := wide_discrepancies P
  obtain ⟨rw0,rw1,rw2,rw3,rw4,rw5,rw6,rw7,rw8,rw9,_,rw11,rw12,_⟩ := four_mixed h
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
  rw [rw11] at w11
  rw [rw12] at w12
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,_,_⟩ := long_discrepancies P
  obtain ⟨rx0,rx1,rx2,rx3,rx4,rx5,rx6,rx7,rx8,rx9,_,_⟩ := five_mixed h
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
  linear_combination (norm := (simp only [a,b]; ring1))
    10453456 / 2216481 * read_6_3_3 P h +
    31087216 / 6649443 * read_6_4_2 P h +
    659916780043 / 6516454140 * row412 P +
    2173548 / 738827 * row414 P +
    515275225834013 / 1720343892960 * row420 P +
    144232054489 / 3258227070 * row421 P +
    582244 / 738827 * row423 P +
    6735609989 / 434430276 * row430 P +
    23070617372699 / 4105366108200 * row510 P +
    10070023223 / 4189149090 * row512 P +
    14041127219899 / 2052683054100 * row520 P +
    661034972 / 232730505 * row522 P +
    32555503409 / 9774681210 * row530 P +
    128864203 / 11082405 * row531 P +
    817180 / 738827 * row532 P +
    1483143688 / 77576835 * row540 P +
    4406584 / 738827 * row541 P +
    16561272 / 738827 * row550 P +
    20904853632 / 36202523 * t5 +
    5357938300 / 5171789 * t7 +
    2085888 / 738827 * w11 +
    971264 / 738827 * w12 +
    14262752 / 738827 * w5 +
    8594208 / 738827 * w7 +
    13813184 / 738827 * w8 +
    553800 / 738827 * x0 +
    368888 / 738827 * x2 +
    32448 / 738827 * x3 +
    71942 / 2216481 * x5 +
    896512007 / 39098724840 * z -
    3551872740303849 / 568896790 * a -
    5894729479186645 / 7168099554 * b -
    19039904 / 738827 * read_7_3_2 P h -
    385303739081 / 3584049777 * read_7_4 P h -
    8285217870757 / 3584049777 * read_8_3 P h -
    102778163 / 3694135 * row413 P -
    81803661 / 3694135 * row422 P -
    7869399 / 3694135 * row431 P -
    707772 / 738827 * row432 P -
    33871676 / 11082405 * row440 P -
    2644980 / 738827 * row441 P -
    5191281809363 / 1368455369400 * row511 P -
    119031653 / 77576835 * row513 P -
    7264244546 / 2932404363 * row521 P -
    132860 / 738827 * row523 P -
    2964376220 / 36202523 * t0 -
    51635421968 / 108607569 * t1 -
    16921546927792 / 1991138765 * t11 -
    36753215199376 / 1991138765 * t13 -
    82339893619776 / 398227753 * t15 -
    64834442816 / 108607569 * t2 -
    29096860312 / 108607569 * t3 -
    19996371772 / 36202523 * t4 -
    3455860876 / 2216481 * t6 -
    13570828444576 / 1991138765 * t8 -
    36523039072 / 15515367 * t9 -
    560247584 / 738827 * w0 -
    108724688 / 738827 * w1 -
    44736384 / 738827 * w2 -
    646797360 / 5171789 * w3 -
    13323072 / 738827 * w4 -
    286231936 / 5171789 * w6 -
    3905440 / 738827 * w9 -
    781560 / 738827 * x1 -
    287768 / 2216481 * x4 -
    553488 / 738827 * x6 -
    933400 / 738827 * x7 -
    1102400 / 2216481 * x8 -
    569400 / 738827 * x9 -
    10327587517 / 15639489936 * z₃

theorem value_read_6_3_2_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [0,7,3,2,2] = 0 := by
  have lower : defect P 4 [0,7,3,2,2] =
      defect P 4 [6,3,2,2] +
      defect P 4 [7,2,2,2] +
      18 * defect P 4 [7,3,2] := by
    rw [descend]
    norm_num [Finset.sum_range_succ,
      defect_perm P 4 [7,3,1,2] [7,3,2,1] (by decide),
      last_one P [7,3,2] [7,3,2,1] (by decide)]
    ring
  rw [lower]
  exact read_6_3_2_2 P h

set_option maxHeartbeats 22000000 in
-- Elimination in the two measured kernels and the actual split equations.
set_option maxRecDepth 16384 in
theorem read_5_4_3 (P : PsiTheory) (h : Seed) :
    defect P 4 [5,4,3] +
      defect P 4 [6,3,3] +
      defect P 4 [6,4,2] = 0 := by
  have a : defect P 4 [10] = 0 := sub_eq_zero.mpr (single P 4 (by decide))
  have b : defect P 4 [9,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 9 1 (.inr (by decide))))
  have z : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  have z₃ : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,_,t11,_,t13,_,t15⟩ := short_five P h
  obtain ⟨w0,w1,_,w3,_,_,w6,_,_,_,_,_,_,_⟩ := wide_discrepancies P
  obtain ⟨rw0,rw1,_,rw3,_,_,rw6,_,_,_,_,_,_,_⟩ := four_mixed h
  rw [rw0] at w0
  rw [rw1] at w1
  rw [rw3] at w3
  rw [rw6] at w6
  linear_combination (norm := (simp only [a,b]; ring1))
    217143119 / 7056 * b +
    1 / 3 * read_6_4_2 P h +
    12 / 5 * row413 P +
    161540479 / 18627840 * row420 P +
    14 / 5 * row422 P +
    249307 / 23520 * row430 P +
    6 / 5 * row431 P +
    13450541 / 18110400 * row510 P +
    2087059 / 14817600 * row511 P +
    13 / 70 * row513 P +
    3927391 / 1481760 * row520 P +
    16445 / 3528 * row530 P +
    138216 / 2695 * t11 +
    96 * w0 +
    24 * w1 +
    72 / 7 * w3 +
    48 / 7 * w6 -
    455992599 / 6160 * a -
    1 * read_6_3_3 P h -
    1 * read_7_3_2 P h -
    1588547 / 19404 * read_7_4 P h -
    7492979 / 38808 * read_8_3 P h -
    516139 / 70560 * row412 P -
    98263 / 7840 * row421 P -
    12 / 5 * row440 P -
    247 / 945 * row512 P -
    7657 / 52920 * row521 P -
    26 / 105 * row522 P -
    13 / 10 * row531 P -
    104 / 35 * row540 P -
    1989 / 196 * t0 -
    5967 / 98 * t1 -
    18978492 / 2695 * t13 -
    8632572 / 539 * t15 -
    4342 / 49 * t2 -
    663 / 98 * t3 -
    7059 / 98 * t4 -
    312 / 49 * t5 -
    715 / 2 * t6 -
    1053 / 14 * t7 -
    86892 / 2695 * t8 -
    3380 / 7 * t9 -
    2213 / 112896 * z -
    10673 / 112896 * z₃

theorem value_read_5_4_3 (P : PsiTheory) (h : Seed) :
    defect P 4 [0,6,4,3] = 0 := by
  have lower : defect P 4 [0,6,4,3] =
      defect P 4 [5,4,3] +
      defect P 4 [6,3,3] +
      defect P 4 [6,4,2] := by
    rw [descend]
    norm_num [Finset.sum_range_succ]
  rw [lower]
  exact read_5_4_3 P h

set_option maxHeartbeats 22000000 in
-- Elimination in the two measured kernels and the actual split equations.
set_option maxRecDepth 16384 in
theorem read_5_3_3_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [5,3,3,2] +
      2 * defect P 4 [6,3,2,2] +
      9 * defect P 4 [6,3,3] = 0 := by
  have a : defect P 4 [10] = 0 := sub_eq_zero.mpr (single P 4 (by decide))
  have b : defect P 4 [9,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 9 1 (.inr (by decide))))
  have z : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  have z₃ : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,_,t11,_,t13,_,t15⟩ := short_five P h
  obtain ⟨w0,w1,w2,w3,w4,w5,_,w7,w8,w9,_,w11,w12,_⟩ := wide_discrepancies P
  obtain ⟨rw0,rw1,rw2,rw3,rw4,rw5,_,rw7,rw8,rw9,_,rw11,rw12,_⟩ := four_mixed h
  rw [rw0] at w0
  rw [rw1] at w1
  rw [rw2] at w2
  rw [rw3] at w3
  rw [rw4] at w4
  rw [rw5] at w5
  rw [rw7] at w7
  rw [rw8] at w8
  rw [rw9] at w9
  rw [rw11] at w11
  rw [rw12] at w12
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,_,_,_⟩ := long_discrepancies P
  obtain ⟨rx0,rx1,rx2,rx3,rx4,rx5,rx6,rx7,rx8,_,_,_⟩ := five_mixed h
  rw [rx0] at x0
  rw [rx1] at x1
  rw [rx2] at x2
  rw [rx3] at x3
  rw [rx4] at x4
  rw [rx5] at x5
  rw [rx6] at x6
  rw [rx7] at x7
  rw [rx8] at x8
  linear_combination (norm := (simp only [a,b]; ring1))
    123884 / 9855 * read_6_4_2 P h +
    1150406597 / 8278200 * row412 P +
    3952 / 365 * row414 P +
    975485173273 / 728481600 * row420 P +
    400822 / 16425 * row422 P +
    1135857323 / 2759400 * row430 P +
    55286 / 5475 * row431 P +
    272885628223 / 6374214000 * row510 P +
    1794 / 1825 * row512 P +
    3887 / 5475 * row513 P +
    31016450621 / 289737000 * row520 P +
    8658 / 1825 * row522 P +
    37336741 / 229950 * row530 P +
    38623 / 16425 * row531 P +
    1456 / 219 * row532 P +
    22568 / 1095 * row541 P +
    74984 / 1095 * row550 P +
    22058608 / 7665 * t5 +
    4476082 / 1095 * t7 +
    133952 / 365 * w0 +
    16128 / 73 * w1 +
    2352 / 365 * w11 +
    4256 / 365 * w12 +
    30688 / 365 * w5 +
    21952 / 365 * w7 +
    51968 / 1095 * w8 +
    312 / 73 * x0 +
    312 / 365 * x2 +
    208 / 1095 * x5 -
    3499876235159 / 144540 * a -
    662005668757 / 337260 * b -
    13068 / 365 * read_5_4_3 P h -
    1373 / 365 * read_6_3_2_2 P h -
    13796 / 657 * read_6_3_3 P h -
    211792 / 1095 * read_7_3_2 P h -
    750060139 / 252945 * read_7_4 P h -
    2417990269 / 168630 * read_8_3 P h -
    153358 / 5475 * row413 P -
    414703711 / 1655640 * row421 P -
    1664 / 365 * row423 P -
    208 / 365 * row432 P -
    427352 / 5475 * row440 P -
    624 / 73 * row441 P -
    5015978539 / 579474000 * row511 P -
    2695199 / 229950 * row521 P -
    288236 / 16425 * row540 P -
    4597307 / 7665 * t0 -
    81798574 / 22995 * t1 -
    1340126112 / 28105 * t11 -
    7494860048 / 28105 * t13 -
    8543184 / 7 * t15 -
    36880376 / 7665 * t2 -
    21664526 / 22995 * t3 -
    11146382 / 2555 * t4 -
    18523414 / 1095 * t6 -
    1023260368 / 28105 * t8 -
    22696544 / 1095 * t9 -
    140896 / 365 * w2 -
    84672 / 365 * w3 -
    18368 / 365 * w4 -
    2016 / 73 * w9 -
    312 / 73 * x1 -
    208 / 365 * x3 -
    832 / 1095 * x4 -
    832 / 365 * x6 -
    312 / 73 * x7 -
    728 / 219 * x8 -
    797521 / 7358400 * z -
    1535833 / 294336 * z₃

theorem value_read_5_3_3_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [0,6,3,3,2] = 0 := by
  have lower : defect P 4 [0,6,3,3,2] =
      defect P 4 [5,3,3,2] +
      2 * defect P 4 [6,3,2,2] +
      9 * defect P 4 [6,3,3] := by
    rw [descend]
    norm_num [Finset.sum_range_succ,
      defect_perm P 4 [6,2,3,2] [6,3,2,2] (by decide),
      last_one P [6,3,3] [6,3,3,1] (by decide)]
    ring
  rw [lower]
  exact read_5_3_3_2 P h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
