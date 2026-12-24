import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineTests
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineSample
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineDegrees

/-! Exact elimination using fifteen integer evaluations of the characteristic. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

set_option maxHeartbeats 24000000 in
-- Simultaneous normalization of the thirty kernel products at fifteen integer arguments.
set_option maxRecDepth 8192 in
theorem solve (v : List ℕ → ℝ) (hf : Fixed v) (hs : System v)
    (he : ∀ x y, evaluate v x y = 0) :
    v [2,2,2,2,2,2,2,2,2] = 0 ∧
    v [2,2,2,2,2,2,2,3] = 0 ∧
    v [2,2,2,2,2,2,4] = 0 ∧
    v [2,2,2,2,2,3,3] = 0 ∧
    v [2,2,2,2,2,5] = 0 ∧
    v [2,2,2,2,3,4] = 0 ∧
    v [2,2,2,2,6] = 0 ∧
    v [2,2,2,3,3,3] = 0 ∧
    v [2,2,2,3,5] = 0 ∧
    v [2,2,2,4,4] = 0 ∧
    v [2,2,2,7] = 0 ∧
    v [2,2,3,3,4] = 0 ∧
    v [2,2,3,6] = 0 ∧
    v [2,2,4,5] = 0 ∧
    v [2,2,8] = 0 ∧
    v [2,3,3,3,3] = 0 ∧
    v [2,3,3,5] = 0 ∧
    v [2,3,4,4] = 0 ∧
    v [2,3,7] = 0 ∧
    v [2,4,6] = 0 ∧
    v [2,5,5] = 0 ∧
    v [2,9] = 0 ∧
    v [3,3,3,4] = 0 ∧
    v [3,3,6] = 0 ∧
    v [3,4,5] = 0 ∧
    v [3,8] = 0 ∧
    v [4,4,4] = 0 ∧
    v [4,7] = 0 ∧
    v [5,6] = 0 ∧
    v [10] = 0 := by
  obtain ⟨p0,p1,p2,p3,p21,p29⟩ := hf
  obtain ⟨s25,s27,s18,s19,s23,s12,s24,s16,s8⟩ := hs
  have p25 : v [3,8] = 0 := by
    linear_combination
      s25 - p21
  have p27 : v [4,7] = 0 := by
    linear_combination
      s27 - p25
  have p18 : v [2,2,8] + v [2,3,7] = 0 := by
    linear_combination
      s18 - 8 * p25
  have p19 : -v [2,2,8] + v [2,4,6] = 0 := by
    linear_combination
      s19 - 8 * p27 - p18
  have p23 : -2 * v [2,2,8] + v [3,3,6] = 0 := by
    linear_combination
      s23 - 2 * p18
  have p12 : v [2,2,2,7] + v [2,2,3,6] - 18 * v [2,2,8] = 0 := by
    linear_combination
      s12 - 18 * p18
  have p24 : 3 * v [2,2,8] + v [3,4,5] = 0 := by
    linear_combination
      s24 - p19 - p23
  have p16 : -2 * v [2,2,2,7] + 54 * v [2,2,8] + v [2,3,3,5] = 0 := by
    linear_combination
      s16 - 9 * p23 - 2 * p12
  have p8 : v [2,2,2,2,6] + v [2,2,2,3,5] - 30 * v [2,2,2,7] + 540 * v [2,2,8] = 0 := by
    linear_combination
      s8 - 30 * p12
  have q22 := he 6 0
  norm_num [evaluate,factor,recK,Nat.factorial] at q22
  have p22 : -6 * v [2,2,8] + v [3,3,3,4] + (2 / 3) * v [4,4,4] = 0 := by
    linear_combination
      -(1 / 432) * q22 + 160 * p29 + 24 * p25 + 10 * p27 + 3 * p23
  have q14 := he 4 0
  norm_num [evaluate,factor,recK,Nat.factorial] at q14
  have p14 : v [2,2,8] - (1 / 9) * v [4,4,4] = 0 := by
    linear_combination
      (1 / 256) * q14 - 35 * p29 - 3 * p25 - p27 + p24 + (1 / 3) * p22
  have q28 := he (-1) 0
  norm_num [evaluate,factor,recK,Nat.factorial] at q28
  have p28 : v [5,6] = 0 := by
    linear_combination
      -(1 / 210) * q28 + (5666 / 21) * p29 - (162 / 35) * p25 -
      (157 / 105) * p27 + (1 / 14) * p23 +
      (1 / 15) * p24 - (1 / 630) * p22 - (1 / 15) * p14
  have q26 := he 3 3
  norm_num [evaluate,factor,recK,Nat.factorial] at q26
  have p26 : -(3 / 40) * v [2,2,2,2,2,5] + (3 / 8) * v [2,2,2,2,6] - (1 / 4) * v [2,2,2,4,4] -
        2 * v [2,2,2,7] + (3 / 2) * v [2,2,4,5] - (3 / 2) * v [2,5,5] + v [4,4,4] = 0 := by
    linear_combination
      -(1 / 729) * q26 + (1 / 13440) * p0 - (1 / 80) * p2 + 45 * p21 - 113 * p29 -
      4 * p27 + 3 * p19 -
      (15 / 2) * p14 - 3 * p28
  have q6 := he (-5) (-5)
  norm_num [evaluate,factor,recK,Nat.factorial] at q6
  have p6 : -(21 / 5) * v [2,2,2,2,2,5] + v [2,2,2,2,6] - 14 * v [2,2,2,4,4] - 112 * v [2,2,2,7] +
        24 * v [2,2,4,5] - 60 * v [2,5,5] = 0 := by
    linear_combination
      (3 / 3125) * q6 + (125 / 24192) * p0 + (25 / 48) * p2 + (3177 / 5) * p21 +
      (27471 / 25) * p29 +
      60 * p27 + 51 * p19 + (513 / 2) * p14 + (153 / 5) * p28 + 31 * p26
  have q9 := he 4 4
  norm_num [evaluate,factor,recK,Nat.factorial] at q9
  have p9 : (3 / 10) * v [2,2,2,2,2,5] + v [2,2,2,4,4] + (26 / 3) * v [2,2,2,7] -
        (3 / 2) * v [2,2,4,5] +
        (9 / 2) * v [2,5,5] = 0 := by
    linear_combination
      -(1 / 9216) * q9 + (2 / 25515) * p0 - (4 / 405) * p2 + (35 / 6) * p21 - (193 / 18) * p29 -
      (7 / 9) * p27 + (8 / 9) * p19 - p14 - (2 / 3) * p28 - (5 / 27) * p26 - (17 / 216) * p6
  have q20 := he (-1) (-1)
  norm_num [evaluate,factor,recK,Nat.factorial] at q20
  have p20 : (20 / 9) * v [2,2,2,7] + v [2,5,5] = 0 := by
    linear_combination
      -(1 / 40) * q20 - (1 / 14515200) * p0 - (1 / 28800) * p2 - (603 / 8) * p21 -
      (24541 / 40) * p29 -
      (17 / 10) * p27 - (13 / 40) * p19 - (447 / 80) * p14 - (39 / 40) * p28 - (5 / 8) * p26 +
      (53 / 240) * p6 + (44 / 15) * p9
  have q15 := he (-2) (-1)
  norm_num [evaluate,factor,recK,Nat.factorial] at q15
  have p15 : -(2 / 5) * v [2,2,2,2,2,5] - (2 / 3) * v [2,2,2,3,3,3] -
        144 * v [2,2,2,7] + 48 * v [2,2,4,5] +
        v [2,3,3,3,3] = 0 := by
    linear_combination
      -24 * q15 - (1 / 15120) * p0 + (1 / 210) * p1 - (1 / 10) * p3 + 49152 * p21 + 406656 * p29 -
      6720 * p25 - 1056 * p18 + 96 * p23 - 96 * p12 + 24 * p16 - 8 * p8 + 5904 * p14 - 384 * p28 +
      656 * p26 - 230 * p6 - 3056 * p9 + 888 * p20
  have q7 := he 4 (-4)
  norm_num [evaluate,factor,recK,Nat.factorial] at q7
  have p7 : v [2,2,2,3,3,3] + 2 * v [2,2,2,7] - 27 * v [2,2,4,5] = 0 := by
    linear_combination
      -(3 / 4096) * q7 - (1 / 1890) * p0 - (2 / 105) * p1 - (1 / 5) * p3 + (93 / 2) * p21 +
      (171 / 2) * p29 + 15 * p25 + 12 * p18 + 3 * p23 + 6 * p12 + 3 * p16 + 2 * p8 - 1125 * p14 -
      3 * p28 - 125 * p26 + (367 / 8) * p6 + 611 * p9 - 186 * p20 - (1 / 2) * p15
  have q4 := he 1 2
  norm_num [evaluate,factor,recK,Nat.factorial] at q4
  have p4 : v [2,2,2,2,2,5] - (70 / 3) * v [2,2,2,7] - 15 * v [2,2,4,5] = 0 := by
    linear_combination
      (10 / 3) * q4 - (8 / 1701) * p0 + (16 / 189) * p1 - (4 / 9) * p3 - (15020 / 3) * p21 +
      19660 * p29 - (1100 / 3) * p25 + (380 / 3) * p18 + (20 / 3) * p23 - (80 / 3) * p12 -
      (10 / 3) * p16 + (40 / 9) * p8 - 2080 * p14 + (40 / 3) * p28 - (2080 / 9) * p26 +
      (820 / 9) * p6 + (10960 / 9) * p9 - (1090 / 3) * p20 - (5 / 18) * p15 + (5 / 9) * p7
  have q13 := he 3 (-6)
  norm_num [evaluate,factor,recK,Nat.factorial] at q13
  have p13 : -2 * v [2,2,2,7] + v [2,2,4,5] = 0 := by
    linear_combination
      -(1 / 43740) * q13 - (1 / 1575) * p0 - (2 / 175) * p1 - (3 / 50) * p3 + (193 / 90) * p21 +
      (727 / 270) * p29 + (1 / 2) * p25 + (17 / 30) * p18 + (1 / 10) * p23 + (2 / 5) * p12 +
      (3 / 20) * p16 + (1 / 5) * p8 - (1624 / 15) * p14 - (1 / 15) * p28 - (1624 / 135) * p26 +
      (40 / 9) * p6 + (7994 / 135) * p9 - (3221 / 180) * p20 - (3 / 80) * p15 - (1 / 8) * p7 +
      (1 / 40) * p4
  have q10 := he 6 (-3)
  norm_num [evaluate,factor,recK,Nat.factorial] at q10
  have p10 : v [2,2,2,7] = 0 := by
    linear_combination
      -(1 / 12150) * q10 - (1 / 224000) * p0 - (9 / 28000) * p1 -
      (27 / 4000) * p3 + (112 / 25) * p21 +
      (776 / 75) * p29 + (12 / 5) * p25 + (42 / 25) * p18 + (18 / 25) * p23 + (18 / 25) * p12 +
      (27 / 50) * p16 + (9 / 50) * p8 - (2811 / 25) * p14 - (24 / 25) * p28 - (937 / 75) * p26 +
      (913 / 200) * p6 + (4559 / 75) * p9 - (937 / 50) * p20 - (27 / 400) * p15 - (9 / 100) * p7 -
      (9 / 500) * p4 + (9 / 10) * p13
  have q11 := he 0 (-2)
  norm_num [evaluate,factor,recK,Nat.factorial] at q11
  have p11 : (1 / 3) * v [2,2,2,2,3,4] + v [2,2,3,3,4] + 2 * v [2,3,4,4] = 0 := by
    linear_combination
      -(1 / 16) * q11 - (1 / 11340) * p0 - (1 / 315) * p1 - (1 / 45) * p2 -
      (1 / 30) * p3 - 1260 * p21 -
      5040 * p29 - 180 * p25 - 60 * p27 - 60 * p18 - 24 * p19 - 6 * p23 - 12 * p12 - 6 * p24 -
      3 * p16 - 2 * p8 - (1 / 3) * p22 + 886 * p14 - 36 * p28 + 98 * p26 - (147 / 4) * p6 -
      (1472 / 3) * p9 + 141 * p20 - (1 / 12) * p15 - (1 / 6) * p7 - (1 / 30) * p4 - 8 * p13 -
      (250 / 3) * p10
  have q17 := he 4 2
  norm_num [evaluate,factor,recK,Nat.factorial] at q17
  have p17 : v [2,3,4,4] = 0 := by
    linear_combination
      (1 / 384) * q17 - (1 / 272160) * p0 - (1 / 7560) * p1 + (1 / 360) * p2 - (1 / 720) * p3 -
      (191 / 6) * p21 + 117 * p29 + (31 / 6) * p25 + (13 / 2) * p27 - (13 / 6) * p18 - 4 * p19 +
      (1 / 3) * p23 + (2 / 3) * p12 + (7 / 4) * p24 - (7 / 24) * p16 - (7 / 36) * p8 +
      (1 / 24) * p22 + (527 / 4) * p14 + (14 / 3) * p28 + (553 / 36) * p26 - (1571 / 288) * p6 -
      (655 / 9) * p9 + (509 / 24) * p20 - (1 / 288) * p15 - (1 / 144) * p7 + (13 / 240) * p4 +
      (5 / 4) * p13 - (41 / 36) * p10 + (1 / 8) * p11
  have q5 := he 0 (-1)
  norm_num [evaluate,factor,recK,Nat.factorial] at q5
  have p5 : v [2,2,2,2,3,4] = 0 := by
    linear_combination
      12 * q5 + (1 / 30240) * p0 + (1 / 420) * p1 + (1 / 30) * p2 + (1 / 20) * p3 + 60480 * p21 +
      483840 * p29 + 8640 * p25 + 2880 * p27 + 1440 * p18 + 576 * p19 + 144 * p23 + 144 * p12 +
      144 * p24 + 36 * p16 + 12 * p8 + 4 * p22 - 2496 * p14 + 1728 * p28 - 264 * p26 + 99 * p6 +
      1324 * p9 - 198 * p20 + (1 / 2) * p15 + (2 / 3) * p7 - (2 / 5) * p4 + 66 * p13 +
      (740 / 3) * p10 + 6 * p11 + 12 * p17
  have h11 : v [2,2,3,3,4] = 0 := by
    linear_combination
      p11 - (1 / 3) * p5 - 2 * p17
  have h13 : v [2,2,4,5] = 0 := by
    linear_combination
      p13 + 2 * p10
  have h4 : v [2,2,2,2,2,5] = 0 := by
    linear_combination
      p4 + (70 / 3) * p10 + 15 * h13
  have h7 : v [2,2,2,3,3,3] = 0 := by
    linear_combination
      p7 - 2 * p10 + 27 * h13
  have h15 : v [2,3,3,3,3] = 0 := by
    linear_combination
      p15 + (2 / 5) * h4 + (2 / 3) * h7 + 144 * p10 - 48 * h13
  have h20 : v [2,5,5] = 0 := by
    linear_combination
      p20 - (20 / 9) * p10
  have h9 : v [2,2,2,4,4] = 0 := by
    linear_combination
      p9 - (3 / 10) * h4 - (26 / 3) * p10 + (3 / 2) * h13 - (9 / 2) * h20
  have h6 : v [2,2,2,2,6] = 0 := by
    linear_combination
      p6 + (21 / 5) * h4 + 14 * h9 + 112 * p10 - 24 * h13 + 60 * h20
  have h26 : v [4,4,4] = 0 := by
    linear_combination
      p26 + (3 / 40) * h4 - (3 / 8) * h6 + (1 / 4) * h9 + 2 * p10 - (3 / 2) * h13 + (3 / 2) * h20
  have h14 : v [2,2,8] = 0 := by
    linear_combination
      p14 + (1 / 9) * h26
  have h22 : v [3,3,3,4] = 0 := by
    linear_combination
      p22 - (2 / 3) * h26 + 6 * h14
  have h8 : v [2,2,2,3,5] = 0 := by
    linear_combination
      p8 - h6 + 30 * p10 - 540 * h14
  have h16 : v [2,3,3,5] = 0 := by
    linear_combination
      p16 - 54 * h14 + 2 * p10
  have h24 : v [3,4,5] = 0 := by
    linear_combination
      p24 - 3 * h14
  have h12 : v [2,2,3,6] = 0 := by
    linear_combination
      p12 - p10 + 18 * h14
  have h23 : v [3,3,6] = 0 := by
    linear_combination
      p23 + 2 * h14
  have h19 : v [2,4,6] = 0 := by
    linear_combination
      p19 + h14
  have h18 : v [2,3,7] = 0 := by
    linear_combination
      p18 - h14
  exact ⟨p0,p1,p2,p3,h4,p5,h6,h7,h8,h9,p10,h11,h12,h13,h14,
    h15,h16,p17,h18,h19,h20,p21,h22,h23,h24,p25,h26,p27,p28,p29⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic
