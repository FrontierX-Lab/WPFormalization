import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedSample

/-! Elimination of the measured characteristic at integer arguments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis

open Universal WP.Analysis.DifferentialPolynomials


set_option maxHeartbeats 36000000 in
-- Eliminate the selected rows of the measured polynomial.
set_option maxRecDepth 32768 in
theorem axis_rows_a (v : List ℕ → ℝ)
    (rows : ∀ a b c d x y, evaluate v (Quartic.recK x y) (weight a b c d) = 0)
    (p76 : v [13] = 0)
    (p67 : v [3, 11] = 0) :
    -(1 / 100) * v [3, 3, 3, 3, 3, 3] + v [3, 3, 3, 7] + (69 / 5) * v [3, 3, 9] + (2 / 15) * v
      [4, 4, 4, 4] - 2 * v [4, 4, 7] = 0 ∧
    (1 / 2) * v [3, 3, 3, 4, 4] - 2 * v [3, 3, 4, 6] + (23 / 2) * v [3, 3, 9] - 8 * v [3, 4, 8]
      + v [3, 6, 6] + (1 / 3) * v [4, 4, 4, 4] - 5 * v [4, 4, 7] = 0 ∧
    -(7 / 300) * v [3, 3, 3, 3, 3, 3] - (1 / 3) * v [3, 3, 3, 3, 5] - v [3, 3, 3, 4, 4] - (1 /
      2) * v [3, 3, 5, 5] + (26 / 5) * v [3, 3, 9] - v [3, 4, 4, 5] + 6 * v [3, 4, 8] + v [3,
      5, 7] - (2 / 15) * v [4, 4, 4, 4] + 2 * v [4, 4, 7] = 0 ∧
    (1 / 80) * v [3, 3, 3, 3, 3, 3] + v [3, 3, 3, 4, 4] - 3 * v [3, 3, 4, 6] + (69 / 2) * v [3,
      3, 9] + (1 / 2) * v [4, 4, 4, 4] - 5 * v [4, 4, 7] + 160 * v [4, 10] - 24 * v [6, 8] -
      (25 / 2) * v [7, 7] = 0 ∧
    -(7 / 75) * v [3, 3, 3, 3, 3, 3] - v [3, 3, 3, 3, 5] + (294 / 5) * v [3, 3, 9] + 12 * v [3,
      4, 4, 5] + (52 / 15) * v [4, 4, 4, 4] - 4 * v [4, 4, 7] + v [5, 5, 5] = 0 ∧
    (1 / 150) * v [3, 3, 3, 3, 3, 3] + (3 / 32) * v [3, 3, 3, 3, 5] - (259 / 20) * v [3, 3, 9]
      - v [3, 4, 4, 5] - (17 / 60) * v [4, 4, 4, 4] + (13 / 12) * v [4, 4, 7] + v [4, 5, 6] = 0
      ∧
    (1 / 50) * v [3, 3, 3, 3, 3, 3] + (1 / 8) * v [3, 3, 3, 3, 5] - (63 / 5) * v [3, 3, 9] - 2
      * v [3, 4, 4, 5] - (3 / 5) * v [4, 4, 4, 4] + v [4, 4, 7] = 0 ∧
    (29 / 100) * v [3, 3, 3, 3, 3, 3] + v [3, 3, 3, 3, 5] - 12 * v [3, 3, 4, 6] - (3 / 2) * v
      [3, 3, 5, 5] - (456 / 5) * v [3, 3, 9] - 38 * v [3, 4, 4, 5] - (133 / 15) * v [4, 4, 4,
      4] + 220 * v [4, 10] - 57 * v [5, 9] - 96 * v [6, 8] - 47 * v [7, 7] = 0 ∧
    (41 / 1200) * v [3, 3, 3, 3, 3, 3] - 3 * v [3, 3, 4, 6] - (17 / 16) * v [3, 3, 5, 5] - (159
      / 10) * v [3, 3, 9] - (73 / 12) * v [3, 4, 4, 5] + v [3, 4, 8] - (379 / 360) * v [4, 4,
      4, 4] + (2095 / 6) * v [4, 10] + (437 / 8) * v [5, 9] + 8 * v [6, 8] + (31 / 24) * v [7,
      7] = 0 ∧
    -(3 / 400) * v [3, 3, 3, 3, 3, 3] + v [3, 3, 4, 6] + (1 / 2) * v [3, 3, 5, 5] + (33 / 5) *
      v [3, 3, 9] + (11 / 6) * v [3, 4, 4, 5] + (4 / 15) * v [4, 4, 4, 4] - (470 / 3) * v [4,
      10] - (57 / 2) * v [5, 9] - 8 * v [6, 8] - (8 / 3) * v [7, 7] = 0 ∧
    (29 / 480) * v [3, 3, 3, 3, 3, 3] + (65 / 32) * v [3, 3, 5, 5] + v [3, 3, 9] - (10 / 3) * v
      [3, 4, 4, 5] - (191 / 144) * v [4, 4, 4, 4] - (6275 / 4) * v [4, 10] - (5835 / 16) * v
      [5, 9] - 160 * v [6, 8] - (1015 / 16) * v [7, 7] = 0 ∧
    (92 / 5) * v [4, 10] + (179 / 35) * v [5, 9] + (88 / 35) * v [6, 8] + v [7, 7] = 0 ∧
    63 * v [4, 10] + 8 * v [5, 9] + v [6, 8] = 0 := by
  have h := rows 0 1 0 (-1) 6 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p59 : -(1 / 100) * v [3, 3, 3, 3, 3, 3] + v [3, 3, 3, 7] + (69 / 5) * v [3, 3, 9] + (2 /
      15) * v [4, 4, 4, 4] - 2 * v [4, 4, 7] = 0 := by
    linear_combination
      (1 / 12960) * h - (20808 / 5) * p76 - (1302 / 5) * p67
  have h := rows 0 0 0 1 6 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p66 : (1 / 2) * v [3, 3, 3, 4, 4] - 2 * v [3, 3, 4, 6] + (23 / 2) * v [3, 3, 9] - 8 * v
      [3, 4, 8] + v [3, 6, 6] + (1 / 3) * v [4, 4, 4, 4] - 5 * v [4, 4, 7] = 0 := by
    linear_combination
      (1 / 15552) * h + 217 * p67 + (5 / 2) * p59
  have h := rows 0 0 0 1 4 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p65 : -(7 / 300) * v [3, 3, 3, 3, 3, 3] - (1 / 3) * v [3, 3, 3, 3, 5] - v [3, 3, 3, 4,
      4] - (1 / 2) * v [3, 3, 5, 5] + (26 / 5) * v [3, 3, 9] - v [3, 4, 4, 5] + 6 * v [3, 4, 8]
      + v [3, 5, 7] - (2 / 15) * v [4, 4, 4, 4] + 2 * v [4, 4, 7] = 0 := by
    linear_combination
      -(1 / 1024) * h - 296 * p67 - p59
  have h := rows 1 1 0 (-1) 6 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p58 : (1 / 80) * v [3, 3, 3, 3, 3, 3] + v [3, 3, 3, 4, 4] - 3 * v [3, 3, 4, 6] + (69 /
      2) * v [3, 3, 9] + (1 / 2) * v [4, 4, 4, 4] - 5 * v [4, 4, 7] + 160 * v [4, 10] - 24 * v
      [6, 8] - (25 / 2) * v [7, 7] = 0 := by
    linear_combination
      -(1 / 5184) * h + 3 * p66
  have h := rows 0 1 0 (-1) 4 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p72 : -(7 / 75) * v [3, 3, 3, 3, 3, 3] - v [3, 3, 3, 3, 5] + (294 / 5) * v [3, 3, 9] +
      12 * v [3, 4, 4, 5] + (52 / 15) * v [4, 4, 4, 4] - 4 * v [4, 4, 7] + v [5, 5, 5] = 0 :=
      by
    linear_combination
      (3 / 256) * h - 89508 * p76 - 3552 * p67 - 4 * p59
  have h := rows 0 1 0 (-1) 3 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p70 : (1 / 150) * v [3, 3, 3, 3, 3, 3] + (3 / 32) * v [3, 3, 3, 3, 5] - (259 / 20) * v
      [3, 3, 9] - v [3, 4, 4, 5] - (17 / 60) * v [4, 4, 4, 4] + (13 / 12) * v [4, 4, 7] + v [4,
      5, 6] = 0 := by
    linear_combination
      (1 / 972) * h + (57187 / 4) * p76 + (1663 / 4) * p67 + (7 / 24) * p59 - (1 / 8) * p72
  have h := rows 0 1 0 (-1) 5 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p69 : (1 / 50) * v [3, 3, 3, 3, 3, 3] + (1 / 8) * v [3, 3, 3, 3, 5] - (63 / 5) * v [3,
      3, 9] - 2 * v [3, 4, 4, 5] - (3 / 5) * v [4, 4, 4, 4] + v [4, 4, 7] = 0 := by
    linear_combination
      (1 / 250) * h - (254183 / 2) * p76 - (12919 / 2) * p67 - (175 / 12) * p59 - (1 / 12) *
      p72 + 6 * p70
  have h := rows 1 1 0 (-1) 4 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p57 : (29 / 100) * v [3, 3, 3, 3, 3, 3] + v [3, 3, 3, 3, 5] - 12 * v [3, 3, 4, 6] - (3 /
      2) * v [3, 3, 5, 5] - (456 / 5) * v [3, 3, 9] - 38 * v [3, 4, 4, 5] - (133 / 15) * v [4,
      4, 4, 4] + 220 * v [4, 10] - 57 * v [5, 9] - 96 * v [6, 8] - 47 * v [7, 7] = 0 := by
    linear_combination
      (3 / 512) * h + 6 * p65 + 4 * p58 - p72 + 16 * p69
  have h := rows 0 0 0 1 3 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p64 : (41 / 1200) * v [3, 3, 3, 3, 3, 3] - 3 * v [3, 3, 4, 6] - (17 / 16) * v [3, 3, 5,
      5] - (159 / 10) * v [3, 3, 9] - (73 / 12) * v [3, 4, 4, 5] + v [3, 4, 8] - (379 / 360) *
      v [4, 4, 4, 4] + (2095 / 6) * v [4, 10] + (437 / 8) * v [5, 9] + 8 * v [6, 8] + (31 / 24)
      * v [7, 7] = 0 := by
    linear_combination
      -(1 / 486) * h + (1663 / 2) * p67 + (7 / 4) * p59 + p66 + (7 / 2) * p65 + (7 / 2) * p58 +
      19 * p69 - (23 / 24) * p57
  have h := rows 0 0 0 1 5 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p60 : -(3 / 400) * v [3, 3, 3, 3, 3, 3] + v [3, 3, 4, 6] + (1 / 2) * v [3, 3, 5, 5] +
      (33 / 5) * v [3, 3, 9] + (11 / 6) * v [3, 4, 4, 5] + (4 / 15) * v [4, 4, 4, 4] - (470 /
      3) * v [4, 10] - (57 / 2) * v [5, 9] - 8 * v [6, 8] - (8 / 3) * v [7, 7] = 0 := by
    linear_combination
      -(1 / 3000) * h - (12919 / 24) * p67 - (175 / 48) * p59 + (3 / 4) * p66 - (35 / 24) * p65
      - (19 / 24) * p58 - (55 / 12) * p69 + (25 / 96) * p57 - (1 / 4) * p64
  have h := rows 1 1 0 (-1) 3 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p62 : (29 / 480) * v [3, 3, 3, 3, 3, 3] + (65 / 32) * v [3, 3, 5, 5] + v [3, 3, 9] - (10
      / 3) * v [3, 4, 4, 5] - (191 / 144) * v [4, 4, 4, 4] - (6275 / 4) * v [4, 10] - (5835 /
      16) * v [5, 9] - 160 * v [6, 8] - (1015 / 16) * v [7, 7] = 0 := by
    linear_combination
      -(5 / 486) * h + 5 * p66 + (35 / 2) * p65 + (95 / 6) * p58 + (5 / 2) * p72 + 20 * p70 +
      (485 / 6) * p69 - (175 / 48) * p57 - 5 * p64 + (15 / 4) * p60
  have h := rows 1 1 0 (-1) 5 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p75 : (92 / 5) * v [4, 10] + (179 / 35) * v [5, 9] + (88 / 35) * v [6, 8] + v [7, 7] = 0
      := by
    linear_combination
      (1 / 8750) * h - (9 / 35) * p66 + (1 / 2) * p65 + (107 / 210) * p58 - (1 / 210) * p72 +
      (12 / 35) * p70 + (131 / 70) * p69 - (5 / 48) * p57 + (3 / 35) * p64 + (9 / 20) * p60 -
      (1 / 35) * p62
  have h := rows 1 1 0 (-1) (-4) 0
  norm_num [evaluate,weight,factor,Quartic.recK,Nat.factorial] at h
  have p74 : 63 * v [4, 10] + 8 * v [5, 9] + v [6, 8] = 0 := by
    linear_combination
      -(1 / 184320) * h - (2 / 5) * p66 - (35 / 36) * p65 - (209 / 270) * p58 - (25 / 216) *
      p72 - (2 / 3) * p70 - (73 / 18) * p69 + (7 / 54) * p57 + (4 / 3) * p64 + (5 / 2) * p60 -
      (2 / 45) * p62 + (35 / 18) * p75
  exact ⟨p59, p66, p65, p58, p72, p70, p69, p57, p64, p60, p62, p75, p74⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis
